import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132506789224625) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 3449251) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 122610245066955)) (node (node (lf 9961593105864873607174) (lf 17114783935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 12080021511) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 134706081112293)) (node (node (lf 6715326495144419672198) (lf 3277083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 12886147096) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 15302393956) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434569) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 16980549861) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 3441023) (lf 127005875364007) (lf 127005875364007)) (lf 1564735) (lf 16980353243)) (node (node (lf 1187977) (lf 16980582593) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 61029942616103)) (node (node (lf 828750302635262088) (lf 3457321) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840803) (lf 11274977320) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 1925227)) (node (node (lf 10805813401) (lf 3293529) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184565) (lf 14630469716) (lf 136902151184565) (lf 136902151184565)) (lf 6107586627) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 16712130793) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 12214902838) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 1827023)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 12080021521) (lf 3288719403) (lf 3288719403)) (lf 13893181639) (lf 1108013067185733798)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3424613) (lf 11476983971) (lf 11476983971)) (node (lf 34638710399003) (lf 128658162139236) (lf 34638710399003) (lf 34638710399003)) (lf 14161600663) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 15704563818) (lf 128104447385737) (lf 128104447385737)) (lf 12953575613) (lf 7181475939)) (node (node (lf 702645114753925252) (lf 3162383) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 5436416009) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3277119) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 138550679928886) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3342703) (lf 125905692565667) (lf 125905692565667)) (node (lf 104466155389082) (lf 139654083887216) (lf 104466155389082) (lf 104466155389082)) (lf 1549304248150851608) (lf 13577312605488510992464)))) (node (node (node (node (lf 548899) (lf 1007667) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 3187075) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138605) (lf 999920078253867162)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 14161600707) (lf 134705812644005)) (node (node (lf 84626873552489231146975240) (lf 3277089) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7084346957107568115856) (lf 125354526933016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3457359) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 16644571256) (lf 106115288719541) (lf 106115288719541)) (lf 14027448525) (lf 9298240007368015970476))) (node (node (node (lf 565253) (lf 16712130791) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 1089543) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705583) (lf 16980353229)) (node (node (lf 1204243) (lf 2040049) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 13208337187768711561254)) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 128654135607336) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 109412288176133265261609034)) (node (node (lf 1335331) (lf 3195229) (lf 1335331) (lf 1335331)) (node (lf 106115288604825) (lf 16107044948) (lf 106115288604825) (lf 106115288604825)) (lf 1728659) (lf 69826438291535))) (node (node (node (lf 79791760533807327459983364) (lf 16712016057) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 1572997) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 17114587355)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 62129454243941)) (node (node (lf 1946378261) (lf 3359031) (lf 1946378261) (lf 1946378261)) (node (lf 1098981675520925844) (lf 138550545711156) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15906513101) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (lf 135254830104774) (lf 140203773452495))) (node (node (node (lf 1679493) (lf 1711436586065559612) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 16644087928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953559217) (lf 6913024067)) (node (node (lf 30238650343447) (lf 3293455) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 16107044881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 66528037642281)) (node (node (lf 14832607389) (lf 3391811) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552431766) (lf 12482936890) (lf 855785096552431766) (lf 855785096552431766)) (lf 100949364644900102929465414) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 3457393) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860085) (lf 52233044189211) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597573) (lf 1666398938913718322) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3416479) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472861) (lf 1810525)) (node (node (lf 1695903) (lf 2089213) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 13422362631) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 130307497435301)) (node (node (lf 101715631349911) (lf 3227941) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827363070096) (lf 136349643374616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 119860189937736) (lf 106115288719529) (lf 106115288719529)) (lf 14027432137) (lf 62129856929895))) (node (node (node (lf 1613957) (lf 2089207) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 1187973) (lf 31338833174565) (lf 31338833174565)) (lf 11732412989545260630046) (lf 69825364451407)) (node (node (lf 1812127763) (lf 1144052860462170304) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3178801) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 139649252048936) (lf 33538930286613) (lf 33538930286613)) (lf 7315497035) (lf 109412288176132714901618730)) (node (node (lf 6644080675) (lf 3277151) (lf 6644080675) (lf 6644080675)) (node (lf 7084382990303170461848) (lf 125358956118106) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933445) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 8389615707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 1089620) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 17114587343)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 13422362641) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 62129454243913)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930803) (lf 109963377180726) (lf 34638441930803) (lf 34638441930803)) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3539303) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124557991190806554) (lf 138553901154406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 135254830006422) (lf 8855513644349823500462))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 106993846205060452603936802)) (node (node (lf 10268893331) (lf 3195157) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 16912449553) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 1107989974220062870) (lf 128655343566906) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13893198023) (lf 130307900350669)) (node (node (lf 8412526037914533249156) (lf 3391859) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 52232909905947) (lf 16175194345)))) (node (node (node (node (lf 1335443) (lf 16510779602) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3539325) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697964) (lf 68725718556749)) (node (node (lf 139273) (lf 2089201) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 14630469639) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 1099005867796758692)) (node (node (lf 720660063086346376) (lf 3309863) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187603) (lf 100066832859176) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 8855486620552901755048)) (node (node (lf 106113677910169) (lf 3490133) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297257) (lf 131954818023496) (lf 136901614297257) (lf 136901614297257)) (lf 1728595) (lf 62129856897071))) (node (node (node (lf 581639) (lf 2023607) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 11275378728) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 1827035)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 10200743953) (lf 15906218149) (lf 15906218149)) (lf 12027736546106405347334) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3195187) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 109963242962996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 131407411765419)) (node (node (lf 6644129827) (lf 3162467) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405299277976) (lf 136354072559706) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6241820741) (lf 132507192058031))) (node (node (node (lf 630801) (lf 8523833403) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 15301910628) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751483038) (lf 1826977)) (node (node (lf 86321931657363) (lf 3244301) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 57731273269289)) (node (node (lf 10805813403) (lf 3195197) (lf 10805813403) (lf 10805813403)) (node (lf 34638307680295) (lf 126456051843126) (lf 34638307680295) (lf 34638307680295)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 3457387) (lf 95119098552483) (lf 95119098552483)) (node (lf 104466222637226) (lf 138554169589866) (lf 104466222637226) (lf 104466222637226)) (lf 8120868889) (lf 62129856946281))) (node (node (node (lf 647175) (lf 1720444884831944766) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 10200743943) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 13134568226422340206628)) (node (node (lf 100615985488019) (lf 3424537) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 92369177608216) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 139104396091621)) (node (node (lf 30239321546787) (lf 3252619) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 104576584825607806998102042) (lf 16175177937))))) (node (node (node (node (node (lf 286727) (lf 8892402629997261095088) (lf 286727) (lf 286727)) (node (lf 56628003266595) (lf 3473785) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021045) (lf 122610245001371)) (node (node (lf 1302673) (lf 17114718431) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 130307766132933)) (node (node (lf 1253401) (lf 3490077) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 109961363914776) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 15436611686) (lf 66524279119913) (lf 66524279119913)) (lf 62127843418185) (lf 9298240007368016167116))) (node (node (node (lf 73733) (lf 16980549813) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 3473791) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 14832853149)) (node (node (lf 1319057) (lf 2072817) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 56631493189671)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 119858042454056) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 12953329821) (lf 3359067) (lf 12953329821) (lf 12953329821)) (node (lf 101716973658265) (lf 15301640276) (lf 101716973658265) (lf 101716973658265)) (lf 6107586579) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 16712114409) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 12482723845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117039) (lf 2089183)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 9076870068535266164902)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134702322458773) (lf 128654940913716) (lf 134702322458773) (lf 134702322458773)) (lf 14832738507) (lf 129758144315562)) (node (node (lf 93469629776035) (lf 3457381) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064487979) (lf 131956697071716) (lf 33539064487979) (lf 33539064487979)) (lf 14966907031) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 16107044869) (lf 128104984289417) (lf 128104984289417)) (lf 12953575609) (lf 6778806339)) (node (node (lf 810733704834072708) (lf 3211535) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 99135754491495030974873608) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3309887) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 139650191573046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 1794139) (lf 13577312605488510992432)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3219847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138589) (lf 999920078253801626)) (node (node (lf 1433735) (lf 1148553160883421374) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 945866985711370435) (lf 128108474179749)) (node (node (lf 88520954929301) (lf 3359011) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 126454038577176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 16913006716) (lf 101717107974313) (lf 101717107974313)) (lf 14027448521) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 2040055) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 139269) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 16980353181)) (node (node (lf 1543675923) (lf 16712081601) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 1026930679425286276) (lf 13208364209916567142438)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 131952670539816) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 2617548835) (lf 3277149) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184553) (lf 16643981396) (lf 136902151184553) (lf 136902151184553)) (lf 14698569923) (lf 69826438291503))) (node (node (node (lf 79791760605864921497911300) (lf 1121531563521933496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 14967070879)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 66527500755045)) (node (node (lf 4093878299) (lf 3408183) (lf 4093878299) (lf 4093878299)) (node (lf 1098979476296204436) (lf 139650057355316) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14832738501) (lf 68727060930667)) (node (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (node (lf 94905178124558541550665770) (lf 128658296356966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122059885166742) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 16980484285) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 16912449541) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953559201) (lf 6913024035)) (node (node (lf 10256524826167014998022) (lf 3326223) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 16107315312) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 62129453998121)) (node (node (lf 8117414157133615939732) (lf 3178821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1107989974287311014) (lf 119859250413626) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860077) (lf 51133398278219) (lf 13577312604388730732592)))) (node (node (node (node (lf 1204359) (lf 2023669) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3441021) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 68725718605909)) (node (node (lf 1695919) (lf 17114833089) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 13422878792) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 1099008067021611204)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 125357748158536) (lf 106115288719513) (lf 106115288719513)) (lf 132505178579145) (lf 69826572574827))) (node (node (node (lf 73735) (lf 17114783927) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 10200743941) (lf 57727112241189) (lf 57727112241189)) (lf 11732696719070832476190) (lf 69825364451359)) (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3211569) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 131407546245323)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433594024) (lf 126458467762266) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 51132995625029) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 8389615675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 14630469637) (lf 128104984289447) (lf 128104984289447)) (lf 7084410014100092207262) (lf 17114587295)) (node (node (lf 46732801155093) (lf 3227913) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 13422960712) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 62129454243881)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (node (lf 31339772796967) (lf 12214501430) (lf 31339772796967) (lf 31339772796967)) (lf 1695823) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3359083) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559963) (lf 139653412798566) (lf 105016045559963) (lf 105016045559963)) (lf 1108007568218308758) (lf 9372026984762365821102))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 139271) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 1876069)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124826914795126800) (lf 16912621692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 130307900350637)) (node (node (lf 8412526040113556504708) (lf 3424627) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11658617006051033448476) (lf 104576584825608357357961290) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 16980582645) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 3359103) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697948) (lf 68725718556701)) (node (node (lf 270353) (lf 17114734785) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 1099008066820014244)) (node (node (lf 828750302635278484) (lf 3375401) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959873587) (lf 102265856147496) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 9150634525732254580904)) (node (node (lf 10805829785) (lf 3178841) (lf 10805829785) (lf 10805829785)) (node (lf 136901614297241) (lf 136352864600136) (lf 136901614297241) (lf 136901614297241)) (lf 6107603027) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 57728185999397) (lf 12080021509) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117051) (lf 14967070927)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 10201735192) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 1108016365787996358)) (node (node (lf 120407194820755) (lf 3277107) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 12080283700) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 130857723322570)) (node (node (lf 87650737709102135901454371) (lf 3309923) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 6241820693) (lf 140203907735759))) (node (node (node (lf 368669) (lf 8255266907) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 15435874309) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588483047582) (lf 1810641)) (node (node (lf 99516071190675) (lf 3260685) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 5436416069) (lf 66528037642341)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 128655075131446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 3342701) (lf 99517145063587) (lf 99517145063587)) (node (lf 104466222637210) (lf 139653681234026) (lf 104466222637210) (lf 104466222637210)) (lf 8120770585) (lf 62129856946225))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 10201653272) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 13134550210374361710628)) (node (node (lf 10671546515) (lf 3162395) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 98966247473176) (lf 132503030849709) (lf 132503030849709)) (lf 1044945627757707400) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3424585) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 13423345736) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 132507057823949)) (node (node (lf 56627600613411) (lf 3375481) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 122610379350219) (lf 16175177905))))) (node (node (node (node (node (lf 286739) (lf 1007715) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 3506553) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 120410684874907)) (node (node (lf 1433745) (lf 17114718399) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 14161584323) (lf 130307766132901)) (node (node (lf 1677910037) (lf 3408159) (lf 1677910037) (lf 1677910037)) (node (lf 132504104607917) (lf 10201235480) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3293515) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 15705047146) (lf 66524279119897) (lf 66524279119897)) (lf 12396576851988690042896) (lf 9298240007368016167084))) (node (node (node (lf 172037) (lf 16443547829) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 3539327) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 139103053766861)) (node (node (lf 1450129) (lf 16980517057) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 15704342535) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 13208364209916567371846)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 125355600674856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 12953329817) (lf 3391835) (lf 12953329817) (lf 12953329817)) (node (lf 136901614280873) (lf 15435874388) (lf 136901614280873) (lf 136901614280873)) (lf 1794259) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 16712114361) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 12483338298) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 1826975)) (node (node (lf 945840594210685075) (lf 3449251) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 15503794375) (lf 1108016365720617126)) (node (node (lf 1286173) (lf 3473717) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 131953475846196) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 130857655943338)) (node (node (lf 1351717) (lf 3506533) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 136354743648356) (lf 33539064487963) (lf 33539064487963)) (lf 16577716375) (lf 140203773485263))) (node (node (node (lf 1417361) (lf 1711436586065690716) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 16107217008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575585) (lf 6778806307)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091751) (lf 12886425658) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (lf 52233044189267) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3375485) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472885) (lf 990912328639266970)) (node (node (lf 1695879) (lf 17114833145) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 1572871) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 134706081079493)) (node (node (lf 84122774184073) (lf 3178789) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 128653061865496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 17047224446) (lf 101717107974297) (lf 101717107974297)) (lf 132505178595529) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 16712130743) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 1187845) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 1135028616763637916)) (node (node (lf 1812111379) (lf 2040001) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 1026932878448541828) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 109411845445267746617638954)) (node (node (lf 2885984291) (lf 3162463) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184537) (lf 16912449620) (lf 136902151184537) (lf 136902151184537)) (lf 14698569875) (lf 110620845065368920025317422))) (node (node (node (lf 110512261243017) (lf 8523849851) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 13422862408) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 1572881) (lf 7449468971) (lf 7449468971)) (lf 15503843527) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3424567) (lf 6241361947) (lf 6241361947)) (node (lf 1098981675319459988) (lf 102266795671606) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15906480325) (lf 62129722712141)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 135254830104726) (lf 9372026984762366017742))) (node (node (node (lf 1679517) (lf 16980353213) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 16912523388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953460897) (lf 7181459523)) (node (node (lf 87421443301523) (lf 3473683) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 16643981329) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 66527500509225)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (node (lf 1107989974287310998) (lf 125356808634426) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14966989007) (lf 132507057873069)) (node (node (lf 6641602578041397330052) (lf 3539313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860061) (lf 51133398278171) (lf 16175194349)))) (node (node (node (node (lf 1335431) (lf 2007251) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3473789) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971869) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 2089209) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 688135) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 1099008067021611172)) (node (node (lf 88520954912905) (lf 3211559) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 139648178307096) (lf 3959857203) (lf 3959857203)) (lf 129206509478091) (lf 9150666052579048063176)) (node (node (lf 1297054836638056464) (lf 3391829) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (lf 16174948553) (lf 69826572574823))) (node (node (node (lf 188423) (lf 2023655) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 10201636888) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405495) (lf 1576312102422429726)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 15906250925) (lf 17046683655) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 102266661453876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 131407546245291)) (node (node (lf 3422871587) (lf 3342687) (lf 3422871587) (lf 3422871587)) (node (lf 9150418326558640242840) (lf 128657491050586) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51132995624981) (lf 140203907735783))) (node (node (node (lf 237585) (lf 8523833451) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 14630821978) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751548590) (lf 1827037)) (node (node (lf 46732801187861) (lf 3178765) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 688145) (lf 11879702699) (lf 11879702699)) (lf 4899528773) (lf 66527500755017)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 119858981978166) (lf 34638441930791) (lf 34638441930791)) (lf 5436465227) (lf 68726792478797)) (node (node (lf 88253503491431971867082756) (lf 3391851) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399583387) (lf 131957099724906) (lf 103916399583387) (lf 103916399583387)) (lf 8120868937) (lf 9372026984762097385646))) (node (node (node (lf 385041) (lf 1720444884832075870) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 1187847) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 59930162520101)) (node (node (lf 10671562903) (lf 3211543) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 17046683665) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1044949476249747652) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3211591) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813353) (lf 136351925076026) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 139104127639757)) (node (node (lf 8412526040113757855876) (lf 3473779) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11658900734477227884572) (lf 104576584825608357357961242) (lf 16175194321)))) (node (node (node (node (lf 1597603) (lf 16712114405) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 3383707) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 12839352759550854397980)) (node (node (lf 401425) (lf 2089153) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 828746454143238280) (lf 3408169) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405347) (lf 12886278184) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 9150666052579047833768)) (node (node (lf 12953329823) (lf 3227993) (lf 12953329823) (lf 12953329823)) (node (lf 106115288703145) (lf 138551887888456) (lf 106115288703145) (lf 106115288703145)) (lf 5704933443) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 8121032761) (lf 1237127) (lf 1237127)) (node (lf 57728186064937) (lf 12080685108) (lf 57728186064937) (lf 57728186064937)) (lf 106115691372719) (lf 17114587355)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13490512067) (lf 1108016365787996326)) (node (node (lf 120409073901723) (lf 3309875) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 119858847760436) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 130857723322538)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399027) (lf 139652607492186) (lf 34638710399027) (lf 34638710399027)) (lf 12544200348022960848916) (lf 140203907735727))) (node (node (node (lf 630813) (lf 8255266875) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 15436128358) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 122060556337312)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 12684861595) (lf 3162431) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 131953610063926) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 3285391) (lf 125905424130211) (lf 125905424130211)) (node (lf 855787295844155546) (lf 136355548954736) (lf 855787295844155546) (lf 855787295844155546)) (lf 189121637711896) (lf 62129722695761))) (node (node (node (lf 647199) (lf 17114783983) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 11274616839) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 13134568224772871192612)) (node (node (lf 12282159251) (lf 3195163) (lf 12282159251) (lf 12282159251)) (node (lf 106114751783081) (lf 100065759117336) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747592) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3490121) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136297) (lf 1572948) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 30239724216359) (lf 3408249) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 122610379350171) (lf 16175145169))))) (node (node (node (node (node (lf 548883) (lf 1007699) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 3539321) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 999920078253867210)) (node (node (lf 1695889) (lf 17114587327) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 134705812644037)) (node (node (lf 1677893641) (lf 3211553) (lf 1677893641) (lf 1677893641)) (node (lf 132504104607913) (lf 119856968712216) (lf 132504104607913) (lf 132504104607913)) (lf 50033081278531) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 16107700336) (lf 66524279021593) (lf 66524279021593)) (lf 114912858317001) (lf 8855504637150434525356))) (node (node (node (lf 303109) (lf 1135043461982748852) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 1105925) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 139103053766813)) (node (node (lf 1712273) (lf 2072769) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 15704580202) (lf 7315365933) (lf 7315365933)) (lf 918844288368394372) (lf 13208364209916567371814)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 126455112319016) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 7084274890716363292816) (lf 3440987) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614280857) (lf 15704342612) (lf 136901614280857) (lf 136901614280857)) (lf 1728707) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 136905641238713) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 1572869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 14967070927)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 1908841)) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675520925860) (lf 136351522422836) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14027432133) (lf 1941613)) (node (node (lf 24741763391523) (lf 3539301) (lf 24741763391523) (lf 24741763391523)) (node (lf 34638576115755) (lf 138553766936676) (lf 34638576115755) (lf 34638576115755)) (lf 16577519767) (lf 140203773485231))) (node (node (node (lf 1679505) (lf 1711436586065690684) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 16643981317) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953559225) (lf 7181492323)) (node (node (lf 30238247673875) (lf 3260687) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 66528037642313)) (node (node (lf 14832345237) (lf 3547567) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (lf 52233044189259) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 3391869) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472877) (lf 999919527894007962)) (node (node (lf 1433759) (lf 17114833137) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 1572999) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 134706081079461)) (node (node (lf 101715094462613) (lf 3195173) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 131951596797976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 14966579351) (lf 3244369) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 13422461000) (lf 136901614297269) (lf 136901614297269)) (lf 16174948559) (lf 1957999))) (node (node (node (lf 1351813) (lf 17114783975) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 1089553) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 1826911)) (node (node (lf 5570207763) (lf 1974465) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 1026932878649892996) (lf 135805726957799)) (node (node (lf 102815008792731) (lf 3326251) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 138549740404776) (lf 33538930286629) (lf 33538930286629)) (lf 6241755211) (lf 109412288176133265261412394)) (node (node (lf 3422855203) (lf 3211615) (lf 3422855203) (lf 3422855203)) (node (lf 136901614182553) (lf 17046683732) (lf 136901614182553) (lf 136901614182553)) (lf 6241820755) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 8389615723) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 688133) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3178761) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 1573009) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 66528037642343)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 12886392886) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 135254024700054) (lf 9372026984762366017710))) (node (node (node (lf 1679533) (lf 1139544861982818492) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 17046683653) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 7181459491)) (node (node (lf 100615582834835) (lf 3490067) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 16644186232) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147913) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3227973) (lf 4228128799) (lf 4228128799)) (node (lf 1107986675685179542) (lf 126456320278586) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16040730831) (lf 139104127639781)) (node (node (lf 8412490009117514285188) (lf 3359091) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 52232909905995) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 2023635) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3506557) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 68725718605853)) (node (node (lf 1187857) (lf 17114800321) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 1106004) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 98967321215016) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 9150666052579048063144)) (node (node (lf 106113677910173) (lf 3424597) (lf 106113677910173) (lf 106113677910173)) (node (lf 101717107875993) (lf 128656283091016) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 62129856897103))) (node (node (node (lf 319495) (lf 16577781943) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 11274616837) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405487) (lf 1576329145188204574)) (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (node (lf 12684992677) (lf 17046757502) (lf 12684992677) (lf 12684992677)) (lf 12027628456416746422278) (lf 135805726941351)) (node (node (lf 120409073885339) (lf 3326257) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 12886376500) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 130307900137643)) (node (node (lf 6644097059) (lf 3514795) (lf 6644097059) (lf 6644097059)) (node (lf 9150449853405433495704) (lf 131956025983066) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 46734814781461) (lf 132507192058063))) (node (node (node (lf 368657) (lf 8523833435) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 15301640197) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548574) (lf 1827025)) (node (node (lf 83418980732527781374738436) (lf 3195149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 1187924) (lf 11879702695) (lf 11879702695)) (lf 5436416071) (lf 66527500754985)) (node (node (lf 85837127663781805736280084) (lf 3522875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638441930775) (lf 125356540198966) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 68726792478765)) (node (node (lf 88255274378863047984037892) (lf 3441003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 136355146301546) (lf 105015911211163) (lf 105015911211163)) (lf 5704851481) (lf 1974385))) (node (node (node (lf 647185) (lf 1720444884832075838) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 1187975) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 13134568226422340206660)) (node (node (lf 12282175639) (lf 3227927) (lf 12282175639) (lf 12282175639)) (node (lf 97318524526761) (lf 17046839422) (lf 97318524526761) (lf 97318524526761)) (lf 936859236700815496) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3227975) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 139104127639725)) (node (node (lf 1368103) (lf 3539315) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 104576584816600607743361050) (lf 16175177961)))) (node (node (node (node (lf 873787397950718084) (lf 16712114357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 3408255) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808193998979228) (lf 14832853197)) (node (node (lf 663569) (lf 2072825) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 61029942616163)) (node (node (lf 828750302635278472) (lf 3424553) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405331) (lf 109962437656616) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 9150666052578913616040)) (node (node (lf 106113677893785) (lf 3277145) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 139651399532616) (lf 106115288703129) (lf 106115288703129)) (lf 5704933395) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 206716307046456) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 12214255621) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372703) (lf 14967070879)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (node (lf 134702859493557) (lf 125356405981236) (lf 134702859493557) (lf 134702859493557)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (node (lf 34638710399019) (lf 126459138850916) (lf 34638710399019) (lf 34638710399019)) (lf 14967005335) (lf 140203773485287))) (node (node (node (lf 630829) (lf 8255135803) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 15704342533) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 6913040483)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 7047094345) (lf 62129454227497)) (node (node (lf 14832345243) (lf 3211583) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 136351656640566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989323) (lf 68727060930637)) (node (node (lf 99517413499043) (lf 3309935) (lf 99517413499043) (lf 99517413499043)) (node (lf 103366643761306) (lf 138554572243056) (lf 103366643761306) (lf 103366643761306)) (lf 189124053631000) (lf 62129722499121))) (node (node (node (lf 647215) (lf 17114783967) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 11275395112) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 13134568226422339960868)) (node (node (lf 12282224791) (lf 3244315) (lf 12282224791) (lf 12282224791)) (node (lf 132503030849705) (lf 102264782405656) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249731208) (lf 136904835915945)) (node (node (lf 86441664369572614550798358) (lf 3162443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136281) (lf 14631305306) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 139104127590605)) (node (node (lf 56628003282983) (lf 3424633) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 121510733373595) (lf 16175145137))))))
set_option maxRecDepth 524288 in
private def p2475526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30624bfca0912fd106e24185410959106620d806b0831350e4268869141a233450d8c1288230e4410c826c881f10442074d418a92151c3494d3f843a1b0269ec5a50c5934ee3dc8d39843a1af269bc39106d5232626688c89a6b152c2534d338a9612b2312c6270c4934c6263848a9a130ea4663c1a5023d32e620683489903130c35d48cb928e232c41f4c4989421a62513c20f04d52486108836e918f231c67b80e5145a289c52785d51496248451b837d070628fc51d8a47195e10fc21e8095132b190426085d0924333dc52785d51496231c1b98ce114660394026811f034a291a463c0e5198e231a464c7b70d75231e67b88c91476338451980e50042293c2ea8a4b19d6294c4ca8c491902013451b88c70dae1ba452d8a63098a228c2e78a6b102a3422463ccf701ca009c0128023107e27f450188c3118e25044908339048a0c4c0fb836f147d320608f811d02c2196407185a90b9931264648a3b1a62320467b8d33189220fa640ca3719ee20ec07286d70dd2320452d8a63098a22bc2e88cb9076534ce6708a33004e00944a08339062628fc1c98a469a63338451983a9148d232646480e5198f33ac529885710a2331c5374d2f83ee1b12464ca4f119233dc0728ceb132a294a502c21f06dd26562cd86c70052009441f89fd118626542de86131a65266632c811e919334bc40a8823104a29ac52b8a4f19ee039401480250baa292c67585cf14a613142cd861314b616f43658999107e23245024d2f9a5e33dc0728d31146e293c2ea8a4b19d6294c6848d3394d6229c5234d3199ee338451980e5145a289c0108a4f0baa292c026811f0cb2066c2e685d1180213040ed809504de0b5c1354d2f99c228cc1cf8a469a13166c67b80e5144e00a401280210c2616f44ca8997118623144fe8a13107e219464086e30dae1d1c52b8a5b098a1a5468485ce9a5b0b741154d2b90ca34a664c8a0c9a4f31cc4de4d2594b6322c52b4d23810210c44b0c8e713ba25824acca0b12b1348641281e90e0e1da434a455b8ab2156a65cc6411971232e4658a06935b28244d64d1f851a300440c4d1d87ee0d1a68dc9b511d7020446088ea9a330fa41e64d179a1621d2675c5a519d534563d488749a270c4c19c4d11871e212a687c13f07c134363bd807099c333cc6708a669247232c4914cb9945a289c0108221043e32e248fca01123d342e64c89bc997332e404a4d09837a3002645c029004e322a683cc07128534163ca8d038cbe1a92680c65f0d5133fe32f87950d921a9a67ec43506d933ee10c86bc99f311241ed4cf799e6299a67acce9123933ce4568a4699e3131435d4cef85c602522adc55b10e933b6508894099d718e42e64ce9942226fa48dcc1d123532765fd87951939339e3ca88768d5b1e7c3564ce5918a27fa47dca0911f5338e3898c9e99c317645274cdf8322116a66ec8790ace21da66dc65101293366040812d11c623f650588fc99af1d643648c6e99ab100c1ed4cd3904a07a4386869499a3280c62386a6999f20b41c7836c999b231c4904ccb8c8e14843074cc98c721822663c89114d533163c08070998718bc43a4cc18996174a65fc869197b27f465dca11141d32e66008cb78c8a173265ac43b182932ce46189ca996318bc2e64caf87120db2644cc89124132b60f48825068d32ae3c786bc9953148c3074ca79196251a207c40f00e132964fe8a1112820ce2651c8c3137e19ea650ca111329327e40f83a51095327643b8c9b93f6326650e8a1a992f128400f4c958eb2295a649cc7313f532464ff8a0113cd323e32485d2991b12d43524c8b8cbe19ea644c9eb1405245e4fc891699031b5c6408a5a990f0f2c4a8c8cd12a1321618a8c83804e009419c497d919225f2640c6c7106a1bb45258c7f898a1b0263ec8e512ef27e44bb4c7b89621a9263ccc49128131de416838f06dd24ae4ee892a98eb0c541f4833498e728744e44c71892e19ea637c65f0cf131b63af876100c131ae160827898d31a6434a854d0efa01c2633c6990d2a15342534c558af23152632c28d0e89318e33087490e5531863d7874498bf207c62ec8291031316e330874f0e5131665068c57943a274a62ac2e70129314e09b813f027a314c00f8281050e01c4289809498a704dc09e85170a3a01c413e809498a319843984c4f8a8a0abc0384c4d8a8a1832625c9bf189328444fe4c4793d6273a622c1c50d35310e418844d1883194c4454c3f818e0ce261ec3db0322182261dc13f0c1130e621c83da986f280c33b89c3918e270a61ac20106b530ce41788188c4b18940384c318e7a1d1415d854500e130be17181c2985b238c615c061117322e446b4c298f221a9a613c8b30015309629187429847002c03088b314122352610c35b183f27ec60eca1d1291306e36d8678982f305c4704c198a1a16144bf8c179412262a3bac7770eea01c260ac3f707b5304e2138876982313142e444bb902a12ec28e848a981f08141038c0d8016020445b8a0b11c5302e471808098132194603c8c514253016241873a98070e5c08f4c018b4e16a400f4bff84261b025fec0f70b9d2fee367883e97f308643604bf78db620fa5facb410d9e2d125f9cba50d9e2ea25f8c373068e2fbe5a78bed86f22cda5f5cbe9178a2f3c3648bdc97d32fa45df86cf17852fa636586db1799) (q (ReplayFast.packedGroup 6 0x28444f88a0f0cbe039454b8ad714a21e546fb8d051baa0d6425888a7175a21343ac8c0910ce272440888750c2217941f188170b8a2e841ec83db18a6181a4e4c84d102221d42cc862f0b911cfe5d1889d175e384c32f869d152e294402680f11c2e2ea4183871104de09b40e281f7037a007c11584bd05ba0b9427d84fd091a106c3fc867b0e7e26f45d38a1d0f3e27243534e17809a2e8c456889d09a2385c714c8a71759385e5d787951756197c7098b530d3a2a5c5278a95109a1d644b58e29034a21dc5fb83551a1a37dc17e84691c2e0f640e0822a9c5b12f42e44e2b833e0482714c65f13fa280c50889eb137e27a44e786790fc61a9c0e28e249c4f19244454e2585d607dc13249738b4a20624b5c7950cbe28845118e23140227ac4b589c1139a27a450486771a0a1f844b984730aae12da70cc4b11c31388e3ca865f1442288c50089eb138227344f486771a0a1f842998473093538860268cc69c2720e47094e1f809a342270ec8af1751386e3088da2992f077464b4e198afe13da70bc9cb1392284450e89bf13c619e43f181c505d6099270ac8ad175536366c689c89c270e441b58211042a33f454b8ad714a2300407f80fd012a007c26386410b91384628f848a9c1f15ec0c780949c1b2b5c528846f114a0f8c1fd83f9175a219c03887470b26200a656c3f71959382e09983da9c131f8c703c8671c0b32ec4f24e03894a1a4a700c3e107b205746184d0d86e60de459d83f708dd1e163a387ea8efb1df468647838f0601bc3c24dff818620626fec84f18c537ee50489729bf319e433f8663093537de32f87950d4d37d610c836a9be70c6c21383cc9be3304c5a74def843e0dc26f6c06d00d61e1a22bc4c30d81115622b808f08a933ee41b8cfa9b2336446094d5d906e35726f5cc79066918a6314862b00e137a6036806f082d379e0c884589bcb1b2c41f8c930d51378e1a5834702ca03826f0c43f01e60db2633cc6700621a626efc9f1102137760ee869499df00fc6774ddb862a0c4c5a64dd98cbe19845e548e1941223826ebc4830a4d349e3528d270ced374e18a83349b9b213c3a788649b8721344324dbb8d9219da4cbca01132d36d650089c091f3280447c406580ca359e57788ad159d2b9e42687591a0a365c432497b940225ea55fc6670f3e35d253bc8af15d501960328aeb115e2b3a4a7c967129d28c642a88769187209440c40678cbe1d646a240659b86169432a80651072173407b88c280cb370c2d2865500ca2b8c41a85c9098a36d45694065958e359c6eb8af31b9a370c2d286550c2201942e4806719962bda461cabb0bb22b5a033c4b1158e0294051884d0f2a019c4fe8a0313fe28444f58a01141e273c51088690d5621dc60983e3040210845658abf1ba62b3c2e3c3a908dd019e3ca884d096202940508a3114ee20fc1b9837d06fe0de456b8abf15762b0c2ea80f115a612f400f81db04ca09bc0fb870d0d562b7c4e58759142236ea032c69d1ace375c5798dcd0fae370c2f180a70142025c04280651462021c03388310b8e2bdc3ea884d0f2a376441f837d15ae2afc2ea8ad309ee13f4246870d15be12b43c68471180a230c5734d679bae2bcc6e687d71b86169432a80a30142021404385cd106a20c457187d515ee1e546ec883f06e60dfc6b34dd9909a370c30889fd13fe28445008a0f1442368c432886910ee304c573874707c61084565873b0bfe0f6a6ebc6211b8537561ae880910ed374e0418a771ba304046e7c0c107b537363738d7b15a536ce41a8db29b97074419c4dc9993621d26e3cd6f10e9371610986bc9b87018c0338db90c59370665e883e9b7f10841b54dbd8de21af26ddca0f10c936e64538ace9b6f326c41f4d7b814e028436386cf1af613f26dac5d515ad36ce26585c89b63288c3f48daf93d627a26d6c8310b9136ae0f486f50d3136a63a48da78cc219e2472c8e50101369637786929b47213c3a588649ab7006c09f8d5a98b331643954da193fa2fea6cfc7590ced367641885cc9b37214c1f488689b3308041af4c0997ee1d646044d518cbe35426cbcc731419365640686a69b27286465383349b231f846c7ca1b1b1b28744f14d8b8faa1cea6c4cd2910d1361e69488749b0b302441f4d838f22199c3524d8181ca173a6bfc48d09ed08be11787e29acb21546b24d7d8e8e19da6bdc4c515c531f625b8c7d010135e626286fd09f935de06983389aeb08043534cb3840220443538cb313e135ce1ad8d7194422536500894c9adf28846b6ca01139935ae07b8393023d35a606385bc9acf047c55d4d658f2621d26b1c5ad0281345e68b86789ac3312c33c4d5f843e1b126aec21f0d81356e293860e991f20c46474d598f3e1a92603cc071381355e3cf86a69aab213c6a9c74f10cd354610086a89a9f16742cf8c22983f307c1ae47518cc21d4424c86769a9b031c1a54c2d8cc21d2436d8676916f282c45b492f985a0202460c92f0a1a23044c34d4b86260d726a4c0d1066d235646a8060981330244ff4d478dc2351624b8676999722745674c2788420f6245ac8b5184d3066069833693bf169466549d381021eb447489b313bd233630a861700c1231613982770bea17cc09281290a16141461148c38cc21d3c33b89bd137e270446688c3118a274c4f28a1318b61f84432852f0aaa) (ReplayFast.packedGroup 6 0x21344568bab0fae384c5a9873f045a2b545278a9514a22e9438a8673195a2cec1bc8e37107e2c1450189ff13d62804684812113d228846e787e910ea038c2bf862f1caf059c32e4e21915a22745d788611a3e21345d58e1316a608b454b8ad5149e19641f183f708d62cec6868313107e27f45018a1113d6283c4a089cf10ce21a419a83370eb21d840a98ba318da1bd446c8ba513f238e448881d68cb311bc32c81a3034a06746e88e2107b5347e7098a9715ae29443c787950f262e945d386f51a3e38f417e82530d8a133426580951c020f6c1468e558272007a68fca9715ae29441fb83fb104e347c6184e3d9c7a11bc32c81a51ba21732729c7470d3539464278e4b8e96219a724ccad167538d63f1886707de0bc26ffc01f1bfe0f6a703ca011382273433b84d31a09305e25885c89393381c3f049499aca34a46d148b7909a219a450c8b700151cfe4e48ba30e1a1cfc1b983ab1c262d4c1ce8b3b07522c14268822d1c92228441a8831174a229c4a48e1c91431cfc1d58bab07522c147098b53073a2cec1b989c917461c347248313045a22845d2889d1c3a13444538949975e2eac41f8a0313d6273c71c89ff140228844f489fd14222504507831315aa293c54a8bad109a38dc43b82c512921d8471a82f1141624ca4a4cbaf175a21343f08c1710c922863868a9714a2131445086c103ee252271ac7611c693926728889d175e392470e49c993921cfc1b983ab1c262d4c26888311ca638745d5883f13fe28045108a0313d627a47254e53939239464188baf106a2e943ca8e1c9c9f0bc445cc061117224ca4e4c9c91c3939364fc896e9393272439f837307562eac7098b53107e27fc5008a21140627ac4f484d1113a2ebc7248e4b914e2ebc5d58bad0eb221343f08c09182f14d460b4e498f1e1e546788ba49c8f0b14161835a93931c443808ba50e7e0dcc1d58bab1c262d4c1ce8b3b107e27fc5008a21140627ac4e789fd142227c418989c89c8b0a2c1ec49c98cbe2ea444e88a7175e2eb4682879509622722721c3e307b125b6505896c9c7f1d245d34e33817a056c0714e0f837e07ca08bc04d022d363e0e083d89b03363c3f14893809a047a39fce1316a62a5c528873f174a131438088351142224c6568e310d822cec5d581f706260de44a4c83f13f628744a48d8106bd354e3c786ba9127294454b873f174a131438088a1106a224c2e748a1906a2ffc6004893912611a417e873f174a20d438084c51c262a5c7198a9715ae294402680f509fa13ec04a85470ada12b42d385c891272e8c39f8ba5106a1c042628e1316a62a5c56b8a51113a224c58288a11aa62eac1bf88a7107e27f45088a0f1c3a2ebc5d6884d0eb2219c2e883e31c1b19642374d53909620542e748a194a22b5c54b873f174a224c5828e1316a62ebc38088a117560dfc707883f175a27f44268a11141e38fc5d48dd11c1a11bc3d783e31aa62e9a707c3fd1c1d38fe5d78a97175a1d64426886707c6383e6e8846e914320d438084c51096205436086bb0b92085c7074893906a1c04262804d04de09b427e81bd042e30042e785c901ea15b404a473f8e7e224c4504e3786f220fc50189eb139e1e5471c89ff140228844f489fd14222504189884d10ee10bc2168e369c73081433586a699b71d1c34b48938e1a38c45d58e1316a632b459d837909a220fc50189ff13d628044f48a211c720bac1838ba911262ebc3ca87e30fd214dc4538c17975e2b5454a8bad109a21d443b855b0b0a05f42168c1691270c1c5d4846905fa2a5c56b8a511062224c71f8bad0e962e9c71e8cdb1106173266dc83119b538e63868cad1676384c5a98e3117560de441f89fd142227fc5008a21140627ac4e78a0f113a38744538baf0f2a2b5c5288bad109a21d43178e3907c60fec23583f910d201c430885910cb938e6237819d03462a5c56b83d907b6388440b85cb0962130435280950cce0a2c5d34e2199d617342d4814292c31e5c3cc808112c210ca450ce2117461cfc4508bab1c7222745d789bf1c3939063cf8874982f305c04049bf9c262d4c582837f107e280c4f589cf13d227f450889bf1746197c3ca8df703ee390c1758e410fc5390e5d18267038a19e4720c7591c5138fe41882eb05fa1f8c3c78cdb9886336c4454e399756384c5a98b0506fe20fc50189eb139e2e8c32f8711175222745d787951bee34142588e389c7b300471dc28d07b138e65d78bab160a384c5a9837f107e27fc5008a2113fa28444f88e29109a21dc43a83590c5e27244b5c8170b9522862688a4f152a20ac3898897115622844258baf17522eb440a8795109a1d642e6896b1985388639f8e20987f152427b473f987e1cfa71bc84d0f2a1f8c3f487610ab602044718a0b1c6b235c4878c6d03ae034419c4c3f8e1a38c45d58e1316a632b459d831301ca30fc5828377107e27f44fd8a11143a25044a4835f03ee375454b8e339b9e04040c383da987f32b459d870d009a38c45d58379107e0c4c4fe89fb142228744a0894906be07dc136826b08da071461f81209c6320ac717c81d1095385e25086929bab0f8c2348dd498a70bac0fb826c8e7f2e8c456889d0e7e314c70e4dd5866a07141334dd1830611ac6e84c5397562ebc7098b53160a0dfc41f89fb143a25244ff8a011442280c4f589cf13fa))) (q (q (ReplayFast.packedGroup 6 0xff45c785e517460eac3638e2e8bcb1b8436e85e4912f11b436886d50bcb2ea44558baa88af27ac4ec43fd88ae0fec56b8a5107f201c42368897143638dc1f1846708d20ff45d688ad1c262d4c5d5846b1a1a17945d184a507ee2cec18986c7113a16445d78c4912ce251c6ea86b909e931264268a19144a21a443a86110cb318bc32e45e597561b6c70e4457915e38dc4568bab08da2ea436d8ba314361b1c54b8ad714a2227445385e50cb20bf418084571026382c62483d9192e077447144579cba0f6c1ec8dcf0fa60a4410984569b9f1cd43e0828d0d2e02542508e549893382c64b8dce8bcb38dc41a8bab08da2ea436d8ba31c6e286c3638a9715ae294472f8c49102a0f6c1ec85e50fa6162c261845704aa13f22f2ce3714362a5c56b8a510f820a3404a85e50316061c2e94c499cbe382c64b87d308ae084c1268c491bfd325e3b987350ee21f0464b83dc9cbf0b841ec46599c2638dc54b88350cb1373e7058dcf0d3139760ee824b0bca1b0270ac04d0241382e34986951c1612940f38070919320d44644cf1906a33c264bc095025e01c250dc46d14360c1c5d48c97171e1b9c70a4df78d2a373e2528788992f22b45d58a1b060e2ea423686db174639745288a970d8e11a418082fd15ae37dc1ed83d91026229c6e78291192e077425286989cbb286c183846d17e63852705c6930d2a12840ee8e0b003d286e23688ad1756286c5c78e598dce3872724c37306f2392250dce1316a622b45d5889708da2b5c528889d1cb20fdc1fe83fb08d60fe459d8d0d00e222bc50d49439402250a50dcbab1cba2ebc5d6884d06260f8c3638ba90db616445d184a51cbe2e9c3a58867142628345008a1d1286286c19a8875038a18bc34b854f0cb9397e252859118da1dc440986970d7a093c27f4e5d8d8e2b5c5288ba517e61b2c2c98ba30efa200a72cce3708da294454b86c715ae20d46fb4c9780e21e240998693192e1a526fbc6bd042e37da71ec835103138de4568bab08da22bc5f949d59422275244bc8971c3934b626284f493e309f417448978f1e11b43638a9715ae29444f882fd060211a444b8baf0f2a1e4c5d28ba71a5a2eac37386db171e2e8c6e7cdcf0ee201c46fb881707b60f64099828d0e6e007c2f28e218942122a6fbc6bd0d76363c2f24dcf8e7a0a342f286bf0d76092c40986949a5b1b1c54b8ad714a220a435e86bb1b1e092c2f28b8f0dba2e8c40e8dff09021a622f2c4c3097e17924f8c46d0fb21b1c7098b5315ae29444f883e307ee0ff41fd846b07f22cec5d68071062622745d78793109a2e9c4338a131402250c70a86e70db6343419a8b8f174607143b88d1f894a1a5a636c7710e76150434949f18f1e11b436388971a3e2eba44bc7d708da1b1c54b8ad7112e2eac5f986e7105e2e3c44586bd0d76085c2618095139f062c1ed49bf8ed61db40384941850a0f62470c8e10101238e157829088db11b470e48dd87e221a239fc2d305a20d6a236c8ad17561cfc5c7846d07523882466c0d107e20cda45cc153066d11b62368e288bcb273c04a446d913a2ebc45c88ad1756384c5a9822d15aa293c54a8a51109a347c4668813106a2e942f282eb08da11a41ed88d70fc61d1c3ac8ba3195a1a5459d8e3304b638dc0908b0491af279c4f18a01143a27344ff8a1b107e21dc1bc8355167637dc6568ba28bcb22e444e8baf115a347c4268bab1c262d4c11688d707c60fdc2358b3b1a1a0c4c41f89ff13fa28045088a13144225044f888670bca21d246bc8cd106a2e94456889d175e22e45d5873f1c262a5c56b8a5108de0f640d2805104de09b44df81dd1a59233645c889d175e22b468f884d1756384c5a9873f171e08b454b8ad5149e2a545288dcf0e961d643b08ba7174632b459d831306f220fc4fe8a0313fe28444f58a01141e25044f889e9144221dc43a842d085e179471e82eb0fd2160404088e311ce282c4ee88d7136231b431a83f1119a21a22f2c62f0eb22e8c3a38a9715aa293c56b8a5107c60fec1fc886911ba0cd40388611035206c40e28c0110221a5c2f285410c0e2e826e7c8b9113a2ebc4568d1f109a2eac7098b53152e2b5c5288dcf05d60bf423487e313ce278c5008a1d139a27fc50d883f10ee21d41bc837f06aa18bc59d8b05195a2e8c6fb8ba51ba220546008d1d037e0f626e8c5c90b9a133407a80949b9f21345a98a971cb2196268fca9715ae29443c78795174a20d435d86bd099a132c10b8213012a007c322819d027203ec0c948b9917238a24e7ce5507b522e668f88170fae22b444e8baf109a2eac7098b530e7e2e3c1168a9715aa293c56b8835174a1c543ca8673195a2cec1898379107e27f450189ff142227ac5008a0f128227a44e78a211c7221dc43a842d0c5e22e43a3874b174e23741f18dd105d611b41318dce91bb1d844348335066e075c0a9891311ba31b26e8c46f07b206940ce828b1ba202542e585791c6b15c439d48b990ce1f8471a83f107de160c45c4e5b80c223764d988dc9cb30f8c23588671a1a3702710c5db1609347e456889d175e218468f884d1756384c5a98a9715ae294471082eb05fa0c04236846904c6373c37a8ba30eb21f8c4f389e513c628045088a1d13fe283c50d8bf710ca21d41bc837f0c2218bc59d8b051a12048432e80df01ea01c42c480949b9f) (ReplayFast.packedGroup 6 0x2a6c5ea874f17852ace2138878955f2f245988bd31aa22d8a555c7f10fee1cea553c853109a2de2551c6df0dd22f1254fc0a100a52a6e3a5875917812a5e5968b75168e2a2c5e24a9381fa0db2547c85110a62daa545c3e910a61d6452a8d0710cd2a1e03681409507010401f86c494ff1cec500878c94f72d7c4dd81c106d527e60df89f894db1ba441f4a5583a231d250ec34b06920adc0f74a118dfa212a505c52309152826384884a94031cec157874493f30aac0f649f7839e31ba4fac6c91a09007e532801e93e729444f949ef949227ba4f5ca4113d5277653689dc937729a44dd49b994e226e24dbca61136d26ce52689b2935328f44d449a5946a26924d1ca5d1345268652c89a0933b28e44ce4989948a26224b2ca5512c9251e41b8dee807700ac01d40a5805e251a04ac2d50149014e0158052809f00ac027405180560142011c0990045011e04c80468097026402540238066008a023c033008d012e019804a802f005c04a4015802a0252009c0130129007e555801e93e72a5c00f49ef951e007a4f5ca87003d2776559801e93772abc00f49b9956e007a4dbcaa7003d26ce549801e93532a0c00f49a594f6007a4d1caa3003d268654f801e933b29fc00f49899516007a4b2ca9b003d022e045801e8113022400f40418082007a01fc03f003d00ee01d801e811b023400f403d807a007a030c96500c1002e4b2800a926f259449b4081936602024c2c9b3134126064d9898491b7277446d48bf93ba22fa45ec9dd117922ee4fc88ba92d327e44ce491193f2244247bc9f911ed234e4fc88d291d3282c4744967941626a24aeca0b1301249e5058926921f282c48748f1941623c2338ca090ce1255e504895c924b28244924905940224124a9ca111bbd11fe508847e927b28444d2493b9422254a481ca1d120506ee50e81ba927328744d1490b92ce255a0abc9b702ad02e64db80b88ad327ac2b4481193ee2042482c9f31021240e4f7881091df27d44084671937219c2476c9bb0ce115a64c4856888ff25a423f432592760c92474c9390649239e49e83248377242c0dd417f920a05fa0abc90302ad02e647780b891bf23b405c408191d2020246dc8e70101018646f806091b3236403048bf91b60182005c8bf001522f645e800a917722ec00548c590ba2312573c6c915cd25863ca89609a4f197c6934c0f806e303a033c6d100cd34362d68d5a9167009c4594cad8cbe3792356c6670d59304e41b8df485eb0e4c6f040eb806a03aa179c09d05e5065604e82f48137026c0ca40d7804a035a2c2c85918250bc604e82f083ab009c0ea41d7804e075a105c0370415082601b8208841b00dc10644b7807212da25cc03909711276014849c893700a424d4049813e1612011c0230091011e01180468097008c0254c97909a21da62dc84f18b531ae3848e30928f0aac70740a5814a251a62ac39d195931264128daa980300c469a4a1b806234ca267c041099d12ae01884aa80a700ec0294597814e165a070c02d01c1038e01680e2861702941854309814a0c22187c0a5061d0c460528310834f028c0d3404f8076013a028c03b00a10a5614a8c6a941f010462a4101807a0402114c03f0451088e01f8222894f00c4253430d814a0c320fac02f03e9089e01f8226845700fc1154225807e0892256c031095912a601884a8895f00c425741f3805e07ca0f7c02f03dd07c601781f083db00bc0f649c1805a38ca486c5411bad106e018841a9167197c334866b0016075c4598a091219251e154830c91af01bc20f43fd915e235c41a83fc8bcb148430343fd914e2eb41fe8461175222b45d58ba5128e2e8c2f28759138127fe290874293d3161c27b49d9899a1b124e6c5210e75251e1fe843b175e2a5c56b84370872025421a8b53084239244a349c18cbe1b241fe843b175e1e54210884d10ee28845118a0113d627044e689e90cee34144c7c4d30fc1235e45783fd08c622b45d588d708762ebc54b8ad7086e10e404a843516a610844c786f5195a392459d831313fe13344ec49ff899a354a4ecc6bb0d821f040fb8ba706b635c4518498f97520ff44568bab08ca10ec5d78a9715ae10dc21c809508422e8c36d88a7175a21343ac898f10ee287c5118a1113d6283c4f488650fc218442bf86410cb9263e1fe843516a62a5c56b84370872025446b88ad17562e8c3c789d913fe28044c749d9952e2b5c5288bf706fe2c1432084cd1ba21b141098c00931f235c1fe843b175e229c5d6884d152e2b5c21b8439012a10845108879099a18bc3628213152e294460085c892df14843e0873a91af0ff4230843516a610ec5d78a9715ae10dc21c8095084222b45d588d7174639244578947974a2b5c5288ba917e61e5441f89ff1402288443b8a31109a215c5d38bad17421dbc29088210e8621bc142862491af22bc5d2865f115a2eac36583fd08c610d45a9843b175e10845d48795128e2e3c4538bad109a1d6443b88d71442381c3f04947974a22b426885e51c51225e2d285c88bcb0ff421d8baf17521e5432f8bab0d96118c21a8b53152e2b5c21b8439012a154c2108ad5149e21343ac887711ae1f847118a21143e25bc5008a1113f22704507898f0cee219429c858488db1c2c71743fd87fa2e3c44b8ba5106a0ff45c7846d0bca39645d545e588da)) (q (ReplayFast.packedGroup 6 0xbac23783e311960cdc5e380c70de6046c35e86bb01de087c25f89dc9a9333b467486e9070629ac5788ab1062a35247af8f1d178d3d7e0e8875b067219e40648ed29b631e741768db09ebb0fac7adc76110cd08be67f8759045e31ba14ec247048a0a741794f59885210ac42c88eb1cbe27841f587ad0eae219a6d8cdb110ed158621f85609eaf08047144f558cd607ec3534f5390421dbc3798f2b0e793d462418541095137e64b68c2b039e37e27a7c0ab01d53d3632f8bd29e970b141234f49920224b461287430a363d140e2833b019e16d4096890500f63bce0dc8ef29dd707447758ed29df7396c49683e9062a3bea7a3c3e910b224fc6538c99143221d46cd88670f36186430d87611cbd3c4e60587931e253bb618a8a0d12a20f2c16683cd1426250c79e808111b6302c49689011dda167c766812d03923b927a2c81d0d2a1a6c38484a69a0f341c6cd4c19870230627a1cd07066d3d063cd87a916ba2c3c5db8b991e122f3279cc82d14113bee63a8efb1e710f9600280ad07ca09ea79fc2ef0ec21f8a79ec025004e0cea79dc6c70da63cdc425414f84e21e3c3ce827b125a396c39e8ae4828f016c18a814f028e0cec79cc3cf039209ea79bc829105a2d6279ac6f11c61282640e8a089e671bf46784f3192ea12da77ace29169d35261c08d491cd630aa1f2c31507ca3bd2797c5710a4d3c8e79186069e5b1da43494cbd997a366a795c9f90d291de637787790d293ca65eb866117891d362c1874d0fc13c9e2fa852f0bf13c9628785f89e47062c3064f2184421b1278fc21b06d53c5e18a8f169e3b1bcc6784cd9862a0cdc1e683cb019e05dc66c4f1b906a304278cc8210ede21ba78bc3e711713c566058f13924e09ea788c27b07a1352618a83e71a913c3e5018c470d553c361e782710e793c2e1f5886705360f2a731c42b0852302a4fbc76513ed392618d8e628ac310f456143c99426283449c85f50be604a41e485611c922412784c5a51d8d2b0e5618013002e00544d445038a0617ca783c5790fa902be49d80ae9e0b0e4c781c0f710720db2780cba50f2a2ea277fc173016204b277ec65f0d9a19ea77dc1751ddd02be05680af079e254c1658ef2990f0c541f48d9b10ce14f464389ab029a054c1e68337128625524d5c61d117e26aa77cc01513393bde00a89ba990f0c54643472791b61c9c479800501ad3bd60e6833a9de71c9413d472791b6302c4798ea101ae02bc05689050e4e0f3a778cdd31cd607246114eef862a39ac19b88bf015a24040964eed862a284c5068943120a25441e683cb03721c9c13d805b039a04b4775c0cf06753b8e18a83e91dd233745108a1f128632ec49d8ea91cd6366c1e686191dc623ec46a4ee9862a0fa446d88e112023ba46cd88670c32186c46a8c879cd60a6c643893e9dd30c545098a0d1286254477183cc9dcf1c9c13d4ee581aa0cea771c3151d520cdc067812c9dc30e0c18a83e913fa27ec65d8ced1276366c4338e891ba63aa419b853d0392033c2da88d511b222ec48188fb124a19b40968edf84f60f3a76ec5a51ced3b6e5a2879516813b665a1879316893b5e37c8cf09dab13143624ed38cca198c4504ed18cca0832767ce5d02f60d72766c59d0b3e2282765c48d0d3135c61008d7110ed3b260e0828e9d8f20dc07b8ec29d8b20e42d28ec1043e174c3238ea69d8713142e74ec1843e13347534ebf813202741244ebd86ba2d7a75dc1230c110b1e16382d1048139761ae873f1cba03aa73bc8391ced3ae624b867e9d6f1e545c14eb597023a0c3818795170d3ace5e1879317813ac65c28eaf8f262e1a11cc7e104721f9a756c59d0cda2412755c2830e793aa618a83e701aa0cda753c017002600fa752c045048d3a8e39585310e613a8647e892704f60f3c056812c9d3f1dcc34d4e9d8dde1a52465c1d10dc6232c6e94e9b99d23a660e8867e9d2f2f7c3ca8bd099b30b3466c4e958ae62432746ce8d07993a4e334866b18193a463d786ba9d1f1e4c2c24e8d92162892745c2eb0fd13a261c18e6b862a39aa2dbc339101616dc33d4e878f2a1612742c59d0b3e22d2741cb810de22e0a740c0f7023539fe0698af88b47168c45d4e7d8ac224ba5fec83917f939ee5708aa1125d39e63768b929cef03dc2e64e758b42254a739c1ff03f630326e4cdc9107d39c634c8693057207b2737c3931cdb03dc1b64e6b87ca073419a4e698492091c0d5820c9ccf168c2d08127181939964bf88d49ae335c47144e63884e0d72730c6f110521aea72fc42b085224ba72ac31b1ca92b6e56d8017002600544b248c59272315c462872a9cbb23dc4724e59956639564a98a1e9c93198c3328c0c9c6f2c741c18b369c6738cc1be8383166538ce58b8379163138be42c885716d538a618d835a9c47194432980169c3b15b42bb84fc9c272c7436f8b869c1f0a347004e0b9c162c641c38afc9c170dfc1be8af89c0f2d6c3a78b569bff0b8417281c29beb08743624def851a26fc39e4de5937e1cea6f0c0930ae61d14500828e9bbf1be435d4dd790a6213c5b84dd5808200f42e74dd190a2213c5da4d578cce355a6d5cdab16c9373e2138b4e9b572acc5a74d359a6a2f6c3a78bc89ab72acc5ae8d6516b5354e5ed8be117a635463c887289a6b2f6c55b8bc89a673764682c74f0ced2ade33086769537) (ReplayFast.packedGroup 6 0x281c5dc86311f19281e308842716be10a45768a6914ce18bc42c8bab0c36235449288390b4a33ac2e486070c1203f42438123007a0f3c0d4827a8e47053c1f48315066e031c5c484271e81053e1f48859062a0e0c3748a6d13fa280c4fd8cbb19da24ec6d78c991b36219c7ae8f3d066a3dbc78b87470ebe1d2c0e487230796053c43b47239e2e0c541f48f3d10b221cc7b888d51df624942f48ede859b0f2c391887684672f741c18ae914c62aa41f48859062a281c119893f194e254464c8a1907960f3443b8d9b059a05dc2f48ee3190d08ce5ee8a0707060fa45748aa9062a0cdc0638ba918322c3c1198b5d1cde2e1a119c38307d20c5419a823307d20e0c18a8337019e306442c887719ba3c346cd8a13129a3b3a786c383197b0c541f48a978b760cda503c38314ca18bc2138b5d152e329c503883f0d8e1bb436b8b99179a20dc26285d10b921b046ae80fd0b4e00fa54bcb87084e2d741c183e9062a0cdc0638ba9183239bc587491581de245442c8f5f170e3c345c48acd14da27ec64c88791f2221d248ac0ef07d2216418a8a97102a32f448a88791442287c4a18ce5197624ec6cd88671eba0f2c1e686110ebe1d2c0918f8907062eac3098cc917713e260a6831507d23cf463a8a6d03922bb446a8925175609ec309807b1ddd24564098421084e24541b9838307022d7c7368b10922b109c1f483151e1a0cdc06389151e832d7c5d58c19162239be0d28e80922b10a4213842b10b229b44fd8c9910ea35943ca89151f2132f640983e910b20c545ee8383175232f443c8a21143e250c65d83370b76366a65ec421084e2d742ec8e6f161d2a5e07783e910b20c547a08cbd10f2288450f891f1286339465d893b1b36219c7ae83cb079a1d1c3af874b152e0e0c1c0837516222d7c07b883919d636c67c48bb8952f053418a83e91e7a21641dd8c75066e29b40e281c915da2a5c61588d5117e263449288f30d2a09ec363807b00fe0bb46d882c91dde01241238613008a3d6265ec421084e32f41b9838307022d7c7c9cf03162132f621483e910b20c547868c831cd632f45108a1f19ca32ec49d8a6d1b36219c5768f170ebe1d2c7c48efa997b3c3421484270856216443a8d650f2a3e4c48accbd12293e4e3ca878f062a0fa419b842707763e4454b8b5f179e3c7454f8dcb1622034c5d54f918f361e547358315190610a421383e910b21ba453689fd140632ec6668d9b10ce3c5c3af87db11b2397c734c917006639a27c7c61b0c32397a7c6c6150c2e397a7c4c613175532f65768ad514da184c65e4f87941a24e42f9491598ea07247358aed1f0e29b410689fd1f1224527c5c90b14313e2618a83e9066e32ec49d8d9b1e2e3a82786c3e910b20c5449f8ca712a2326450c8a0710f221d46b28d9b10ce3d74536878f0f362f5c3a3875f14ce2ab45768e5f029a3c327c3c099013a2bb47c2c6e914da32241234f598252049406b4f4190b22f745548a6315d20e0c5d48f85127e329c64c8a19140e21e455988751b3620fc309861b0c321bb436b85d91e823d627c2c38307d2216418a8c75066e30640638b0f034a3a045ae8427156608ce510894d19ca38a4119883e9d030e4c7404f7f915a3dfa7c1c66912a53e06273848109513df642c8c0b1cc636c26d4c6df1b51346e68d863481df03bc7be8f7f913e2e2a7bec8ad01dd36a60e88da89ef721d46b28795179503be0778b1d01de229c5974f79931601227bbc6450c823a9a685cc2d1a1635927bac9c311dd3dce0198037153a07441224f71813e02743f44f6f90b210a47b6c79d10ed33163bf8cc49ed73afc0e88adc9ed30e041ba8b111b962d7a7b3c52514fd02e62cd8315019e04a405c4f65902620542e44ee58cce254a1f3c31507ce3b927b1c4990eb63a62168c7490ced03be07782d117123c465bd8ef58baa2df2465c5a51cee2d3a168ca9f10b20c544538ab115e22f8c5ef88cb173a0e0c4fe89fb19da24ec60e8c991cd63bd42ed8b13034a35ac5b0842706ba38a42c281f919ba05ec16887930102397449680b11e213bd646589fb19322e745f18a9f10b22acc5b085db1626372e0d28d6a81df03bc6e58ef51ebf0e0c5c44ef5970e3d7c7b1862f10b23d9c3c787951eca27ec60e8b01170620d426286c50ba207dc07b8ef49ecf21dc5108ce51ecb29b45c44f638c5e10844398dcf17122c041c186e9107e280c62380f710720dc42e881f7096213143558b829ec330645d54f5f97123d4e2ec8b7c9b9718bc42c88a717c62f7c465838313fa27ec6768c1d19323d4c43b878f0f2a2f446e58b13106a131436285d103ee03dc7148b609b970e0c18a8f1d175a2f1c0698dca9ea710842138b611a923c145894ed18fd20f8c175846e9a9317645d640ef90b203bc43c8a2119ca232c4538b8907063522077c0ef1442339446588a7171238dc6a4ca6d170d232e5f18bdf070629b2077c429084e10ac2688859062a21d43c780ef17162e2471b8b87148e2b3454686e91aca1e543cd883f170a2e0c73188e513fa280c7a988d3122e33a46768ccd17023a240e888cb07ce397c7af875b004619e4768824481df216443a878f0852109c215842109a20c544538ab115e22f8c5ef8b6107061ba43ca879b107e2f4473188e513fa280c41b88d3122e33b46668d491626008c0d283931cd2)))) (q (q (ReplayFast.packedGroup 6 0x33740bb87930f2a3bb460588e111ca166c493899b122e24140dc827b041a07343b082ef0bbe1bac12184e10fd501f600183750e460e04317890b046622b44658b7e80f333cc083872307d2216418a807d143e3dbc43b8cdd00f2074436f875910ce284c5068db51286254433c833b07960f340dc866302ee02b46064079847601e203ec3e910b20c5465d893b1b36219c7ae890b079a1d7c0a689aa80f31e5479b88ad1d6a212a001c10702ae33cc1f48859062a01e411e815719e6000c49f807c8007366c30d88591eba186472d892d07d2219c3a58613062a254464c8ca707963dbc001827a80fb055c65e8d9a80f3216403e807900fe18c4771415799e6041c1f48859062a055c11c823d942628344a18951193231d473583cb079a3dbc43b81c902ee1e4c13d892d0e46020211cc859190e2a54485415790b218c466e8d29190d051e0578873029e0fa442c8315019608e41f28a13142a28346da89431b5e326479e814703a21b7c3ac83e71ee23d8c79f823d1d3230ac2ad8497131a01220a3c31507d20f9450989431e7a283464c8951142a36bc50b8239085220ec42c8723020e15a43af87610e960f242f086311cc6397c49380d5028e04940ab45e184720e043178233115a373c76e8b7e8ad30c541f489431e7a0e0443984290856216411e855b1cc623844c5899b0ad201243758e091e7e08dc1f38c2a87cb0fa442c88670eb20f9211cc873085220ec1f48859062a2a2c6798723020e0f945098a15141a250c6d78951193230647548c751cd6178411c875f0e96397c3188efa8bc310a421588590ab6238472f899b0ad3160c2ef43e59b360f2630988ad1702373c5bf881d105a25ca166c8ad16fd08ce4568b00829321644aa8a210599032e4568b7c815f0fa442c8315029e02bc43c8a21143e288c4a18d6d197624ec6d78f3d1b36219c7ae83cb079a1d1c3af87590e96053408388bf1cb630ac46a80cb120224b44c687230292184c11983c904f63a1403d879d0592241409680070ce21b4c3558f7d09ae01221e4c943039206e419d85b5120908ce03e807f07ca04b20a4c3750e46053408388d51ada216418a85e113561b4c3ca8f550ad1032e4a1831507d20cdc63a81c9038a053479e891f117e396c61588f3125a263413d807b00fe1e7417682c91dde184c7ac823b01961b1c3f48247008a0122065c6950a0502be083814f0e4608cc0658859141a326443a879b062a0fa450989431e7a36d4214842b181602bc0e886df0eb23bac33c40af846621645068c9910ea1e5405784270a0e0522065c859141a326443a879b0f2a359450a8daf015e0e04214842708560fa42f086df0eb21c8c065809f013a1faa065ca131b6a1b7c0e886790cc6202c74c8943062a0cec79e8a0d1272254450a8daf1816032c478895d07923d6429c8f24819736d436f81d10cf2198c3328e9912860c5419d8f3d123e302c472896d1da6245c065820d0e4e017c177849b0fd6137412145e184760522119c0af06e610a421383e910b20c546cd88671eba1d7c3ac874b0e4633cc08382330c2e3e343098e5b11aa1e6c11d892d10ea3cec0a48a21143e35b449d8f5504f60f3c2b4c1290bda22d423dc669120908ce213885907d2219c3ac810719e61c8c3a5875f1eba366c0578429085608cc30d8f8f1e8e22fc72d8901125a11ec283c81d0a0722b45c0447b90b21e6c43a8a231b5e287c49d8a211ada0dcc18a8f3b02923d5413d83cf025a033c19d8231046e1aac2ab87e88467041c679872306e6216418a89ab02a6053411d8f3b02921e5443a8a21143e250c6b6893b06763d541e782331e29052679b8148847720745d1414986e60522119c237039208ec1c0883b10b20c543cd8875143e288c49d8daf079e1fa413d8581125a26142f04149909622b474140af885210ac1f48859062a1c8c6798107015e284c506894312a224e464c8c75066e39ac43a8d6503921e6c605892704f60f3c0a480ad18563a8445086151cce140a083c8ad159902be42c83e910ce1d2c3af8d9b1eba109c679872308520c541198e5f117e236472d879b11e6245c49688751442287c511891f128624ec63a83371df6072405786131176035c2d08507120a11ec3348569041a1f743ef8107048d1c8e4568a8c846710a4213842b10b20c5478b814d128a24fc666895119320f3c43a87950f361f6c3ec823304f624b44948e69010108ce0e481b30481053e4568b8680a703bc48a8233029e2bbc317872306e60e041ba8f5f16222d7c7b48f03107239dc07b8053087e10f42d485a70ba226ec26080148e471c8c119814f15da2ab453383e910b20c5474086310c66242c5098a0d1286254464c8c751cd60f2c7b7887703923c4a485c6330c620fa442c83151b363d742f486150c2e0f34615890b181628947b74e818466053c5768aad14ce3a045068ca717553a06119814f15da2ab453383e910b20c546cd8867190e1d7c30d8ca7127e2e2419b8c19018e2c440d28e8d02ee05ec1e689551d02253475e4e8d87d2216418a8ee31dde3a347b74ca787d2216418a895119320f347b78cdd02ee3ba2391c233029e10842138b5f0e460dcc1c08f92847b1f8411e87e694331d643f04a078c5e3b72391c233029e2bb45568a6707d2216418a8723127e329c4a88a191b36219c7ae875f0e96) (q (ReplayFast.packedGroup 6 0x3445389dc820b291444e8a41020a28f40b98a69103e3e3a0b9ca41113a041451e8a711e8e05ca51cc61910c905ce0b989fb107e3b8c016802b104a294452c85d90dc628d451c81a507520482771c02d0022003c006802f069624fe1cf8f9114a105ce42c8427063600b4008800f001a00bc64c8c1d15660d741ad862f01ca05cc2e68813106a0d2c4d1839d1dc505ce40a8f9a820b29c442c8427063628bc514802107d23d040828337127e250c64c8c1d12a2284c64b8ab319ba0d7439f83cd1e16366c433817b11c214f40a688d4820b0fa442c8427063628bc5148fa11b36350c5098a0d129a32644a8835d19ba0f34055810502e639727d0c011001e00342dd89f299b333644d54727805a00ac3934f41805a00ac1b983771e81117e1a5845f06993e7e23a850c9f3b22fc4ad83f29f3700b4017834b08ce0d327ccc64f0c0d3e3e016802f1f1d3e5e6238a0317f53e5641f8f93920627ea7c8c5d913493346100837d19a229b27c7c3a106953e263f084d70d493df61fb83d89eeb1e443338cb29ed30b6c1854f5f842e3d6617e82e89e93085421e83689e8f00b4015837306fe3d063938a349e7b1cfc6054f3b885a1cfc43b4f3785161cf2795c5d514993c962d989529e2b1ebc76b4f138b2a13fa786c6e303a235866b0883e9e1306440c583dc9df7198c33288b49dd73bac00f4eef86e6212a776ca591dd7019c4d14ee9801a003c00888ad13dd3b8e100899c984712642498c229dc3240c5064da783a6369a76fc7730ee201c2209c413082a01c2767c59509f93af60e88b309d430f6c15683e09d1b1f84648883e9d03060432e42c9859206cc13c4e6b87b60f7c16f88e29cd320940f486949bf301246fc898c9ccf36d44a186791cc7203419a4d2788920f62679c4970b3632f67ba8676994f07a43b98771068e0d2c0b2807095cf2054304860f02d2150c0384a978cca0c5c482498f87de1d94433422f8cca0c5c4a94067909a1d6432f86c90f2a08bc43b887502fa2a5c03386a51a4e2b9c4e58d6d005214e46748cbb13ce31bc4338f710fc21f8c0aa82a31cb623542ad893511c20bc401b8237195a1c8c55640678f2a213411788750d92197c3ac80670ac6263c4f389e51b6a32ec33b886508e63cc429c896d0b72126a643c38f06d5306601c8c18931f21343ca822f10ea158c033803910ee2a5c0be86c90cbe1d647b887e111c2262c4c78677138628544328c298a6a01224c7c5630a660122117c7950d92197c42687591442287c5118db51ada32ec6d78c6f0cee322c67f822f10ca219c7b887e3054614e416181551c9d019e3ca86c90cbe21343ac806710ea28845118db51b5e263c33b40678f2a019c3ca86c90eb230a463cc4d70fc130a601c87950d92197c426875913ce27944f18db5197632646378677191621944338877054612540aa8a97183330ac4a240678d923dc44f38db500ce2b5254bc7950d921d6416782c519fe36343f14a8b983a240c1ae835b0cd2039c0748c0e944b0e7c68e499b906219443e4888a930b061c08049458ac624560be8c0a92170d74167835e91e31c3402684fa9197199c61447df8d0a1a2c2a847db8dc620fa3ecc015002e00f2393c1a5024119c63188d1489c322bc5c043e789c2014c33885e100a60f9c2ea88af16f50f9e1c18233085210ac21083e71b9e2c0439386131b36284c672883f0dae2e0c07b8ec7128e16a42d389ee8e4f291c5468acd070621645bf8ee1107e1b5c7848b828ce3138402985d90bc322bc5c445698f5e1af2270cb7d07cf22bc02943e58dda20fa1e4c63110e90a5e0d28393024108ee2cd85f48467014c0a3c8a301df22bc5c5405381de000c595805314fa28dc55e83e910b20c545908147165a08cc43c8f6f10ee33743c787930f2a2ca4593823b142628344a1895107960f340bb88db0102302c480892d037231d419d83e706e6033c096859b120a3b4c79a8b2484770fa442c88670e8e1d64592873d103a1bc47954233946e2af41f483151442287c4a18cbb1276366c4338f5d07960f3430986190c361d1c3ac874b04e22c8c45f8e5b164a3d245944147964229f455e83e910b20c54119823b142628344a18ce512a232641e583cd1ede21dc66e81770f26302c4878927028e06e471b8e33070a0cec57c823d818e39ba11dc62f14fa28dc55e83e910b20c546cd8f5d1216186430d8b23185608ec4a18a971c660e1476e8af8847721644aa8a21079a3dbc66e8177181508e663c833684672c8451b8abd07d2216418a88791442287c4a18ce5197624ec6cd8f5d0796184c30c861b1646396c48981471c6608361c2807d15f106e60d6829704f5051e5fb8335035a0a5c0eb4053963a22b45968053084e2c64210814706e60e140d8cf0315f1055e36d8b24828f2c742138b1908420fa418a8b21028e284c4a1833701a63c1457c41478c5e109c58c8d9b0c262c8c76e80af8bb22be2029cb2d084e2c642108b2b10b2014c1b9838515f22c840578a0d193221d43ca8b27106e39b2057caf9084e2c646cd8613164601f631c8edc80f306c40eb4053963a109c58c8a7d146e2af41f4831516423d1c19b80c701a639bc57c400381de014c057814f028e33cc083800306e60e041ba807910760fa442c83150e4601f45098a15141a247c6d7895119320f2c1e68f6f10ee) (ReplayFast.packedGroup 6 0x1e742168c96a0270e446094c3b8b5a30ea808c1e30699359e3d58c969577359c2ec8aba9ff336e4579884d00ca02140418087115e401c5758adb0eb23fe2807c5a9201b03841a6500b8ab2159c3f050098a46181a5fcc6f517f1401e05380a30c721972802c6e7107d400e1a580bb1bc540061b8825706d93ffe42a88749ffb04fc1ef4ffb8e9e19e27fac7591fea19da7fcc61310c9351636e8d449fef04fc3064ff59386285443248bd885a1e7443d4325917a0c927f9c83710313fc63b884a31fdf1cec2bc848a9fdb10d47f6815b18293fb61c48349104a01ac21a838906920d14409836b07b20f6c0e0815903de092c2374fc38dea3f0a7f5c40307b13fa63a487289fcf2d345bc8abf16e13f961b78eed06d93f8e00d80e09fc30a343a14fd986960d1c0b28fd89fbf0d1c7eec3ff080201c27edc82506960d1c34a869902ca15347ecc2bb00e130be39982b9185e38027ebc28b0f8e1cf27eac2c51ed9327e37f8c9e9fa32194434875f07da23527e7c3db07c205a415680709a8b1d246a24fcd8b5a16ac4f545a38a9e05a403845a18b42168a361c5950df22b1c41a84c51a5a3f3c7e88fcd095a106c2a686c31faa3f14322865d030617427eac7b71fa719042be46c38f721b0c16b88029fa33f3c56386f9098a16546968fcd14353f3e56386f9098a16547e684fd106a3c7446486c10f723f1432285d101ea03ec027821300753f3641a801d0b4e1aec2e486c10f723dda7e5c6fb1f93085c35e4fc787d20fbc218895711a9231642d88c49f8b2b1c00a8013002e27aa7e1c6fb0f193f0601480270cfd276e52c831d11751d9e03089db0ecd3efe5fb8c4b18593ef6213858506b634be3c78d2e9f772aec00a801700262692573c34b017e378a006c00d15cd104e00684129eef00347bb47d9801a1f62662c00d19893b7e0068ede994f00346534ec1801a3b02753c00d1d4d3b160068ec49bdf00346f74e0f801a383a045c00d011537960068de481130034044403d801a00f2046c00d011900fe006803e9bab00346ea4041801a0102541c00d15051df6006877c8c5300343144e01801a38024dfc00d137d378e0068de2881f00342074625801a1892627c00d189d31a60068c6880e300340384c31801a30c23bac00d0ee93ee60b4815f07b93ede2a085249f6b05740a04fb385560a3a7d6c00d1f5937ae1bc83131bd620fa48ac55912293ec641b86c49f5f20bc3624fad8f1e1e5454189a29f5720d43624fa98366082a7d3c5910aa13e960ff82c70d4d3ba61c88435182500860e58317067100461c88368801f03fc1b6400d8022003c0068ee90041341e6838c749e6f1f0c79b4fa3899e174a7d0c63310f1294607f837081a30fc4068833c9493019c00f4a358f3e28c2247c48f0cc619ea015c78f0e7900864dd8a51004200ac2ec8a351b9629227cdc6690cd622ea7c8c60702e315ec39d416f82de05c443c4f8f86ce174a7adc7f111153cae1c98f1381ee33f2776c2e3044936366c687e89dd70b941124dfd872629c60d2846e94d3214c4334a658632254a530c19d0cb929762ea89f294b30c7c2cf8952804300845244a4d88060d32522c84f1dc92906309885110d128f622583d8945f204c2e64a2985160f824adc91103ad24fe2b186a48e4f0b9c22d41738516112c1f041058f2628c2034c87919ba346a010c021115a29a2017c6fd1dd500b67a18866804304140168011001e00340178021147a0fdc49f834480631e4c6fe40218022003c0068727133a00843748f128043290444e8a710022003c0068727133a05cc52c88a713ba256c5288815102621341bc8313006200bc41f8a0313f6311c64c8c1d00421a5c03489a304020d7c514879514ca1c147954a2981ca21d4355862f0962174a034c02f148222745388011001e0034393899d02e6296401888a713ba256c40a8a5100421a5c3798f2a80430c4c1bc884d107e27ec64c8c1d1e8e27f465d8a2f145200440078021001a1d1c43288670c221864309861b07de23544b28a4514ca1da453080690e7e1e963d288e080d329845178a29002201a45188875085a18bc47086070aa6149a522ca2f004230ac4c6884d107e27ec64c8c1d1e8e280c6d78a4d1d1a29142ad8048949b28bc5148eec92b721341bc8313145e28a40188011001e0084006802f12b620fc4fe8a0313f632ec6d78c99183a3d1c7ad8a5d0d321bcc377869b149a007c3a38ee310ca219c1f88a450f361cfc6058c2b0c3227ca7adc37912b620fc4fd8c1d1932280c62389fd197621341898a2f006200440078021001a00bc100835b1aae10b44db869b0e8e1da44328867003e0fc41f787951d1a21d435585351831256e018802f0d8e1a620b9c95b02e53d1e217835d02f621e279ec7631d3214e4432495b92b63cf27a0c0ad02553cf6426837918123c4e4578a6492b70de40e883130dc620fc4fe8ced1f420ce2393c89d14e205cc520895b149a0044007800d0e4e176c4d24eed8f363cf2771c3ef1eb5336e21780e906b92916373884d145e28a40108875192e1f840be842d0b02160c497495b8022003c006895b003e2914380870d1dd929161bc803100560044007800d005e13fc27d857f098a268c03387950d9e296466d8e8c8e4f0ea4393495b8e2200c40158f1287eb0fd445f895a820b04140b9c011001e))) (q (q (ReplayFast.packedGroup 6 0x1cf277cc063002e3be2818c063106e0dbc36090310d79431670287e0a18715d4860c5a50c1e2bac303815f208d42fe05d8100a17b112c1ec82e11115273e0c889cea1771b0435d82e50445276e40489daa17342dc2d685ab13ba21344dc50b7a16a2f9c4288bbca16b213442b8bbaa1672f7c4268be0a1632ee442b8be49ac31b6c6b050af8e861cec170828ea15b018c00a8013002e2622855c2df051d42a610086d90d51429e049828b0a5142962b884870a4941d640a9074a147007428f8290a143018c28d80710c4604c4304509f90521bfc35e4c7f8e0231fa84ec0fd06e1426e0ee8dfea1331f2c4455047830e411a84bc5d5167142562668f64a1271d2c5a150918dde1af2845c6131b85421e37986bca10b04dc1ef507b850a1cf276ac8131da941763178f648ac3416c5a3856115872fb457d4561a0b62d1c2b0883f1026417483d8b390dce1b543768b4516822c5c7d78ac2a0f7417482d8b470ac220fc363908516822fd436b86cb162e2cfc026859509fe1a3456182e705b2200a561c81510262b0c83d908aa10b018c40a8cf120a63b0c17381912109417682d8b470ac220fc8438b3920ba40da847c4c10b91417682d8b470ac220fc8438b390d8e15ec70e905d009a2d0436b8b16a10f1b1c37386d5168a23245a045618ac2024c8438b39098241ec7b25087a0b6421c5a34bed8bb22cea2b0d05b168e158440a881317da0644845c18d0b992fb61b98813158633bc5f680f706dd2fb616c905b168e41f45a58b331c662fb421b8b35115e422a846c79f1685422e1b98b452116423418d885920b62d1c41e83730e1a1c040268b3f168209943ca865f038a16145108db5120a2cec2d8867aa11b416c8448b46a117416c5a3826d009a422659c90878baa2cea842c0f10fb1158657d837f166e15845995083915e2cda840c37f166541fe100820503a941f644e8b369e8317dc2f981771e8141ee3208645158541e607d8088a0ef063406250758c461822839ca1f0b0941c6213831b06c541be07680889b0f21346c38dc2a0db019c5a2506b85520c22834c2151a6d419e05a812aa0cb09c43955063842609aa830c2210d79417e4278d871b9941760c888130d7a1aec2bb8cee985f018c291851b026e04fc0388c2f0115416e40f9059915a2cda682c6611a09415e59a831b166541562a18526a0a713147b250519dc22192827cb6d03a22c6a826c8152097183c303815f028141265b9875916d9411e0608140a08b018c00987d89b77197c6dd504381e2038c090504181ea173281fc21506d540f6031828b1c0140ee0b2841ea073194481bc4c11ec940d60318015002e004c4ee503389f613f42a384aca0630634507502f809a09ba807c2e51d4d3fc607f85cc9d4f018c7534fbd86363ef2119c32704650f9e19383e69eeb1b4c7ba4003845a000a699c7211a65369e3a98da68f9f018c0ad80708f9b1f3404987ce9bf3027c6fc49db901a276a7e3c3f11f8d0f9e11683e699a31b5c6684053864e014a785c8531e1539ce01b8e729ab721646ad45118a223fc27f4c815201d3c361c18f0c9cf7296c73d4df190b237c27e5c6611fd13d8e36f8f629ebb214c7ae4de18af637826acc6671ab134464298d1093ef1b344fb4d458cc235127d7c7b91f95245604f89148ce3215c338494580722512761c8351d8528464148a10956721645594a9390722a4a6f9c8591be53d263df8fae9de70e447a4429b85363bca764c2dd1d9102862b880a09f6706fc7d9498581822612816c063002a004c00b89a2a057018c00a8013002e27ba640cc812053018c0098017002a2a0a677c06319dd3a9e00a8ea6a04f07b434d5025905a0e6c5044f318f2e3cc2811c4271c514086412801903c6378a80fc3e31bd503260648338812f3f5404b5007837a1b027fcc83308920daa793c83901ee0e341b74e7d803605026dccc2b122921fe43f86069aff214c1f4802c9af70e8c1a54d1187d2219a665c1e919570e741a34c8f83ee32aa63dc1bf03dd2bde411840310dd2bce63d84f695df0a3439e4aeb8b4a323a571c9c3140620fa56fc21106d52b5e00c80e295a70c4c1af4acf8cca06ac33c4acb8f56325c1678a74958f33a433b491b86be246c1224abb9b1221da53bc82d103e344253ac65f0d4d28b62d280869327169441c85c8917b1d3c3308d550cf20f8c0e28346814f06f40f740a38eba2352050c487099d025e3ce87e880c7018c56b408790722062042c6170c2a30aa041c0190281019680a8ee3125d018e0318acf1b722bcc6658af7109a2aec05380a3014202140418087115a22bc5778aeb00ca175432e900715a6372c3178adb1af62b1c309859b012e29dc4c989971932284c43a8ff90f1e1e5456f8f1d15c5025e4268a75012e02140418a2d010e0dcc1cf883f158627f44fd8313197624f464c8c1d1e8e21a477185f310ea22f41f88e7c94ef029c05180a10242047c06385c31afe16f2031cacf1b722bcc6658af7109a2aec05380a30142021404180870c3229dc4328a13141a339464c8939115a22bc5778aeb00ca175432e900715a6372c3178adb1af62b1c43c859b1e4e20fc559842102460dcc5658c1500c529de6dc8af3159e1d7c53b501d8c3621a280dc48d0b79018e05180a100c64066090811f0176038a80bc5f310ca14043a3873aa02b) (ReplayFast.packedGroup 6 0x139c37e863b238d473642a8dc69bb337645e08667177d472e426884f17b54726180871ca37f18ec8e291bea38f3f843e6857ca38b1a2c3438093003a169404388190c0e182441a851307ae129c0e1870d0451470e5ea8b2b17862f745a286611e1946fe31d91b3003a12b42a391bf0cba119445851c18c76181a8dfd1bd0a2643bc8d851bd8c0e182c40a83d310dd46ce8d991bb8d0e22044b951b9862630828dbcb7d236b176458051b38c9a0074442841b108712b4255854709ce15f2420c843108220628d8c86f0d0e12b28d7c63f030a19728d6c547094d46ae1b9837906de3f12749c8350b9d2a2e5458903085a3a4a8d4c137234f169466451a5850a467c03881370b4a468631c860ea33f0a14145828d106a1694036851b2342467c39d87710a9e1dd4306813d027e455c00b902d206a292652489a0a343146c14285a50c8e468488591a38a9e1cea8d0c51b050a0a342d289df0c8e15e409f910b011a152c245519f80e2146c6f2519d831a061c1f0519b85c6116a8cccbd10c262eca8cbc12108da2a7a649c6cb14ea324c41f50098b5640228cac423084a302a8c9c1e9073a0d128c8c1ff0f461a9a8c7c6450c82455e00a9156a31b0c1c37d826c949b208c526518b8f621ecc822511580e2443c88a518983b6418a8c3c707219946161918902a3071efc4455161842645828c0c6bb0d8a1bd4111517f8dea45f60ee8c66a2f707941a2517981ea41128b6c6f50d79459e17182229c47194c3288ea69883114462048839c46194c3288887110640a4110837122ce170c6fa4e239c4600648a9916d089e114489f516da2a6222c35c909c9c4745b4445909922d2251c8b58e23007e0dc28b6c44f08a2221489e913f205202348b6917786ce1b128bac3e91a223e2c1e6517387d2392a8b8c21506e145be17e8264a2db005c2638e22a2d7132c020516981fe448a8b3ca5106e24274891915f007945962ec85d5160529462288a50a2b345548ac5163a01e1b028b0c6f50d814536266843f087a45328afc4cb0d89457621a83daa2b708641c886fb2062404a8acc1910af60b9c8abc013002e26e28aac57b03220b9c00a515381fa16a42e9515187da393a8a7c43f19de0e2421e904506dd453600a913ea29716a42d389b8a2931f0c3e09044a28f1edc3dc9044a28b244446c51438ca603fc228808f128e1ae471185d30b520222832d06507b145061c58c12a27f132c2668013008144f610f80150f92276289dc163034d44e61c5896aa26f088476085d2a26b1ba45934ebb8c223aea899c7bd0f761f62186c04f09f90ac6136826b05620c32898c7c5111544be1c5903ea25b01b40b09128a2571074036816302d244a62cb865c9bc7378c070806b03dd449e158830aa24b113c84c51238f921f2c8224cb9904632e2711ce230b4e174a890c4c10ba1447e224888aa14318fc850511d8f66446e17f8802a2330ea40d2811a8f4f0b5c18547a58f4e1e9288bc39319f9445606f834892d7086441b836e8ba325ac2e84e6d907e0dcc2ea8b93222a2c941be8b571702265641c8f2701ee39b417a899519dd44561b98b81009a34240d280f51c2a037c88a82fd0602411403884c10c82162c27b854b0cb944560268d0901e2069470a80df222e372c5ab80e510e209940fb911508de0fdc8388b6ca22f07940ed80711342164425e849f09ed44560268d0901ea372c67782e3098219042c5845d1eca13f41288a24a22701f458451118c2617da3ffc7ff0fee0af2887c40b081201c2886c1f704023c9c5ab510b8c12181c09b851b00e144263a28a011d91441e2d585ad134544162028940a2071c4c1cc884aa2032c041bf8b4ea1ff217442d8b6aa1fb1ba474650fb83ba1a626e3c79f1b8e355a7c6c1db068d0f265108a1f13aa24141e1872a810b217c4fe89fb197632647b780851f1a1e6c1e44f8d88563d7442f8f8d11c23f42042c9fb19323dbc4fe8cbb1eba217c43c8cdd0c66238460580851fa143e61448014a1ef27f441f4f938cce3e4a87ac21f04221c72879c36f08b543c61fd83f900e143be203840500e143b6282892e98b319846aa874f18b143ae40b87c9111615dc36250e9886a0daa4e9c87719ba274a873c373069638ca872c73b0e860b843d88ef88b47168c59286d7177d168e36586e3164d018e03185a29f9f018c7e74fd980c63f627efc0631fbd3f6e0318fda801b018c006441380c6104a7bbc0631eed1f6603187d8998b018c6624edf80c63b7a653c063194d3b060318ec09d8b018c7624def80c637ba707c0631c1d37960318de4802b018c00a401380c6004a00bc063002d388e0318e228efb018c3be462980c618a2700c0631c0126fe03189be881f018c207462580c61892627c063189d31a60318c68809f018c027405180c60142507c063141d01c603180709863018c618477580c61dd2871c2a71f3943862ce859f181d308636b8201184220fa86fc06307b20f6c142813700e1437619a83390cf6054429d88d8a1b71b2c0e98c6f054e0cd286cc0631d4e004c00b801500821afa86bc65f0d9619da7c9cf9317f53fee3308ffaa1ab0adc0f950d380c6099463f8050a1a30f840ae8142a19f0e5c7364ef780c6005c77b50cd80c607a44128e690d3215347ec4fdd80c63f72865c2bb05720d12864c0df073e0d22863c0630eea)) (q (ReplayFast.packedGroup 6 0x4a360178c0109ce478c31185a525194a7e0e1808aa53b2da45d7805316754a6e1c6834aa53315ec00b49ff850627fc00a5297831a0624949529587d22cda949c0c501114a4671b8b889eaf2534672883f16ea2cb45e78f5716bd4a3e1c48348a51b4a244c985d1121a0634945c09308b94a262e890470c1d210e8d78842a50f02440c4890d0c1d4a0e017865525054a164568b8aa50700bc50d85ab0836006c2f2c5e50c1d46ce6ec8865142628346da8c991a6a19dc8d9484399d232ec43282d08bcb057c0c48140805f18e401785e510864a068048c3b24fb00f402085d095d7010457549a59fba0d322f2c02f2412210c2f281910c92269422e45e5805e4824421900924fa139c93f85e5007a17422f2c5ad0bca004a93fc189011216b4304527da4de49f42535231978a2f945f19231179d49f603790aea4f7491c93ccd6f146900be421802f0b4a18e493bcc3b2482181a93ac0130ae63fde2d68ff6a4e702ec2e7521796ea2f5c5f18bdd242e2d1a91fcbe523fa20fa8fdca3516de0c541f481491a2146ee5ec8b6117a22afc5975175862a45d2017d1bb23f600bc22e8093121a48fa7f3cb7917ce2d2c4438d1088a72dbc7f38b1a805f20e422988ad005d49c63e99028934b16948de402f88a6210c01785ab0b5a26ec4f9803f007a0dbc2ec8393134900be017868710313b6676c8b4aa4df150424184a6a4db2dbc3ca8b72a4d72dd45f28053168d45ce4fe89fb1976326443b8b7917b62f848b98b4aa37746ec0175269a21e0d32933ce37107d49965ba8b47062a0f32931cb7717ce014c5a444538c72114a930d00306dd114e8fd845308b2024c4868843246a181a92fcb710e962dca443cbdb0e962f82229c88708a547ee048890d23f5497641f925b93f6496664c9256990b32145215257970a494e51a8b82a49317645f244539086492492985ab0b5a48d40448452a4a718243038189121a49460498452a49300bc34586871086114441988190b5616b401f803b007a49041b7860b24760504036815d02b2129c7a2834d0e1a04641dc5241921a120c046504fa09e2cd2846d08d168147f65b18379169546f63238839002e004c6ea5107970a34163cf8b82950f0e8c1a4402f950e106c0178639237900be9208a87083647ec421842124923414928802f220e494c317848d0d8e47f425552558026007a883d2491a0a00bc20d91fb220e494e31d8016a20f106c25586fd0e26494c2d6910713ba29244dc5253905a183440c813f108e00f47f2402f883630ec30385ab095627744dc802f134149464218a872482341438784ab249f16ac4204d05a492106c8fd8421091a493c68292512409341624686c7249a18bc31d801700263bdc7e284ab1a0a1c441be8ef8a49f106c8fd8435249d4946317863b22ae005c0098ef7136e2684685801ea49f493431d902aa49b106c9025249883647ec913924d208a2baa923c201119547fe5f78b889a0b47e48ff8d3510f22884672883f1a092a1e4219241083647ec924845d08b2491c543924b2381491e20d860d102e16ac2d6803d007e491a924c41b249a2a1c924524d8c9a181c925c5ab0b5a0232924c63d0c152a1e00b8013150e12b2923c46306dd491640985cea4870574823485d90ba216442a8b7090bb2de442e8bda985b2f245ed8be1185a2f92920c41b247f210c91a923d8c72181a8fec6fd0e2647f291dc0bd23e948e66eb8b7710ba2f6291bc0c1130a47d409052358b5616b404542d1978e2f641688bdea4672a6c433523180ce2f72917cb970baa2e9a69acd3517cd48b62788547095d48ae7368ba2a45301b4037841ca44f139c24084aaa44b077c15e5223944233948e852178e9634428d7ca9b242e2f1a421c843003a46bc90d868b243a488400a813d0322182c486851b051a129c39e86f30e0a1f52910c2e3243f0a1c0e1521d8896113400a521b8836486631c9204a3fb47e46ec91fd240221e45108db50cee2a6c90bcbd90e922f7a90ad101107d484e1b98346a40b16943035201964a2efc5e08b57146a35bc55f51fd96622f9c5e98bdb17c22d8c69a8201137a31cc46551f9a39648028d7c84323fa13c4902868b23f2243490491af00294846553885916ed483e57c8c2115f948365b4920b8bb22bfa904c2e705be1cf2903cb3117ca2d2c1c18b3117a62f946108b62a40b0074256841b23f601b400c8141240716943065201a38a2f9a8ffc9bd138632645018879107e2f928fec01d0956129c345854123f347e48fdc1910312182a8fcc01519de0b7c0e151f788a2113c00a51f582b605028f9cc99146947c60ac865ca3df0c5468c4881910220628eec819038620cc11448439086024c04891dd0ae215ac2b991e308b2119432e4161823a047c0b080e2a3db199c35351eb974e199c5d251e997c62f7c5ec8b2f16c22f448f3c79123cb199c66851e38b4a36b28eec8430c764772207c40f10dd478688791df87120d1a8eec091003a00648ec860aa3b7139c2e451d9828201b40ac84a723af13c432e51d58c9a182a8e9c67b1a662d0c0e88b28a3a338cc41f4d0597ae2f146828be2a38b213442a8bd8a367325c5e0879f177d210e31d91c50c7600748d9841b0fe2210a8e7d1cb10ed46ce8d9863b2389471e5f08bcd1b8e2f528dfc229038546ce8df91b3003a12b420d84ab0a8e) (ReplayFast.packedGroup 6 0x2d329b3cd9b16962d043ca932aa6cb152c9345363954e21a49b0d29516c94a0e9418f98a6bf22745c4535d81e6411294cc86525322e129a2c8cb1705490e4538b889f334b747cc868710de490c9a2535ba6a22d929acc9fb26af32649aacdf116c94d4e42c8eb710e94d460298b36a69f46ec6b792069f334b747cc870526894d365ba8bd7165a2f3c5af879f157e35bc2c2532796e22ca49938b5aa6971e7c6ac8d5710ea00e416793498ac64d1e0be8d1aa6833a9c82283689f333e649a09345a4de48629a1ce4b16b94cbe3a587e29ab7356c9978b70a68322c42d284f109ce18e432e85d10346411c30452bd96ea4af493d52c9834a4b228f3cbe117ca2f6c5e98b3123ce2d8a99fcbe5267b2ebc99dc5d5173d4ce65b9805316894cde5b8805316854cd6060803ca127424c5a25333830e33aa35ac6b50ba54cc697f8874a65f35945b9532b80a64caa996c3e9265716145994f918a423e42994c27f05f30be415e532786364b5e1be92d6a64b43e494f5323a1f2070a008c03d007e00420b8c52102e13ade75b8b86a6430e2c1a3531f806e1aaa921c4e70c72169430492430ba14c762d292caa637192c30452cba38218fc9658608a38314848e0529f8e7a403c94f87d4a63318fc53053178c121834326890ca5b30f2c0ba812c85431fa415087e09f3316947cc51d9879e0f34165827aa3af214c96c4f99a3b2193c3048f990302475c93752ef802604d49778070a62b320c51d5311970e4a54986ce4b1709476696e868b005e18f498688170b5a222c44e931123b2182c2ba902aa627086c1b853119bfe48d2987c06b026a022c147530d8c9220c430391db24dd4c2e8a281d4a0530c6c5af4a83a05237d45414239847220fa984c0bb00794c1e31f8140a60b1cec1708742a6070de41c28afca6032db42c28b56a5ff3d343ca8b5d15662dca7a6cb6f15662d62524c0131491367e5e48f4d1b3d292681a902d002a29248ab52fd84fe022c97dc20f03854be65ae8b4506f20cda97bc013206a40b400a89a1003e1d6486b52f583b2070a965c08f0faa4b2a979c08f0fa94bc65b98d9b16894bbe3e392ed84fe1cf209dc13b01114bae3ac8d10a30720bc8c152e984fe3b2296ec5a525b94b0640992c0a5bf222c96f8606a5cf2d5c0338b5ca5cb2e0c971cb8117164b860338b86a5bf15d448652dd9436106c91e52db8c76005296cc3e9079d4b5e2138c20a5ab43e439e52d385061d0a968c71109554b2e098813b259601c2967c20119253bf620d873a9897312c77e52c58c0e4b1430652cd9ea21c6c3d7873aa5973aac0445057a4760d326edcddb20ad3a061b6836b007a086c82241418c163a040a052c9873e047a963c42716a54b160c5923aa58722bc5c652c184420dc295fc8390b9d4af62138b5ea49f2ddc2138b609a6b2f245ed8be71a6a301c6e6520796ee2f445ec8b6123931e7c2c24e0796ae2d6c7038ab6a37b3d44254854b0c0d46ce0e88b4888c7118c3ca87931795118e5e6879f17a900be017924f08c5220631d857c805f00bc2a5846311021a2c7a24ce7905a2062440ca1b005d17966ec8a13142a36d422b867717822f0c5df884f1aa1118e2318ce709421a2c34385e50b5646cc9038483005e152c8de862300e2220451691c8a5770b7c16c82bca39318e430783d707a60af440c82d9106a472422d48818b56220294cc74b170d46f6673868b0bca118c241802f0a96188c03886550b56183c1eb83d30ffd339e2f2846319ce46ce24185ab0e86482460283d70c1e064494c4ce7805e1884231802f237a12043088421091a1b1c8d7865509e647e49578dd92366210c5e88bdf17ce287c67352af8b564ab641a85c8a51b2d5c1bc8b3ea4b30a143a151bd805e152c25786f90bca118c2418481245a4a3438885ab091a1b1c956860f0c460f5c0388c251eca46f2900c57d002d46f61e983d7115e2e346ec8421145a46f490082d9057a071433d925913794a36225844d002e19343dd857c9b3f2f245f08d9f17cd4a1e38387110951481e0c89286a3732f2c59491b916b5478e5b18b4b0626481a8ded1bd08b606340c885d0a37b111c4c98647002a46f2563d1af171620fc42789fd158e2f02279c64923c5118e01785e50a9612343638a1b18021a1c34584f30de61c34382928d0c4601c4231920fa4120a1439e8743203314843ea44638c42188c308842123f24aec516927b23d238cc8e892af13fa27ec6508cbb19324aa443492a508c6483c0d29018a41f4af42de85d9101e483a95ec32b01a6483e9078b0aa57718847ef846311614ae60c69044a4f72f945eb8b2d179e2f7493d8b5ea5632d6c3a58b5ca55f2e248e889fd13f632ec64c886524ae221a946c02f2507192495745e5805e4a349049283003a17946f08191002d4a0e01792b1251a4a0c9048c0109ce1bcc38292b9132611740c685d0a57317ec39d857b0fa94ac6946802f256217ec444873aa56f2dd46cd8b46a56b1a1c61945e58b561792959c37d18414ac6946802f0b4a4abc2f2c01b0a461792957cc0109ce478a946d28d255b195401752ab8c4601c292fd2ab24be2192946c02f251a006c2d584830bc94a965d392a5175d4aae6cd92a9968a368c5a152a78f1e3eaa22fc45f221e03841cf8346a54b28d45d252a382ce05a41a6528b81224a2a950c38b0695))))) (q (q (q (ReplayFast.packedGroup 6 0x192474dd3731947180c1ed49a18bca16940a089a10e0a49bc625c60d07aa1d0a4d0c30f0bca12a42d28141005e1c7425290ef1f2219249b9860307c20a1403883fb116121fe0c780c48d5f193c09f817324e90c3e2f284a90b4a050401786070c12442c2a08521050a0c3c7c086af250e0f64142813d18760adc279929e8d5f0c3c6cc85e50282169488582850c1204f43038521095200bc24686c707b230ec1fc82b70c9a383c6ff80148c9b26ec4d489a11346267493381d118950c3e2d28607194605042f285a522160a1439e868b0c0e1484254864d057a1fcc16d87d5113a0c3a326c5e50282169430385210c1204f488582850e7a403c3458c3b07f24e6c4f745e58c9a228c2f2464d8b4a05049268e951e4619340178e9b0bca1abc943806f1b3205042d2924d1d2a183409b938e8d5f21fc6cc81410b4a493474a8f230bca12a4326802f0d8e1abc1ec8d8f13f24a4a357c48d07c622bc5c086af17ae4e045f1524d90fe4932357d26713fa33a46ec8b8123a646cc33d45e582821694017864d0bca18e4357524184220dac12f81c29d370f6414392da958f118c43a46afa73e49022f2c89902821694326887f0952366401786c70e2e18f46ec848d0c0e4b7c920850110660a040ec939b07b207dc1f1840507f246bc8ff86af158e2e2c2f2923290ff12a4343868b0c9a21fc38381410b4a3a6c74a9218a56b2ebc93bc5d916293a6e3039241121a4e6c0498a2d045121fe0a086870b4a19342548d99005e21fc74d886f080a18e49204e9b8d163a6c38691dd24823a547919277252718ec90f5277841e191c75352418c0e18242a0813700e14776363828127360f640fb90f507c60fe47a8c6af1d5f47fc41f8a03188e3abc2318b8323da2e12757cbd317b63abc8f64e9ba3f21b1c38e84a51d3618bc74a860d026e01c414083d907f22e342318b891c6e372274dc609026e01c4685c2811a160f6243fc1410d0e16943268819095221fc98b81370d0e1a2c2a0890d00e2024c14091dd19471c3493746af97ae2f749208be28c9b12a42d281411b3200bc36392770c5e3a547fb89bb1352268c4db83690c7a26e43cf84ab90aa37221b4c03d007e0dcc1bc836913d512a60a0802f095225bc79b864d0d5e12ac146801515c704f41f046af8df21bec96644ab89523d4432681411b3200bc3638ae31d3618bc35784ab19451abe40986af10de441439d84070a8201c2651c48d256a26ec4d4801f137226744d08fad03a20e0c41f8dc913fa20146514e9b8b4a0504303910b0a8210148d84ae38c9a2b8c255c70109552b8e2548f510c9a05046cc848d0d8e3a6c3179293106e106c57152938c5e4a4c95ac41b1fed4a4e4dd89a9003e26e44ce89dd1f5a46f642683831b913a6e61d89bb1352007c4ce89a113ba0e0c74d8a6c9ea300bc41787bf1c4d193625485a5028200bc343864d1c1e1abc40c464d8b4a12a40a0864d1e32101431c910a8c9b169425481411e6e1a1c7f992b50dea25bc6cc802f0d8e19343178ae30a82180c1ed83e1055a01c41fd81652056063c9494ae39fee1cec4dd89b913ba1e3c71993788c9b1694379926f0c0d12a62d293990282193437c91bd1ea23c8c3638d990df63fdc57184a900de07d49ce4ae3891a26ec4d489a1136e267433081d107062b8c33d53a39aca1e4c6c053a18aee15ec362539f85020f642028d0b87f222c2326d3990b4a05046cc848d095a12ac20d922700de1c047fb8f230c0e07d4317864d1a164e7631d9393a43e087400a4d0b9376268400f89b71a1626e2326c82f0c9a4e4c90f86b315054e4e4dd89a9007e00f4045939313414e6e14081c2a73316943438e3ca72f1e4c6e4539584a20ba29c9c01f136e46ac7df51b3a3662cba74dc7591d3627f29c8c08b011a02249384eaf9d5e2e329c7c8af083d4e364ea872aa7170a341f0538997021d3c5c252a38f1e37226ccc141005e36642a58a1b18023f74343868b09ce0f6c1a68347254604fc2fe938781c2043c2e85385802a4e0e107921ea70334cc6038d54a6ff005410d921ea6fb487c1078a48a6f7070c4f74d979b2e392a90fd21f00294de64268dc89b3305040178d9924314dde6238abea01b0fdc512900ca6eb3f8404693738e764c143ea537197c64dbe5d693458baa2e72920c84f1c96284c6b693449b33150420d8fdd0d0e1a2c1ec83db134a04fc3e78285050249020a0cd99113e0502983c08b011a022452452dd80ce2db27ccc22106d505066cc88ad028236649b284ab0e261c3c96e9366828336649b284ab0dfa1c4c387922d25ba00bc4568a1b083612b4037806d24520c4440f8f9903de06fc0de80190e864c1c0a087cd0c760ba4524536d9b2e368a9b5c4271ae616129b4c7950d554d9e9ad8b8c9b174c147c88d8aa6cb366434392f18b4a20ac40c4f999f320d342d692c4a5bb22546cc4f99869a0d1c1d380e09b333e643108f9925ba36643798c009b333e6496e8d990e0a3002941caa710d136669418f990a964b746cc8c01179e2f945ee879516ea1a2c34386c70e1a49ac5c4910f23c22d7c21385851442484c7ab4d99a5063e6496e8c010a96184434586870d8e139c38688b11b3218e488793650ba2059c05d8347021e03826ccd2630c7217444c980e51bb638cc8e889fd13f632ec64c8c1d25e24d9c58d8b6f1b32) (q (ReplayFast.packedGroup 6 0x478a006c00d07b5496e09f81370116494e03892238a2e48067d18606a3c7478c1488d0e9a171b1c38e814100de01ac68582f91161342e8fc8463239e3a8409f8d0b23c7204c11284bb205a005c8228ef9003e26dc1b8866719a23f1225dc4bb0119473e210889710ee10d4911458f8c72163a8dcc39f22293e060c691b89def004c77b458f8b1e05047c088250d3607ac2d290e4a373059c0624f819f02163a872cfa322153e063828707028243944fc8f810d35439664d8c250e7a133c2e8919d231539169048e449f47187c9554f818b4a326c4098d991a0a04f47adc60f1ea302847b24d99a4121ecc81e4d05802e41147d14c9b8a421ec439d49f1915e2c024dac8af1705163e31c858e9343238449882f29307147400b4897a4b6499a440c60f0a863f74421c3db07be0b7c148458f915e163a3f9d34b1469163e2c78c3b0282169490c8609026e1fcc412869b03d6078c3ffc0710a2e49f23f9c58f0b4a182409b87052432028438381410d8e172440988390d3627e43de83d908422e248f191ff24b91ef615b841e8b1f22bc38293710d8e0504383861f0c4601c42c785a511861b1c0a087070e0a187c31180710b1e184444b84b101421fcc5108b850ffe10843de47ff8ffa47e425887f31426390c43447fd8b4a183c09f828104fa010426382fa8fe735b467292670e1e2f922c7c8130d3607840f589f9056e0f7c1ec813f0bfe0624210858f17a22f645f18be724ce326c51a47bda4a62e322c7c421102e204c516845b23c64a1c045848b09624a442c7908d0e1e34148dc470f979e35645eb458fa50e478c8e78a21170a33946ac883f179d0bee2d58017027a183a0a0c2fb0282152c7c0802f26f24abc25642fb805e1bcc9bc81410a96129c24092ae805f0504310802f112a05042a582fb005e1c3c2bec8ad044f4b945c6402f85f605042a58f8109e605042a582fb095a16ac9bc862308363e0494481410a960bec20d84ad0b564de4311807124b247e46ec860f027a12bc9168f810c2200bc24686c71eca28b411392310e2e1f34421857d13fa005c41f82f713420ffc87891fe844f007438882270fe2163a381d0e504491a1e6e78b8c85f70bec9b284830b564de40a084810c1e057c82385d085f70bec34384e709e51a1e17d81410a96129c24084f285f71a2c9bc81410a960bec7a285ab090213c641585c885f7050431081410a9600bc17d8071026e05a41ed42fb85f64de40a0802f0e06139c27893a70f9a1a1c9d2857c8d0f00bc0a082fb0e0612849d38d9926f2152c3088d0d23f21c3425086870d8e28b493e91e905020f641f190f1130621a2381c02f02824de42a5806b24de129c17d92590f9a3a8409e87bd0036120444086870c22178c51687028f7b12040359293002e196c2be4703a3f21c74363937125321c0c509846319ca48fa381d1f90f9a1b1c94c8a13142a28346728daf193248fc6518b870e06005c13e82f705d226840fb83e31ea11c0e7b8887702fa154c2be857f0fd21f8431a8fd50e9626d455288ea85f74de40a0854b005e1c0c38387050fe649bc2538f5b003a12044198fcf2752089c0af813d002e01c43de82fb13e11fce34593790282152c382926f094e006c2d584810c1e057c09e807111021fcc20287fd0fe24e7c3ff48818d161a1c4d293871fbd1fce0a0854b0e0a49bc9bc84a70b56183c0af807124b247e409e8481003a1c1c34586870c2200bc36385e3145a089c457858f0f1e1fcc5c5898310d20f8c15e88811705260e5098ce524e92206943847104e209f44408553002d22064408be5165a2f5c55f8b5e910347444fe89d5170a199c8f68ea30d4a1cc4286898312ee20042ea84b690032c841008b528b1f16ac307813d1002163c4f880168b1f163c440480190020bec90053a98f761ff42be53a7a4b24e962ff8ea0a36346c45c2539f84fa4802387c7030e1e12ba9cecb2b179a2d7410091c6a73343c41ee4c4b85c2312a9cacb99271f17545d450e585ba43929c0cb950baa2e929bcc65502814c5e14083e0990f20b464352df8c7618fc00b52dba35e28846da92d197024b369668ab716854b3655b8e9916514a4e34584a305f343c417c8070a0af2e4c5d185d716113ed67da9056a50f311c5019275a4ce2e22926c37d16a53c8641b8f20a20f441c43a51bd9676074459051b190aa34146e450e585ae0af2651cb851aca2e1a17cc27d05f105060a084832431312e16e8faa934309f49ca82bc90ff2d3c357c37d163919362d58f231f224c1400b45e596962d046e38b4282830504254c5a510810c3e456902a8283179425485a50282366401786c7061e193443f85e50b4a3e44254864d005e0504926830e8c9b19340a085e5134216943574aab9bd627aa357c41b189519364d085e5028200bc71d92d10952268418785e50b4a05046cc802f0d8e19348d88541155519362468ca30d5e226c32649a1861e179425485a51b32050401786c71f222684383924d10ff312c2a090ef0c7a0da66258603271618bc1f08285051601c40b2836910fe49d21b4c9bb1352268c00f89b913ba0da43ca937893431a2c18785e50b4a05046cc802f0d8e268478c928721ca0a346c781c2a1cb18f4651c62f19463fdc791873b21ca26ec4d489b913ba1e3c8de52878bca26842d28f91061e12a40a0802f249b) (ReplayFast.packedGroup 6 0x145e188863918750c460468089011626a49a08aaa85d316ac3ec85170cae1f7a0f6c00d0282208434d83690bf61f34363871d13f207b40f081bd0c4a21bc45384071c6e0c44038883f0b2227ec2a88c990a260ba4210925683db208434d836903da0adc3ffc62110dd17ee451800c8b1f38dc8d842e987c20ba409e801486d32bdc0f58624801b0504363858f001a268c3ff85fb13ba26e42d6813f1ea205c49b9851b06d248240c8915693bb16ac6a947ff8ffe05c49b9851b0c0627741b4c3691fba0f6a4eed20903223bda4d1cfe1051a365c28d85210e7a078403887d5026e48249c547ff8ffe16ac2d689ba8fff354c7a889ba8bf700342c781410ffe209434d81eb0b4a43940b893730a3617ec8d480708fff18e43ff436982e24dcc29186010bf6146c1b48e9a8fff00342c781410d8e268c50187ff188e2014859884d17a21e5435381f713ba16ac2d690b926ea0a3429086051f0127766a98f5126ea277428d8521051a3d6c0e149a3801a163c4d185ab0b5a4dd429086051f4e49f24d1c58f0d8e20fc00681411aa63d444d1927d03c243924d1d3750a421a6c4098d9713520224045803d007e46aa3ffc00d0b1e05044fd8c991a561ffc2d585ad26ea148430289a31f4f0a347c0d38b0e7a48243ea49a38b5616b49ba86050a42205c0e286c71352022c01e89a3003e1f543ca873d10ee27e4210900107b6407c7e647ff8282163c0068d2b1aa63d449ba87ff0a3614841468f5b83c21cf488580710faa48247dc4f51827e179461d860f241e482428d852100e23e0400947ff8282354c046808b0faa1ffc39e4d2b9a561a6a6a9c52309161cec2bc93729a57365c40a8d531a55365e7f0828d0386148439e82e50fa9354e40a89fb193204fc2f2860f084248242908877002610e475b4d2b9a5614847f7808c9a574dcc2918089253e1ffe14290e4801b18e400683bb0b1e47e45f28be711022d2c41281410ffe1a6a440cbdb17a62f843c88667110e29bc57a86c70b8a32ec4ea8da31c963b8c6a9872b02aa14bc72d892d126a0b244658c471ada280c4f3883f0fc60e0c16082f08b8b1b1c4e589e513fa1a943f0883f09ae0e0c5cf870d166115866958876801b003444085a50b1e0504412869b03d21c740f181eb10323e8c2b0813f10860d042e280c48ac305046cb88430c1a15847ee4d97828204dc3018fa700e122060068141104a1a6c2c787ff83d21c740f181eb0b4a1ffc09f888118751ffe7d186090c0e04dc03885618a2e14fc020803b09ed0be625e848a801b0be4386858f08c647e40a086c70c72003421088771442287c6728cbb13aa15845e78bdd17c62f5c333874b1b4616946cb87288ac315847a8869b03ba16947d18c3b0c12181c09b87fe9ea320547d18f510c0d34c60d2865c8ac320fc0f3869b102a15841c28f5b027a0f4c1eb92bb057a0c0422d85fd80fa2c0212bcfa30c11003617c814104ae17f400681dd1f4630ec4dd87fd8b561f663048607026e145c038400d8d36205400685e5026e04f47d180710c0e145c2899385137517f612b8bcf17ae199c2c78bdd17c61d2c17c870d08c647e40a081e723ba3a8434d813f027a20544dd85fd07b20fe45c445fd84e209f43958ef708ae147450a86070c22219212bc2f90d8e095c2fe81c503ba1f641f083d9027e04dc1f187bd00e21ff42d592228ffb26a40088aaa8fb30a4491a85e50fb2182430785431f9d1f6614892350fb117f612b82f90e1a050434d8813102a003409b813d00e217f469881c3041e1ff2698c13700e204f414387fda3c600522fec13700e204f42f285fd2446023468247d9826e01c414885fda446022a12bc2f90e1a163c0a086c703ce4774750869b027e04f440988150bfa0f8c1ea83f905661f6412b803f26e247e43fe82151a624d023ecd1f90f9a1b1c17490350ffa40043ec8d3100791ff68ff883f13fa32ec9868b868bfb20544098ea1027a04fc36383d904e209f481a87fd027a04fc8fc85fca06b40d44ee8d318a3a34c22fec815102617f41fe85d5136634142638f649d5f1d2c6d1872f1b2f1844685c5010c0d1ff613e8ea1027a04fc80087d9007a14743fe848a8bfb118c8ff883f13fa27545c38b851706199c3a5872a8bcb04fc61d8ea11f450be6363858f0e3a050417c862f0bca1a6c4fc84bb07c20f6409b85fd0c061ef47d390f08bcb47e45638a1f13aa32ec25d84630bca2f3c5ee8be317ae199c725874b07c641922f2c813158e28846728d6d08c637248e8837306d607dc8e385e507062c9c4658b2885f31b1c2c784bb02820be409e800d0d3627e41f0400d9d42003225dc46323f2473c7578b8885f30be4363858f097627e41ec83e102ba1ef403881ed037a27e438e87cd1a16005423482e89a17050492d44bb93f2118c8fc82b709762e2475783d88977473c1ec42f98b1e1c748fc81410d8e1a6c40a8d0b179e2f745f18bd717123abc17c84bb001a04dc03891e3243e07dc6c788cb07c6365a8f1c513240112ee1fc8d8f27350be640a82f9001a04fc09b925313750be6037806b1d420be409f84bb1ded3abe210843524f5342e38e846323f2050436391cf1a16003409b807123c6496c90f937f03ee363c8f491d11d5e0f8c4fe8cbb10d218442c8925d88d6197292dc5870a263e8c2a851e388c6473c006881524b6))) (q (q (ReplayFast.packedGroup 6 0x311c0be8e4b1b46464429a8fc6808b0114382933e808b05243b487050e0e117c34186c70376209434d81c503d6078c857851b0a4601c43d08b2d17362dd44dd85ad026a03740628d2b01ca2f3c5af831b040203c4588804506f6246a3d0c683037620940a487690d3607ac22f81e30e0a1c1c69587a092ab02244f7808b07124d023d0c6c7155642bc28d87a106e6382c1be9115169d1e86857851b00e2148c0e287a112aa1694857851b00e2148c9088f57144221dc43c878f0c5e1cf4987825692ab01c46e78427221e2d444f580dd06920e7c2ed8afc8f432d9c5b78b1b13122d340f685ad026a0374100883f018a280c66680f1048a011457f41bb88be48440a487690e0e1b1c0dd8be3168e2dd418a83e9165a0f9c01589430f4201f47b08b108f432cb45af83751ead00ae4aa8a21079621dc138802a8377117c0a4876919361c1438386830d8e06ea106c3e9062a0f2a0ddc1bb10721694908820d0c7201f46e087a10f1e1cec29180a122a6174c07f92d50079370657c85d916411e86622883f13f6326443b83e70f422ce2622c383070e2bea3d0c3e705e7176c57d42778baa2da2106cb6700fa176c57f41c783fe3d2a0ddd21123a227ec64c81c703762dba0e3c639038e1e3c39e873b13f202847b2869a838f21dc2c28b1907ce2cca0ddcddb1c6647444fe8ced262a27ec60e8a03188e16945448ac916362cd45a6820118420d7c21680e503761e3c39e873b13f20284922869a837703946e486a71eaa1aac31789450cd212c445085d30156204c62283388293083422f87050e0e1f5c363814916f234ac5e98bdb0cce2e7c5988be717ca2ad45378af516c60c6c1be8201184220fc212842313fa280c4fd8a45199a311c60e91ed21520d7c3d084b30166465404088e5114224d447b82770376071c07582f31d490526106845f0e0e1b1c0a48d2b269d0526106845f0e0a1c1c3638d2b0291365e1f583ed077e3a8c72f4d2b8b4a336641c88c282934d340a4883f0fe7114c1be8aaa88a72d44119c5d516a507b658d837d1699052691c85e313fa280c4fd8ce51976311c64c84530fe633645e58b590636109c0f68149116d07b65e589fb19322d642c28aa115c20c6c3f9837d183a3d1c3d289fd127632ec2138f0b14b60fb411988d503da18645d24cd9a64e2afc3cf86671ab228d45428ac516a221d48c889a9896a10ac68d46838d0600ba3f9cb271652472458c423395c22a8452d8bcb16b21d5418d8f470b0a1e9446a420d8d8e117c38387050bc6083457a8a6f17a62f945bc8be717b62cc45a5831507d20e0c11c883f13fa32ec6768a451b36344474485b51e2e14f44d5420da472178c1068af117a22f8c5ec8b2f16920e0c3f9883e841b08cc91c820d179e2f5c5968b4716ea0f9c1f48a350b4a18e450f86091276048c932420da472178c4d1820d15822d0c5a08b170fe620fc1c3807d15f51fce50189fb188e32643f9420d934626a441f8383041926a64d192390bc627f450189fb19ca32ec676893b188e32646958d9b1a2214f44d48cd9157a1fcc5944cd987d20c541f38e89070628d464b887919ba320c78b8ae5154a3362695ca03188e2dbc58d8b7107061e7c6ac8dc9096218bc4c949a3a3a227f450189fb19ca32ec6238c9908a6268c5a18b4116662afc58b49a3934626a659389a91795268e993879f23f616141f38b18846718441198be516f22f9c5988b4b1b360e0c6e0423393462ddc1198b48934718444d18bcf17ae4adc5968b4716ea28341f391f2934718442f189a3107e42241c18aab963e175459049a393fa280c4fd8ce51976311c64c928313462c9c5e58b4116de26a61f391fa934748e44d18ac10fe62d0a4d1c3e915921fcc5b847f187d2350a2fdd0f122b9117e006845f1dbe1dcc3b885fb026e22c48788fa324061cdc1ef44bb909a2e2a22fc4bb0bf6003434086851162117c3c4806d0a8a153c7fb900c88bf0fdc037806b055e22047fe845e8fbf118c43b44bb8bf6003434086c70fe21f7c3868a2d23f2479c25d88810f1215142a785a50c0e18bc9ce8ac7144235b467291d1179e2f5c596924716bd22061fc82af07b11f7e0068681145a18e42fd800d0fbe1e242a2854f24091f7e2fd871d0fe200343a386c707f20abc3ef8b4716be0c4c5e78bd70cce2f743c88b5f17c62f945768a6723f20ff4440861107b2108451a9219143e14044ea87289103199c3c88da31b0e41445098a15141a16742cf8d6d1b5e32646ab900b10ee10bc60747df8bf61c743f883fd268a003415782b50fe247e42fd874707761f7c38e83fd07f247e436384631102118c1fe91f90b4a181c28083d90842325c50f89d5245e17543948667172922063088865142628346728c99107e21dc8b28373084229c23f8c5fb11611f7e4408b4a8bf71fdc00641ed93fa280c65d8c4710ca46ea006c141001a20840f6869b06d217ec4ee87df0c4a3c6420380710a363fdc9ba47df856e483c9d38f188bf71c1c3f8851793f21cf20f6c1ed17ca003441081410d8e1a6c0e283691696145c0f38625145a21bc80f8b628a2f07b400688210bf628b48f341ed83da490c00642e9888e111400a41ed801a0504410869b06d2071436381ed03ba079c128825f0c4a21bc45383e3080e01c4174851707a618e461d927f0c12022c01e881721e5) (ReplayFast.packedGroup 6 0x20843ff45af884a0114006802b0d8e16bc66286850b8b1054453846326aa2884672883f242a0dcc3d045af88c62084310886f081a4d645a786af107d117e5b9858516b910960158045001a118c36388a723fe108e6db9354801b00ac0068cc50c4e46a21dfc45714450116451802b88be00ac3868f51077d00ae1df802b08be01145e986c71a562cc45f38b7910a62f845f28ab514de2bd45a5831507060fa411c883f253a27f406a80cf197633b44338d9b0ebe16d47c18ef0877f01140158be117ce117c5bc8be517a61a0c3638b8d077e08b42118aab16c60c6c4298be5156a2d2c8fe923f07d208e44fe8deb19763d746cd8baf019e16d4459895288471c345cf86c7171a2f9c5bc885317c22f4c5ed88870f22199c2d2842303d20e742d787290a0217145098a151ada36bc21245c59c96368c1f18611258a0d122d7c79113ae27546b689e5084b31e46c1442397b6199c5f0879117ce221c5a58fe7197617121dfc45f00562de45b1831b0d8e01145f28be710a62f845e98ab514de2bd4598837d107e30844fe8425084632ec7ae83bf0f2e23847e88baf0793186c30c88d4877f2f4c100837d16f20c6c363883f13f630741af8a03188e1aac25880e502e3169431c85ca80571a0c1df85af079200ac1c58170805700ac1e483bf0e1e0e445c4470f877e20e42d2802b168e16bc22f8b7517c60114341870f143e32ec68892b70e8e18444ee8d8b1f22146c98e8ef7241226a65498e808e1f0efc41c85a5079216bc1a7802b179e01145ee879508be4844341887710ea10845c4862f15261c3c53d924100211c3e2918d532012183c0af8ede8b5f0efc015804508be484436385e307921c346958b9b179e2f743ca8b7515da2ab490b8a13141a35b464c870f158e21dc7b789a88793011401583bf08be2dd40298d2b168d0efe0158bcf008a2f743ca845f16ea484434186c716be109c2c28a21143e35b465d893b1c720efc1e485af17122aae1ce81708b5f2dd45e7879516be161450f89d519762f8c9088bd70cce1d2c39485011c3648621e4cb7517c62f745768a67242e2d1c95b8f5d0e4234448f7820d0a7a1d1c0a682710e7a1d0c72d8521125a1f5415f827a877f00ac5af8bcf008a2f743ca86c708be2dd42c28a21129a109c95e8b2d00a62e241008b471c520dcc1bd8b110d0605242d7417183d22094653869a82932094555402b805634ac0a4402b8292209422f9211008a1a0c363817109a21c341df83c9005620fc1b98e0b1ca6365c5a74e538d062094363883f06e61abc6cbc5af15571a143b88fd88b5f209434d85af03d6078c29090ae8f43037c1a245af904a1a6c9b981eb0a364452015d211077e27ec64c802b17a22f7c7438b60805727ec64c85af25fe159c439802b16ba1e545ac402b8f1e27ec60e8c9913fa24ec65d831b1e1600ac3a38edf1b8605143d087950f3a2c9c5d2837d0c323d1c73d47a196564acc5e6402b863627ec60e89fd1276339441289dd0d361cf439d802b03d6078c1388fb30a360f8c1e89235011601c409180dd018a0d2407283731c9116be4fd8c991406311c6d789fd1976161443b887516322a1451f8ac516ba2d642148f3f1eaa16bc45b8dc30fc2402c1f685351cbd16be5ac8b5d158a28fc54288250e8e1d7c4ee869b03d6078c85789eb0a3602a4038814511b2306445d86690d490f265bb8b6f16e62c6c5a681ed0f2a334441f880d140627ec6238c99183a2aaa1dfc5e308c64d3c1df87a1107e365c50f8cbb1ca622dc6e18e9716b62d645a986670b5e0f2274bc31b06fa2c9c5948b210b5e2912729d2b106fa2cac3a58b289b2f118c56387df0b0a10a42158b5b150a2b145ae8b592562346c63ed00b0ac6279c6b68d588f43118c4fe8a0313f632ec4ea8daf19322b1c3ef858516b62a1451f8ac516ba2d6495886671c96402c6cb43bf96de2dcc58d8b7123ca2d320b8c14908be011434186c70e3a07a40b88277104a07a434d83bf107e0dcc65343bf904a27ec64c8ca7073a3adc6f84171904a394c908827708c605c45e88bd9173a2f7c9038b611b2228846b684d71ab105c6908827708c605c441f837308a6161450f8cbb116e0f8c1a341718b4a118c4fe89fb1976275464c8639116e1f7c2c283bf16b63abc5ae414988be484402286830d8e05243d084d10e1a498c63e8a2d0c721a0434489dd102a204c0b885cc98fb4ce46ed8e3323a2280c4fd8c471932307455580531db64caa555ca8915922dbc58d8b4d0f2a334410090151e8e21d433486ab0ac631f20b8c0fd01fe00f4992852102e241323d0c7a108be3d423d0c0450292117c90886c70f422aac6ed8e97084e114a74bc9fb193221dc76d8e9713fa32ec67283e91a221d1c01547a188be09de13b8b668293117c02281490d8e1c343d08f518c7220e42d289930b9a3d2e0508ea58c0e183c31190469d3702842e44e898c2248623d0d2110bc61e84555846313fa27ec65d8c99240e4cb42c2934316b52aae41f89ef937617544d149bb96720de45a849a396760de45a947a188c648445448ac916ee2d9c5b78b7316e22cd45a6874b06f22fec7468dc922e61604217842d1a35052690886c724c6268c1a7814900a64a7403e81bb8bb22bea0a4d33726721d2c2318a4315922dbc58d8b350cce0e0c5fd8e8d1b9227f450191731976)) (q (ReplayFast.packedGroup 6 0x76c5b981f71ce70a340e14e65801222c2273c5a509ce106c9444e5383ca16942fe8a2f1fb200649698eab25fa4062725c13701c139060f281db1f461f6461d93069c372ea40338bac9b9f3a148c288b4801322bc0044323892616cc4a98323064222d2004c0091719371e84281371b7f0b7c1ed4d638c0e358c305473184e21cc22dbcce919da16dc4a94db7803203826cbc39d03ca09926bec5d515a9354e42a8e409a6717545c9401190720e4456f8a93002134ae41c8f129a1710d42f0d0f121bd002600485e0994f29d4167887699171d941f588b6801300243888c7b915e3c4263cc08d0a4d316e2918a00945f49f406d80f1145e35ea628cb930baa2e8a610c51b1fc12aae0b3807094f7179483b80128c9704fc2f289df07c2192c145801294cb3f8471d88e98a3643c2004c0090bc122ce0fb836a8f43111c2228ef68e370a0c91245fd8a460be22abc43521bd0ef641c8f2a801326d44518008858f004c77c41ab8aae1a92077c823082621ba004c00d09c229942fe8639001a06ac38d82c7112e1ffc004884d01dd0026363883f115e2e2c4fd8c9910f2108468a86c70cbe280c62388b30b2a23a426887a1001236ac59b8fdd21bd0b1e45183bd13690b161638c97058a0b3c12048e98ed6050447443bd877a29964578b1c8f4320e467580ff23161fdc3d04a37932626a61c48839098212f48a789a88f43169441c89930b9a130425e80fd25aa49f21dec6c7077a20fc2fec37d070e22bc2fe43bd8f42225c1de80ee940f07fc3d58a7493ef14f433b48ef8bb22c4a1dec3bd0ffd225e4578acc877b27ec64c86c71406311c565884d0bc61abc66e88af077a0df41c385fd8bfa2d3a1dec6c70cbe280c62388b313f630742f183bd112d23a63b5851b0c3e1542460ccbb19d21d8c86b85391b8522ce01c80370d51002632f89fd19d211e44fb8c8b1406311c65d81d10c4e19ec61588d511b2124c4ba80091d0a299445d4897915e2d3c03e91b48d5f197c4fd8c991406311c565887302fa29d435280370d5d1ffe4578b7c8f43003427047538a361542387c5d916111abe2b18d1a8c4f0fc480e402f8d8e12346be802e83f70aac63d41ab835607ea2e5c4b10b8b03942e841fb915e2e12004c00903f612dc354447989321d8c33b43bd84020d840bd8d1a835726d442a81ab001a1c6c36385e30f3e189c1de8a37157a11e443a8a211ada35642e28b2f114a2c722e2c85510ea287c4ea8cbb144236d482f8ffb1a66355462d8539054605542ae8e651f3d11e6451862f157a28dc3cf8b2f084a20fc1b9849b1396287c6ab8d59146a0d542588993163110964fe8a0313f633a465d8c4719323fec6998dcd1aaa35645658a35054614e40aa8c18877b21546ec84d1077a0df41c38425114a2d3c5808a071b8e07dc793442586fa0dcc3cf84250c5e11e456285c515e110963cf885510ea371c51082311b6a35b47fd91bb084a2e2a23cc37d06e61e7c42a8dd909a2178c2e5870f1396287c6ac8a350d5e26f44e18c5708f11c3e1b9837d0b96178c6748cbb19161c3c2128b608e1f34cc4fb8dcd1aaa14e42dc8155135511e62b18479059631447518477096e14344ae897488f3158c01c817d010223944b18977086211e425b88ef08ee0f1c39846af9aae08c47fd84252375172e317879f17162d3c2e2c49b1072171224dcce9197627546e688bd18b6184440a8d0a877b228c41f89fb1932280c6238d5913fa1e7c64981ff10aa37241de849a88f3158c23c84b6877b28d40be84210ac633a46458cbb03f608040ff81f70f3e21543a883bd0b962b14578838906d6204c45e45cb82fa158c4ea81fb040207fc01b894501023b344b1895308620c8c1e38e7308ee31421dec037064e178c1de8acd18150ef64ea8cbb006e215476689530b960ef46aa8b8a8b97257449385ca893720fc4fe8cbb19d21e7c42a8bad15aa34cc6e685390935189e0068b2503561b1c2f18ba30c4e0e1c58486af221a355a357c9d1188e253c5018e6c8c4f2a7456e879f10aa376441f8dc9140627ec6238c991ab246449a48a348c4b001c25b41ab914606aa0d3c18102b2069a2e5c8e9000e143439487310ea60b220d5c8af0355126e41f89fb1932280c6238dc90d4a325c4a2847312da126a2e2c9cb13fa287c6ab883f146a07dc1b98dbe8b1f07447fd41ab801a1b1c9338b851706178c8fc81ab1406311c44b84210e36165441c858f1aae35640fb84b106d60dc41dc811309ed163e3fb802e8357499c4fd8c991406311c4fe89d5197633a444b8dd91702163c6e78b85170646ec8e98acb1ff621cc3a78d571ab237346aa84730a720a8c0d58c5b0e56158c46082788b5f459458285db171d10961c48b2f070e2654589440f979a355c5ea4311a29e0db2015c5d516f5003601588a7001a2e32022c5af0b95003601592430d0600ac212876f10421a6c0e2804513ba003436385c50e1a07a40ee81e704be42bc312851b1e32103c7a8851b00e205741f1862508aa0c442d68cc88b8b1a0c01584250ede208434d8045001a229c2e245cb83d6189478c45c58ede172c9ad85af856e1dbc0f184130a3642ba212c5af1a5610922d7c5af001a1c347a884248b5f0114006802b114e4d6a212c02b24860114006802b0d061b1c21285af03d2189c2e28cc48c4f07a4410869a8b97) (ReplayFast.packedGroup 6 0x29bc57a92310e2a1c5c2f185a506462d2c68881d316f22e3424d880923f217f495a8b4b07520694026807d0242047c5b191fd018e0394984835d04720a342108e42893732ec433886507e20ca429c8f2513550c8e00680090e2a18e40bd8be717922f4c5f08ce919ae071432f802f0d8e367c65d8759156a29bc57a8717064e39941ce8baf08f21abc1918aa70936347421c8437206e455a191ccbb10ce2194151861b1f3a0c8c46a46af873a169431c81a5009a047c07a842523f22a9c2fe8a25145e40dc9be442590ce21941f18611068e19742758f6482f705ec00680090e2e1c549188e65178e21345df8bc30f2a1b1c21288751b9228844a68ce50d5e2cfc946838522251abe363922b09cf1c3c5d144258c722f1c4268bbf17861e5454e8add14ae08b436385e3084a2cfc2738b09070a20fc4fe8a0313f632ec6768daf188e32647718c9708421f645ab8313119a1abc5d147d9932612f41c8883915262b7c98346af8f2a325c0be8385062638e480a8d771a36075c80589130ebe396a273cb3f109a2a7456e85e307520694026807d0242047c5ab928d018e03d4189883f047227ec1f18c99183a325c80a8f470842346c237855305fa4112212c6c717461094510894d19ca39b43874425873a18e45df8bc30f2a2f1c64b8421084a126c980899310722a4c26084bd15be255224dc39d0c7216941fb8e4107b617947258344884b325c0be8421073a2a7456e85e3034a013403e811f16ae4c0407a901507ee0f6c68d849b0aa641120bdc00d00121c5c73284250e2a48c45e88bcd0eb205ec363863909ce2d0435787d9107d1abe5e8884d179a27f44fd8cbb1932219468888751ef621e43088b6f0f1e402421086ae89cf18e45e8884d179a1b1c1ce8ba50bb22c2c0d284e71b0e21d429ac611144619746d7857f0fc105ee5e88bcd0eb21b1c0bd883f06e614d45a087d9870a0de4585807d16b114d63178bd1109a2f343638ba50bb22c2c0d2804d00fa047c5ac80f509ce14d450f8a23197636bc43287e10c22155e2bf865c8a6b2a8457085e3202a325c2c2842102fa2dbc68d83f70aa6305424d902c89cf01340d2811f01ea1e3c23181a5009a048408f80db01be139c2d2930903b63abc82389df0c1240b497e8fa282f72f444268bcd0eb2296c5508ae10d8e178c4fe8a0313f632ec6d78c99183a219445b900b0c220f8c29a84630f3a21cc3ec8d1b168248640bd8d111a96146c5b7855716b114d60aa884d0fc61f8464b829f1faa14d46dc47d9873a2f445e6875913fa32ec45b83e3109a219430886c7140636bc80585a50c5e2a8457085e308c61e748e08d1b0c1205b48168ba509361764585449b85fa0694026812108de10dc91d44259cca002400692310e2a1c5c36384250fb228dc41f849b1a933524589449b8c720dcc5ef87950cbe1b1c24d4a3797be1e5432f89fd140627ec6748c47193200bc67f887510f607dc8e292110842169431c85fd0c964c1c1468e3b14ca4bd4031910a8fb318bc004842517be1e5432f8e65001a48c438a87170d8e386c51b883f0bb20dcc589849b834a013403e8121023e2d8405d80f506f22d2424d8a21144636d46b68daf005e27d467f84b103ee1f6224dc5a50b0a126c5bb84c1097a010472090451493083c8b74a37801210945ef8e65001a48c438b8a0313f6311c64c8c1d13ea33fc2588563146e2d243178af11562178c0b8899301ca2d846a58207268d28de258862f17be1e5424d47d9873a0694026812109ee037c2bf85910fd201c41758d9689370e742d28f6513262d842c28b771c823472212c84d00ce197c7328009001a48c438a87170d8e386c21287d9107e17641b985a50c722c3c0d2804d00fa048408f8b5d01ca03d41bc8b45149228dc43a89bd1442287c017849a9493037c31c80f501ca01f43c7846309ce4c2477881db129a3abc51092fe8fb3213432f89fd13f633a464c802f10ea2b1c43c878f084216943ec85fd07221abc97f47d98f1e169431c85fd0d5e4bfc4c9883915262b7c02046af9c1e192c98344258012386c42680670cbe399400692310e2a1c5c363862f084a20fc2ec83730b4a2c3c0d2804d00fa34240908b5d01ca03d41bc8b450d5e28dc4de802f0fb2288450f849b929a35b424d8a750d4a2f541a984b10bfa241427b93091de216c42c581db1bfe4bda3eccb5d0c5e2aa457485e3192e117c210817d085a0fdc2378d1b06020bf42a98fa30fb2292251bcc9918e6325c1aa8a748d5f019c70d86c70bb22c3c41f8373009a0694090807d16ba0de45a280df0c5e342407a80e51552298c574884d0cbe178c3c784630f521eac68d817709ce4c2477881a903b6252c7578cbb127623045b98c8b1be60c6c1f68d4f12a5139e2d285fd0a46476c27391a50e8910960048e1b00ce2aa45318ae90cbe399400692310e2a1c5c36385e313fa280c4fd842519d2311c64c8c1d17aa00bc56586af0f5221cc51b8827168a346c0bd8d4b145a2d726a5c3791a951abe4fd8c990d5e325a51bc0670f1e1ea4439862f15522ba42f185a50bfa346c0b6817b1d2e3bc4587837f146e2d72778c39d034a01344ca8d0902422d74078930903b63abc5b991f520e2277c0fb93229d5f3194290937c9d2f05ec74b8ea38bb22c3a74bc39d034a01344ca8d0902422d749848e4906c2)))) (q (q (ReplayFast.packedGroup 6 0x1a1476f87730c4604c477890090c16205c2d68737188246fc0444257801213bc51b89cd0e3a341434186c70e2a205c41982570e8e1a1476f86230c1248ec0ae90e7069a20fc44e8e1884af1a6c39d873d1a02146c29182ab1b8e095a38ac00909de28dc4e6871d1a0a1a0c363888b113a347438a8cef0e8e1a1431190091d3620642d68fb50c161cdc9bd4e9ba4ce38664fe8cbb145a2d92682c7c50a42264c7d18e18939b002474d8a690f8e13bc34089cd102a204c3868d05102a204c27980a12666183a534c00909de1a044e688151026222c904800911162274534902a939b1f144e64ef19f4642843034e9b801213bc3418e9b0e1a3e8c8048ef1099e13ca778c5a523813abe2bc90c29d4719a424e40fb8bfa1734822818701f603fc01e860f04521ce40e14e9b83ce3a7a732c4c109e5371e96a92ef011535463338d509327148450047159dbe3472277c009113a2e2c004889d1b8e28dc5c18993247246bc41886c7001228dc38b8715113a3a6c41f83731bb22e0c732888b0f1e1f4416d82e509e61b1c25884ef0d4a09944e581c519d22e1c66b8b809ccb002444e86c7107e0dcc00485a514d213cc2e68ea319de13bc27582d9089e399413291ff03ca3e8a74dcdd9170627f465d8df125323a262808e889327002444e8dc70d8e264c3e3887d1d363a8e2d285cd208a03fc07a92149d371e3c5018c470d8e13cc2588d031701264e004883113253a5e61882ad0839264e004889d1b8e264c4454e6d830a063408f4e4b86362d3a4c9ca370e2a1c5c00486c70b4a476c2fe8a690b9a13cc677904509de13ac16c844f1cca1844725883f242a0dcc8ff899303b60992725c9fd1976392c729ce5317013996304865d208e06844c24e5390ca1d645c34e4b90a62d924aac95505e1390e8bc85cc9c830e740ed83449c57146c8d14e27860211ba6e3c009146e371c38a4e198b1602448ea91f11ac537c64ea8b850e521e445c34dc78b4a36e6418908e9b3f214c8ba4d8b889a17940444d4f8a86183a6a5cb69100238a45a9420d90a6083268ed2091a031cf47d9869a989f20c47134c2587062952601c83115e73a6c3034a879066447a534c649031a367251bc899001128be2258e0f011528b694a8a688c9b148c3264a0b90260d224efc5ab14152776078803c932719244c0d27d01e217320bdcc471b5e1e6453a82c30fc5003614281d9184a26e2004c17b114e2e340bd800d0012229c5c04955930224d23ecc813102a1732004c009248605ea24dc049084b264449b82f085670acc5854009801205ec45391b6884717645d342f78c723d92159c5d91749097e32b84f683b30a147fe400982f6229c00440a585ba0704115402f827e0232004cb89170600240528b87005e1d245c240a59712076417b800d00121c540ec80a50fb21c5c026842502f61b1c0a0849b21de2e0c3ca825f082e06840b2812106e60e5c211425f84be1e5415982b7140627ec6238c9919fe07dc132839726a907660048b86814b1f640bd800d00121c5438b8b87014a076417bc747170600be00680090e2a1c5c02684250d8e00bc12fc83f00fa47fa017c7950d8e27f45018ce91b5e311c3f0857f0d8e197c3ca802f15e507660ec81a100da0134363814110de20544ee91c12596097c17b8373072e20fc4fd8c9917061e549aa42f7823e048482280d926120a2494f425f80da371c86f90451806116a0ecc775028221bc40a89dd2382362c28d807125960bdc15e827f2055029600680090e2e05ec21287d9170e1c5402686c7038a0294128825f03b201b403581f3003a12b44aa87471706197c3ca8c6f137a33a463989e50d4a38643f04955834204840ad886f0c7241d20ecc1c50eea21bc6128813102a362c7c890c70a361e3c3ea80711c8a482414981d906d6022c8ff8ddb015220fc4fe8a0313f633a46768daf188e326498a8f711be22a245b78b3516d22d3432f8c6f21ba19ec2498e3911750bde3bb809505ee431c3a185750fa910960bd88a7084a2e223ecc62102f510960bd88a708491d4e06f8e2a8d5f0e8c06f81a11c29126e2c88752884b05ec00680090e2a1c5c36385a50c72188430492190836109432586af0fb248544c2849b140605c442a8c47096227d45e547d9904628b2357c5a50c7218843049219104617f428d841301de1ddc3ba87cf026a0d340ed927c8c973a8c5d444258b4a18e431086092432208c1d1807d084a2e1c24d885d08062bdc09b83470a8a0794038449b88c614045c28fcb08ae288c43b935508423fac57b8137189d10961d185a50c72188430492191046146c2098e530f9e2a1a1aec5fd137204fc32589df087210dc8ab41af851a070c0fb82110d4e2d8c8fe878f06b61084700417b82f6002400692310d8e0d7441f81af16960d0e91f8385064701f458a41af80120034918817b256a00240068715246205ec1ae86c7116220fc1b98be70e2e06940268baf0c72048408f80db0b4a0c8c07a89cb035e2a9c7208a251eca40dc25e937d008106be1b9899516c62f845e48be70eb22f4c32f8ab514de13443638343142636d46cf8cd70b62124c48281af06a60c7c3538d0111423cc21a1c04d034a048443284250c2207941a1865d0b2244521aec00d02f62f245e9865f13fa33a40178be700122f8466b86c71b3e27ec60e8cbb0eb2) (q (ReplayFast.packedGroup 6 0x8740e08ae321b14a4e360900f0d754a462ba85710d754a2635e85790d814a1e25290eea4f3225445688a924f134166828b94a21701bc30f910aa4f34bc440e927925e2206c5c5527fa46a2c4a93dc6670e5549e68c58b8ca4eb18fc9115103905a440a6c5cd8b0f79497e3ca8d72a4b7213443c8d29116d3cc65d68f3117392aee4268abaa4ab023c04982e1201e0f841ec8269026e1ef2929c7691b311ff661d828704fa1ff4045525196da2dbc5bc8b7300ce2dda923c74b274549160d1816aa4830a1476f8742a46f21342b0523596162c3c0338b08a317462c5c1522b8d320ae4349522596c646445ac522385f604f42f2938b01110bee047809105f511b61d7846ca43b2f843ac8bc8a0db2d045a58b4920da2cfa908c3a110953406036806b0f192a966808ba494bf297c5528ae5125d483e52b8a9d15ba24ba903c54f0f11435686a83d89aef0ddc6bb51d3905603dc1cd91d31e050bfe17f821504d9480e1008b1c9b7f36fc1ef520181fe41128fdc3af1f9d47d640f83a71f9d41368268bcd164e1bac5ca50558c1e4154304503f888a40fa8f9d2791ab147be5c18d531709479e15b81f4a3c70b9c3ea51dd8576107a8edc2bb1899248607b8920a3af153425751d5856e39128e9ccef06dd35ce6b988769e873d0c43451cf875a28228e4c31f1175471e06d80ed0189193e0b98015243a193a70dce1b174931363c68f5b189947163bd8e02a37f01b40358788a377078c7394ff780d607ac63449b99fee26e28d8c81f074e46aa1d2c70b074946ae7ee8fdf069207ac06f807086d31dbc1b481418d36050434a51a99d420a428d2c8cf11aa008c0e68248a34720b41cc846c9b1704dc1f04a2f889a193a0b9ca2f027e05ca327c13d2716023c32782fb1b153f363898fcc85f7148c17d4a2f8f8e0a2c51785230e89467e25884f4a32f21e443a84210f1e383a8c8d2e716c1386e70d8baea31f214c42c8be6a3174b845c04e5990b20c6c72c51858e1a43328bfc1e91fb645d6137826b05ae08aa8b9c34703d646e28b7cb1d225a2d3a8b2cd29156526ce0098017002a26ca8acc791174d454e18081e7205d452e2528070a287159c2ac87e6a27b1d740e98c6e9fa33d747e84883906a220a89bc5a71b65432620590c8a25b1b4c92350cf8b36433a7a8c7d71ea1357e41b8d5e9fdb10047f64df99f8237e21aed14b06b93f464298fd094f704fc53d4dd79bae4a62869c83521a5364642c8d909c330e2470c417b8d9205ea4d0c09d134144960c39236a23f20c48cf5115907244da617c16722592b2e39b8c2e940f1b2c5654003864e000a101c66b04051b363668a06a227064493f51118d6e450a886c01d22fd43ce333919098b3213c62c50e7906644f286ec833224926561c68994a19f214488850c18c9243026bfc3151afd3b161108ec4945f1f1c5174d978602365a7a8c69d1ea13e6641b8f988bfb16ac2fe50c5862a475a861c85323dd29464188a50a16720e48675099905e426284ec839213931fe41a8c7e9d8308847604cb9871232e2854c83922a52fe641b8bf8a147190c8c7508f8126428a7cfc52d1f3d3ede4389210911322248ac448389063eda031c2bb00c540be1d4902ea0ef1dbc83b42038f32080c35350858f2e302a83bc8210d291e8e3d1820723d9326e3b48c9aa0eb02b48ec500da01a1a5268fc86b1a3e104a832c5450f0d417e40e8818a09b413436c86d1165541365cc86d3163d40d60f493209fb7078c7ed501d8f3e291450f8a30874b0e9486649ed924627b280cc1e318cd40369378ffda60a3ecc3a14ecb838a3b2a7f7c68111153f9e1d78a088cb7196c27f84fd0902286a70dce1b17453f3e415884a817b02f40ad80e09f9b0ebc4254fb996f6140e2eb8b0081f703ec44f850301f63ed64568b8295e716945794fa7a6722f827c1cbdf0f2a2f9a7c0cbc30f2a2f227b0c09125e53d6e2a7878c9eaf4c045e44f5188c61e445ed4f4b802a4952798c5d716253c964568b649e2715ac785c53f0b2d34764568b8c98ef31dc66781f7084249e4465450381f6140c3848d1c9df30e9c06f81a1232d3bc69848a1c9b8f125c5cf45038a064a1407d45039b8e140c07d4dc781f622546e34ebba18a21926e3c0fb1b8e3aea74dce9b16f13aee4568b8700ce2e32757c14500e13a6e96e8b729c5706f401f4e19a29e3a026e3c8a901f522f66748cbb1179358e9638b689a3b20ac68cc5a519d63d2c2e44d05972e1e7c5cf4d01974e1e7c5d74c41812201b430f85131ac5300e1ba8b4694d33a946754a3783ce0af24fbcd6d0d5503ee004889d01f62e2243ece2b14fd1a265be8b371aee2c02342c1e925411a06048925081f703ec44880088a7300f42e644ef8a7227da07dc0090e2a13bc51b868101f648e400486c70d0a20944e6889d24ce27f465d93108d0313bc386936f0d8e002451b80fb09de1c3434288150d021a24412923910fa3abc3e8889d05c20b6c20c82bd1f46300a4e6c89d16c921f640a881311162274210907d16ca21f44fe883f0b5e3b748ff487d862a32ec49d925f1d763462342c009106225ca12bc2571b051a0e048808f0fa1095e25884f281f713bc3418a370012273438e8d0504ae204c40a868914d21f1c07d42578012095c43e897284af002427789cd0d0a095c38ac89d17151a16341808f1a02) (ReplayFast.packedGroup 6 0x9b413380f103b600ea575c8531062169431e80f5030e4854880860913fa184465d8d9b18122cdc4618b80945f20c467547fd913a18f42d28f1b1e21193e37a8e6882e705cc3278a2f002e41140098aea8c9324b413c44f393ca1faa12bd35f04ae13cc3fe88310b4a226431e8649260e412c418863d1cca3462324c7fd1062169444e863d0c924ccc82544f38ffa20c42d2889d04ae18f409e904b09e6130478849b7802e004c00a89b69baf2c741c38b0094731d7c51c4d8b913a22445c54257913a095c5c447fd9062169431e905484af224444e88990ffa2e2c6c58b87170a48e43a58b830cce1b3c6eb89cb04ad375e65d8df11d12375a6c5c8310b4a024c31e913724a91ff644e8b85113222745c3889d112213cc2588b8b1b161b3c6c189cb19761ff26c5c89d0c7a362c5c150c1902605023fec63d1b46394430883e30ff929468888a508c9302442d284cd0c92144c860504b80264aba4c9c521102e264c3a2904b00320a3a1e7c12d035a0f3a1e4cf5d07923f4253ac79914e94d960e08222a6b72f645ef86cf23d94d6681781bd04554d3e5ae837916894d3609683ce8d0b20943425321904607a468f9320a6970aac148534983d20e8c1a34a75840e29d29a3c21922d94d0e37386e9163d4c4610992889547055c5ee93111785055e551815716594b6e9698bdd17861b845cc52d3a5b64b4c5cd53419736125c5e250558c1e41542e4507fa0fe0d6a96dc6db25b545fe026917ea67f31a40f38070a65b1bfc7e452f3a5e62e543708bbe9c27384c5c0532b9b522e027f7c7011fdd4c9e97a8b950dce2f323fdc7fb05aa1cf2992c5a3107d4c761488d26a62720cc227931285ff0e5c02682fea62b2b047b58abca6231b8c5955303965e1d6459543b5876a11ba681cbc71a062f42825c0910a42412a87dc70d21f545c62279170a1034c0c8408afaa61f079c133530d8de648aa82ac571090e4152983c6830312222a449c3a9112528f60f1869a8ffb1ff451e530184f21cb2652cca5107d1cbe154846e8e5b1cb439752ff97b219845e34d39902634e297ecb43168a39445a451db9066476a97bd2f30daa1b5c3b48e69163d4bd636786d517310c0e18181e504dd07860f08694a5e71b2c36a8b9293071b3c4c150a9998a01c443782b70d2931e61d190cc93071b9c5ca46498c9220bc04984cd18f242a44c152f1978e2d247868b2ea4ab49542e6472d900a1cb296dc6e717254b4e36e8bc4a5972f7c36d8bc6849b0c04237824d0579171e0cc85c6a5571b843718b1ea4eb085c8b65271897e13d292acea50a4e415403690469fdf085c35f4c798f923fba4c1d04b13064b8463c51db889e222a8d4c6df1fe93f263e18fc8982320a4608439984320e648188c12a1b34a4424392929bc7378c50e50998f861d12714cb731c522d72508c3a71421362e22590989b1322543014d3b9a760052651c84d1b1221d2301c8ad1152180a61dc5770af61aea301c89f0c0529fe3c98c628c07169493a81d90c5e49e44148c5f14fe317440e8c3b0d8e1bfc37e8603027a06449c58ca28c0749e441481d924ea317c53f8c5d103a30ec37e86ff0d8e18bc00a8603194530ee61d808f027a06449c587d321b130ee963801527260a1c3018d8b187529fe93c8a7f0de249d40ec91a924aa180e79b87c305161d1430191db1b7d495631f902aa353076493c8a7f0dfa1bc437f86c718be18bc651cb8116fa2e3492a8ca2a1ab1d645c04d0fa3520f8253fd27924ea0764414863f25264b1c86a8d0f20be29fa687c7c305161d1468785230081435631f92df00264ada53fd279105249d40ec863f258e4a4c62f9271213e343c0208481097e121c94c8a7f03e21e0c8d791f903b218bc86a8b8b10ca48cc30883e30c1a0af409b80710cae154294cc2db05ae1af286aca13141a36d464c8ca3175e2f845ed8bc91a8a2e7a84fc2dd05c21af253fc1d924f218fc414927524e24b1c9498c5f042e427c1708d0f008212fc17090d514fd49d631d81d8a4ab4b6c24b8b7a83b316940ec4eb3961e34362eb8b9883b349e427881d88cfb36d433e832d1209076645481d88edb0a143b6873c83b316940ec4c3b837a06fc35e92bd07b121067588b8c83b330ec0ec92791082007482a813d002a0a1c62f889f10524b1c1ec88ad003a235c29386070c1e188c09e92aa9877076493c882925a621040ec927910524b2c94f8c3b22d529fe16d925504ce0ebc02845e597321e4c5cb44a99d662f2217dc81d1ce1076625485a503b20a3444f92791052439403582fb08424b1c21c813d0c1234341ef42fba4464a6415c939283b31694420889f24f220a4965910b21ca0bec93a843903b10bee96385e525324adc3b98523002e1f0c53f41d9a4f220a444f92cb21ca01ac14282fb24ea0224889842103b2343630883e318621e3c5c58abb171930ee09f8d0d18754bbe35c880291af01b446b52e78a421f0463252e18aea15c46af52dd85020f7a6a7c4c9091534366a78d0ca5a716ac2d69390a59716ac2d692b6a58f4a4c6778a0f0d7929ee6df8a7aa57b0b9c3e943bf90aa1ca41df8a30a56f00fc02086c0a55f005c00a853889e3133427852ab8f7a4e4a950cb3f06262d5a94cc5e524463cdc00b801500824a6294fc6c10d760b943e95299a2c62a0a94acba9175e1e4c5d350d98d7a))) (q (q (ReplayFast.packedGroup 6 0x1c3463c49f3805e27cc39e873b215601bc85249f3805e1dc43b990a521561d124f5c6530ca200ea169c87505a621e2228c451007526de8ac8ba8811b024c22d408b892e2c0a044c08d0116022401d49b39c7e2e8a4cec6e30b1d26263ab83ef116d259630c87551b8521ee19c833502a20a9c1fa48499a2a1ea42b186aa8ffb216c772430f8bee14c443242c79be60a6413d40418b2a1c4427e401f803e282201dc30f0025007e424865709f9004e3fe8017002a004c01d90451dee0b1c00f8041102e49f42d2862f13e62b6c2ec8fbb21463eb442b8dc906e6047c0d2902a80833bdc4ce80150026005c163801f0ffa0104822927d1d263754317902d1062455c3ea8795002e0054009883f1b9227ec42c885710aa32644c48965136e447c43d499da056005400b8013008200ec82289b3133a4afc7e2837f1a123eea4d9c373002a005c009803b208a0e1c6638fba858f3bdc3fe8015002e004c020803b208a29744f985d5136605c493e86f90e0a1c448bd8adb0c5e428c81684ad08360b1c42b806d13d64afc7e28ecf06fa37224f5d045002e005475380131d9e372440b837306fa0dbc4f5517b8b2a13da767c78f0f3e37944db4a5d9dee005400b80131d9e29744d94ecf802a005c00980411d9d1ff600a80170026010401d86c722f640b48c68ef70daa1b3c3fe518da2f640b43638015002e004c020803b1152007c36889b309fa195c93e4ecf80763b3a8bdc0131d4e005400b80410d8e20d436047fd8ffa3b3c4d9514780d60a14863507b8ee641ea88fc4211c020a148a3911f00e1451e210806d0bc240aa888c4b10ba1399626285d085cb20d42629033003a121435d86c11e360b947bb40f1809a0e8c07a80f11cca010284ec56f09f9426e07a80f11a7600f282ac8350d75412e41a85c3031e4a4a81dcc3b2526063c7495039a24e11ba6bcc4c51af23ccc2b7929ea05f3b0c76b80f5228d2fe65fc84cb04321bd441a9289268e427495b8947213648027e9c39d21993e361c391b9162932fe65f883e937319344dc4f4b95b200bc57a4ea590a2001c05690cf04763a262af850e9cd321445b1802f16a9301e6e18c071d31378e50e80bb1bc537c61ef83d903121c9a6e3c42107b21a1e3438b649a6b184c69a4d97971633ee3098b7c983f4d54510894d20e22d9225ac201096a1e5c35549e99d4240ec1ed47f9909a370c43485310296438a3e6cb7316da27d45b7475b90aa215c5da40a38eb6028a0b0c0f702c1164e5b18bd304022b4a2c3c1eb00e1149e10c8c7e89f3074436f87591ccd12ce25984b5181911ce23984b68953169c715834688d720e440a8e7706de0db4322864119dd110e320912087331bfc1cc441189523d5a155d2910a4d093667d8bf9087e283a0f9c82100e233147014117809a0ea46e38307231a40bc7538199022e0ae415582b71cda093208bc04d01da0c1c1d4918d205e084c22184111b8e01c40f981171c5612fc25084f90fea1fe48c0881315d5045e1d480d9022d110e036806f0b2607cc252877d25de13e2085c3a9009a4d6413640ed9c3e229c085858701ea03c4076846b0e2600246f8814301ee0ea402684430f9a27a417e82e304ca365c0ed8071007a127c28c82f893d3411422e84c107ee0f7c142828d00e200f424f89e88f9b03d407b80f1075220542d3803d03b62924512845c8887110c82284c1207236b42d384611f1a00f22c3c10b08d603b438680f501e21c441d4804d0f06307c01e858703b648b4913841b1492411444e87cd1fa536b63288dac983f37c407b80ed08d61c4c004870d009a007425e85a7183e13dc24f910f00e207946cb92bb045537c61d480df033e385260fd22d091614fc2b58528821703d407883a9009a307c2c384bd09ee16440854d1997ba2f3c4658bd682170ea40858e15033e2fba085c3a901be042c6f84587807a076c5249045098213dc2c3856d221e40dc1a34c1f834a11ac386922701ea0ea40268e1501be37c424f930903b6292482286410a71002601780088a73164427b8a1b0cb911ae07a8d19183e11ac260904488d7307c23582fd205e076c07884bd0b82170c29c4d1981da0ea402680df021639949848d19097a13ea732c01d03b63f6c5138015098240ca68cd309093e443c03883011a3103b61d4804d0e02371c0769045098613f42b78cf081db1c041d4804d231203b40c681990112385425f80df09fa13ec2a38df1a21e389c0384dc7842e0bf4136424b84961b0268ccc4f04da11bc1b3822a989f024c04782fd04da33bc2374c1f8752013470a84fd09f6067c2a38befa21e45ec038446b875238541d4846b1415045e0768199022d03261c2831901910ca66748ffb0396369c65d86611b9a3554277832907e2254c46c85a113552bae379869294d3166c5de4a2f81e245ac7d543ab87562e324c9cb751afe2d1a31ecbaf1b8e2f2212bd341175500be44a802f26bd03ee0f58694805f095c07d8521005e18f404987c5132618f42d28a68805f14843e2863d18ca492c872860f18b600ba3fec0171e9503ee12b80fb0c7a05cc41985a5145e03fc82541738f8e476a07dc89d1132095c3fe8b87113a2d3c31e889d112205cc07d85a5145e3a9429180e517162d945c1831b0d9e2bac82287c7189e108467782d925662c745f78c1f17f52fbe1b98bef2202) (ReplayFast.packedGroup 6 0x3842d485a70112169441a87870d8e1c0412584650ba2110c317864500762a0c80787c305ce1e3c1b88e0b01811196130825d0176038441a85a70b5202243c386f90c96092c380804f0d8e16942df8465043e07040de86b30202382c22f809103060edc29c88a7095a149427b87450afe46bc746856d0bb24a522b6cb150f262c32232c0bb0b7e098412e80e1106a169c2d480890f0e1be4325824b0e02013c36385a5102a3eac43581010ada38641c4858b06d613dc25684650a7115b68a4878f009e15b42bf856f185a00ec95e83731f3115b627b856d116130b65c28e8d14371d245c0486b8f1e013c044825d0122023c07f8183031a061c3e98e0b0a724e2c256852509ee15fc43588a7107e27ec64c8f5704b23a343ac8d4890d7382c1db883f2006280c4fd8ffd1b5e32643a387e104b1092e12e8261106a02ec2d385a901121e1c380804f0df21b1c07086431cca092c7a48fab0f1e448c8b4889d0306382c29c8891095a46bc27b857f1ea63a3458740e1a6be0382125c21f0d6604040c6888a81c3038473285a517722eac2d485a70112205441a90b117ca092c37981e32042458478e86c11aba1a541db878f038204045af8747114e46745f18b750c26109c2b0424b8b52169c044883504961e1e81986c10426013a125cbc517ca038473280e50b4a2ee45d58b110b52169c04486f90e022f74596824b1f56357c0e081bd02022d7c8ce845f06f62dd41db8e49114e252c5f18cbb0eb2422a125c6f90e02013c5ee86c701c21e3c125924317c515b62568a1b0a9a14e443781832275092e5e28be50b4a42c45dc8bab0b4e1d64309908b1d76284c2bf8db509ee12342568a1b171219fc036925d038a3fa2070c5a90b4e02242d288350c5e1904322864300764a4c2e38a8321622f9436386f9178a1e3c3e18dff17ba2f5c0e287490cc2345a05dc25d106a09842e792ad0c5e063c31c86410c8602ec01d810115ce3c8436386f90f1e1f0c95e8f9906e60e245c480c1907e27ec64c80c10bb22e9c7ff8bae81832c5458388571b9102ee12e87870e02098441a92ad0b9e063c00d856d01c203f400c85c70c5e039405d8bc516222eac5dc8b5f165a0dec320803b01822f945ee8be30eb2184c8458d8714261e4c4a68bd71c923cdc5ba40c190463bc445383b6817709743c38701106a09842e780fd1c161b1c956818f0ada038406080190b8e18bc41f89fd13f632ec64c886b0176208c85b8c2d189636fc12591490e7930b601d82232741092e8d789fb193227f465d8d5b185a2ebc2dc824a817720d42e7804f255a063c00d80bb0032171c1a681ef00de12b412f486b906a4ab42e7818f0b8e0f8c0c788351032208c85b886b07ee3f7456d923317152b6e8a4873b1e6e145401d486b831e18bc43591491bc21cf47d592e9007521ae6ad923317cd1e1e1308783906a40ec956456d8df22b9a070c83504c2173c05d80fd00320974956818f0b8e15b40708ae70e02013c1db911f068a30fc7ee45c78de62b9a070c01904ba098407082b9223e171c38087870a9a152427a40e18ada20d413085cf0176006407085c70f06208c435834c81c302ec07e8019076e03846f18345104648a43c6456d803220d413085cf255a063c12e8adb009e2b9c379911f0ada30fe2a68c3e8adb02ec00d818f24d212b441184f70f0615b48a48f66a23f0ae40f74ae798764a4a56dc019073a229c2e387830e6b1bd486645c7906a09842e792ad031e45247d582171eed038603582b92196117c93980e088bf205457342638f7e2b6c7a44261898a09762d78b111756175c5cd425b940627ec6d78c990fc6096622f8be084a746345d8424f8a8a429488f424b90ca2f9a08acfc114ad00fe1ce825b01b600fc12580890426076c0e1834704a21cd440a86bd099a43e407a81990b9a047c0c882630229092e265803f84b6036c07688a70b8e3b7c8eb839d04961f0412782510d8a084c01f851f091620541a3424b84b6036c07688a70b8e3b7c8eb839d0496093c12886bb0d8a085c12c82531cda00ea128c813068d093e15c81db04a21e3404488170a8a122a125c25b01b603b445385c71dbe475c1ce87330f861cd401d824b1026205c245834703b60222125c0db073a092c1a388150916022410981c2849706641ce824b08de0974360824f1cd909761308e6c849709741254a0b88720f622bbc7c109931f0c01d425b834a0e7445385c717de15242a283451dbe432c7ad80ed23ae132412d812089930e741a28e41141611bc2648349102a464c8e387c104a215dc32e42518d76094436251c7a4aa426401d51938312471a264c39d08de39040448349102a122c264919324ab42ac16f9239887200ea8c9c745141e063408d45c780da01ac20580df23261e3208ac46f022a0992129c21704a6171c01d522d9cda33ba913c6bd25121f4a8edc5ad0b5602228c6c6db176d45ee3c98bdc985b27f44fd8ce91932356c6165159914e1e0a88fc7330d753ec60c4846e9c6b38d47d850a3975e184c5de47b78f721edc01d50459eee174a816c201195940ae5f18ca317c93f165d186db17513eee154830a9f5b2f345ae92cf16553bde00e806f0a9a42ba772c38d1e053b3e5c18ea78dae2c7271fc6450075010602680409bab06f41114cc78b364142078c4bd01e12b6e764874494bb)) (q (ReplayFast.packedGroup 6 0x4d5a70ccb7f0b362df20a4c8950291212e5808b1d06f62d3a1c7c1e32376383c91082288437078c0e1414984360e3c0a48a76843722b410d877107433f741d08ffe874b2e345c1879510ee287c65d8b8b16fe422c5be43a1851a078c71d9221158d086e415876f002a20743b48747074a086c0a4884a843742dc1b983a1071e1a1c5c68b8b1b0236f410d861316fd086e400821a9b7b46645d24d819d6e15826bfc6d3163917f625085fc990307dc7d54c5d9f923202549c83915262b7c0444af39f46386239bcf6f05da36022d6c7e10fce1b4c17840158ee63e8c76f85a5243218e400a86090a4604d609a8088876b463c5538b7684372da45d48baf1ac62d4c5d2918f0636497a00ac5ad18ba1dcc7d181d9005e3b7c3b8876f0ed21d1c2d292190c72470485087370c1200543e7815d02b222c410d8af3102642648aa83b503c6155c6bf43b5838649a46de87a7076945560ee92faa13322c48dc865d0afe165c6bf83a91c2935fe931926b1c6635fa579c5a50c72182401788c30b9a261457985c90cba15fc276912506e60ea4931926b1aff2a9c94e8fa721322de45a58bd307d235fc36785bb197d42666ed909916362dbc3ca90fca133014c5998b1725ae2d0210dc21b1072070c347897298bb1da43b98fa31dbe1dc462e85210b4a18e478d86090b2e47c262ec7731f4648622d6c81d213216b462e9278a1331dcc7d191550112402429192df24f220a4378909f213145568aa881d03b23b7c098927910521bc440c860524961f048849288a2ab16948aa524b807643e484c51558ee63e8c66441d98c72076253dd38b22aa31920eccedf026e29ec2b6802f0ede1da40ec877121e222c253dcedf026e1e1c3b992812496022403181670b5a29ea925d28124961484307815f027e01c42888088a4e312849384c8180761f0464045b39016201c43285b30ced098e5008262a2c345848c051d39c76345a235c0f708d5105620a83489b8320a41cd80f71b82281468b4dc1873639dc5fe91d3152637028e9cbfd099a39dc0c891d2a22b4b1c9448c3b22294ade8a6843f0d822b9c88ac367222945ae205846e9b8345ac2e18946993f13146ae8d171823304467846039152327c93c802f0c06227c3ad88ad073234748d78b8b1d621a1c6e08b64a55f22b47584c9f993e49e28eec02f1a39327e4148c9e9eeb132c35d441782ca0adc1a084168eb71d6c017889f23f13d9e5c28855171922365a1885516951d6e3ad888d1ba337449578bd88eb71d6c5ed885b177936f61718228875f22b41d78d9391522e1a603c0f50c8a174246bc03b01ea17420b0d2b71a2e20ac1cd816112422a7a1d7cc070d3a4adc3eb88d7075e2a7c0b08b4e875f169c68b881510564ba41d78921113e225491248d7913e301c59b85a5112a42dc40a85991a2e169c6c987d70d3a0c4c5c6879500a62c745b2820106ea3dd46b98b8508424e2c71d815d11ae1ef48ee8f4525c9364e9748895171a1f5c9714c07a56e20546038f671f69301e44f88ad166e2c7495b8a9f02c22d3c4548b8726662e0c438805306ea0c4c95b8a9f02c216942d485a71a2e20544158b7d16f62dfc5c58b650c26301c5c08e831b7a319c1f181c51b262902603c6eb092e301a6dec6f118ce38ac0df8df11b794cce44a8b8c82c316a41cd8160a5df02346ad4c078eb2301a974c70b22f94ade45692b6a59f014c5b752bf95f2175c58f527fa4fe2c5295dcb3707022c7295bcfb916f933ce32f8cf2a55f216c5dd52959a2e43e46ad47c78f8a1f1c01d527da3ee13346af50ed842631fa284c50921d949ce591859b1641358e6b18baea4ab2c6c18a8b16818b0314044524382be0f6a07ccb79062a2d2a01ec0f9007943fe87f8b7110be2ed2534ca69175d304637e84c5182215ec0604ec5906a3c9c07b82f51d89471638291c4a3f7214465d893d10d217d41f1812307b911a623488029507153c0318a82a38f184c59041b1962e38dc1b98e33070a22bc8e381b0855311bc8eb82a907b1475e18582d507b1471e22084351662014c58d408b81162c126c8c7931b2135be6b78d74a35b383c68b519390560e9c38586f101ee3c9c77281491fca07047368d7719dd406600e9018a31b1a4c88fc4a300e10c261848802a163037c1c6834881bb037404440fb8f0203ea272c4e52359412e1d38f348b0f161c1a34fff90563e1e68b88c29ecf1bfc8fd4f4984e21d02778c28d0d2635dc2418fe09ceb05749c547b3803a006471586b30d291ec63d887b3007538668508f229bc7345c71e4de19f0e21920d5c6c90f2e06ac3f0408d81220232248c8a1092230aa6e0c8771a5228b26bbc73d0aea1d0a4ecc7c113b1356e2d385a51a931cf43a285450a49345e2d485a7011132a61c88cfc945311145144c4b8122024c22c4c3f97322e745c98067172930b66da8997120a31c4196c32d0b792b1e1ef83d90312116a225c44d089600ea541c3db1102057c0384a61862635da4f4d1f9158d21ae4e089e88fdf1a6434a854d1fb11e1e2d58ca88adb0a341ef45398f5610a443b44ad8cd239d2232c64514c1098610e8dff0d790386265878281833a4c82592ac8177098441a825d017620542d385a90112038406086f303c640848b08f1d0d2a0dcc027878f0e8e13f42bf87ef0c963a34125c6e91b810306130825d0176) (ReplayFast.packedGroup 6 0xd3c7928b7506f20dfc0f68b3501da2bfa79cc21920260e448184ed7898a169431c92ac9a9b07146a64ecb88d62d32351c80d0d460d7a2dbc1cb0b6e08ba740ce811d95217642e90fe9d972ddc1da802f151d3a06717889116f138be42c8fb7114e2d920e7c6dd0eba073c75c49db97f6010c5b7491b9a2e3c9c73b82151eed0b964158ce3009e1bf426282e509f5106e0f3862880872da42ec8aff1cea106c78d8e650086345c07b8b71123642b42c590ed163607b44ed8b730f6e3b5a4edca6d13fa2d9465d8d310c22229c6d18b769237131441a8df5043a37fc69f87b918fe07143798b7303da2db43a486611ac1106e5b485d915fe39d426288350c5e18e4320864300762de4717841b1d86345c5738df5043a1b1c380878f05ce0dc40f68dc8883718e43218b791c5e131441a8b690bb22bfc73a85c716da190401d862f0b7e246c5b8841b205e2dca48dc0f7169a246c3c787b916e61b6c6e4837903da2d940768b34923703dc2628fef163607b4371902f272e2dca20dcb690bb22bfc73a84c5106a290c5648a89008618bc31c86410c862b9c01d8b790d8e1c0415f87c31bea38bc7908fab252a2d340f681f70b9e372441f80e513ba1e6c4fe89fb08e2326460e887906be10bc4ed88e4808739d426288351e36414c7328d1701ca03dc8a48df5169a3c7482a8fab22124a54363870103ee37540e0841b1aee14542b58b1b03da13dc02181131fb2376c827891a9ceb191407a8e649c6322bc5b94e2d8fc61f9c3738048925f2304503892e8b8718bc2e192a710e9093637a824d20252176017885c90f70c6406783388b6f201c405880f0b6d055e5bb8823166a0c4c40d8b75070608b44108157209e2db45b48a4315922a245368e2d13fa280c6748ced199a3d8c19c8a6102a2033c43d8c1b1d323ae43328efb18460a7c8d2487b96ee208c59a8b69045a2084827881b16ea0e0c1898a6d13fa33b45b68ce91ec6290c564887a9c5b2084411904f1bd62cd2248ced30cf219dc0e584909c5705dc0be92649c4734446e3cf8b0419360624e85bc9aff07ac25291b89ad735442f38864983f0d3c60f435d805e0d720d5c65f035527a643889e8937300bc4dc400d805e0032673cd1720892fb641d83e694eb062c9834963805e4dca131c7bf04c5223e00e917c8a73216429c47fb85b61fea3fbc5a71c591b2697b92f48b531b2489e40e18b4e038209fc6c914e904ce3df873a811304cc04441398272022207ec0fd0111036606c808881b7036c04440e3827e0222061c0c3011102fe05f8088815302a4044401b8036038a0a1c01b0285006600c81428203006408044a9a38e2c8a211cd9716fd05860b088391dca03dc793844f1c4617320b0c839102a16a468b85a708460dbc1b693131c56110422491f71c4605842548fdb224222543fb90f5111e48a20b0cd171072108c1b7836d23ee05842d485a71c56345c40a88990886258a4fbcedf1aed1fde63384a721ea1fdc34d4963a1ea319a211cd170b5200bc07f842308923fe40e090d11b1d108e4b18d1701ee40840b08423241920b62ec8b68884703fc2d4802f01ee16fc68b85a70b3220e44fb888b15be3a0489191330f8a43fc6738bed005e43fc6738315070a20b4269842313fa2edc3fe8bd488470e1418a8f930845339e57d8b0b15f22c3c5868315188a3e4a4fbc441236d258e68b80f720424d7c0b0c83914120582416c2b3179d194e41885d10b9e194c32892948e1720947ef44d397f620fc36b8b2a874b1dbc1d28b8a8757162c26084f4874b1dbc5d68769072a2f8c5ef8bd10d9e005476f81a3113a42dc5f38f8309a621dc2ec85d514422c4c5ce8ce5074a0eac41f44d38ede2eb447787690ede3e0c5d68bdf0d9e4d143b78be70842005485b8edf03461da45ef8747074a493c1d58dc91d1a18bc2bf8a830cb90eae5b0837d06f22cbc52e8b48874b20e46b580f7132a445c0269262872b02ac38580151dbe1dbc3b48747112a22b485b8e3123460eac1d28d1717160e541468dc709a50e5685b8394874b20ac82f43958d0e134a0accb3d00a62daa0a4c87526a649b2055c0ab0ede22540a487731dbe1dc43b483a524c62e2c1ca84350bf643c40ac91d708dd0e960a49059074a02ac41688950ed2258c4fb8fb519ce28241ca8b8699cf207400a876f0e8e339c79c83951afe3602738cecb0b793606812804f1b01339e2cc8ce69b031e543849025216e3ce41ca8b0116fe034c309908b1d76284c2bf8997203613fa4fbc0ab12c62df41ca8c6a92c702ac0a4881d02c2339a2b0c67100a6158443a817d0862258c0408039263d0e9644a8d1c815722b43b78015112a05243b48747074a41345c380ab171a2e2c85b84d39d6e2dfc6cb8560815742dc0558b8b171a2e0c5bf879516fa2c745a78b7b1b2e422c1008ebb1426134c4fb43a58ed222543b78149002a1d1c6c0848d170e0e94055cb8b166e42dc5c68b830f2a2dfc5be8a8d148e2c745a78e191b2e422c369842d062608041ba8d8720a23aec509866b0cd224544cb894d114216f40558ad2874b1da43b78895170e005485b8747074936063b48b870ed21dbc0a488951dbe1d1c00a8d81103a1c247388699037e3ffc6e3c4211cea371a7ffc7470ede005485b83a49b033e9c5c68b8b26c21a1c85b929d10ce36048cc8a0d0f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af2679c21320f232da66bc81f2421333e5db8793176921064568895108109667a88bd284a300bc3cb8be9107e27ec64c89fd197633a492883b518123d743ac82590c2204544338d11244a0f8c1f6906d04a22f4c5c1879b1ede118c6678a391749333e1c4802f17a62a845708e7b1cbe05b443c862f2012169441c91c10c12276c188803b1e3e4cd2128c611005e019c66b865f1ea22ad457a8b8d038a13bc1c48c2b068e09441a28799102a4b140b691c10a4600ec4ed83111e3e4c223cbcf8317a1096641f89fb183a0c6c39f834f193227f465d8ce9005e178c6048f5d0eb204544338d1107da09645708aa117a63d343cd8f471a35096618d806719ae1e5c32f8ab515ea13bc61588d9232a244483f413f97d220fc4fd8c9924a248941da8f5704b220fc5018daf1ee227ec64c8c4713fa32ec674858514de2f9c5e98c091eba1d6432f813f09de1f8c4338d7522a130f637886928ae730f46df86090c1a15cc01d4c3d827a30f263bc0932705317e42a87931f95035e06b800520e9301e28785f294ff215c3cd86311b9127de40f8a109333427c83588028ebb1d7460d441d898a1072236c06f0efe409a20ecf1b106a1bcc81d43a7906a3b0c07a85c72559087610e84cd00750e5688886aa871f2f7c53f8bd884630ebc8fa86c71056227c1d388ad029e2254118867308da412c77c8a9f24f20e3c6038b8d171625cc1ca8c5f133210740f181eb0d1627740388519091612c475a9355144235b45c186ab24062d3a20ec14f115a0ebc415889f046211b48258ef924f22a7c1c78895180e1a1c5c68b8b12e60e5420e83a7068d10761f1841d03d63a7c156926f0e821e3c4fb4c5f8b4e345c0f1834724523d12603c3a701ee333c7938c4b24590e3e8259279105611b48fa86c7113e0e9c0a78895071e03dc66784471e4e464c7f28421003207041ef83e3180e2f9c5e88c7717b1301e5c6846313ef108c55d438fa4f20e3c4b98b8a871f20ac82f8d1703c60a341c78dff13ee1f524b9c4230e332e0c5c2936d22dd08c61d791f50d8e227c45688950462362438c89731716317c5d7863d1a6a2ef24b9cdc123ea22544b987c30f821ac4603803a98bf0ebc8fa889f04621b1c1d388ad029e2e045be8d8908461d646c48dc3142636d44cb8b7b1c32125c75c8d4d0b7925ce62f8d17051a4bbc7074719846236241d791f50d8e227c456814f112a386c97290b717ce2f245e9863d177a197c3098ff484630ebc8fa86c71056227c1d3814f112a3c941da82310e3249e470d891b244a0c6c4b98be717922e7c5e98bbd0eb233ca4b9c231113e22b4972491b9242246a118c8ad112a2e341d791f50dfe2a7c6e088951056227c1da8f250d8e0e9c456814f17022dec58e8b4f17162df43ac849712e636d44cb894d046219dc724880b1ad125ce5c58a1310ca25cc211423196fa125c6da8997129a3ae433b8231101641c46b4c0e519d604742118d68875f20ac1d78818933326642e64fdf8c2e23623ccc79921093f665aa861316a53ede1f183e907b23c926e3c0c310312a6e17392b8945b2cfc5a28759153628b44568a9b168e2d1459f875910e241b459d908b167a3b5c84b4a9b9426339459f8b45162e1b7c82c8b47107e47449338373188a03dc6e58a9f0886276c7814a279b8e366a078ca9b2711004e25e84c1009a03c408e811f01b6066c0ed8a2700253ed641c86451fe10d661ac89529f4b1d5c6a98a351832356246ec61711b93b2e41b91769c7f190471f4e939abe20dc7ba80fd1d253a6e07e85ce9d2720dc35f822119cd16362c684fc953722bc54d4e31906a2ffc2e74d15906a2ffc74985c901ea2b9a5ffc83517fe345a646c4cb099a20d484d49db887a10fc01d49cd9072453c772493f927e061c00c493fa66a061c0a148b991aa028c0e9867e8f5334543d4893e8f9b40c41b540439e4a2dd4021827682df05bc04d45658dea0022120c37906263d1a0abc7a919190196189837907e222e465f404380ca2dbc792804316e901964ed86c71e4a2dd4032883f06e63ddc5b485d91d962bfa032cf251d022dd40328b3516d2055c5a68b650bb2265457f41579e4a276c34e800916d627f47408065166a208c5bb882516da32ec5b4861310ca41243888b1b1b9a2dc43a386c70cbe166c5018c47127a2dd47bb82011aea32b43c784b10e76140482e85f280cb019458d856513f632645018c4713b61c445b9870d0d3a1f343ca84b120ba21d2032cfb513b61b1c7928b75070620fc4fd8c1d1932280c6238daf13fa32ec193869d00122d346ed8201186a2b4c0bc824116e6055c5478b6900ca15964e68b7884833c945ba83830d8e20fc4fd8c1d169a0c9c6ed8c3504022b4c0bc8a03188e33344fe8ced19d208b454487d70e0a2db4827865f21b6324c6568fa5048215944d049db96ca3edc7bb834f1d023e2c5b789cd16f23c945ba8e9b104a20845b48b351bb62ddc4ed8cbb1c6220fc50189fb1b5e311c64c8c1d1e8e22bc032c627069e2dbc5218ac915122dcc9988795202a3b8c51c88771856019448a88490fd208047274e319e4a2dd43678e3093b73ddc7928b7513fa276c7184e9b9fb23e2c74d8b6e9fb3229c5bb4fb79f6a2d3274dc9cd115e3a6a7dacb651f6a20b657f8f25105a2dd27dac39308d53dde7bb8b649f17131440a87829eef) (q (ReplayFast.packedGroup 6 0x75c7a880b711e5304e06b8027197634443ac885307d221a429e8ee31ca223fc49d8ced062a189c1e48e5b11f624944898f5108520cdc1c181d7000a23ce0d692d8885332ec429862707d221a4688893b062a16d40678953025a05d46c940d79976214c1f48fe710d2344429e8ee31ca223fc49d8ced062a0c9c6e9833b06e60e0c1c2802502a606c445f8e5b11b22404479892d01ae16d406789531b26108414d8ab523fa304c7cd8bd2853710a4215829b2699364e10690c31b260a6a6d8ccbb10a60fa463a8fe70fae21a4688853d1dc6394447f893b19da0c542f18a410c2e36c45d78a4f152a22fc72d88d911e624b40018e7f1ba60cec1c280d69cff32ec42983e910d2185c688853d11fe24ec18a8e7f1e953f9e65d885307d22184017889d084621a27d9c1b904193e965db8a4117513d4642983e9062a0f3486282cb03713d2e03c89529d072ea43ac8ba2981b2ab45338c0c9cff17b42d081ad218901e6152914500f1364e03d812c98eb22b47a58cbb18ea4bac6c94c75a4f220a434e8ced19760fa41dd8b811d0620744548b871a2239443a38b85187a1a540e28ffd1ba649bc1b98a0894ab0fa418a833718ea0c9c52a8e7f23793d2e16680cb19760fa452048ff91fe2b527a2c8a915d93cce4568aec94e71d64515c8af15d123fe65d8d9b11fe24ae0838aec91ff184c56c8ced07d20c542ec8ab911fe16d451548ff92560c541f486130bb22ae456c8ced11fe033c515c33706f201f456248ff90a60c544a98cbb1a2201d40398055127628ac47f8929025a0a6c8624a2b90a60c544a98abd14e628ac02b8ced07d2244403c8dd306f22b345628f33117619ac11786749e67198c334867595ba093457040798cea01e2495ccbb0c263d2c688883b00ea01cc02a893b19da214c1f4831507060f9c19b820d2186033c2da812d12a62404495829a9df3185c65f4eed80de01ac3164dc19a2e3b1a298cc2b0a6214ec7a085bc986f3c9c7768f0293ef17544ca8b9e86bb0d241a2882503dd06be0178bd317c20c8c5e4865f23ba2f9436580090c223e8c3108be7175e1d642ec85d5162a2e7c03e8b6313ee2d2c8fe923f062630246b08c37140627ec55391cb038a12346238c1d035e0d745c649f7809a07941d1801322ea00748194323805e3be44fb83230c422f9a4fbc02f1a3a00224b9c9dd19d50c8e430802f1df22f4c19186111e662f844fb8825103a2f947d1862317f627f465d8da31b8225cc5ed9241050a17fc290873d23c63a824fbcf33005e3be45e989f724f200bc5f08861064618445f28bfb1f4627f40f38cbb1b8205024fbc02f17c2218419186111a3a2cc45f28a6d1f4627f465d8da31b822f6c0a081e1038a07ac15b800d13ed3cce457802f17193be60178baf23ba3be26e0c02f1b813be65f285d51dae2e7a74fd249175d398679b803a9b831d1c00a91f910c935c68fe8d78864700bc6bc802f1ae20c8c5a54d799a3a2f926b8cd7103d63e8a6b8c82506e60d1c4128063028134a65b18c9b86fa2cc2191c02f064e0e1419191fc987304f461c49cf9936494c01d8439139e488a648d0111a2d31ae21b93050a36178261dcc910fd530de36d8bf71812201461b4c1f896e15742b185f294ef1994190c32112051d7648981d687eb0744374838307ea1d7414f8efb2349284641b8f9926ba0db24fbcb311a3a2de45a5926b0706341a4b9cef916f11d6e4ed8dfc8e331d547d242e58e32007c4fb82e48e3322b400f92e51a39158603387592332370a296c5f50eb2370c5068c991426265c43a887905a61e6c0ba8c0b12ba158429684930a1d15868d485bd015a3b4a055d0b71b120ed200fc8ad0e122074508801f18d60ec40558c9f1e8902ae44f801f142231ac1d8804f1a3a1d6c95780ab24f22cdc5c5834f170e2e145bf8b7d0c261d2c6d18a13141a35b464c8acd163a2e0c36990f30ac10e86694908a803f2844027801f074202ac93c43a1803e1c2444f8a771422013c055871907422e2c6e08bb68e332e2c4b98ba887432e2c3098719170d02ae41587091af1007e3848a77015620a4508804f1a3a0e8426286c11cc2007c2e881f70f1e039460f8b4e87431c24508804f109629dc1d0484b8b22129427f40ab81561c2440e86950d2607ac0f18c3b094a01c4250808d10963f7404483da9097284444f80ab0e12207434a869303d6078c61d804f10961cf4643c579213930ee93c848326e5212e7929279216e347476490ab190e212c3438b1d169e2e0c75b8d709423227c384881d18763ccc50880ab24f21a5434984a5094246c474f8ffd1f66024c2414f339ea2227c61d870910563ccc2628f839cea1f048b14f51913e30ec384881d1e8b02ac93c86950d2627e425284a11d3d3cd683b876f1ffa1a4c24184a50942024c7d98e9e9e3f0b5c2374ef99b362d2a6a6cd4d16c53ad607a8cb69d3f1cf43a185750a49386636081c1217535a61ec8df1158e0b8c35e4d3587b2111c222803a9877032c61d8d35115a34740a780cb1876409440e8d691b8228445bf8d8926a23c926e0d27912e535a67f3882924f22dfa69ac81d177649e46c4882914223f349314c3ba50a184c61d882b1a69353618989029a6b40940a7881d1f9a473c38c4c3b8e123cd441484c51af24a7c0898c3b22410bee34c81bd05f5087668b86bb043a) (ReplayFast.packedGroup 6 0x4b40d78d1d17ca2de45988be10dd208345a58f6103121f5416d82e10c9a258c28d910f032e0af46ff829a832f34745f2800d16f22cc44578be10dd208345a5803d025a06bc7b0818912c6146c88787d505b60b84173900f00122f4c32681c5032e068c5e4823d0535068e0e2803d115e003468e8be516f22cc45f086e9041a2d2c3c78bd30cbe1d646b08cd1070e2d8c5d789f71629065e8878d1d17ca086c38d8bc900e2197c3ac81a322d60dcc6b041898a42470431d860b102a310491d8ffd24d100f609681af0c9a34745f2800d16f22cc44578be10dd208345a5896f007a1e3c3e1803b0c7e065c3a1851b221e169457983430c121c6c0ef818703120bac0e186b71a3a2f945bc8be10dd208345a58819104a2f24657875916c6096c1be883e832f04b44b7803d0f8600ec31f81af0e72481201ec12d12de34745f2800d16f22cc44578be10dd208345a581af0c9a1cec39e851b221e00f41118197102e0abc1e6c34322ae09fc14d434382764c6a157ceab15e643e20cbc73b0a361cf44b7881923b6180475590f9038201c40cb86c5185e13ac98c4223807a34745f2800d16f22cc44578be10dd208345a588251dae1c7a01ec12d0e7a25bc68e8be5001a2de459888af17c21ba41068b4b035e193415788130d7a427c0e0803b0446444c01e8cae855f169471e42a58e76146c887873d0c9a1a5411e81bf053701c406e81352489065e038910f0262065c0b5423d83d6209434a420d829a0e0c87b41af847a22bc1918bc90c2234745f28be1035e3022096c23d1a3a2f9400a8bc9041a1844096829b035f2ebc31c85d50bb22e7c58a8edd1dae2d8c0d78c9a8537188c4df420d915e469c00a8861041a1e3428d9218841b00345bc829b16c60c6c1068d1d17ca00545e48be10db61d1c11e8a6f156a2bd403582b9055e0a941b9839d073e2fdc4fe8ce919760d0c0418e7d01522ebc2d983c91df63e521a1cd1d011e062c804813b038602ec11442a5856a1024865923b033a3ec214dc20d10c200341c485a523820a6c1528409056a432c3ad80bc854b276c1c480150f1a2bcc0368083247600ec8238caf1de6204c50e429b871200548e08609189a276c20482b51c19083668e8be5002a2f245f086db001a2de45a5814d13fa06b61a1883e825b34745f28c090259003600681ad051610dc1f08a83159648620d6c00d035a476c1068a830bc24a0428d860d25be038a106c1ad23b610e48ab8521041a1d141eb91a0841b148421c91db001a00545e487ed11121f043078bd321ca038c32f8428835b003400a8bc9047a34745f2828d035a31943c7829b22ae1ec4973857b0ade2f845e98be90cbe0a9421a8b6319a22cc40d791c10c1620542cc83d3041a076c65542a5801a2a0c92e83d8853710e457141ad8e66148491c8e0e801b00345328fe118d610e42909156801b00348ed829b1f46038c0d688e90ae508f64308aa7239642dc1e682a5047a3f840d6800d1f450a964308aa723960f3485b82a5100a0f3c2d28d1d17ca26fc5f0853d1c7610d421b8b6322ae14848e092e718ca2f4c0d7878f07cd0f3e43090b723962a9c85c83cf0a7b43c431c910a879f218485c90b72396005455383cd137e0a9440283cf0852439496f828b086e0f62214c52317c234745f2806f18b62204685878f086e22245b191570c0e1f040d78bd307cf334459843cf81c60f7c1578c4c879b42dc311813707f615b485c8572801b0fe400642a58c7e10e4911429b8a46193492c8fa2847b146c878807118d630e44ff800c82eb1d640ba420d9a3a2d2c91f8d4d13f506b67f089b882eb22bc5f0414d9fce035c05b812da5862f8205bccbb10a604b4116814d0c4e02da096c12d1976214c1f4800310d233b41938e37047a0f9a0a6c00316f902de65d80031a22214c1f488690a7a0534152802711fe24ec18a88bf00f224044a9817508562a341e680b7000a0f3a0baccbb10a60fa4434814d1276083486181ad0bda02da096cc751712000e0018c7501ae22bc5ee40b7829a32ec68882a510a60fa4434853d11fe009c72d892d11b2244445f890112760c540eb8d5523b202dc096807b02ea3eca001c8af1976214c1f48429029a035c6768315064e2aa400183cd176e1c94313829b066601f497c472581ae2ea2214c0d718ea22bc5ee8aa9161e000c1e685d91976344442983e910d214f40a682a5004e23fc6768315070a23344d543e79e2e0a6e429831511fe05340138cbb07d221a4688853d00f2254c1528ced066e16d44d58a95079908f60a68cbb1a220a9442983e910d214f401380d711fe24ec6768315184a2fb41c190c3066e3c5c3b3823d0b6a0a6a1e6c14d19763444152885307d221a429e802711fe39fc7ef429b8bda26aa11eccbb1a2231d449d8853062a254c1f3872504190536676831507d20cec65d885310d216ec3ff80d707d233b46e98c7517ba0e14587837916ba2e1c18a823d0675035e65d88ff18ea035c5338fe70fae2eac1e4892511f6214c3138be51b620fa44348d11127633b418a800311e60cec2da80cf0852254c14d83cc81af36c465d8fe70fae34443ac88531dc60fa472888691276035c6098baf000623cc0a690c51ea206b44ad892891e7009c65d8d110eb2214c1f488690a7a3b8c72888ff12760c5445f8e5b00f22404489892d12a6))) (q (q (ReplayFast.packedGroup 6 0x4fc57441ad80ae01dc02c807500aa01cc52f884f035a483a0e1c83b017506be41d81af0d8e1b8c56e882501761fbc1cf8acc835f01f40d78af110460d342068acc835f015c03b805900ea01540398a5f109e20fc4fe8ce9197606bc1a683e31aaa219c7288add0e8e3a7457441af80ae01dc02c807500aa01cc52f8825241e03c456a8ab70b7237320d6c0f10dc6361203ec83500fa06b456681af15da062405d84c51f0633c20d7c82919ad04fe04e809f0dd204fc53681c514061a546d78784835b04b4578809d00ee01d4039805900aa027c02b81c315d206b490787590dbe1fac56081c315d2015c02c807300ea01dc02a81ad241e074414b8aed10521b7c03e809d0132279c48f8f6b04862b341b9837503ee2b1494489db06d506b60d781c315d206b4560807d013a027c40988290d2a2bb43a383830dd207c661d8a6c835f070c5748ac100fa041c57683830dd229b40f88a0303ee36bc0d786bc83e3027404c83831f09070e0d6807d045a1ebc0e1823f03e22b743b486971d3a204c8488e91213e1cec60281c10a82139485288031332273c182828e83e32b04116867303e220a457686e30706093c644931483e32b3403e856903ee07d46668a03049e07c211fc1c3035a2b0403e822d00ee01d4039805900aa015c14d823f241d0a6e3d787690d2e3a744098e91180a13942348998847f0ab41f1807d047e15a4764807d025a2bc41f1823f0ad207dc0fa8ccd1406247465d824f15da362456c8a4115a9093e1c187da847f074412741c38f5e2b040968af100fa01dc03a807300b2015402b82a5241e07440e183e3047e07d40fb8569049f20a441b8aed158a1b8c6f5423f923a23fc5648c3107f62b320e1c05700b201cc03a807700aa01f4152920f0f5e2b040968af1038607dc0fa891d11fe2b241ef8c610e7a20d44df8137049d07d60e8809d013208fc1c18f4483e322ac57641c380ae0164039807500ee015403e82a5241e1ebc0d6812d15e22b0411685690d7e070c40b8829105e20dc39e8c6115da2bd471987470ed626fc85284870dc621346c28135041a18442b98ac8835b2b04116807700ea01cc02c805500ae07144fc829b241e07c40fa91e7037a0ae415781ad15d10abe0968af100fa027404f87590dbe0a5c57688290d7a4a243c787c30fca00ec4f28c75159a282c564429b959a08b44fc829b15d20a963b481ac85372b0411689f9053607140968af100fa027404f829715da20744148c3d05f61d1c35e92890f1e1efc3e18d1d00761f9c4f28cbb18ea22dc56483e314150a6e0e28691035a2ba414b8aed045a0a6c0178743003e49ba14dc73d0e861f042414297870604fa0d6c7af0e7904fe374813f14d9050641f813f99123afa022d077008a20843b786931ffa3cd4937404590420da4022412d914e2b3203ec07700ea01cc02c805500ae1b1c096920f106a01f409f8aed035a208c0a08ac0835b015c02c807300ea01dc02a812d241e20d403e813f15da2054363809d013e2bc40d68ac1052e1be457487590fd6279c05d8ce50fb63b1c1be8ac4852f01f456a805700b201cc03a807700aa04b49078835027e2bb4128c5d515a106b602b805900e601d403b8055025a483c41a807d027e2bb4363814187063dac6668a030fb504fe363809d0132027c82d86f70dfa206c0e88ae915a22bc456a8759092e3a644e289c719d225f449189e509c6090c3f284b11a5d01f603e813f113e2bb209fc07d035a0dcc41a812d045a0e1c1be8383159a2ae45628ac1081a32e486483470eea0bd40fd813f02821ac4863407d95e206b441a805700b201cc03a807700aa04b4907822d020e2bb41c3837d07062b3455c8ac515824324539889d15ea213417a86c7013a027c03e8a151b5e1fac57486f904a226fc54f813f052d01f64328ad50c2601f456c41ad835a24aa0d7c78f1ee106b60d78a03199a06b212dc0ff2291094637c8ad10bb6088e7938ab8835f015c02c807300ea01dc02a812d0fb6483a0d6c6c7013a026412381f7025a08b498a88351076276456a80bb0baa2b442628e7509921b120d1c6f3031335f456841418d8a45241b7413f8d66087c11080db0076147c39d412d8de62b443788d7d15d903767ea82f0807b2c5468e8e9e801b00f409681af001a2de468e8be501ba2d2c0a689fd031204fc5e48197035904fe68e8be503ba159434b8141102a2ebc7c8813f0bb23c8c58a926f22a62bca0c4cd1d17ca4ad40d7812d23b63e440068b7901ba2d2c0a689fd007a34745f281891792065c91f89db2165062609681af0c9a27740c490c119d5065e96186db17c106260d7812d23b63e440068b7901ba2d2c0a689fd007a19347fe851b115e2f841a1915724120bf40cb8b4b1a3a2f940f382b717922fdc8fe83851bfa2c5206ec03d025a06bc326800d0312476c06e81e51ffa146c0cbc071026a332206ec1af025a06248ed8f91007a0e74326834322ae4c1428d910f068a4ca406e8070831300f409681af001a076c0cb8189027d065e0cb84090b4a2bca0cbc1db073a0d1c40a8af306021c6a09fd2d51bfe455a01ec12d035e19340068b7910c234745f28b31115e2f84374820d169600f400481970e761cf428d852103463aac0df82af102a0a947c691e1027e2f220d1d10f23b60f3209fc251027d065e01e88af001a) (ReplayFast.packedGroup 6 0x2ea15ec435151900d601980371406333412382eb13f630741118ab50e4600e4550803520e22b4c1b08a891502108454683f701760e7c53842b78c863c6c73290dd1a2e03fc87342b1898a1c045ff8f1a855f1c042628d14855b175454842a59152094667182e4848720e41cb8920807300dc01a8723155a0ab45408a8d054a0abc54e8825114e22745588ab5109a1e5401c825113a2311c1b9894f144621dc210824314fa07a462a8a8920e22a1441c8ee5200632ba121c38706fa090a157c2a5151a229c44e8ab100ce2ad20fac825073a07d438381e9104a102c63442ad951a0ab444e8ab4854b0a9454642ad8e462ab454682ad06e60e141bc8a79150a34ac54488a7156205344e582a5007300dc01c86cf26d10ab65468251054b22bc554429b94f2176454a42518e462ab401b80390d9e1e547878bfa848729e47728a848447227454641a38de620d42628cf11f161b0427a8699037a15bc68b80c083130c748e4414188ea25b44ae849d0e9e143a09fc0550c6218cc41f89fd1976422c52082a70c26166c49e8ca110a223946058e4d12ba04fc02e8151029616f42fb85d508ea143c6e6849c827f015447e859b127a3284298412d8bea027e1e08878813b1e7c8f98477077d02665b48b7714822daa03ece81151e217c5dd4077851a0a1409c812f0a3201c203ac08f012234d45634059915a205441486ff00b21aec3e080c080b3016440a8829265a1bfc26584cd182200ec0288075196e41e41098845056101d6414932d0076205437f8cf30ad10166414932d0dfe01d435e82131052016489f407590521f0402c803a80e7108c86a8dc280b3205475a40578d3212046334055959a3ccc02b805900e601d403b805500fa483c04c86db0139026604c809d912e2ba204cc1a300ae0164039807500ee015403e920f107e280c6d7809d013e1fac3ac812d15e101f61118141034601dc03a807300b2015402b889715d204fc03e8e7b0d9e02645728bfb140636bc7b8878f014a1cf204cc89715d201cc03a805700ee015402c807d1cf61b3c11181f7013a027c3c88d8d119501f60c48ad5013201f455e822304260a5a09fc89715d209443738ad1044601f455e824315c2084c09f8ab9052f345c147c4c5074d09463a3889715d2068c04e809f187620fa121c747112e2ba40d1809d013e1b3c61d8bfa847f205468b81bd0d29088e0c4807d157a088c63f8ae084472b340d1809d013e22bc57486cf17f6280c6d787e90f2a227457a41f583d20d1a0f9c08900e105060a08acc835f06941c8870d1c3e013470a915301e6212c038816502ce313c01d858b1c3a34c20a0c1af00fa2af48598140835f015c02c807300ea01dc02a81a3084210d42208ac915ea21640d78e7b193a28aa0d7c44115ea276c21081a300fa2af404e809f0432456c57481af107e280c4fd8daf19323dc43f581050f1e1d1c71a8ae483e3400c2e481db1a2d06b61c581ac835f01f455e86db0d9e19d20d1c1a3159906b641c891a8347062403e8abd03462b141bc837f158203b455c41a380fa2af409f8ab9020f01346e5407d820e2bb403e838715722b341be8ac5070606b45604141957204fe2ec8ad480fb225c03e40998bb22ae203ec09900e601d402b807700aa016403e8e7b020e2bb436b822d15d21e547b889e719ca134a07dc823081a477a04ccaf5113a2b3203ec05700ee016403a805500e601f452f809d013e03ec0e2813f241e19840838aed0dc602645748749183633a4279409981322bc44528acc8133015c02c807300ea01dc02a813f241e041c57686e301f6071403e8a5f013a02640f98ffb1582271c4918ebf04860df41c381f704462b1209fc0fb038a01f40d1813f15a2050457688290de206bc57488410dd607c47778ebe835f3d140a0c13f15a21bb407d81c502820e0c1be8ac1158a078c41b8f86827f20d4262822d01f604fc37986c11bbe1edc3dc81bd1baa03fc673413f83460714116813f035e2bb209fcae90de61ba40fa8837158a0df409f41f5813a026436086bb03ee1e3c12181f193da3dc20d7c895003d068e40e8821104a2bb457881af158103ee07d8ac1020e2bb40d18af1035f2b5402b807700b201d402a807300fa297c0f98add070606bc57481f104a107ce1c181d10dc6267467a8ebe83e3176455c81c39cea1edc78e41af813a027c374874b03e1068e0838aed01f62b041c181c30d8e07d40f98ae900ae01dc02c807500aa01cc03e8a5f034606ba0fac6c700ae01dc02c807500aa01cc03e8a5f1042483c0d78f6b15aa07443308ae9123a1be46748c7115a1070e1c1805700ee016403a805500e601f452f81c315d207cc410920f15aa074437186611d7e24746748c711f162b420f9c38300ae01dc02c807500aa01cc3bc920f03a21b8c0a041c38706015c03b805900ea0154039807d14be1ba40d78821027d06be03b807500e6016402a8057241e3dac67a8da881f724ac07d837d070e2b145668ab9035b35f44ca8ad081f720ec02b807700b201d402a807300fa297c04e8099035e35f456881ad15e2208c07d920f0dc619843ed89fd1406333412380bb03ee35f45688f2715aa2b1476b8ad910b6166c4a9831b1592289456640fb904602ec37980df01f607ca0d6cd7d15a201f40e18ad51dae39d456c8613035a209478e86f30f6e)) (q (ReplayFast.packedGroup 6 0x3b41cf8591113a0f2c1e6865d0c5e0f3c41f89fb0782326465f933121450f3e2d184a506e90f064fe89fb127a32649988b31177a2de45e98a69214617d418d83c125650f3605f809f114e01f40d28591113a0f2c41d80ed073e040c308854b06ea32fc1f18655048a1c5c8cf82f887972f7c5bb8bd117ce0e9e2138c9c86eb1b1c2d18fdb09ea12f417d43698dae2f321b0c19901ea046a1aed1e9235e36121a1cfdb09420bea182c07101be0d7217ac02f013e02fc076839f020620ec25884c5097a002417d8fdb05f230e417a42f9876a0be217dc0db13ba046a17cc0550006168c41f89fd140627ec6238c99183a2abc17c831b0b0a2acc21380b31e8e159c0028e5c85f32dbc5b6902d163502ce02a800312760c6c2c28ab3084e392479d8f470ace397404080b3016224b44a98df307a20a6477342f587ee12f4260803b086e36fc1ec828701c50b96049928b20710b5e95e846e85ab036c1ae42bd85aa3eea156d0b7177a2f9c5d78be11792184c604429b87960f440a58efe844710844398e8b08dd04961ec82d508dd027e14d8b55057a01544538b610446049405f82ad197e2d4c2cd883f13f632644fe893d197628fc193862f113a17cc2fa8b63013e1fe215ec8a716c2088c09280bf055a32fc1f188af16ba30241228b56855b229c5b08fd9053722bc01786390535088e4268e68824b03b458c86c70dc61ba45ab803316b902fe11180bf06fa22bc44e812516aa0a6e0d2812d221e229c76b8245244904b62c8861f0cb9049609680bf06fa2d4c11188af16ba1ba44538b61113a2d8c426839f01da184c3188633024a2d5c91287591e3613148298e651cea219468b8a13142a28346da8daf19320a6c1a381c503be029c7fd8fab22922d6a14dc0550006088c457889d114e02fc1be92251cca414c2628b5d16c22d5c3ac86e916c60e7c0d280ed09a2443c1fb84090a5616440f6865d1ede152c47584f713220434024834b0fc2029c95341258006015411180bf06fa22bc5ae86e9114e2d8444e8b63109a28fc07684d1048a0f8c88783f710d214ac25281ed1426285450681a31ada36bc64c895116b214e43ca88eb0102302c7aa8f3f132224b449a8c2b009216b409287e90e9608d46ca91d8848b20940d2839f068e0d240f581e301b646e468b849f097a164424585430cb904b605f837d16a622bc4538b61113a2d8c1228b550b3604b2122c223017e0df44578b5d114e2d8444e8b63109a0e7c41d8ed716b248940048795104a3f6c43a8a1f197609143088d310b22443c8b94245904a2134651886507c64ac41a485fd01b504b65ae884d147e04b2111c0bf06fa22bc5ae88a716c222745b1884d147e18bc5a9863916aa166c096c61301f62d5c09683e3221e328c252879503462d62096c825073e0d1c1a481eb03c646e468b80db094a12f424585010a324ac46f040fb80aa000c309859b109a1d646f08865141a326449c8d650a5902fe076839f034a229c59780bf115e2cac44e8b3101f63b5c31c8b270cba019c2c88b25221e088a07dc0ed034a02fc44e8b31115e229c597883d073e2c8c254885101f619742bf85910b16443c0968b25044720948b9412d96562cbc98180671d762c9c3c9812d1651070e41291aa825b39d478d8e6522924a5207dc0ed16462c64590889d1662229c597862f01f603b44538b2f034a22bc595889d16622c8c93984a90c5e1914320803b025a20f41cf846f05d60b5c16d82d50386491c59441c3a52a1cf43a38d870f2a2c9c41a8ed5103104b6428842105ce0b7c43c8a1f197624f46d188650be62ca43a385010e8102fe07680bf113a2cc205fc0ed073e22bc59588a7165e02fc76b861f1f462c9c8878067164a20940f58346817f03b458c8b21114e2cbc426839f115e2cac3088b231dda04b405f8a0d10ca4c0c5928825068e0d248dc81e30a96150c68b82f901b502fe0768b191642229c597839f115e2cac591812d1dda069432a884d0c2220f464c80bf03da070c122887713ca108465d846f1b460c2c16d82d50445091607688a7165e21341cf88af165606940e18877084211bc175830b05b60b5499782239c022ca20e1c0ed115e2cac453878f0f2a1e4c5938b291e3a39d48298e651eb62b6c8dc40bf99322c642c2878f0f2a2c9c41a84c520a63c6c36287f7068e0d240de80be825b213430883e3221e0fdc0318a410a862c6c506831b084e350c64c8951020a0f2c3c78f49165103ee1f183f71482459458d40379a8213d2001c723155a2a540018036807319143db4003952a1c8c55682ad00722a8400182af14f9000e3918aad00722a8400186ed0dc61ba45488a9d1552070c391829b155900de2ec8a78806b1ecc3604033904a47147fb91b880071c8c5568039154220d4001837d070e0e0c5428a7915022a3407b89cd1e4e024c266821f19cd000e3918aad107e08b454a8037006627f45018ccd048a071401a8a8501f62a047b9812d14f22a3401c8aa1106a3cac5448223156a00e4550800300a62ac44108778825b1c8c2ec8aac81f700d45428033006e280c6668245038a27ec64c89fd127a32ec391803915420af45448a8d071203ec558812d15323b1405d412d84462ad43918859152a00e4550859b0c2629041f1812d068e18bc40a8e7701750af601a8a850e4600e455082bd1dca) (ReplayFast.packedGroup 6 0x317a440c641206d217e09c83da83fb1e740fe8d7290b713ac33d4853809201844c848459dae49e2420c2dd26c920f60de82249077023c2268d0e8b4f169c41888c290532094808481b9c0a21a23fcc927074d1fbe3a5885113ae284c6b547ed82ba24fa31dc0cf01aa18ea3f2c4c71c211f6e5e48bdb1f7e2f823dcc3830f711636261858c8f731b8c0e88ca48f4b06040c3811e8e6f1e7439b479f8f360e9a3ccc42d1ed91e1624387848f1b0bd42204785898e4dca3bcc375122e08223b3c19b20de04623adc37b1869106676487410d663baa1b3c0fd1fc9060e0c1841902c6107c00c939b06ce4c5a3abc97f05c91d563a38743235d1d3e3e087448d63277408c4691906e1af2228c44f08a115761ae8f78893723243db9061007506ce2a6869123c1000636782990cce1e540d9849b1aca00044eb89d51ada27947c4449b8d9e28845118d6d1b5e3e2214cc66710aa1e5463e88751442287c6b689d50d4a15746a841b390aa1b3c3ca874f0eaa3594000845713aa28544f2886518521f82000c6cf0d62126c0be8375122e0d0c4c383a710aa1e546a8927b0002284c50a8d6d19ca36bc6ab883f0fc60d540d982350411000645b886502aa0a6429785e705ea000428647558d9e287c5118cbb13aa36bc4328d510fc214bc024474f8d9e1ac442a8795131626443a7893710ea37248e693a3143e08d465d89d505e222dc14c927a89371b3c358866710aa1e5443b923723e632741df8a21143e288c297855d1ada32ec4ea8daf1aae22dc93d87e30fc20a6411a84d709351d3e3338dfb06ba05f48f9809d096d1ac633388550f2a1d3c51181051faa0b2c358932e8e9f1e546d78c470fc60b0c6ab46cd90821b32397c837268d07360e683ef1bd51c967ee8dbe8e4705541e9471997ae2d0c1bc8b5a8dff168c6c246f781e22192378c11b023209541d946df97ca2f246498bd28d9b45ec5eb46bfa3b6038c30646b78eae1d5417246b1a71a279233ac98707da018232dce33165a300c5af464d904a078c5124567934e284c51085f50be62acc2b3463b87820b920c4c35d05c9000e001818880ab0154606407980aa01e2300c0550ecd0fd602a800307e917f602a87188bdb015445c40698006015403445e1800601543cc450980aa000c284449180aa000c24845ad8006015469145a180aa000c49740a380aa028a259c00300aa12ca2b4c00300aa308a2b3c0550ff10ca602a80030651159602a930a879301541e4453d80aa393a298c0031b9d14b602a8f9c8a57000c4d0451f80aa000c68d44fb80aa000c4e944f380aa000c8ca44eb80063bea272c00300aa1e92264c00300aa2a2a042c05500060212254c05521c5127e02a90e0893b000c02a88c48907000c2d0447780aa3f1a234c0551fa111060018914885301544a2442380aa3062206c0031d9910260018e8487cf000c76943d780aa000c72f43d380aa26aa1e7c00300aa3972005c00300150f3600188a08797000c45d43c1800622d21d3c00300aa302a1bac00300aa23921aec055000623821a1c00300aa23aa192c00300aa236a040c00300aa0202185c055117d0be602a8e5a80c3015403042f780aa236217ac05518550b9602a88d485af000c02a8960855b01546074245964e2c940338b2a84470fdc505417180060c9209fd2ab1cf22c92096d02916e902fe7a68bd2814f46b440c409f8e02317204cc89d00fb01f476b84c51cea22bc453809f017e42dc05383e3221e0fdc2c880991cca497407286110a96068c27a82ad0d8e20fc65f89fb16ee307472440999dae42dc41a84c50c82171c01d82ad027e20d406086c7107e27f44fd8cbb193230747de8098814f01f476b88a7216e20d42628e75115e02fc053862f0c82171c01d82ad027e01f41cf80ed017e06940968e3c827f18bc41a8d1715ce37d436392a2825b20d42628f8b0d8e37243c786c51bea459c78f40a7898a39d476b839f115e069407692ad20a639941228d17068e43240ef801903f6029c1ef8fab05ca3da48a482d680fb0e7c45381a5107601f431c8009025a443c12282f505ee05c41a4810d09f6196c90d407d873e22bc45381a5017e03b441d807d07ee227485b813f0c223bb432a82450b461c5c1568f5b107e27ec64c82231c8a0c2c2378421087221dc01d878f1dfa0eaa111c5a310760d7209fc8a7073e22bc03e83f7113a42dc0d280bf01da04fc2c883cf08ca197441f862f0c8227f44fd803b193210dc17c846f177a2f9c53490a3057a47ea09fc8a7073e22bc03e83f7113a42dc1dd81a5017e03b40e185a3055a386c41f89fd140627ec65d8daf188e326417c8d310afe0d0c11188770f2e04fc64e8561177d04fe00185a314c62cac5db8bcd17861b3409f42238b46088c4398fad17850d0e1fb839f13d221e48cb8421060a1cbc1ec42f98c5e191432089e910f200ec1458c2680fb229c04f80bf01da040c1e6910f00fa0d0c41f89fb183a195c122889d055a494417c85cb1c910d0e88781a501da0e7c36385a31fb6209417d84a124560c1203ec1a501da0e7c03e86c70b460d0c1ba407d817e027c453807d113a0f2c1e6910f01da0e7c081883f13fa27ec64c8c1d074e0f043178d311dda0c148dc82450352010c05982ac874f20fc4fe8cbb079632fc7d2809921460e9c6de43cd914e01f40d2809f017e)))) (q (q (ReplayFast.packedGroup 6 0x32ec43383f107c6219477189fb183a326445488ab9bfa09461288b0691530b345dc8b5504820cec1d3412f859a2ee45de8895103e15fc5d987950d9e3a343a3874b176a1cec39e856b0a7e0a1485390f100e200ec5d0812f053a45745aa4895859a2ee440f87d717f6225244bc7471e6e1cec39e856b0a7e0a1401d90f100e204bc1ed46dd8e261b7444b4895912a2eca44bc2cd177222745de88a7177642dc2108713167a294c4578bb7193a2ecc44a89fb01a2326460e8b6b192e10d43ce8b5506263d1c0344895976e0b345dc883f04a71b9c1298f1d1721222621b923890d7402c28f48479abe3b2c6734845817a4572415c8a717751c4e3898ba0903f2e8436e871316fd207654f8dca8e270b345dc85d50bb22e442be8b068e13197c3d485a08dbb1b7459e46fd8cf21b9619788668dbb0b345dc8385160e0de45aa838316462dfc344c24301ee345c779867d9c7e39da301c6191741082e567820a8bdf0e8c386917e8afb265404c4561913a2ef2283c7ed07b10ce633583ca854b22bc5db429d859a2ee45de89fb1932218485b8c1d06263cec1208b7f176627f465d86271406311c6668a530baa17641528b230dae0734100884906ba233c49882e5004628e414e42a593f60b345dc8bbd10c242dc60e83130bb22c1c0d285d517222ecc4fe8cbb0c4e33b4529822d0752387c4578e1501ca2edc0638ad3147215847718339040a0a92278c2cd177220fc2ea8b91055e2ecc3678bb7115e2dfa22acb5f07632d4c2ec8afc875f345c2e943ad8de620dc2628d1701fe03f425090d909150e6e3a1873d1ec215d4807439983ba1bd4831430f8c2a0c3a19ec8611efd0c3e42889a714260c3a19dc33b0c2a184c52782f48677294c5d0861905e90b7e5d0861b0c3232ec529895300f2219a152c95b05ed09461668bb90bb22e82118c643150d053e0d2838d07ee10d445782a8822720e426286f91aba038468b8e9a81a327f406b8085167902ae189890a8117020449a4073a1de3c6420d907680b3090c68b402193f6307464c89fd204607e4059401f915a007c01088a9103e08c408940219152008200dc01b13b90086010825120b6207440a801f10c22254055882b029e022c19e8399007601641d6884701c24b1c84f8fb721aa0b7c0688d3912e6352202cc251102a008419e808b073200ec152801f00b22a7c82d8895105621844568073067609c416e82e1073628bc08e8ceb10d60b3479286870c26289a1cdc251102a008419e808b073200ec19d82dd00b227e4456881d27264c8c9b080f101a10e6632084f0867b20ac75a433b84a2416c0398fb710c2007c04588ad029e207444a80ab05be0cec3a3873d01e10cee44a8d1d10c202ac00f8251103a416c02c814f011622b416f807301a240f40298f2481a3218444a80ab10ce284c6da8251103a007c5bd80d1029d0b7e3e1833b246501ce430801f04a2008402c808b115a0a9440e814f153e225468e882b1cda0234393919b08aa116c8af8d8905be01cc6a4833b94262dec6da80d181a22e02152c02104a20e6c235408b84a220742be405984a2416c40e801f10c222540558d1d045a0a9445482cd029e166c309808b0eb2422c5098a15141a36d44cb8daf1932228402c8c3f092e1b742de8c2d1d7203540678a970cc6074c248863b1266160c06e87ea80b3225468e8251103a0a9416688a9029e022c3ac908b142636d400f8059115a2dec068cd451709022e28382508043094440e801f20ae094440e8021054a0b34309905b003e218444a80ab1a3a022c068908b141a175c4548b99187e01641cc92af172e2d446c38661062617ba068c759003e22a4686408b8676094440e8021054a0b34309859b003e225468e808b0b7a265c50980d121150cee128881d00420a94166859b20b6007c43088950156347444480d3092e0cec8458a130cfa198432f8b0d00b22c2a19dc25120b6034c068c75911522c3a010c25120b6007c44a8d1d075e0cec166859b0c260084509908b0eb222a475940219b6a265c4a188a1257e07441d880d3070216f4010833d10f603441f78568876307444508b0301161b9474c85bd18e2123c344433b875e094482d801f1b123c9418a83e90c06284c6da8943076228cc5818af901161b940e88e9918e2123c19d86898eca1d8c332863a87630ebc30183b11425180e6c48f2504a2416c44a8d1d25d622a499c43b184a2416c6c48f25075e250c52a88ad25750ebe128881d003e415a128c01f075d044e7dc801f803e2114166401f90c2225408988ad105622a4128881d170e347438485e30c26007c9b18dc31b461d1c5c288971031007e415889510c2044c40e87091152007c45682510c263f3459b859b14120dcc509899712860ec41898b010d12034c73843b1912a044c454801f103a22b48818b4e854b49e402c860284a320ac12841139152218444a8d1d022622b49728713105613147c58bff1031044e089857d0dfa3e2a089c861054a225468e88ab022622b48c54113912a20ac37e84c5115a327c7e780e1253e0ec48198113088522ae43082a5105615f437e84c5115a327c7e78cf10d820ec43e08e75201d15f643088950af90a9644a882b054922966b687ee914300a401285bc913f02f42b648979de2345a444cb3901a62c0a001c50b000517be62b89030bde) (q (ReplayFast.packedGroup 6 0x5e01783b5002e183c30591db051a1d0c031856c802f00bc1da801714f607667d186be802f0a141ef82bb0e85005601783b50a4616ac3c3860d1f46316c2bd828524b20aec1ee8f0905ce005a004c02f076a04dc2ff801501c607640048de510f9002601783b5002a038c2ff813d0012005c17393050a9e018c86f4009803e00bc1da801501c607645f1813d0f624b2c5ef878f178e17fc09b88050f8215e45e8800913be12342a5807124b20ad415c87470cee26f44e18ce918e6280c4f286a7107e1f8c0fb8373046a099c5974015803e17fc01783b5027a04dc5f3880517c60a3463287430f1e1ec43a3854f00c600545ef807121be2f1c96582b92736283c0fb8cef25ce15bc5e8800919fe272c6b68ce913ce19dc3f0848d09b613d45ce41d9827a04dc2d5852303b2490498280710a2200ea44bc01f1161225601780d0882b037c20a483b837e4d2a13cc7f904f120ae58e932b1709207e58e8a47170e384c79f852c852b24b414a47f79082459c1ee47ed8af615bc32e47578f8e1c9a341c06b02ba4c7219ec169083d063e341818f150d032e0e0812f1b1d007e19e9285003e032a3a4cf2516e915d672287430e7a2b1c2ba8d348e2708b436b83b91166355a36ec38d1046104c85885868167337418d80b3000a0f3a32bcee508a203dc32891208c0720949a442498dd209222fdc821103116ee18c83ca8b6b20d410c89d913b6404a2b0c6a70d5619a425b455f864a26c229fc2cf0b5913c63fb89dc866f10b46b3433587120daa16fcd17051a35da06bc0d71b410b6e0ae80188317062c41d40d181a22dfa169c21f1bc50b361468de2855320e440c8d17043e0a344ec8d34853b0a14314405980b239da128c6571005072669a812f8fda0f82068c2cd177204bc3c788af176e0344317889d177a229c85a881f10ea372451086e919ca2c8c5d085d909e22c1a0accbfb13fa33a42d48a03188e36bc4ea86cf1b521d247df87290fc606ac0bd89551f3d046e3af900a81a31584389812f0f1e22bc4538bbb176e157c3a58bb501a242d440f815904a21d843af811b039243c414e8bb30f8638ec169429d903e22bc5db82cd177204bc3c78713167a294c3678c9d17f6372465f817d140627ec1f88daf188e326417a82e512660ef45aa842d08820d743f48849040203720e4c11b0c06229c5dd90b50abe09440d28713167a04bc4578bb7103e1d2c5da878f01a20564438806d174207244fe8cbb10d20f8c71d82db0a864c14169829d16aa0e4c8ae82a9138224fc88c42d38f820b4a16dc713025e22bc5db88a7216a2eec40f855f0e962ed43c780d102b2046c3018251034a2e840e489fd197621a41f18e3b10e219742b7853f260a4dcc169c03b1a2e20d4820411b8c06229c5dd90b50abe09440d28713025e22bc5db881f0e962ed43c78759176203440ac876110e22e8430d81c913f6326464b887502fa0b7c08d90f11c7611bc16d82d30ade165c14b87d4823701b408d42df859a2ee44578bb7114e2eec2af886304a2207c3898b3d07520e4c5918b550dd20c4c2dd82388393207c4578bb7059a2ee45368bfb0baa17ea08dc8af176e1d7c3b08a531742186c17288630e262cf4097881f0e962ed43c780d102b227f44fd8ced1932325c43a817d0dba0cdc2da8ba10e262cf440f8ced066e033c0638335034a04bc529895305be07241e084710cd2046c5d9893f22924e2c83746dd825e1e3c64b8a53115e2edc3b0875f05ea257c389874b176a03441dd8871167a0c4c5aa8431057e0b4c2b7853f14224dca0acc2cd177210844448c9d0f822eca068c81f176e0b345dc8b3d14a62dac0ac814d01a2287c41f8bfb0b0a1b1c5d98f3916a9180e3a3882b0abf22bc5db82cd177204bc3c78713167a157c37486e70d9e17ee5918b9105622eca2afc84d103e0b345dc8d85107e27f450189fb197636bc64c8ee310ce0fc42af451585ce06442bd803a855b392466d80e705590a961898f3a84a705f4167851e825f04bc15241f38dae43cc33387a9157e28d46a9817d0b5904be4158713167a218444e8bbd216e22544fe8cbb03e63b8c09741f38c4e2e82097c25310c204bc36e8713167a294c85a889513fa280c4fd80d1197636bc64c8c1d16d6383c30187470e761cf414585fb05a621a41f183db00ef0a2c14280770076145484781f285a7294c3af82e5135a0bd443090b50c221d5c03f863505a51d5e1d3855308ca00ea2fdc28b050a0b345dc816d048200ec5aa8515211e07cc2fd46039976218485a886710ca157c3ca879b0f3a2ecc30183e310c242d41668bb90fae1c4c59e8a5305ca0d741208b551dd20f6415e88aa8abf218485a82cd1772207c5298875192e180c17a855f131a01fc7ea8e2c84a72ed42b0889513fa32ec6d1861104a5157e0be82e505ea0d744998441228643f406e433b8e561cb4336852f0abe1d5c2864253976a04bc44a89fb19323594317865d034a0942097c7d7059a2ee43898b3d0afe229c5dd881f113a2ef485b889513fa280c4fd8cbb1b5e3264771812f176a333c3a58e511b461f9c87e83f101ba0cec499412f8e262cf44538bbb113a2ef41668bb914a622540688b6b025e1f5c129857f059a2ee43898b3d114e2eec44e8bbd112a280c6d786dd14a603445b5812f112e1fac175881f1d1a1e743cd90b713fa) (ReplayFast.packedGroup 6 0x85441c80f7072e0dba2a7c6cf0d4d14a642c8878818b277406240b7956602dc50f401f803e1c4a22ac01f08a9145600f87188a23007c8ff4507803e196a27ac01f154504b600f812c80ab007c02a44bb803e3ca2009c01f0025121600f8e2a88cf007c815445b803e4b6a12ec01f04b902ee00f80ba883f007c68c43dd803e264a12bc01f04ad0f5600f92d28773007c8e143b7803e1e821dac01f24610ece00f9216867f007c9354323803e47a216ec01f076d0ad600f83b88523007c5964255803e2f5a11ac01f076508c600f8b5e844b007c5ee4221803e209a0ecc01f17c5072600f8b9a837f007c5d54197803e2d1a0c7c01f1621062e00f871c830f007c5e74183803e2f120c0c01f0e3d04be00f8bea8223076c97d40f3907203fc50240cb8be617dc0bb9066818727ac68b8f8f111500be00f91011711005e00f81110186209c017844901e604bc0c080cb1ff2030c40a8833067e005c67c8187007615e46d6412f805e03cc224809306460722079c899003e03cc224883306e208840ad89471a1e08641b683730186205408883bb005e034400491af154620fc4fe8a0319d232ec6d7812f150e1e3c35c87c9007604e444e8b8b1b0a48cc30b861507c6349c148806f0a52122c24692d1064e207a0adc01f26bd04be079844910660dc411089ea81e720cc2248371005e04bc00f80f302223764419844906da0dcc1b881f70012343c1128ca9113246bc53a801717d61e3c11a815b13ae284c91983e317122e046938c9304e21cac5e5415b803e35b4672883f1a3103ce00f8111106611241b6837101860b741ec833f104d030e2248833005e030c04780f306e24c4c16e83d907c2371c0ae814281e720cc0618819005e024c22481c905c216fc54340c38892056c1ed83e3018600bc0c0818f04e2044407981d90f1e0ad2079c02f0892030c0c080cb1ff220cc40c8183022203cc1c685bf150e480400f804f21d61eec2bc856f0e2e13f42d740f3803e00bc22480c30302032c7fc815b07b6119c1b98833031e20640c18271037e0ee4079921f21d6062c00b415b805e1124061818101963fe41b98833031e20640c18271037e061c49f921f00da056c87589a5056a062e00f811100121e3c3dd91af26be376499289fd13aa1cac5948bc11e1a2d0a0c1c02f030633e40cb893e830711244198adf0b7e2a1c1c5802f019634dc0c781bf0502060c19e80ff0315076600f8be317ae31645e24197889220cc56f83970b7e2a1c01780cb1a6e063c0df8187034e057c0c5c7ed243d060668781970a0d030e2248833005e0dc406182190422343c44c8a751b8e1a0c0a140c390662064419844906e200bc0618225025f07040ec83e1113229d2061c01f106611241b689471a1e030c097829107b20574233841f071a02ea097c449128e20cc1b68373022200bc068806b0286062c54387b5113a46bc0048b8b003e2a8c5be82db0c263612088c449106604441b8812f1b1e349c67c82dd11c620ec0c08231044a30cc34d8485018508c6088844910660dc40978d8f1a4e0b7447181811076400434a4181913204bc6938449106604441b88d8f05ba0a44035806f1076238c67c836d005e060453a8703028600ec80082550d2e005c64384a6830304bc224883302220dc469382dd030200ec3e482b483031124419811106e204bc6938d8f05ba0a44037802f00d618b440a8cf90122217c0c581810a522a1c35c848b094244a2097c449106604441b8812f03820b741ea8d0e825f226422483e102ba20cc0888371005e04bc8b88219042229d400b8143007615ec2bc80c30ba504be44c811108920f844198371005e08c40ec812f0126266c1124231906629d45288c42825f20cc2248371201e08c2088c449005e044409783d8822304440178449032e0c8e170823085b7007c5c441979a1e0a44035893e82231124017818f050e04420c7d19d03b1044600f802f0892032c7fc889902220e340cb80bb031d065e017844901963fe4088838d104a27ac44e8a87113206fc140803b032e44ec7ee87ed0a96481c34d419799f202f4414411193d622745438281005e11240658ff905b603cc088819700750b6e00f889913d6227454381bf050200bc22480cb1ff20ee48b4801f0fa22e242bc85af1eca1c346fb90fa856b27ac5434235803e1e3c5f1844910660dc41b681f7201e0dcc3dd87c917be2f447cb935a83b30f6416d83e0832f1fb419e9243003233e2004c0091ba200bc8fc4009801242dc06888510e2905a639e80770e75031606c80c4802f27ac445401593d6460a006c34313c1002601783b5002a04f400680e3051a00243a28e0115de2b2c290888905d2116a004c009005e0ed400a813d001a038c09b85a5002e1ccc91e401798423e44038803b23aa37fa004c02f00120052006c639005e005429185ab0c0e00260068008802b005401783b5002e0f7c2b6828523b63e8c2b94017805e005c006c84d001a2e3200bcb8b002e00bc1da83f921e2146c63281d8802f007c01783b510121e3c00b851b0a421ce439983e107be48244448a9b0a2a0f8c7ee803b030a111c8ff85a50c1205a419e87bd046a031406384bb005e35e41918b4b1792065c11c4235803e16948ff802f076a2b5c9cd81f7046a213419186df104e38f211ac01f17c62eb42ec86f11625))) (q (q (ReplayFast.packedGroup 6 0x4c3c15d8961042611bc91b845d0c22141c37a8d710c1e177c309888f01c22452490cedf0a2a33140ec892f0a22083c0cb8377031e06941128d7100e2481c2c4860f0bbe1972447c815111e21322efc62f0c8e184c4a441458a2224bc112874700da01ac0a282eb114e1e242888507114e0764004820f032e0ddc0c781a51ae2154c3208535030e1e544908421084e10b4217874906ea43c471d8969128a183c8458a151b5e1f8c36885de924321dc91b8a230c2236bc32e857f0fcd14d637a84cd1a29051628888a706e61444107806d032e0ddc0c781a51ae225840358145062624bc1128cf70e8e141c11680090f12076429a86c70e1a3f0c0e481870f2a21dc5108a1f144625346b68cbb1b5e3b8c3f187e10b0614f410386ab06c612c407289208a6b0dcc288820f00da065c1bb818f034a35c44b085070126190429a87c1128d14d60d2810b030e0724368879510ee14d491b49618842109c23790f10e91256e290873a92ab01c409b8608928f1bd4378883522da084c68b8980928b23fc426893f8a4224de323860689af19742cb856b0fda1d02136c4d70d5509ae28d86068467229c288420f841e1a0c1198230841f08c41079080845703d40cc8e6d0f4a18fc0c9401b95ae006a107c511041e22745b1420f846208ac2c5892f0a0e01342888d0906e621c410782af01ea2d6401d82fd04d9083e283804d0a223424118822b0b1624bc4539179042e083c912893713b908ae840892f0a0e01342888d0906e613f46b8826b0456085c1078b5913ba229c8c88937897a16aa115ce3f009a06940908d3102ce0abc56b822a84d709ac1578b5889fb2274288426b809a0694090826d0602229c8c8870d109613f413584ff00e2077424080d884db09b438688a7232124be4578510925704dc06846d38da61b3c1484929979a1d2c5e84923864e0e0c0d840d797aa035c5b8425984b22f821d7c839128e0eba490c6410ba1247641c8f991239247e0ec88a705b52476900836c923707a41c592608b9f20e43868ddd1a2e173c70b80fc922b038c30449118c8a19720dac1a9036a345c60b86ac92170e340e14321864214c22f1c06f00d6178a267c01d0996345c24544898ba21224267449b8dde126a47fc61f0c4601c247dc13d07b523ce88f80e291e3188457b48eb8bae063a474c8af05b52396820825c91c70ddc0c74487890e3cba209c2db115e22ec45381d8869b12942094305a38a15e4887830485bb0d241a681e905b9150e1c68fdb0d190aae2b786090a860aaa165c8370432489a13cc2cb04f113c668b84f10b9900d63798835052e3c742628f8b006923862d28e3c91b7209451e48d98a02181a46ac1430032036a41dc3df1b7e20ea467c08f107601d2466c82308063fac66a80bd06920d341c581fa918b169473b80f72582221631f86470075218e1c0818e8d8b2e1c50d8b8488a34d0c59586ed1731030e44280c2889f184c4318ba71ca22ea2061c44f08a220cc266927d01861b1245fcecb0ba522ee12a874b044922e64178fc9002922d607280f506be448c64048b3898a35746e048b18de613148038de2915b12dc4ba8979079a080c1a148ab9a2e0b7c2258e3a9153184c2cd8cbb127a405a445c6930d361c344fc44f389e64aca43ec59b1dc229023e6c6f9106e1f3242cc837043e1f3229bc7e30a6e1fa20f8ce3f0076130444081f085c73c9c1718ee490a30684311865c832b38fc02c40dd81ba0652065c80f01951e16265878485a31ae416840338de600ca0b4caef02d100063a580008ad349d42b4484f906a457a316c83513b1183603592408bc7178c31640198bc600620a1c5e3028514962f1852481a3183406846078c0e0342304c60901a104ee09d80d081c7038c0684135826a034228ec51d01a117fe2ff80d0826304c40684137826e034209ec13d01a1181630280d08c7f18fc06846398c720342311c62301a1188631080d08c3f187c06845218a420342323c64701a1144e28980d08a47148c068451b8a360342426d1db01a116962d280d0904f21840048868903f21840048c08901320d400e84cb21750ca6427832880270e8c00940cb9012032a061c83301850a961bc82a483fb10b40fe44919f82124240bc6131d491f4642e910685a34bfc168438f80120e3a236c82108d91ef641b91148f7720dc95b47b5a5e207623d0c8212151031668b80c48f0f20d4461463b8e0e4cfa1b3c83906cd14ee012863a893720dc24d41418a760502346c38d186d01d650580748ad31cbc8b041178e02045a25ac6d3096900a601485688acb009c2b2443d887a41a2328c6511b71163637c858c83671a340d94745904a332a39cc7011e711cce1c591848e3f20546484079804e01e238ec08f18ed0c461c48310843b205c10e47198de649c238bc38b21991c562a08ef68e27209480c47038e1a454a364c39d17dd0bfe38882fe8d871b1c3644579904a3fda089c1130d850e5e1cb857880ef0a3403b423d8ee608f2378c8351ee91b7e32582248d7f3f140df46b9a5960762341c9bb0391196e94681828c1f268c0df41ed83da1d2213bc2770e91182e91782548b7f2fcc0df45af97ea065a0d8c1b1052116ae25088f08af7144471b8b37070a0854580457981ee25aa2b9c60b01a115be30780d084871c44386906c842b090c68b8e771c7e) (ReplayFast.packedGroup 6 0xfc417a45df830e1bd42ef441f803607641128117041e141c1b985150826368c91b8a13142a0d546b68daf083e1f8c37a86348d07160400d820f032e07643f88749022e1444031850706e616ac28a8413129248dc216842f0a3d01ee00d820f032e07646b881170a2200240e4822500c6141c1b9807b0d8e1b4422d81870bbe14542098da3129228546d786598fce18d617582c304cf077410982668bbf061c0ec87f10e923cdc2ef85f183ba084c73945df8162061a2b5c005025502c671f80b0858718bc058cd1701c220d44c0407b8fe21d240d28cf7020608b475d84130eb2060c2d585cb00f602c450f8a23197636bc768886881631e6443a86330c6215aa03dcebb08261fc43a4874b0ec21d7c1898cf70842222443b8abb0aa6288450f8a2307e225346b6893d1b5e0bd417b80610fd223d44c3853d058601ec1b18d77051a177c39d87c1030e080c25684830796143c05885f68bbf423c05480ea8b970c041fc8285146d16ae0d28589111216ac1fc8e268b57069447f85990a3643c408580708b334c147f0803b109a18fc30345898a4218347f089448ad73aec3b0875f01020e9c49a82f505e20fc440d87e88acb24cc4d782f100f6152603f863488cb172c355445d8f3a1e7a1d9c7c112b50e6684588650b4a18e430892ad0c0e19742668f0a86f31cec3b6851b00e105de0bb83a700d204a42f883e712090dde71f8e4285272724506857f04873264661865c8037083c1bc801b04662d2200dc1170a22083c1bc81a50a0e41f4430892f0c1e0dcc2ea86831c3e3854157801b20da090c0b2c5df02c9067e33b867f0cca0a8c2b240638a22045c4578062832320d468a8c8d0b99045e107908111c6065a031c0630a2245640c88063022e095c03181170cb60a4c402880b0cbe067c0c3430799d20c1a1b0ca21143e36d4183ccbb0dca19fa0cfc4fd1ae2018c0c88117032e196c10785070a220dcc4538221033e0aee32084cd0c5a4ab41098d16833f229c0ec81a50e4208942c4819f1eb6119401d87c3252a38f2149c0630322116c08b820f032e0c4c32d87470a22229c00481d9197a14440d2880b0b32201c031819108b6045c112865b0c1e095c2cd8ff50c72184432e86070ad616220cfc747052601bc18082bb08de25844448749029a0fa49758d9f1c46287c92d8a13033e33740bb8a970ff209ea0cfc8a700121e620c8c511113a141c08b80630a22229c0b5c2af076905166748cbb0df9045e031820f0a0e0de483e89ef04660abc836410b826e15b40b5884d01b2148c0684063841e018c1bc907d1696042c08b87691db63b7c30785070a2242040cf837308ba013470a889307324c2425f85aa822f042c283820f00c60de483e8b4b210205142888ed9211a045c4f7410b8c1e018c2839081028a14441b9810b1dbe067c2ea86830e1a0592085c20f00c60de4283907d169642042888515021622bc0c8934f101a0d4c0828a211ada153c2ea8b41055e1a0a085c507060e1a0c386810a860f1754031410b841e018c1bc850720fa2d2c2138b3521020514288837306c20134183877d022e042c0cf83fb189d0d8603185110a0e4204381804d1096229c3c441918a0e083c031837920fa223428a8b4b21021d1c28888af269e04145108a231b5e175434181910cce0abc5a041918a0e4d3c10783790baa1a0c3869081009a35b41b989050b320a3c5a085af0a9e314c3f14165809a224c49081210076006c0b28c4e80c71444457823303b213f400482251ae2083c0cb8377031e05143a385070a220dcc0d2819100760bf41d98a1f00c611bc210836080c70dcc2888747032e08cc00484fd03b2083c1bb818f034a05140c8803b0a0e0bf41d98a1f044a35c40318749084e0d82031c4fd046635c43a381d900c60dcc28881970012083c1bb818f034a05140c8803b0a0e0bf41d98a1f044a0fec8788edf0a9225ac28a43b399760534433874907c610dc237436190f221dc317878f0f2a258a0c8c20f032e0ddc0c78511034a08cc0ec84fd001208946b88313028a1d1c283822d02da06441b083e3116e284c506894d19320ecc3b88edf21e205743a484271c4614a47b78e8719ba18bc1ba8193122e03947d48362876713f41198d710e8e07641b083e3116e283464c82bb00c6083c0cb8377031e14440d282250a2a1e246b285490cb10d862888507041e05140cb8377031e13f46b88225046600240ec8191034a1d1c1b98e2706c23b7c0388515240e15244b58a1f19760ecc47d908b037d25ae32c8d6486c314441b9820f032e0ddc0c781a50a0e05140478e3f124230bc1b04191884222240c88749029a287c43b8e870f1e258e4a38186924303d444947cb8f9649d22cbc04d0e1a13fa2c4c5490b2d0516288889d06e6144428381452102069430785890a2a3b7c22e85df809a1c342c58e151c3a395a2c4c60f041e05141bc8511114e2d2484081a51ae224bc9a78721237e177c2c490810a0e1444381845d8baa1a0a0a2cd71125e083c283851106e608940cb831306ee063c0d28145198a3b7c0ec85150d9a11740c3860f0bbe24842c4c071240e162432e49218cce1d1c037830112c248dc80e83bf0c22184c2cc88d888bb35c44978edf0d9a145466281d90a22083c0cb8377031e0694112809301221d1c28383730dea248403787030602)) (q (ReplayFast.packedGroup 6 0x2e1c16d812f080a2e140978dd9170221542318b830af62cdc0ac8bfb0b3608ba15cc8551d1a3efc2ad84990ab90a060f786c509ea0ee416d926713fa33a44158b3683df131415890ed0e02191471f80e11c623fbc99a80fd05c21c9c1f0410f8d8a157c0878463025e2e1c16d8dd9170a2e04201882303de04145108db519ca306c41f81c5242507be42a8403104610847f5836b04e22e0c93d89d71b6a33946378bfb038a2fc2087c40310460a046f681ef149a0d1c27e810f1cea110c76193931a2d07be1408ded080620ec15c88cf00e241942c8854d0aae34b400c870103dd104e3308c1a8503100c4118af711e219541408d171e3508be42a89fd140627ec67489d5045e36bc64c8da70825101628e8ba6853b100c57b829d0ae90b9e31085a50aae17a431c860906ae148c2028285027a00ec07183d905ce4b522ffcd17104621bc314862b03be3fa2154c835088a0edc3e084cd108e18b2053c8351046100c1548819014e345c1468df08bf7236c6f140ef8c42155c28d80ee8553208c20182a88bdb20e42d285fa8bd318a431c85a50aae182428d813700e1177e2ea8b948b7704d4304459990a61fa2053c8231032029c68b808d051a356a2c4cb1f042a2d422c0c28d10bd15c63b788210b1218842b885990a3643ba006c00d0f5915c6310886e85971bd43978bf905ce0b2a2afcf1105b5155e31c86210b4a181a140c86f0c5218ac140451d90aa26cc5d18b3b0cc215ec41f8d6113fa280c4fd81d3039627546d78c9908250dae77288cc856b0dac07b82b4883f107c47844139aca04143c9900b02fa104a28acb5116ba2d6c6a28b528a0f18f43ed44fd9b6e02f473544e38ae2460226fc92505c912ce18b85ba892b27746ce448f8abe18da23dc5190e75083e107813d0f610bce1798b38883f04dc662441384f2318a1cdc1c10735103e2078be087ab4b843a742d981a23a54304428185024b7403a801884cb147449b421183b6084456f836f04ca063416c845886c321fc16d43578a42181a1aac6f3098a42ea198c82520690cbe28d8742860f184c663416982d23052178d2bd0fa60b847be423387ee0ecc79b888911f600ea107c13702d637bc071401b8a2222bc00d416b8a461cea08bc14d20e5006e00d811709fa35e208bc01b046621c410781170a0e05ac10781170a0e14441b982c18e1a1c0c02681a5109605940384293932e241475185bc84db166c2568d80842701348218892841f14444538046828b0a1492c88890bfe4e62045c5211111018e71c80630cd20f2a031ce390d4e1a9410384b280b7120c23d83ca808f13f400d81d9001208941078197062633dc03181170a0e35c4023878f0d9a1e543ce879b030e016c32d8759106a0aec0458749084e05341f492eb1b3e287c92d81771425022e5778f371a2e0dda03dcfc90d7a084c058405b8dea1cec93786970d2607744098fc90161011e6b8801b03b200240e48225032e33dc0318117041e141c288837300b6184402386c70da2116c0c3807b0c1e186c309861905ea022c121814510ed022e2838063003607640cb8a1f029a1d2431c808a828b0764309861b0012089467b822d084e10b43a481450c5e21d450f8a23197636bc51c853d0b56104c3f341458c2209b4045c88f0c0e1824937813d0d2e1a4c0ee881321b2245203dc6d1030e1b1c0ec800906e63b8c3b08a15141a36bc64c887509be1962023c05b0c22045c28881a51ae2006c0ec8009039208940cb807b008e0fbc77187610525011e08b85111ae2006c0ec819700c6141c1b98047143e288c0a68daf0e92022c3f0841304da16aa045c01b03b2065c6b88047143e05343a48a231b5e275451081170a220024031820f0a0e0dcc2c0858301160514136c613037d051600d8cf700c2261c0ec8009041e065c1898063022e141c116851106e616ac1e9851508263ab4997850d0a7a0b04396408b845a0fc430b81450115011e30881170a22069400d81d90012065c031820f0a0e0dcc3cc887510ee1614317842f0e92155c1788cf7020608b4136804685e318640df426d87e2185c4e481458b56104a023c53d08460bd43f488d1074e279c023863112f6138c2dc83d280f7016c08b8511034a35c400d81d900120724112820f032e0c4c67b8507045a196c3ac807b13921f84198832f07de0fc44f389e513c636bc6da8307028a326475c848f092a202c332887510ee1c8c17b85e906ae237c1e5407b83b21d643088009039233dc2bf85810b0601ec04583f105ea090c26d836084871e6443a844110ed022e4338e09141a32643cc887701ba10bc045407b83b2002477182431419016e6b8801b03b200240e48225041e065c67b8507045a01ec2c0858304da196c1ea875910ca48dc5098a15085a10bc6da8daf01020d743f1893505e2016c12b85ec84db006c107819703b235c43f88749044a018c08b850704da1b1c36887dd030e177c6c382c303ba377438e82131026489a136c01b044a35c434185830b020764004820f032e0c4c67b8063022e141c13688751292119c5108a1f04aa0fbc1f88d6d127a177c17b80611c7212b44c38483180d09b600d82251ae21a0c2c18581041e065c0ec8117001233dc03185070c66107c2ef835504da272c6238cbb14463b8c46e87990f1a21da1aac355040e48dc55d83a70ec2) (ReplayFast.packedGroup 6 0xd3446d401f8abe029c4108045012a0164039808d1f4e2e3471b885d1072118c99b8b830d9e134c64e8dc9140610843178c471b062cdc25880530ba22c6c07b801e811b0164022883900e6157c053882109a202545c380ef1bae4ad4231808d170503be36e868d0efe129446d408d8d9e21742698c9d1b9227f450189fb170a05f431789d5188e326433387a91aae360c0fb82cf09620d0c28f85c912f2345c25b821b0a161cc202cc04500e6029c410855f0e1a105402c876f0bda41dc2e7818d1ffa12f42608de90a4901662bd885d05962e1c0468baf17b62f4c07c8f930bb2166c58a863900b102362bd8b83170e1b3c231885d1b9218bc02c91b6808b01cc053855f0d0e023408080451bb603bc7d3810f16c62f4c9598b30821f006c7178b37193a4b3a077c045003601cc2af80a7011a04043b788210e1a37740c690770d260f8c6f4886d082e071425087a102c603bc416864b08aa0acc5fd86cf13f637ac64c8e87169503be02686b0808b157c0538073011a04043b78687008a03bc363870d06c220fc4fe89fb193230745c68b871c5e4d540a48c9d1e0218cc5ac840516dd04063b78f1d0de6131441a81a30f8241dc070832d094a14947fe408d80e61a1c053855f011a043c0808b8d003621745c38c9d1705043e3438b8d06c221742318877144233942698b828203157c053808d00e621743438a5d005e04040878baf17c22d8c5ed8bd316f2166c18d8f92821f118c43b8a2119ca20fc2df85d90dbe3274585410183d2297438688210c42169431c8609017a347c16e408d9e3a1bcc26288350d821e0c94f8d17047e024422181010f02331431481a10fd901ce05388210abe02343b7810f053a0ae47b080730eae482404382df0fa901ce0398571036a3c648828628836b43bc20384a508da00649c5408d814e023413481b5073638da0dac269014e20842af808d014a02540da82b5175e2f845ed8bd317f61b3c5018c471b060db446542b59072215c1b58b8317f61b3c64e8a030842311c20181f7056a0dc2201cd5717090dae231883917aa2cac5e686d709a6280c4fd8c471932103c6ac8a3103ee12c4210836b003d06d613480a71042157c04680a5012a13445c68403064e20e41a783bb10ae06d45c18c9d08423b9466a80bd0e3e230a0dac85708c62f545d48b2b179a166c36b84d31b9227f4501862f0c6218cc3fe8c47036a43cc6ac80810686239c4bc862484d302348db81efa16611140ca40a58b4a021a04ac6f3098a35746f1408d8abe029c0528095003602341b04095971a0254052855f09a2118c5c38a4716fa3d9c5c28b4f17062cdc64e866717f61b3c189842f13fa280c4fd8f9314b2311c64c859d0f5222b4352418d904221bc20d8694814b157c05381a3094a43bc0f740958abe029c20181ef011a02545f08b6317b62f4c598825923c902562318b85170e2d3c5c191e51639023620188210e1a29740f482dd017a33541ef8dbf011a337c04a80a5007609a40c685d109d243ec735869683df1bcc262883503de38646b444158e1a4c821cdc3731042100c1cd8349068e375c06f883b03d6078c46782d50286107a039c76f10421c3470180728737100c19841598b2212940ac42b98ede20848a3873d0c52222c9438f18821f029c3b7829d1042157c3798aeb20ee1294877807313f215d2053c2db0abe043c053837316fa2e345c0857b10460ae412d85d91602085420a8f270d1a1dd41cd42b98af62df41b98b4f005e21fc35782af0eea2e0c75b80ef0572197c42b859b16ca39549aa42e79636085457f42b99046100c57b82b9068d029e5c3855f021e030441f8a0313f6311c64c8b7d171a2e04053834f04b62e0c75b89f519fe12c41738b6526a618bc2e880f723690b9e41f89fb19320eec173885714fe21dc43a823782fa14fa053cb81171a2df42af810f018220fc4fd8c991406311c4fe8b87169e11fc2c28b6505ce215c53f859b0f3221dc43a817d074e0dd40538b830cbe0d6467f40a792ee2e34173885716fa291c67684d10d3a07bc05384b9163a2cdc0e88425046d11fe5a78b81171a2df4523855f021e030441f89fb183a32644fe8ced170e1e3c75b81cb098a20d42098b1d1f7a21045b2873d05ce029c3a38857166e09040e88f0d08ba109643d83e6865b169431c85c884b70cb412d87c31c7d104e2628faa84b70cb412d8e64880b1764059436d83ee12c493b836b907203dc5fe844306e20ba468b432d898a357c7908d171c7e3c6a060c6c7025e13d426282bb17fe0302170cb7314c62d74714831b1e8e0b82173c5e90eee0b9a170c49f12a50ae60f28628850314dc2cc40a3874e0d7417a80a3093236ea11bc59b194233a44a984b3092611fc33d85e70659056628d8550821f157c087815905b508be2d28f1a82b305645c641cb898a08da0acc159170208bc42e84d1148e2df47588b85170e1b142bd8b3716ca19846b08e8d107e12ac7df81cb0ab227ec2998493009214c44c542379fde38fc158415997020564117c12f09ea1b6c15786de82b321742688b7d1d622e145c386c516ca05645108a1f144636d467289d51b5e1d442098bf718be318c3f087e30aaa09d41398049046e10920acc4d126aa04147b78839084210ac77282b906e6375c1b6912f01fe07c2087cb8d0d8a157c08782810776))))) (q (q (q (ReplayFast.packedGroup 6 0x263c51c82f4841f00241d3845d0ab6286204ac01f1b6a0764774820f05220f8c27c4031803e00240ec875925d6219c3a483e3086a083c04a83d9137a09541388c570061089e00f80471af2060c0ec8039044a1d640df82211976422c470420f803e076477480950522163c12a40a38012166c0ca4047803e00e40238b7d0146227470d40a3808e2e8c59d803917521afc051801b06b20e5c49140a3803e00245d68b3b16fa1d64527881f17ee27f450189fb19d232ec49e814d0652333464c898f10ce2da41f883fd113a2c848de8baf1e7a3c3416283d305ea0b94405880d0cc613ac53f83a712fe1ee428780ad0c6617e2023c047170200e402380a3014e22542bd81ef0c26207c5c341ef803e2e2a053c01f044d028e01c80470146007c2bd85d5170e207c5bd8d97045d028e00f8047171502567f9884d1c760a341ea82e8808f22740538d33003e029c04a84170072028c0238923070a1a2493f40a7803e002401c8095025e105c26880a7107e028c4fe8a0313f6295c5e38bc317922efc65d8daf188e32640a686271dc628e47c08c9d05ea21d40be895f020e10c42148441241e1aac3f4867104021592083c00900fe3f5414040a7803e00e404a84170036248c1c2810724fd028e00f812f107e27f46748d25014605342ec925124fe0ef491281ef00120c4c41f89fd1976189c4c789fb183a32645018c471b5e093c1208f3b014e2f343ac8a3905ea14f422e87e2814f002438440a3803e0024097883f13fa33a469289fb1932280c6238ced0f2e2f7c5f38bd1192621dc68188750cbe16a4107817d0ac6028c0538ea90b59025604a82b51a6505be004816e856b007c04a841700720ad40238923072e097215ac0090072025422d883f13fa32ec10493950baa09743ac8b9f034a0e6204ac01f082e00e426883f507722f1c5e18bc9012a2d5c9508371072620fc2ec82b509e90e4e00f8009178e295c4fe89fb1976326460e8ee31472405412082f5241e117443a8631045d025641b85d9161222cc07b8393012a1acc1b743f580361ce449143b9882e00e42ec822f0b360ee41fa8613103e298c14e824f16550fd6004801f09a229ac35c8bdf17ce2d84589883f06260abc4fe8a0313f6240c59791b300a633a46768ccd1cc63d8c3dc887b01aa0fd21dcc01f04b6149c8d784f5077220fc4fe8ce9259a16e440f92ff0f69105e00f803920da2d2c84b801f00722d2420b801b0bb22bec1de8107145a2cd220bc01f167e2d2401c8b45103e184c117440d862a0c4c3a483bd046100e601c88e886e300241f8861b01aa3d0a11cc6110c2618e41b880aa841f00243d58ca6807300e43ff415380120fc465f8153047100e644c8038834f04dc4df820e807300e427040ab8b4a18e42ca865d0c1222bc0d340398072420c05592f30412177c206840f107d10364fe8a0313f605346238c99183a09742ea8277173e002465d8627131e4bcc6748d250cbe1ea42d0824116a20ef45bd4209803e4d12055c03901561b2c4da40ab8072420c20b80ab081e08240f7cbd30cbe0024537883f13fa33a465d814d0b6e11e44c7862716f20b94204895306260c645b1802903de3af433d42098012103c01c883f13fa280c4fd8ce9197616dc6238c99183a34944c78627049e26d432f88c1140e1ea417c82e50b42246420482410412254c65684b10082495458e83bd163102ae00f8be717a2007c004865f0d9629ac2078103107e27f450189fb0b6e311c64c8c1d0f52106c4a9859b0b3e103431c837116c20904055441b803e0c541898b7716c20ef45c544178bb227c2202c5b90ced00e647487ff003e00e420b8405081e175402c807b173a2e4c5258b1f049f002437181d1049e27f46748cbb19da16dc4c786271e7a21ec172802910b501ee41a87af0df601ea20bc01f001200e420285d5106a01645ce8b930c1603c43308f0d163e1bec1cb8d1516a232341898307082b18e42d285cc881f22bc2bd44058072175459c80599cea1be481787b7043900e64748ac3080a103c00f8bad174601640788f0d164200e412e4405880a103e78a825c880f148c26744058e1e00245618835080603c412e85d9098a044c586832d062619841834403803e23ba117c639045d0026004801f914e007a165c815059503ce6e080f301290e961cf875287373f8c1b343718b4a39da1b6c9db1239058e0b18b52828b0514290860c86d70b8c41e8f2686c3276c508408d9a2e0234079c0f30aed0d66582838516750d5e2d2834b910a0d2a1a6cf7716990d2e1ab8609027a00ea19cc5a50a461e1424542ff87ce19da165cfb5110200ea0d8cc4503610ae63209094856b2c241578b92853b2ea436f85d5055e2e62060c0c108b509a65d38d63020908fe6b28c5f0c5e236210dc5410a4903ae1e680ab91ea0e9c07580aa836b1efc26288b50ca50656256833912a506363409167003a14920b1cba516422ea48f589b719a105261c58734821f20bc3df81330c9e1cf4420908724de17ea00fc891003d04069bb8a0281df036c1a540a7893e0d6204ac4c51abe3702046cd17043e357c20986910b8244e40c0401f9146007a039c2ff032900e61588039039501665d386611745011609e863f0c11007e16d80a71042157c4308073008a016404a801f074a4d9c4108095107203bc4618d170bfe) (q (ReplayFast.packedGroup 6 0x2aec0f7448796422e9c36b863e81574b0c05588e8815f053450f894b062a109c08b84910e7e01a2055c8af03de02ac84488af03de02ac2d28639015e09dc0a689fd143e20fc3e8825d1cee121a057c8af03de02ac2d28639005218ec13b814d13fa20fc05793808c771c1c32d8043029a27f450f883f04ba085433f8487017d02ae4578b37115e169431c867b015619dc341883e815719ec45780290cf220fc31d814d143e1f440558487829a287c4a583150d0e19fc5ac846d0b86090428f40ab8b4a18e4039883901560cb42e6861f0c46121c823856e8c7718e431d467b915e169431c8679107e19ec341cb65170602be31386d716322c8473b80ae8cf722bc33c883f0052169431c863b0cf61a065c1867f8c4e2d3a33dc5950e0a1da488e88390596206231dc59516d2010c2ec91c515fe214431d467993fa05345b2467793fa280c4fd814d188e32645b78b1b03e62dc232dc769201a3cb232cc6d70daa2c7a13ed0f100e209f469a44e5854a0904272835d0c620fd232ac1f315f1194e20482050d5918fe41f8a0313f6311c64c81f28c7b189c5a84237946a354c11b8d568c6f1fd432e423f98ae08fa31ac43507b118ae3198528842f085c3e1843705163d62314c4e506ba10b41f84627829a252c08b86a12045065641c8ca9087a4802004c00903290b8600482e084db0024136429380120a4a121c0090485178e0048798860f0024183432180120c821ccc009073105de004817680b7002402d401f803e178a312c01f1251188600488dc8c3b002443e460f801222a22ffc01f24a1005e00f8016867b007c19e40b3801202ca152c009054907f600481fc80430024010433b80120cea2fdc009196507ce00481f28bf3007c68045678012159a2fbc0090dfd17d600f87548be7002437b45ed801229da2f4c0091b09179e0048c1e81bb002406e45cf801232722e1c0091e7509060048240871f007c1c74069801201a22e0c0090f5116fe00f8a2c8b73007c3cb4065801201922dbc01f24fd16a600485c2895b00242564467803e119a2d0c01f187d167e00488488b3b002465f4599803e365a2c7c01f25fd15c60048a388acb007c97e455f80123d0a2aec0092351156e004927a8ab30024998455780121f7a2aac009139115460048d728a83007c912453f803e46fa29bc01f1c3514ce0048eba8a63002472945258012354228ec01f1d2d142e0048626876b007c1da42d1803e0b4227ec01f235d13ee0048dc889f3007c92744eb801248ca270c01f2451137600f92628993007c89544b9801213ea25bc00909910c8e00f8322896700247a044ab8012414224fc0091f9512660048ff4805b0024016449180123d1a245c0091dc512160048f948477002411d447f80123dea236c00919b9118e004890488ab002440844298012240a212c00912a5107e0048daa8837007c69e44178012156a1fac00910e90fc6004887687ab007c44b43d3801217d21e8c0090be50ee600485f68727007c5ec4381801221e21acc01f16c10cce00f8b488653007c58942e9803e2eb2162c01f17bd0ad600f8bd08547007c5f3429b803e2e72140c00907a1093e00f878a8493007c5e3422780122192110c0090e550766004872883a7002443341d1803e2cba0c9c01f16ed05fe004876510ce0a8c33c416f80121b2c41f89fb1932280c62389fd02de0fb477c416f801232ec64586cb0cbe1ea446085a107ae3e8204fc82f0e02027c22688b8812f002404b412780121d7c30a8d8481ab0ecc73040c1803e3cc204ad0790b99011e83c8192806300240aa87590062203433086651e8e083c47e892712b2259c30e805f04f60fcc213829b1c9100e6004881f0eb22fdc4fe8cbb10ce055436d8a7f010a18542968bf7140633346d789fd19d21b6c15182ef0cfe1fac12484dd1bf100c60aa867909de0a8c1e94029803e00e4023802902b60ed2014c0290036011c01c803109ea116c39c82da806300a404a889d0062025602382da8063007c0238d790036060c0ec8039044a1d640df8197044200c45098a0d1b6a025406081271016035433b412780123ba43a48315120616d425d40c1803620dc1b9833f21d23fcc10f884c812b007c11080470306065c0df8039044a006c6bc80311426265c6da883703b21d642cd8613012a1ce40e482571d720ccc2de409580360dcc0cb8291067e0e0467e80f7031d00c600f81d90eb2422c0184029808e056c01c8047005206fc0cb82db08b608bc004801f08b613d40c181d9044a1d6439c823106260c1c06084ba8053011c16d801f0012089c50f89e51296011c6bc818303b200e41128759037e065c67b8221049e284c6da899703a600a411883131e8e1e641b8820f05ea124430c84990b3e033c2de4029803e08840238183032e06fc01c8225044e252c4f28a1f049e28344a88a131af207643ac8029012a0f7406380d31cde063a06ac52704ad00a600f80090b3603540ec81970eb2074c4a18db5152e00a206ac01f03b21d640cb83f101aa13e41ee8ee9052100a600f8009143e27940ec8759032e00a41488ee90e920f741f48f6f018e034c067818f09224464483820f01ca05bc242842b024e05fa014c1d11d3221ec014424f803e00246bc81d90eb233dc313908b0062093c11883131e8e1e6410741d387de074c733424f8012) (ReplayFast.packedGroup 6 0x172206bc0d7004641f45a5801f0b5e3b6c27d862f107e28ec59a8085037a169473b8ac281af008c06b824713fa280c4fd8cbb19da05346d78ccd188e326460e848b190a2dbc58d86cf0236188409382f503fe376c5a68201256622745698b7902f219c40fe83a683ff1b3c09382f512be0d3c10980978d9e1e542e784fb0c6610c404b81ff020e071c26c86aa8237091c4fe814d16de1b3c58d89fb1932280c623889516f21e542e784fb02fa046c6ed8b4d040207f4152c59f0a3d046e2d288390235091e5368bfb164d046e4fe814d0086206206bc029004608b406b811b048e2dbc0a689fd107e260c135c1650565091e6ed86cf17f6049c0a989fd140627ec65d8ced029a36bc64c848b190a2d3410981af8d9e1e5480a81e68237035c014802302362dbc0a689fd107e260c0d782b282371b3c5fd812713fa32ec0a686210236084e44e8b7882372fec4fe8ced190a32ec24582f5126627ec64c8a03188e36bc0a686cf045a00a433987950b9e037427d84210fd20b9c008844108e2080c06440d7845a008c44a80d702362f4c5ac80af16dd046e6ed8895003e1b3c5fd815313fa280c4fd8cbb19da05346d78c99183a122c6428b4d16f240542ac82410f2a147c08d81e681af18e42d28e77056618e42d288950046007c5fd89fd029a2de400085cf01ae108400885230c0e15bc47f86231cfa3d8450041f38f1e0fc20ebc7d91eca220416584b1097a40f414580fd0f1e37fc69a86a5038a0f8c731410b875206942d587731dbe23fc1fd810a82cb0ea41604023803e1b7c00f81d70206007c5e68b4502ca248c26989fb183a32645018c47199a07cc59586d7077a2d7410081cd066e09042cf83750a56234c123938f0045075e44e8be082cb00a400f86df075206949ca870d02ca084a064c2f905ee244c0eb80c9079503a61028e3906be03a42f042518b4a09aa11ac4d90fd108764bb856083e72f345b98b2b0dae08320f3c2f50a7a090c3f441e187de075a0dec01b003e2d045998b45166a109c2e7419b8c26089c506893907a504766228863032d007e474840f003d04661f686172505023e25e84c113b6004200fc899003d01ce25e8e20803f00a400f86ef115e01cc322808f01560972007c447001d036621083f08157165426282b10619023e322808f0dde232441a8059033603d41bb80b10ba220548868057153e06f408c909115ae059c31b407380521bbc46488350f6e00ec24d92931a763c7410e8faf25322a7c11a825d0dde1bc441a8c8d023a173406c877d04a1007e00f88e880b70e841fa401f98f601cc457805b015600a42ca870503c20acc0f9801e83c322bc0f780290e0a165403988af03ce02aa00fc7050b2a19140cd80f50cba17443ec801f067a078403a84e913f21a620f9c645033603d4026865d003e07820f3c6450b322df42ec8b01033603d432e85d10fb2007c0f0804d09d22c7434986d70e8e17a20f0c84b15560462039c8af00e62e320d0c29b0baa0ba2080cb7b163a2d3c5c286d502020f92039c07318f503e62ed832880e722bc59b88af00e646da05cc40305d101ce4578b83115e07bc01480ab115e01cc02d8b7d01723a9c41f40b9877627f450189fb1976311c64c908b163a1d1c0f98b85054a1ec428b40738e0a16540398041098200ec05c8b8303de2df4523859b170a2d3c333831306e2118c22a83071442253c27286b681731da488e405b91d222bc5c688af03de22bc59b81e7115e02e40b680ab00b603e40a3c0910c8a3ed407f848881f32e0c0a689fd01f220fa02dd36109a23d4c5c1814d143e0c5429c8671064a267c2ee86131482157c5098a17004a016a05cc8e9028e420c05c81a10c2207845e98b79173e0fa436a859c83c302e40d08611115e4d842ce837904ba07849c0437996de1b545b340f98daa18f205cc0290342184405580b917a60a8c5a58b7901f22ebc1f48d070c3a071433382a517b502e60a381a10c2202ac05c9082857f20fc2f4859d140627ec1f68c47193214e42fe40b9805213440f38315029a0fa46cd8d070abe287c5098a17038a009c45782a50fa218cc7a986311706016e0a68a1f0a720dd44b488f707d20c547a785dd01721874335805a854b1c142ca87690f621a5440188810ff600ea0f3c8af16c906864578b37115e07bc45781a104ee05344fe883f27021b545bd41e1829a27f441f86d50dae189c2c441a1915e2cdc45791b7115e2e3445781ef015600a44578b65062a4d840a689fd143e20fc0d0862f07ea2e0c5be869f0c39068645787050b2a19740d0877d0d0220e473b84f1102a07848e28070815702ac01486ef03cd08e6117825c83cf1694117883504ba1e0c6468414815702ac47441578db2199c0ec89cb143e2afc0ab823683b332ec4ea822703b2184446c40aba586420c4578b83115e07bc4578b7d005600a405588af06f22df411c883f0bb21b5c38285950b4a18e45808b1d10a201040268597098212f4425890d00e215bc0f3813d270a038a11cc8af06f22df44fe89fb19763264152834f047202945c288270596259451a8d53148e0afc0be8476854b27ec64c91ef13fa32ec2858c1d1406311c5238b4f170a495c18982a512ca262452284230ca60b921bcc029015622bc3b481a70c72169430486110c4623fc1bc82850f1e15d41f083e30842))) (q (q (ReplayFast.packedGroup 6 0xdc437381ba816f045c05b878f0c5e251a0ddc83f024e29fc2ce89fb07d20fbc64c8c1d14860bd40bec5e304820e9a06aca4f16d22e3c042900480a70abc2294021834a040c0a28023005220d400f822f0b4a0cb420a84cb099a03d44ee8377036e114441f89fd1976014c5a58b1716662cec0108b3527260e6440c868f01aa424a029c01f004608bc0148835065a132c20a89dd0b4a13341bb81b708a220fc4fe814500a605345bc817d16c5014e0a2801f004600a441a832d099610544ee85a5099a0ddc0db8053045e09dc0be8452836f0ea437a82fd04cd06be00f864b003e008c0148835034a4e540c4ce750de63c74262828f034600d42bb9293094a14fc20d87ec82fb16941178835065a105426584cd01ea27741bb8889050e4e4c8aa83d9038a114480f4145804600a40748145158505e651d801f1db24aa42b28f3f0c2e14b20a2c023005203a40a2824d003e05f42ec8baf253a2c8421a86e902f105f61268af9162a1ba41068aff086a05e6083825c81d30934074881c828b008c014824d003e3e9c1de864a820f3c74083878f0c5e13ea08dc6f3105e0a5c78e84c51a7e1f244f588d6820f13143798d5d075a0eba074c6f31165035e53f81270311019624581ff0ae211740f340238046019405c408f9072023c2e44065913a035c00f8023058a0ccc0328923048e27ec60e8a03188e074415a86cf0b720a8c27d862f077a0d64100846515a5035e00f802300ca227426e4065804600a40b281a08047008c032801b1682248c1c28689161501fe23483d302520f02011c02300ca006c03f81b11b9603dc54f844313b63c1203fc215158501de41c808f0659008e03280231246019400d843506e620e408d402380ca006c01189230d120e1444e8b14804701dc03283850706248c011801b06e601fa064c2a101ba1fa203fc7950d9e0d3c41c82e7029a272c50f83f5192e14e4338862f0c66108456f8d170b9212c403f40a58b4a18e473b407780ee019203fc6ab0d4a06dc3bc40779246006c2d288390c7239dc196808f04b90196011801f01ae019451d907d0b5e2d045a5883f1db600042e789fd140627ec27d8cbb127a36bc6238c9902fa01dc0938a7f00fe2ccc19b8e39074e0dd4241895d012e029417a8d750c2e19a42ce850f02960ee2052c83f13f6326419b835d131624c41d3895d06ea280c6238e390906049c6d789fd127a00040d780dd0c2e1fa42ce80490296018c1dc80070a1d025e3b087e3053e074a03fc3bd158501de0328b41004641f45a5801f0b5e3b6c06b85cf09f605f441f89fb1932280c623842100022d0c0148077162e01fc599833704020a9203fc21311fe187c541814480ef00045a18b3b0052042c0dd402786960a1447f4025804a009c6898a3e80cb008c0528065113a01dc5ac8bd300fe44d4011806500ee02945ac889d17a601fc4c1826b005101fe189883f024e29fc0a989fd13f632ec64c8c1d091640541208e7a80ef035c44e8065014a0eec01186cf17f6049c4fe8a0313f632ec6d78ccd188e3074245862100ee025c598859314de2d8c10082f506260d6c4af897502f210cc16b807f1c8e071c35582350ac1025e5fd89fd1976188424589fb193233b436781270f2a29fc1fa8633012e0c4c19b8c830311025e5fd89fb1932280c6238ccd1b5e28fc58c82f512be025a03bcbfb13fa32ec310848b13f630745018c4719da1b3c093889d005219cc116807714de2d8c18984ad01922c540b2933c81930c4c17a86cf01d2032203bc22d17f627f465d8621091627ec64c8a031b5e1b3c09383bb0f2a173c53f83f50c6601dc51f85ad020e17541fe407797f627f465d848b13f632645018daf19da075a032c0a501ae008c00f8895037a296c5ac8bd30626080c1238b2713fa280c4fd86e9039a07f465d8ced1b5e326460e8065048201a4210827d174a15c40ff8e7b08ba090c2a990fd0e8e4dcc28d90f107b201dc1ed427d912a2f4c5e5847f0c4a21aa101c1bd056606f40148ba502ca177a0dec63901ae225405283bb00461b3c5fd8a0313f6311c60e8203037a2cc45b1859304020c4c95980e502f20b5c1ca41bd97f627ec64c8a03188e1b3c1dd87950b9e13ec13e85cf0d9e1e5427d817d17f627f465d848b13f632645018c471b5e33b42b8850b037a0c4c2168c830a3e06bc100859e84fb05f44008b530b3e10b428f420380462fec4fe8cbb091627ec60e8a03188e33b436786390b4a035c44a80a5005219cc116820314de2d8c189806504fa042c58a8baf14c215c40ff82f901d21d7213ec895003e09644438bdb0cce0762101c22d17f627f465d848b13f632645018daf19da1b3c1dd87950b9e13ec1fe85710a1606f40ebc313190606ba0deca3f03fe075a052c0d7014a0ef415940a581ae0ef4014889d069e0eec33980230d9e2fec4fe8cbb091606f40528621024e4ad45fd89fb1932280c6238ccd1b5e27f467686cf0f2a173c33884fb0c6616b410182cf0a9e20343348c8305ca255c04b80c915f1029601180d7037a0ef444e80a52569084e31c85a50c1204dc1ab8251127e09f2052cbfb1406311c4fe8ced0d9e0ef421a8001014907fe24585710a160bd20ebc17d12be26bc2a48430814b18e41dd825d014a075c58685d9090d06f641c84350722046e008843d032a2b7c71f84c71a2e) (ReplayFast.packedGroup 6 0x183c480823b07a215dc23e816d0ad623b2003cd79013602ba002c0211af2007c011802900ea022c04d81c9008e0a441dd86730d3a08940cb8cf7123e1b343c9879d0f3606fc2cd80af04620c4c00288730c66117404081ff14262534231835b03f223b400385d7079d001618983710c26166c3cd879d0f261e3c307894b143e124422e808111fa07fc5098a0d08c624e411d83d1025611f400288ec813720d448f86f3098a3e2c67881bf03461e0c360878f0c26129468b87b321e2363c3a38421246d011e01081970046022c7748231062608b403a80290ce6007c6bc891f008e026c45d8255016218c431981bf0c26422c1839237142619b4337842d128601541d380cf10f6243c0f0855e81630084023891f00b606fa04dc0d70dea085c2f880b104b9011e41a86f50f1e1bc482a8dc524ea133489f8e3f1112067409c8046811700a4011801f004235e40cb833f0e92247c0a6894b0dea20d41268231022e323c8114075804600a4010801f1af201d4366808b0776095448f88bb044a065c67b822f0b4a18e40e4809b05221bac05b831303fa06fc1b880c901a6287c5118cbb13aa07646d7848b0ae2368c19d866f0fc60be414a40d3820a10bc28f84172016155429989e507de18644ea81d905f20cec3378648819335944a49247143e184430c82ef13aa076430382f90cde14044969300816f08bc11880af81d2097204dc6390b4a20d437a809b26224a4489b80e30add026e37a85a5106a4a7c26582ab027a038c01d81dd0e39022e00f80211af2065c48f833f0e92045c126823080eb00a4011801f004235e40cb891f00c60cfc3a4824d015e08c2016c61f0ee20562011c021037e35e400f8225030e0ed40cb8023005a0a4436980750392022c04d891f0c26166c6bc879519ee0c4c10081fd06e217ec2a886690cd610bc05b8631074e01540ff80cf1426265c6b685bd09aa1aaa05bc91f0c2635e43ca8cf707ea119c02d8a2107de1d7c6b682e5096a0d7204dc231077a0972045c3bb003e00841128795123e169431c80631176055c12a4075803e00841128187005a1b4c1488023077606fc6bc8795076a19cc0cb891f09a2022c30980750462026c45d825500b648dc14c87ef0c6616b46b690f280eb166c6bc879519ee247c189820103fa0dc42fd85510cd219ac21780b70c620d0c1d3897900ea07fa05bc91f0c26166c6bc879519ee0fd4233805b14420fbc3af853b05ee3934149409b8042007c6bc8225030e1e5421a809b0c5e02dc68b8e0f1c764e2c7b083fb003102de41c80871f6a17342e48881059612f41458a2901fa34d40ae80188137247c3098d7907ea119c50f83e3127a4574091823a81170eec00f8021044a1e5448f85a50c72018c45d82550cce0a640ec89cb143e44b411b406380f2018c045860c80c701e4025c3f9128100b60118021037e007c1128187076a065c48f8063031e026c45d825504ba199c069822d1af21e5467b891f0022012c11885a50c720c4c0ec8371019200b44a589cb13ca287c1f78cdb07ea147c8a1856301ba14f435689310c32081420484aa813706fc0c780b700f20974025c59b01a608b46bc879519ee247c268801104620c4c1b880d50c6218cc064832506ea0e9c48488d303fe026c0258a13141a23e425b80e702110326103842d0aa100463868195086a0eac250801080f3169431c88ff04a22552031c22d004600840df8d79003e08940c38795076a065c48f81030d120594206823103921b4403185a50c72042c45d82550cce0a640ec894b1396287c3d184910a3e0fd2031c6d1123e0dc46bc879519ee166c30980d50c6218cc0318a21143e250c4a68d6d08c632ec2568e390ae2422c075807910f5018e36887950bc602041ba83a7126a07fc5098a15132e35b46d780630192033c0a2c4db0b79035648f86130b360dc46bc879519ee0fd4233805b1442287c1f7875f1286118c17b807910f6028a011c021037e35e400f8225030e1e540cb891f067e1d240a68117143e08c41fa83f10d120e4441c862f0842063c5498adf01a6345c01183dd0c22184c45d85230c0d02de3b985ca80eb284c6b6856080470c541f4855e8043227401082e90806007c01082e9004600a40d280b70411014e323858b1a6100f6215862a8043007c0118021003600f449181b116960ef407485bf166900f6011824d005100860118029028a06bc0108053007a28ec5a580d5009e2c5c53686e913fa280c0428127197636bc59a817905e620d43798f1d06aa212c2bb828d21e201d206ac0230052035c179403d80a600840d78145007a03541d8824b0049035601180290762035c01286e7160617645c74025862620fc0a989fd13f632ec6768c99183a122c01280d481af20d415884c50c8a171a029c0210472008a010c0230052007c0d280b72112007c0118029034a02dc01081af028a4cf400f80230052069405b805308a220fc4fe89fb197633b464c8c1d09161884012845301ab178c12080d6816f20d40c44053906a0abc37a853501c2014c05b80d511120ff40be86e70376283464c81bd24ea06dc3c78d1713ba32c41fa41bd8a6a1bd4157883506ee02c440a910c8377184c1578a411b460f8c5cb8e3b042e02c20bec6130b3620fc53f89fd13f6328465d8c99183a22840ff817c81ab0c4c06a8b670c26)) (q (ReplayFast.packedGroup 6 0x32c30f8251110e2f6c12c87e30f4614f2065c005104a02fe8878cca814300142be92768123011c052825c811f00141c480a5204218e40238839104a07a4342843d1236478480180bd19ce187c050857281174b2400240838c3e01b4047851b01063b7c9b940838122191c0418572804b00141c487051fb620941824009800a007c00486c7115e4c9c2be8025000a0e247ed80b6804b01a436786de80370da4595400d8cb22e543768b268013009441f89fd13f632ec64c8c1d003600f445780bf0ab218c4064831b084e16142e18e490116155c780835d06ea338407387210b360f24004800c819328fc0428b5c817f001400f83890152408405bcd1700e902ce0028d1701520e2441c87331f6a013c1b389a90942097c2e440a9800a2654344881c80cf2e946b18d4a8037001441f89fb1932280c6238daf13fa32ec012801f0b4a18e403288af015e15640338a3f16ba2d4c29c87950002173c7ae85710792008c5ad82f507ae11042a985c120161fa4334866b0e8e0bac1e093730a46146c054910f10521c6c3e7801a815f00142d28cd8811f01bc76f851b215d022e4fd8c1d193227f421380b30b09009600f8025000a2dbc36b86cf163607d45b94025803e20fc4fe8cbb16d2009452083e300ee0014412838906620d1c1b5920a80eb3364002402584ee011c03b40238c360fb4413401f80ea008c5c0807500462e3403a80231706009403a802316ca1b2c41f89fd13f633a464c8c1d1a4a007c0328b4e80eb009415a81930546092417483590cbe1b2c18d883f13fa27ec212859b00c9008e0128023177e2f245b68a5716ae2e8c03a89fd13f6326460e801f00c901d6002883f0bb24bcc03e8b0880cb109c18d8c99183a0194559402380462f4c5d78a6f00e9008e012802300d300145d293810bb201f4585406796de2d64213831b1932307405f80658b8611b40324023804a197c3658067107e27f450189fb19d2311c64c8c1d1a4a281c2e0802302de01a445782e1084e1502034cb531ac60c6c248806880ef00145b482770bb201f457f40658922147a012c02503de001412482b50d9620fc4fd8c99054620e445785b919260fc40fb8421066900960328b8100ca2e340328b8300ca1b2c033883f13fa33a44608d2500ee05bc052802501e21b7c0b78b7d0d9620fc4fe88c1004a1d1c01585a510723ed419684150f62130425e92d501f901de5b28065800a20e40458065177e2f245b68a57107e280c4fd8c47193214e44578bc31f0202142e783f5084210ac19a851f03ee167a032c08b00ca2dbc03b8bd2811722bc097407794b620fc4578bcd010a011c9c040658d9620fc4fe8ce91a4a01945d7807596f205d432f86cb107e27f467484790bd2184c01240658d9620fc4fe8ce91a4a019c011816f014a22bc36f4047800a169441c8fb513520cb2014c5d50b410096365883f13fa33a432f8cbb02fe27ec2f481d321ae0fb4391849305ca16cc1904023915e17fa00fc03d02de19c45ab8f570636109c81180b3095a0ab2003c327000b001c00282da803723fc3044007800a2cdc003800503dd001e0028007003e2e1c00d86e716f62df43748b1d055e46d200dc01f000a2e1c003857b005220fc4fe8cbb029a2d940118b4f0036166401282271b462e343a38b85105e04cc7eb87bf002a2bbc271844a803700140118b4f0af6007c41f89fd19762e1c5238b7d03fe05345b289fb183a32645018daf0036054c0148007112a2e342f1824100ca11741d382430aa620d42d2841d21fa2dec3a3874b0bae2e145808f3706ed008e002857b003e2e1c41f89fd19762df40a68b65004616642ec8a41044e368c58083e30e8e2e140038f37000a220c2ba828d1a2e19f2011c005112a2e342bd883f13fa05345b28b7d000e169471e802316f6140c2d28e77118a11144424023800e00a43798107088e1ef2010c89507a9006e00f8005170e001c1898b4f00361ba43738b1d0a4e2dea00dc005062a0c6418b880f148e007c5c3857b107e27f46508cbb127a122c5be85710a160bdc18583cb1202006c2cc8a4101960cac23a85bc803700141898b4f16fa17640528b00800f001400382da802319441bb4007800a004428880290ce6001c83e8895003e07bc5c18b87148e2d3c3678bfb0626049c4fe8153194232ec24582f71c9a2df42cc80a30baa033c1364011800a0b6c003801f000a41f40f7857b170e2e0c5fd89fd029a2d9400b8449197620cc44a8b7d0b32190c52085d9044e44c40b983e316021d1c4558376800f001400f83d4800b0044002801b004200a4074824d000d004644e8021008e061c00f82251af21e540028023023a0a4412e8005003620e40108d7906e6065c48f801100ee1d240df861307d2119c55d862f0842023c56f8d168047007c002801b00421a2401140478042007c44e83b480470ef419f4007823a0a42002c89d0042011c148808b077601d40148023003e35e4112819719ee247c04d81c90dd600140df86130162001c45d825500b6422c29992370c6218cc50a8daf1e7e4cbc17684410b5a0bd41898370800f247c6bc809b03920a44375861301620eec3398cf7000e08c418981fd06e202bc3188633074e07fc17a8a151b5e3cfa058c75f0b0614ca057c7210c26166c34e805b07ea1d7c3b08a21143e0be41858463127a) (ReplayFast.packedGroup 6 0x27ec674801f01e217a4308806481e700141c48859109a20dc1b09291126d019600285071932002441a86390b4a019408a838901e6060442c812701fe03f486c8606824f00141c4883506de32bc2e9843f1d81045628a841081e700148a0842103e603ca084c043004622bc08589fd021220fa085c0f119d22e145bd8b8116fa19846a3410996f61b845c040f3906a453445f401f81e204542f981d302aa2dc45b6866109de007a06eca4f0211010e02180c980463c4204acc950229010e44e8009115e008c0648181011a20d422d883f13fa32ec021809502162de2046c005106a0e2442c808d0f7632bc48e80fd0f821bc2064c009106a008c457845b107e27f465d8ce9045a16d4079889d012b008c22d883f13f6307464c80430e4200dc04a80dd179102564fd8c1d019100de004869d17c200dc5b94043812a010c01040f3a092001c11381d302aa116c5b98b6716d22db42b88497033d00de01b8b5c8087001404a802308b620fc4fe8cbb001220d42d280430e8e17e4113861101e618e449f8609024e411c18840f3800a1d1c113861103a60f8c2fc85a5007e18e43048251017a1b22021c5a5001220d444a80950046116c41f89fb00a603cc40c80430c72049c3048611026601945f0881f179104ce5ae881f16ad049e0028a9f001202ec081c005073e0694892808a81e7001400485a5106a225404a802308b620fc4fe8cbb073a049c079861125060f8c31c861f0c4623fc364812b0602079438d930900a2434c35a826e81e716941d981310c7203cc30482510aee040c39e41318b4a20d41d9863906ee069430482510f86040c26b412b800a443c03886c906021c6c06d4127912a0ce438a84ae812b00244578095004604fc3eb88350b4a049c41f89fb183a326444a80090e421a7440c8043169e00dc5c64127800a002405280ba820705ac081807125da0a0c09d803a820705ac09892d5026903a60028ee51e4e087c67780db252d025600486fb0f5e20d42d290550de23ebc6e2913f110a025201bc31b084e170c24884b8804700140048023006e026608d80ba804703a40048023020613d2011c09901e200dc44a802300fd026601b802300121efc44a84c51106072c20982631082190c39e91830a8a063201bc0e907aa008e44e8005001202640028009024e008c0d980bb000a209498683890de60d848dc84c3006d049e0028009013200240748023023a1d1c39c84f5107e17a44fe861319d204540844123800a20944704099813202ea08ec22f001100c680a8030804700140048023017504265d7810916d1045e27a85e881bb03745d7410b96d2412484541038e0213148768d170f0503260648085118e3922079c005073a03cc3048607017a04c428d86c881e7001442681db08bd014e002838907660db2011c00501d2002403e839f01da03cc08184f501e2014c41f85e913fa184c0118a4f175e04260428ba88207001441286f315d635fc34a4053800a01f4004839f06c203a407684f501e217a4308805281e703cc00440e9800a002407480ba81d715e400240e980b2002206bc0050b2a29741d1804d060613fc2a6824e80c300142ca86f90746013402091890b1a12fc03080db0ecd01863db911b007500ae002821907161f32011c00500862dc458d8b6d0dc622f2004c0091b16035c011802b00c1030600281ad0316150a011c02301ae46d4030c0d716f9008e00280e914ba134406080d7104a19cc00488951062033c5c3824713fa328465d80eb1eba2df4309859b114215c4520802317062d3c1f1806110320c6c38f8971018e09b2075c0d716c903a60608009112a04bc06b883f13fa32ec2cc853081bb184c40f40d7913a002206accd30009033e32b80048183226400440a1a30e0012012c005004a026203fc5990bd1007e0038b6d02fe14b2004c01f001207ba033c7070181007e00483d500122e340048b8300ce002400f807f0141030638b80048147110c67740a1800a2d945238b8516fa166415f86d50dae2dec58e8a5d236901fe00287d700ce002400f86730e4234845b28a4716fa2c742cc859b0dae16742f4883f07d60fb44fe89fb19ca180464c830f0ce200f429c8129078a028c1ba406780120f540028009003e019c5e98b79175e01fc5b1868706364acc59885d50bb22e7c2f78b1480ff2ebc052927680cf00245c180090142019c03f86d50dae2dec004801f000a2df458e85d90bde2c02033c0050c7200240508687003e1da469080c1144225346728067107e1b1c36b86c30bb208f42ca802d15f2214403840c18c7216949aa841f08da1e3c3d5816b0e7a1cec28f851b0a4205b401d90f904fe23fc2dd8070814302bc00f407f801220fc50189fb188e32643e88b850cce355c51a85c104a50026002801f00120ad415188af058a173c27c83890152408405980c0801300245e98a6f16f202844578be117f61b3c4fe8127197624f47ae80cf0e422ebc309859b0792008c4bf82f701a62d8c18d84ad090a028c335812900fe3a2486740d38bb202a458a40cf97a62f845fd89fd13aa32ec367888717b6096411381d30ab6149433383c30bd61212050c8af00122de45e98be117f627f465d801f01222ebc0118a6f1eba15c417a8b630636280c6238daf0d9e02845cf80cf166212d427940cf8c722f845378bd3045a)))) (q (q (q (ReplayFast.packedGroup 6 0x207c91b866106a20c1a01bc00500120ff407688af07ee175406b8835042e0aec1bb888923a500a60028009034a0ff407688af073e175431c85a501ae38f49568029106a0ae4265837711120bc417d82871ebd00a600283f7007e08ca004c051236e0144014800906e600dc061887f02c20012061c005006e29740288f10806f01440148009006e21fc0678f10806f0144788800900a208540f78029112a030c5c38b810eb200dc50682af16fa166c1a68b830cbe392c21440c3913200a2028c89d005100ae0288004805300a401583d4807b1b3c89a4029800a00241b980290186408401e80b71c15030e002803d001202a403e87f281772c7c1be8b50813349345904077800a20948878586808300140d2823d1fb620941d282fb1dbe4632014c005007a00ac0048029013202ec0204029800a00ac01e80a900fa060454f800901a634a40f683730052069407088350116048417d80e501ea02ac03b93948157001401d92c7253209841a0846e80ef001441a818109ea024c266928925220ae435d8dd503ee21043c785770fda0d1c2fa861107c614cc0618d4309b62d42034c005106a03742d2832d11fe13340ef826106ed015e3e08521140100a6002803d0056002429b80a90afa00a46944041815648d41c38244807b001402080bb000a03b40d0800501da010401e88250dea015a01ec00501da4cf4002802b01da116c020883500d208b4004837300ee0a7401e8a21143e288c6da8cbb1b5e031431c85a5065a105403088e509961334275803b13ba0f8c0ed8a49021a3902062c0c5211617543ac8b92818b001c7ae8095171e2e8c3ac8dc303a60fb430a819f09b61f843f5879d0a79018631c8060807b0014020802b053a01a403b80ed007a09a430585d51d1e2d4201ec0050056010414e806900ee3dbc0768721018a17545258b9316a21d6418d84270b0a2acc3178061007a0c1c845845d0cca0f9c5068927025225441638280818b001402082bb00560a7403480771ede03b422d88350d3a08b45278d6316a62e8c29483f108da0c6c3ac862f0f1e018401e845d010224640628a13141a36d44a6817712a2082c1b1828101ca09c46ad85cc818b322c6e181190c2a0bd2030c00501da018430f825080d3001402080a90175010602080f30342097400480c5008203cc1b980bf267a00ac03493950002182a05fc00503d2069441280cb0ee21a6c2a3854b094619740778e3f05120442041c005104a020c05f40f3800a1c347e94041800a03140158009008214dc07680e98baa035e2d08b9e818b0014062833108161a140048373035a3f8c2308a92818b00ac054807b8b6e176429b4061800a443c257803f080e04c4095816702be390406240418a820dfc2db402b915e00ac0208b8d000a002443f802f00c21bec0f78373106a01ec39a810b143e107c9aa862f0f1e06446e28d1680c3001437d86af00c226fc06b40d383a20df41ac40c38be6284c6da894d20e2381a015c005115e010400483730056375c028cf0305c63c9c6258de7043e345c07b8837198203a2015c0050056450489c805118962a6a055c1d1070e0ca2020c8af01560024017887f1e22004e00280410e22004a055c8af00120dcc0558dd7000a0dac41c82e31dca03dc235929b068e38fc22c81851cda17342e880df09c2051c276841b122102ae00288af035a46da04ccb31070e2c52019c00503e2110a00fc005107248041884009803e068400280090156026401940ab803e068400f824901860b145fb89fb183a27f40c98009006602ac1ac831b19d203240da858f05a210942d882e8819302ec00240c3913200ca055c2b7000a0a6c0618ee501f1019604685b5030100ce00f80330341014600288370716086489c8397109e014410880fc8067007c151819300120194379803306b213e418d8835098a3c74360878f03ee1542019c0050012019400f8033058a0a8c0a481d10dd207bc00286f307123f6c0838d170f75019600f8033058a0a8c0c9800904922fdc4fd8c99183a01941ac858520461e3c0fb841280cb047400f8033058a09245fb89fb193227f4151819300120ba42cd825b13aa092416283930b1e0e3c08283c7084900ce00f81a1003e07bc002801f00ca002417480330805019600f81a1003e0a8c0c980090df20474174859b1e2a044c02c858f015618bc72c401f803e0322021c04301fd00de2cc822680471c4c68b8786803f22740048023003e22bc07989fd197600dc3a3822700ca034a079c005104a20fc363845104ba015e68a81e900ad03760d28639020619747898572810b1d140024053800a1bd47e94037800a22bc00f80230012193c228883f00a6034c06e86130bd209dc01b872101fd00de0028023003e00243278451107e27f43098ca10b3622844fd8c1d193200dc042933a81a7007c091800880a7001401188af003e00243278451107e27f465d80d300a604240e9822707c6184405d8005071220941a381e3109a07ac1b080f323720b5434585131a9d042601188af01ff4e543a5860a81a727f465080dd0c26166c45080d3272a021413b4043800a2094087401f8212008c22d801f0086008c41f810b13f9007e44e80430046042422d883f13fa042c02180f10212008c22d85e9107e007c032c61301b9007e08480430046116c41f89fd1976) (ReplayFast.packedGroup 6 0x9409b80e90022002c0038025055e3c42008c007001a00243a384fd1e6e04ec71f8e751e360b7c01d400781d204dc0128011000e002e2cc8116800f00947888137004a00340748011004e089c5098b7d0b3617540978db5007e28546d78d6d0bd22e1c05386431062013427881a9000e2e045c1865f21ae06ac2558493063e0d4c00586a912f211ca003c06d0352166c006812f004a089c5098db5007e283449c8a151b5e35b45c3802910e200241dd8b5716b2197c0bd90d7035612ac2498007016a433c0cd8501091e05b407b8b850f2247b4712932e81ef1f1c63240a7801a00940534011801a04bc0748137004a00243a384fd1d06184c09d812510fe16741f180f7243a20c432188ab217a0042092c00d027613f43a38009024a190c09c413b801a4e543ac8c50827320c4014804d09e22bbc3e287c708961e949c54125801a487407bc00d004a462a074c00d001200e4018883901ba3c0c07b8125001e11246778e3f0ba213340748536826f003444a802507a9045e012800d10fe045a006c899001900161d28004826b0524002413391b60012098c233000904ae0b4800482530b74002412585c60012090ca5d0009047e2d38004823b193400241199efa001208ad28f0009044e0e1800482230b54002410f8e3e0012003c00702e1043617d80048217088c002410991860012083c70b0009036e06d8004820b3b9400241038e260012080c64f000903b6076800481f331e400240f1a3760012077cd7b000903ae887800481cb450400240e1a372001206fd02100090376793800481b3001c25440d79fba0012069d0c9000903468018004819f3fb400240cb9fb60012062cc550009030e624800481770e2400240ab81be0012052c3470009028e00381d481430d14002409987fe001204ac3f7000902260f5800480fb078c002407583d20012036c1db000901661ce8004808b0e2c0024039871a0012014c3a30009008e1cf800480272094002400d806e00e499e80050072004c02280290d8e008c0064029800a00e400980290dde008a014c0290026011402c802510fe2df42ea806c80b3001401480390012004c0228825004a0e34485877b0d1a0dac79388391e06003c1a3937f038210841f18d7700b2287c65d807194822df202cc3f100fa4a92014c00500720024009882500b21bbc2bc80711d3a36940f188ff109a49bc01482d9125623ca038c0050ed21df4200813701be20a47354059801200e40098045004a169403a887f107e27ec64c805907e21e3c0388aa500fb175468240718eda01e202cc87f001210845c18101034e3a8403c4045800a0e8c0504039804a2e340028009004a004c2ca804514ba016401c4045800a1c1452e882501d61c648e28fdd00e2037c4148089008a1ebc4214045800a20948e28fdd0e0a03ac022884280b300947674045800a1da46cc823d061100e6002802500262974004803910fe0114268805916fa01b641f802500bb001c4fe8cbb21162904153859b0c26328445089fb193224f4672800907762d3c5c1806d0ace0cdc338805d0c660e9c4ac83f2808b004c00285950e0a209431c8851238a15e40384039800a20948e2890a802700dc0098038804f00942cc4013802600940138045171a134402c802510fe168c992859913fa27ec67285f719d232646928b81004a21fc2ce893d19421d8c036c007054e00241dd8b7d17062d3c296859b066e19c42b38151029618cc2de83b900a305041d34045801200c6002838d1e4e20e478180f7001e028a014c0310009009e00980a5004a016443f80090b464c944fe8ce91976011441385f307c6069c0148dbf07be21340134045800a18440228031834e00a40184045970203c46ec840516f9004e0098039804a3c4201bc02503dd00c642680d10696146c3924029800a069c146856d1fba1dac1974025800a00241fb839f005220940e1864d0c060d2403680db004a225444d8cb50876050c7be8199057a11ba012c005073e00241fb8029104a0d2430181c30c9a036c01881d10546009416286e9034a053c069883f13f6326401b8393064635943178d171b650096002800907ee00a430180250062068201bc00500da00241fb8825068e3b7c722847b224e1e3c06c846e8063001400483f70052180c457814f00fa114454f81a500620e7c41283490386193406d806d023e03d40a187f7006e03fc01c86130baa02ec2f4403996422ebc5c7809907ca27ec64c81630b5244da01bc00501ea0fdc3018a9f073e070c03680411dbe2b6c0c54031800a0e7c00483f7005220941a4864d01b6070c42681a50c3e01141328889024a00ea014c005001222bc014803700620ba40a7807d041100de002839f07ee225465a843b1efa07ec15e834508de037c0cc88d48063001445780290012053c03e8031272a00dc30985d50176207c5c94037800e293c5908baf1746026401c4031800a00a4004814f115e00dc018403f812a298a01bc005001200a4457814f00fa060454f81a5073e1754090822b0c72169406b91371c7a0ae441a80ab05f500c627a8a4f16422ebc5d1809917522d4c536881f0eb227f450189fb19d232ec49d8daf1932307445b8007006100a6002800907fa03b4104889d000a22bc076800907fa00a430993950baa00dc1de8b9f16a22e4c2f28b9701e2)) (q (ReplayFast.packedGroup 6 0x407491b85eb077d009e00b8001076a00840e4802703162a7c12e802b80460102013c00100b206fc05f88ea801f000400b83b501760084007818b019602da007c68904b9002e0008017000e00940048187004207243688d790f2a009c45d82550cce00ac148802d0462002c55f89cb188e35b465d8a2313ce155c2f18f3f0e9a1f846d18e510882003c391402b802e000401280070012061c01081c9004e09546bc88bb0da20a643338795076a03143a4808f0462364474384270b06287c04e83bf197614347288f5d0ce9009e000801700560a4401683b50042062c54f8063002e00040128187046208046bc8795076a009c1b9837b0082063a016c017000202bc1da402b8002005c1da80c50105008600b8001004a001c0c38d790f2a0ed4015802d0462008412a8667005e0a443698031957e2294005402f802e000400388bb018a04b418381be8043009400b8001000e061c0168231076a03cc14882010da600ac0df861309a235e43ca80212116016c91b8a130c6218cc2168d6d043a0dd2010c007004a000400b8187076a03cc3698291005606fc309859b005a08c42688d790f2a1d1c3b0875f005e008471f8031031e013c1bd803914420fc40198421094a16440958f0709ed00e6012800105220804369894d1ada35d435584b10b8a1a8a019c02500121e542f1867107e2003421083a700963abc17a4031812a03cc0118045023a044c0888d170a3201ca017c001004a001c004875f0ec208c410087950e9204b47438d430bf6288450f83ed0cd235b449e82f50d5625d42f3402d802e00041da80bb0152037c059402b802e00040c383b5000218e42d28047046200ac016825501e6009400080070cce35e43ca82910da62afc0ec89ca805b001c01280010056011c11886391af21e54028802d0e9204b40758e87084e02145108a23246e0a44369894d1b5e18443f0875b0afe34c40c7402b804a005c0038001008e08c40098d790f2a1d1c45d8051005a035407582910402009c1b9837b014a063c04480e0804f00041188749025a4daa012c0170002089200dc00100720414154802a802f0004474400f800e002430c861b05e9002e6b783f48013000467b4007923e000600080070191000601280010016002406288af0035002e00080270d9600c2000c007017200240008895001e004c003800b005e005c019921513fa32ec01d83e3025202f41ed844d089642fc221825c8077209c22781d280672264000402f80160024000800f0026001c0178033025202f42b688311a2e0422019c00b0002001c017921513fa32ec44a83e300e100be021800e80172274000c00701720004007800b07aa003c0038dd700ce00ba005c00700260024062803f1c15000600380c9000200ec019883f1406311c6d789fd13aa32ec00483bb14de2f4c4438bdb17c209642f481d31196156c292809702aa0b2429784de800300ec019883f001e002400080c5007a1764005403b809a00ea028c06300f202641428df120f50136012805d009a00cc41f89fb193227f449e8cbb1942003c00380090776031402b86130b36290484588a100da15c453f80d902a217640a585d5006216f457e90cf0b9e178c217805080af20fc4fd8c9917522e945278b531e0229fc2e785e3085e015c1ba405d80ba0092036c0070dbd01760048063001d015e5908b53000e2c1441f89fb183a280c623880119a238e435586690796039c351404d8066003c0268b8d001e01340218000809b004c0038009012a031405d80cf022a037c1cd400b80162ea2000cb83170a00045c340439072004c0038009008620643b88d1701ae037c07883651c7501160378089020d010e00980af010e345c16f801d0266086c7f0403f801202540038845022900f64fd8c991406311c003800907762c5458586551619003e003800f017100de010803702620d2c54188ff00ae2222007c0070192003a01bc095109a0a342b68e3b0c0a1d3c444400f807a00dc44a800f000e22746eb803f0b3217da01fc0070dbe1d64013403d913200da01dc007256900de003803300f500d63c78c64806722bc0124031800e0aca013c00709cd004604a810b08721602007c011113a225444c80270c26001c00786df0bb200bc40f8b08804f004444e8b7c80230044012c007236d003e0048045107240fc007803b000e00cc12e4021886e0a2c08c401180120ff400385d9115e48d458a400d8c6610bc1c04007800e00da005cba5175e00045d34007801a0094003800b00221b1c07c845102360f52008c0070016009c0918011004a00c443f807e8017001c006800b264e048400d400b80120034003800b00220094018887f0bd233ec0104031800e00940908f108023001c0068747002200d401380430022001c3a38035001200340128101004e21fc2288123002616642ce83e301fe0b342ba402780260b4c06e4011801a0044013801b807a006a013c011000e0034013818b0206345c018811f0c861252018c0251dea00c2013c009000e003400580250e8e0084008802710fe16741f1801309a200c44188643217a20642788229021e01f4099939b0156452a018c009004a0034003800b0042004443f883f16fa009402e8b8c8023002400680070e8e004c01480750242044c077869b094649bc06d8fe101fd002e01880c0800f) (ReplayFast.packedGroup 5 0x1f409980a5180249bc2a3925d0e820a2471f401f801601bc07a8577001a043451785190831006e005800d153e004401580c88033000400381bf0c26002c00380110de6004c41a8f1d11621e3c34a8747246d005600581230021003e00b83d5001602ec008801301520db406f80930f8219042668d17024e3a4c007868b01a10046000815b002e00240058001000e00940c18759001a13d414887211af200541dd8011039206040108019046206fc12b801f0b36184c84580fb0cc619945098a15141a18c431980c9132e36bc64c8939058616f42f1820f00aa23f44ae80cd0966205c28080350161006600b800b001a00440c080c9011a006a008c01707aa009400480070002002c0df8021002a35e40c1800d0522025401380fb0c5e131478d8e651eca345c00e856d002226140698018804300840058037002b005c0008009000e00946bc81830eb2003427a82910e421d240df80150392095c014859b0c26422c00f8a13141a2034331866501f61cdc6da899712a218c431981cf1d7216f41ae808100aa02b406682e5125a02c40dc8873050100a600a800105b6005c005800d03022a7c032880904ba002c00b81a5004601a40864015802e00940008009000e002c6bc81bf03061d6400a908b141a24e464c8a130e92003427a8291004e08c409684271566161439b846d02ee1e3c86784130a024422013c25b00150056117800a801b002c006882f0f7e009c00986f501861f2c63685691b8a005424089f3013e129a013c00b001a009c15d86430896460a013c0070002002c00b8183001a1efc44a8027037e166c3098227142636d44cb802d0392116c12b8eb90b7a03240e280c7113a0aec01486430142147403584c8801b0004005800d00a60b6a006c0170002009400480071af2009c1168721030600bc0198031046206fc2cd86132116284c50a8a0d1b6a265c6d78c991272178c006802d0392116c12b8eb9003e083c2de8665121e257417f80a300be205a018c00b043218b40184033800200940048007005e060c6bc80270e421d240df859b2116284c5068c9912a200cc118812d084e178c2c28ab30bda0034236845d02ee249c6f9828107d609ea019c00b072e0322018c00b00020edc072402f800200b416d800b002e018412e402d80020b6c00580ed0191009e0128007001600043a387590202060a010c01707a9007e0008007004a060c0df82570c261262005c00105b62274005400f81fa007c68b87e48017005c0008025000e061c6bc83b50f2a00840e486d10016003c118802711760954333802d018a00c4148402d80020094003866704621e543a4812d084e))) (q (q (ReplayFast.packedGroup 4 0xdd48458a1508ae060c25d849f00060c1a009c00b02460014005801700020034003800f004a35e436684bb037e060c2d2822f0c72072422d825703b2351424c8a1f137a184411f4011802e0f5400b800b002a04d40098011106e025405d80cf086a006408a804519fa087c3d3930908de06947f14019801620dc05d90e8802b000416d8017000a00340038025001e000400584bb0306004441b8d790d9a3ba405d90e9052233f410f8015037e184c845855d142a123422b849f0a02133c07e40158016005c41b80bb002243a410f8435019e0254774863522ba0af40fd80e31bfa3f8c05040118002004405d82da8023002c00880b7043e037406f401180020b6c0028001001e00240058017001a001c0128749002212ec0c18d790d9a02ec1b68553037e166c309908b142628545068db508ae12746a28221093e18cc0e4827504e6141428483430a4e0fb44c884f500921552008c00101220b6a007c00500020952006c005000e005c00088ba800b000416d800b000a025400880131bc638f4087811d113d001600082db113a000416d80010e9235e40078231002a109c00c801d001a2a7c00880051dbe006a00ec0c90015006e000800b001e00543a48d790462109c00c801b001a2a7c0088013034a008c045800501ea15dc03b801f003a) (ReplayFast.packedGroup 2 0x19b433783cd019a051200ac00b000a005c0008025000e003c0068d79002208c43668013037e184c91b84270e920b6c001809b0392031414886eb211628546d78f3f08ae016c3198631060e088418e82788007005c0028001004a0034003800f001235e400980110d9a06fc02d86310462184c91b842d0c66)) (q (ReplayFast.packedGroup 1 0x4c0df859b0c26422c02d92371426285450686310c6610b421382db132e36bc64c8629074e1d24001809b018a072414886eb1e7e14cc3a682e5002a) (ReplayFast.packedGroup 0 0x416d889d000a005c0058001004a003c004800d000e35e436680110462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475526 : (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) p2475526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h89 h106 h107 h112 h113 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2904,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z3861,Z907,Z907⟩,Z1513,Z2313⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3244 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3947,Z1035,Z1035⟩,(R u65 Z1670 65),Z2578⟩,⟨⟨Z521,Z3446,Z521,Z521⟩,⟨Z1200,(R Z4019 u32 32),Z1200,Z1200⟩,Z1852,Z2683⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,(R Z4095 u32 32),Z1389,Z1389⟩,Z2017,Z2797⟩⟩,⟨⟨⟨Z35,(R u121 Z2977 121),Z35,Z35⟩,⟨Z942,Z3883,Z942,Z942⟩,Z1534,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3303 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2601⟩,⟨⟨(R Z579 u108 108),Z3512,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1234 57),(R Z4037 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2700⟩,⟨⟨(R u112 Z778 112),Z3730,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1414,(R Z4114 u106 106),Z1414,Z1414⟩,(R u57 Z2081 57),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3083 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3910,Z973,Z973⟩,Z1567,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z3983,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1777 107),(R Z2644 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3778,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1431,Z4148,Z1431,Z1431⟩,(R u107 Z2211 107),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3930,Z993,Z993⟩,(R u128 Z1617 128),(R u57 Z2493 57)⟩,⟨⟨(R Z469 u106 106),Z3382,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1817 44),Z2661⟩,⟨⟨(R u70 Z670 70),Z3610,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),Z4075,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),Z2768⟩,⟨⟨Z878,Z3825,Z878,Z878⟩,⟨(R (R Z1480 u89 89) u125 125),Z4164,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R u44 Z2249 44) u48 48),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2925 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3866,Z919,Z919⟩,Z1518,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,(R u65 Z1681 65),Z2582⟩,⟨⟨Z548,Z3472,Z548,Z548⟩,⟨Z1210,Z4025,Z1210,Z1210⟩,Z1866,Z2687⟩,⟨⟨(R u71 Z726 71),Z3684,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,(R Z4099 u32 32),Z1402,Z1402⟩,(R u112 Z2039 112),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3897,Z949,Z949⟩,Z1549,(R u112 Z2369 112)⟩,⟨⟨Z368,(R u128 (R u112 Z3307 112) 128),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,(R Z2618 u59 59)⟩,⟨⟨Z599,Z3521,Z599,Z599⟩,⟨Z1274,Z4043,Z1274,Z1274⟩,(R Z1902 u69 69),Z2721⟩,⟨⟨Z792,Z3743,Z792,Z792⟩,⟨Z1418,(R Z4119 u106 106),Z1418,Z1418⟩,(R u121 (R u107 Z2106 107) 121),Z2823⟩⟩,⟨⟨⟨Z163,(R u128 Z3096 128),Z163,Z163⟩,⟨Z977,(R Z3914 u32 32),Z977,Z977⟩,Z1573,(R u107 Z2420 107)⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2648⟩,⟨⟨(R u6 Z638 6),Z3572,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u89 89),Z4061,(R Z1318 u89 89),(R Z1318 u89 89)⟩,(R u70 Z1947 70),Z2754⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,⟨Z1440,Z4152,Z1440,Z1440⟩,(R (R u107 Z2217 107) u108 108),Z2849⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3181 u58 58) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z3934,Z1000,Z1000⟩,(R u128 Z1628 128),(R u57 Z2502 57)⟩,⟨⟨Z480,Z3388,Z480,Z480⟩,⟨Z1158,Z4007,Z1158,Z1158⟩,Z1829,Z2665⟩,⟨⟨(R u70 Z679 70),Z3623,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1369 u89 89),(R Z4079 u106 106),(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1979,Z2780⟩,⟨⟨Z886,Z3829,Z886,Z886⟩,Z1488,Z2280,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3875,Z926,Z926⟩,Z1523,Z2329⟩,⟨⟨(R u71 Z312 71),(R u128 (R u112 Z3293 112) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3955,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,Z2586⟩,⟨⟨Z559,Z3491,Z559,Z559⟩,⟨Z1215,Z4029,Z1215,Z1215⟩,Z1879,Z2692⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4104,Z1406,Z1406⟩,(R u112 Z2048 112),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 (R u107 Z3037 107) 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3902,Z953,Z953⟩,(R Z1555 u32 32),Z2396⟩,⟨⟨(R u1 Z379 1),(R u128 Z3312 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2626⟩,⟨⟨Z610,Z3545,Z610,Z610⟩,⟨Z1281,Z4047,Z1281,Z1281⟩,(R u6 Z1915 6),Z2726⟩,⟨⟨(R u1 Z802 1),Z3754,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1422,Z4133,Z1422,Z1422⟩,(R u44 Z2119 44),Z2835⟩⟩,⟨⟨⟨Z189,(R u57 Z3111 57),Z189,Z189⟩,⟨Z981,(R Z3918 u106 106),Z981,Z981⟩,Z1579,(R u107 Z2425 107)⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3991,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2653⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1323,Z4065,Z1323,Z1323⟩,Z1952,Z2759⟩,⟨⟨Z860,Z3792,Z860,Z860⟩,⟨Z1454,Z4156,Z1454,Z1454⟩,(R (R u107 Z2221 107) u108 108),Z2855⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3938,Z1004,Z1004⟩,Z1640,Z2511⟩,⟨⟨(R u107 Z504 107),Z3413,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1184 u32 32),Z4011,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1837,Z2675⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1374 u89 89),Z4085,(R Z1374 u89 89),(R Z1374 u89 89)⟩,(R u71 Z1997 71),Z2785⟩,⟨⟨Z895,Z3835,Z895,Z895⟩,Z1500,Z2289,(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3879,Z933,Z933⟩,Z1529,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R u112 Z3298 112) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3961,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,(R Z2591 u113 113)⟩,⟨⟨(R Z575 u108 108),Z3505,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1226 57),Z4033,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2696⟩,⟨⟨Z771,Z3713,Z771,Z771⟩,⟨Z1410,Z4109,Z1410,Z1410⟩,Z2064,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 (R u107 Z3041 107) 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,Z3906,Z964,Z964⟩,Z1563,(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨Z391,Z3320,Z391,Z391⟩,⟨(R u70 Z1102 70),Z3979,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1771 u43 43),Z2639⟩,⟨⟨Z618,Z3555,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4051,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2742⟩,⟨⟨(R u1 Z811 1),Z3765,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1427,Z4137,Z1427,Z1427⟩,(R u44 Z2128 44),Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3118 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z3926,Z987,Z987⟩,Z1584,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z448,Z3375,Z448,Z448⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2657⟩,⟨⟨(R u70 Z661 70),Z3599,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1333,Z4071,Z1333,Z1333⟩,(R u7 Z1967 7),Z2764⟩,⟨⟨Z872,Z3806,Z872,Z872⟩,⟨(R (R Z1476 u89 89) u125 125),Z4160,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u44 Z2239 44),Z2860⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3234 u59 59) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z3943,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),(R Z2563 u58 58)⟩,⟨⟨Z512,Z3434,Z512,Z512⟩,⟨Z1191,Z4015,Z1191,Z1191⟩,Z1848,Z2679⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1379,Z4089,Z1379,Z1379⟩,(R u71 Z2003 71),Z2790⟩,⟨⟨Z900,Z3854,Z900,Z900⟩,Z1509,Z2302,(R u128 Z2899 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,Z3862,Z911,Z911⟩,Z1514,Z2317⟩,⟨⟨(R u71 Z301 71),(R u128 Z3245 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3948,Z1037,Z1037⟩,(R u65 Z1673 65),Z2579⟩,⟨⟨Z527,Z3456,Z527,Z527⟩,⟨Z1202,Z4020,Z1202,Z1202⟩,Z1857,Z2684⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,(R Z4096 u32 32),Z1390,Z1390⟩,Z2023,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2979 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3884,Z945,Z945⟩,Z1545,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R u112 Z3304 112) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2610⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4039,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2704⟩,⟨⟨(R u112 Z781 112),Z3733,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1415,(R Z4116 u106 106),Z1415,Z1415⟩,(R u57 Z2083 57),Z2819⟩⟩,⟨⟨⟨Z141,(R u128 Z3089 128),Z141,Z141⟩,⟨Z974,Z3911,Z974,Z974⟩,Z1569,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,Z2645⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1315,Z4058,Z1315,Z1315⟩,(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3780,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1433,Z4149,Z1433,Z1433⟩,(R u107 Z2214 107),Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z3931,Z996,Z996⟩,(R u128 Z1620 128),(R u57 Z2496 57)⟩,⟨⟨(R Z472 u106 106),Z3384,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1822,Z2662⟩,⟨⟨(R u70 Z673 70),Z3611,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4076,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),Z2770⟩,⟨⟨Z880,Z3826,Z880,Z880⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,Z2276,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3868,Z921,Z921⟩,Z1519,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z309 71),(R Z3263 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,(R Z1687 u113 113),Z2583⟩,⟨⟨Z554,Z3477,Z554,Z554⟩,⟨Z1212,Z4026,Z1212,Z1212⟩,Z1869,Z2688⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,(R Z4100 u32 32),Z1403,Z1403⟩,(R u112 Z2042 112),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 (R u107 Z3028 107) 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3899,Z950,Z950⟩,Z1550,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3308 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u106 106),(R Z2619 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4044,Z1275,Z1275⟩,Z1905,Z2722⟩,⟨⟨(R u1 Z795 1),Z3746,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1419,(R Z4120 u106 106),Z1419,Z1419⟩,(R u121 Z2107 121),Z2824⟩⟩,⟨⟨⟨Z164,(R Z3102 u108 108),Z164,Z164⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1575,(R u107 Z2421 107)⟩,⟨⟨Z427,Z3339,Z427,Z427⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1786 107),Z2649⟩,⟨⟨(R u6 Z641 6),Z3574,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u89 89),Z4062,(R Z1319 u89 89),(R Z1319 u89 89)⟩,(R u70 Z1949 70),Z2755⟩,⟨⟨Z854,Z3786,Z854,Z854⟩,⟨Z1450,Z4153,Z1450,Z1450⟩,(R (R u107 Z2218 107) u108 108),Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3199 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3935,Z1001,Z1001⟩,(R u128 Z1629 128),(R u57 Z2503 57)⟩,⟨⟨(R Z496 u43 43),Z3390,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1163,Z4008,Z1163,Z1163⟩,Z1831,Z2666⟩,⟨⟨Z682,Z3632,Z682,Z682⟩,⟨(R Z1370 u89 89),Z4081,(R Z1370 u89 89),(R Z1370 u89 89)⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨Z889,Z3830,Z889,Z889⟩,Z1490,Z2281,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2930 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3876,Z928,Z928⟩,Z1525,Z2335⟩,⟨⟨(R u71 Z313 71),(R u128 Z3294 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3956,Z1057,Z1057⟩,Z1701,(R Z2588 u113 113)⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,⟨(R u57 Z1220 57),Z4030,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2693⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨Z1407,Z4106,Z1407,Z1407⟩,Z2049,Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3038 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z955,Z3903,Z955,Z955⟩,(R Z1558 u32 32),Z2398⟩,⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2627⟩,⟨⟨Z612,Z3546,Z612,Z612⟩,⟨Z1283,Z4048,Z1283,Z1283⟩,(R u6 Z1918 6),Z2729⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1423,Z4134,Z1423,Z1423⟩,Z2122,Z2836⟩⟩,⟨⟨⟨Z190,(R u57 Z3112 57),Z190,Z190⟩,⟨Z984,Z3921,Z984,Z984⟩,Z1581,(R u107 Z2427 107)⟩,⟨⟨Z437,Z3353,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3992,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2654⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1324,(R Z4066 u106 106),Z1324,Z1324⟩,Z1958,Z2760⟩,⟨⟨Z863,Z3801,Z863,Z863⟩,⟨Z1457,Z4157,Z1457,Z1457⟩,(R u107 Z2222 107),Z2856⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3939,Z1013,Z1013⟩,(R u1 Z1644 1),Z2541⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨(R Z1187 u32 32),Z4012,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1841,Z2676⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,(R u71 Z1999 71),Z2786⟩,⟨⟨Z896,Z3837,Z896,Z896⟩,(R Z1502 u32 32),Z2297,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2973 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3880,Z935,Z935⟩,Z1530,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3299 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,(R Z2592 u113 113)⟩,⟨⟨(R Z576 u108 108),Z3508,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1229 57),Z4034,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,Z2697⟩,⟨⟨(R u112 Z772 112),Z3725,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1411,Z4110,Z1411,Z1411⟩,(R u57 Z2070 57),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,Z3907,Z966,Z966⟩,Z1564,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3980,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,(R Z2641 u113 113)⟩,⟨⟨Z619,Z3559,Z619,Z619⟩,⟨(R Z1294 u58 58),(R Z4052 u106 106),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z814,Z3773,Z814,Z814⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,(R u44 Z2130 44),Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3122 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z3927,Z989,Z989⟩,Z1585,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z450,Z3376,Z450,Z450⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1810 44),Z2658⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),Z4072,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),Z2765⟩,⟨⟨Z873,Z3817,Z873,Z873⟩,⟨(R (R Z1477 u89 89) u125 125),Z4161,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u44 Z2243 44),Z2863⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3944,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),(R Z2565 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3441,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1193,Z4016,Z1193,Z1193⟩,(R Z1849 u108 108),Z2680⟩,⟨⟨(R u7 Z704 7),Z3654,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,(R Z4090 u32 32),Z1383,Z1383⟩,(R u71 Z2004 71),Z2791⟩,⟨⟨Z902,Z3858,Z902,Z902⟩,Z1510,Z2304,(R u128 Z2900 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2923 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3863,Z913,Z913⟩,Z1516,Z2320⟩,⟨⟨(R u71 Z302 71),(R u128 Z3246 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,(R u65 Z1675 65),Z2580⟩,⟨⟨(R u44 Z531 44),Z3462,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1204,(R Z4021 u106 106),Z1204,Z1204⟩,Z1860,Z2685⟩,⟨⟨(R u71 Z720 71),Z3668,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,(R Z4097 u32 32),Z1391,Z1391⟩,(R Z2033 u48 48),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2981 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3886,Z947,Z947⟩,Z1546,Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3305 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3969,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,(R Z2615 u59 59)⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,⟨Z1237,Z4041,Z1237,Z1237⟩,(R Z1900 u69 69),Z2707⟩,⟨⟨(R u112 Z784 112),Z3735,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1416,(R Z4117 u106 106),Z1416,Z1416⟩,(R u121 (R u107 Z2102 107) 121),Z2820⟩⟩,⟨⟨⟨Z161,(R u128 Z3091 128),Z161,Z161⟩,⟨Z975,Z3912,Z975,Z975⟩,Z1571,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R Z417 u89 89),Z3333,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1780 107),(R Z2646 u113 113)⟩,⟨⟨Z633,Z3568,Z633,Z633⟩,⟨(R Z1316 u89 89),Z4059,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z845,Z3782,Z845,Z845⟩,⟨Z1434,Z4150,Z1434,Z1434⟩,(R u107 Z2215 107),Z2846⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3179 u58 58) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3932,Z998,Z998⟩,(R u128 Z1623 128),(R u57 Z2497 57)⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2663⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1353,(R Z4077 u32 32),Z1353,Z1353⟩,(R u7 Z1977 7),Z2771⟩,⟨⟨Z882,Z3827,Z882,Z882⟩,⟨Z1486,Z4166,Z1486,Z1486⟩,Z2277,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3873,Z924,Z924⟩,Z1520,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z310 71),(R u128 Z3291 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,(R Z3953 u32 32),Z1048,Z1048⟩,Z1693,Z2584⟩,⟨⟨Z555,Z3488,Z555,Z555⟩,⟨Z1213,Z4027,Z1213,Z1213⟩,(R Z1874 u5 5),Z2689⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,(R Z4101 u32 32),Z1404,Z1404⟩,Z2043,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3029 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3900,Z951,Z951⟩,Z1552,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z373 1),(R u128 (R u112 Z3309 112) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u106 106),(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4045,Z1277,Z1277⟩,(R u6 Z1912 6),Z2723⟩,⟨⟨(R u1 Z798 1),Z3750,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1420,(R Z4121 u106 106),Z1420,Z1420⟩,(R u121 Z2109 121),Z2829⟩⟩,⟨⟨⟨Z187,(R u57 Z3106 57),Z187,Z187⟩,⟨Z979,Z3916,Z979,Z979⟩,Z1576,Z2422⟩,⟨⟨Z428,Z3341,Z428,Z428⟩,⟨(R u7 Z1126 7),(R Z3989 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1789 107),Z2651⟩,⟨⟨(R u6 Z642 6),Z3575,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u89 89),Z4063,(R Z1320 u89 89),(R Z1320 u89 89)⟩,(R u70 Z1950 70),Z2756⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,⟨Z1451,Z4154,Z1451,Z1451⟩,(R (R u107 Z2219 107) u108 108),Z2853⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3200 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3936,Z1002,Z1002⟩,(R u128 Z1633 128),(R u57 Z2505 57)⟩,⟨⟨Z501,Z3407,Z501,Z501⟩,⟨Z1170,Z4009,Z1170,Z1170⟩,Z1832,Z2667⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,⟨(R Z1371 u89 89),Z4083,(R Z1371 u89 89),(R Z1371 u89 89)⟩,(R u71 Z1993 71),Z2783⟩,⟨⟨Z892,Z3832,Z892,Z892⟩,Z1491,Z2283,(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2933 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3877,Z929,Z929⟩,Z1526,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u112 Z3296 112) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),(R Z3957 u106 106),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R Z2589 u113 113)⟩,⟨⟨Z564,Z3500,Z564,Z564⟩,⟨(R u57 Z1223 57),Z4031,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1881,Z2694⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3708,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1408,Z4107,Z1408,Z1408⟩,(R u112 Z2054 112),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 (R u107 Z3039 107) 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z3904,Z956,Z956⟩,Z1561,(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1099 70),Z3977,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2630⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,⟨(R Z1291 u58 58),Z4049,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2730⟩,⟨⟨(R u1 Z806 1),Z3757,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1425,Z4135,Z1425,Z1425⟩,Z2124,Z2837⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3116 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z3922,Z985,Z985⟩,Z1582,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z440,Z3372,Z440,Z440⟩,⟨(R u71 Z1139 71),(R Z3993 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1801 44),Z2655⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z4068,Z1327,Z1327⟩,(R u7 Z1962 7),Z2761⟩,⟨⟨Z866,Z3803,Z866,Z866⟩,⟨Z1462,Z4158,Z1462,Z1462⟩,(R u44 Z2237 44),Z2857⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3232 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3940,Z1019,Z1019⟩,(R u1 Z1647 1),Z2548⟩,⟨⟨(R u107 Z507 107),Z3424,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R Z1189 u32 32),Z4013,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1846 u108 108),Z2677⟩,⟨⟨(R u7 Z700 7),Z3644,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1377,Z4087,Z1377,Z1377⟩,(R u71 Z2000 71),Z2787⟩,⟨⟨Z897,Z3839,Z897,Z897⟩,(R Z1505 u32 32),Z2299,(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2974 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3881,Z937,Z937⟩,Z1531,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R u112 Z3300 112) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2594⟩,⟨⟨(R Z577 u108 108),Z3509,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1231 57),(R Z4035 u32 32),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2698⟩,⟨⟨(R u112 Z775 112),Z3727,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1412,Z4111,Z1412,Z1412⟩,(R u57 Z2072 57),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u44 Z3072 44),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z3908,Z969,Z969⟩,Z1565,(R u112 Z2411 112)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,(R u107 Z1774 107),(R Z2642 u113 113)⟩,⟨⟨Z622,Z3560,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4054,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1429,Z4139,Z1429,Z1429⟩,(R Z2142 u58 58),Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3123 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3928,Z990,Z990⟩,Z1586,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,Z2659⟩,⟨⟨(R u70 Z667 70),Z3606,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4073,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2766⟩,⟨⟨Z875,Z3823,Z875,Z875⟩,⟨(R Z1478 u125 125),Z4162,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u44 (R Z2245 u43 43) 44) u48 48),Z2871⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3242 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3945,Z1032,Z1032⟩,(R u1 Z1659 1),(R Z2566 u58 58)⟩,⟨⟨(R u107 Z516 107),Z3443,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1194,Z4017,Z1194,Z1194⟩,(R Z1850 u108 108),Z2681⟩,⟨⟨(R u7 Z706 7),Z3658,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1384,(R (R Z4091 u32 32) u106 106),Z1384,Z1384⟩,Z2005,Z2792⟩,⟨⟨Z903,Z3859,Z903,Z903⟩,Z1511,Z2306,(R u128 Z2902 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2924 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3864,Z916,Z916⟩,Z1517,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3247 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,(R u65 Z1679 65),Z2581⟩,⟨⟨(R u44 Z542 44),Z3470,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1207,Z4023,Z1207,Z1207⟩,Z1863,Z2686⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,(R Z4098 u32 32),Z1395,Z1395⟩,Z2038,Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2998 u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,Z3896,Z948,Z948⟩,Z1547,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u112 Z3306 112) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3970,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u106 106),(R Z2616 u59 59)⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,⟨Z1269,Z4042,Z1269,Z1269⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z786,Z3737,Z786,Z786⟩,⟨Z1417,(R Z4118 u106 106),Z1417,Z1417⟩,(R u121 (R u107 Z2104 107) 121),Z2821⟩⟩,⟨⟨⟨Z162,Z3093,Z162,Z162⟩,⟨Z976,(R Z3913 u32 32),Z976,Z976⟩,Z1572,(R u107 Z2419 107)⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1783 107),Z2647⟩,⟨⟨(R u6 Z635 6),Z3570,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u89 89),Z4060,(R Z1317 u89 89),(R Z1317 u89 89)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨Z846,Z3783,Z846,Z846⟩,⟨Z1439,Z4151,Z1439,Z1439⟩,(R u107 Z2216 107),Z2847⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3180 u58 58) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3933,Z999,Z999⟩,(R u128 Z1626 128),(R u57 Z2499 57)⟩,⟨⟨Z477,Z3386,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2664⟩,⟨⟨(R u70 Z677 70),Z3620,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4078,Z1365,Z1365⟩,(R u7 Z1978 7),Z2776⟩,⟨⟨Z884,Z3828,Z884,Z884⟩,⟨Z1487,Z4167,Z1487,Z1487⟩,Z2278,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3874,Z925,Z925⟩,Z1522,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z311 71),(R u128 Z3292 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),(R Z3954 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2585⟩,⟨⟨Z556,Z3489,Z556,Z556⟩,⟨Z1214,Z4028,Z1214,Z1214⟩,(R Z1875 u5 5),Z2690⟩,⟨⟨(R u71 Z730 71),Z3691,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,(R Z4102 u106 106),Z1405,Z1405⟩,(R u112 Z2045 112),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3036 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3901,Z952,Z952⟩,Z1553,Z2382⟩,⟨⟨(R u1 Z377 1),(R u128 (R u112 Z3310 112) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u106 106),Z2625⟩,⟨⟨Z609,Z3525,Z609,Z609⟩,⟨Z1280,Z4046,Z1280,Z1280⟩,(R u6 Z1914 6),Z2724⟩,⟨⟨(R u1 Z800 1),Z3752,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1421,(R Z4122 u106 106),Z1421,Z1421⟩,(R u44 Z2118 44),Z2833⟩⟩,⟨⟨⟨Z188,(R u57 Z3110 57),Z188,Z188⟩,⟨Z980,(R Z3917 u106 106),Z980,Z980⟩,Z1578,Z2424⟩,⟨⟨Z431,Z3351,Z431,Z431⟩,⟨(R u7 Z1127 7),(R Z3990 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,Z2652⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,(R Z4064 u32 32),Z1322,Z1322⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨Z858,Z3789,Z858,Z858⟩,⟨Z1453,Z4155,Z1453,Z1453⟩,(R (R u107 Z2220 107) u108 108),Z2854⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3209 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3937,Z1003,Z1003⟩,Z1634,(R u57 Z2506 57)⟩,⟨⟨Z503,Z3408,Z503,Z503⟩,⟨Z1176,Z4010,Z1176,Z1176⟩,Z1835,Z2674⟩,⟨⟨(R u7 Z694 7),Z3635,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1372 u89 89),Z4084,(R Z1372 u89 89),(R Z1372 u89 89)⟩,(R u71 Z1994 71),Z2784⟩,⟨⟨Z894,Z3833,Z894,Z894⟩,Z1499,Z2287,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2937 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3878,Z931,Z931⟩,Z1528,Z2339⟩,⟨⟨Z315,(R u128 Z3297 128),Z315,Z315⟩,⟨(R u6 Z1063 6),(R Z3958 u106 106),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R Z2590 u113 113)⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4032,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2695⟩,⟨⟨Z768,Z3710,Z768,Z768⟩,⟨Z1409,Z4108,Z1409,Z1409⟩,Z2060,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3040 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z3905,Z962,Z962⟩,Z1562,(R (R Z2407 u43 43) u48 48)⟩,⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1100 70),Z3978,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1768 u43 43),Z2638⟩,⟨⟨Z616,Z3551,Z616,Z616⟩,⟨(R Z1292 u58 58),(R Z4050 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2736⟩,⟨⟨(R u1 Z808 1),Z3763,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1426,Z4136,Z1426,Z1426⟩,Z2126,Z2838⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3117 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3925,Z986,Z986⟩,Z1583,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z443,Z3373,Z443,Z443⟩,⟨(R u71 Z1142 71),(R Z3994 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1804 44),Z2656⟩,⟨⟨Z656,Z3596,Z656,Z656⟩,⟨Z1328,Z4070,Z1328,Z1328⟩,(R u7 Z1965 7),Z2762⟩,⟨⟨Z868,Z3805,Z868,Z868⟩,⟨Z1468,Z4159,Z1468,Z1468⟩,(R u44 Z2238 44),Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3233 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3942,Z1022,Z1022⟩,(R u1 Z1653 1),(R Z2562 u58 58)⟩,⟨⟨(R u107 Z510 107),Z3425,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1190,Z4014,Z1190,Z1190⟩,(R Z1847 u108 108),Z2678⟩,⟨⟨(R u7 Z701 7),Z3645,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4088,Z1378,Z1378⟩,(R u71 Z2002 71),Z2788⟩,⟨⟨Z898,Z3841,Z898,Z898⟩,Z1508,Z2301,(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2976 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3882,Z939,Z939⟩,Z1533,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 (R u112 Z3302 112) 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2595⟩,⟨⟨(R Z578 u108 108),Z3510,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1232 57),Z4036,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,Z2699⟩,⟨⟨Z777,Z3729,Z777,Z777⟩,⟨Z1413,Z4112,Z1413,Z1413⟩,(R u57 Z2074 57),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3909,Z972,Z972⟩,Z1566,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z403 65),Z3327,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,Z1775,(R Z2643 u113 113)⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,⟨Z1308,Z4056,Z1308,Z1308⟩,(R u70 Z1935 70),(R Z2749 u113 113)⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1430,Z4147,Z1430,Z1430⟩,(R u107 Z2209 107),Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3124 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z3929,Z992,Z992⟩,Z1614,(R u57 Z2490 57)⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1816 44),Z2660⟩,⟨⟨(R u70 Z668 70),Z3608,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4074,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1973 7),Z2767⟩,⟨⟨Z876,Z3824,Z876,Z876⟩,⟨(R (R Z1479 u89 89) u125 125),Z4163,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R u44 (R Z2248 u43 43) 44) u48 48),Z2875⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z3243 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3946,Z1034,Z1034⟩,Z1661,(R Z2567 u58 58)⟩,⟨⟨(R u107 Z519 107),Z3445,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1196,Z4018,Z1196,Z1196⟩,(R Z1851 u108 108),Z2682⟩,⟨⟨Z709,Z3661,Z709,Z709⟩,⟨Z1385,(R Z4093 u32 32),Z1385,Z1385⟩,Z2011,Z2796⟩,⟨⟨Z905,Z3860,Z905,Z905⟩,Z1512,Z2311,(R u128 Z2903 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475526 ok2475526)
