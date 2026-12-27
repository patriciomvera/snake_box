import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 16912621692) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405495) (lf 130857454854342)) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 12482986042) (lf 7449468967) (lf 7449468967)) (lf 15302434948) (lf 7584129069)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 139653412798566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 101553310987325458780586000) (lf 1153054011328954544)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 69825364451407) (lf 141304224686305))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 136349643374616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 62129454227529)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (lf 50032947060803) (lf 69826438324327)) (node (node (lf 12684894365) (lf 3506559) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 6510256201) (lf 8389615675)) (node (node (lf 88253503491431971867082756) (lf 1106010) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977645) (lf 12986944728738600452128) (lf 3260675))) (node (node (node (lf 630801) (lf 3440955) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421873) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 3457381) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855301943827497320592) (lf 15301640276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 140203907735727)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 94300641436780481776779288) (lf 12765696388745191309338) (lf 140754468700348)) (node (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 6778806307) (lf 3293453))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 15973834954)) (node (node (lf 101715631349911) (lf 3408241) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363446580124630417428) (lf 126458870415456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 62129856913489)) (node (node (lf 53330676293657) (lf 15435874309) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280857) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 127005338443943) (lf 1187924) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 15369535652) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 98966247473176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691372719) (lf 1908841)) (node (node (lf 401425) (lf 3473749) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 56630151012419) (lf 8389435437)) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353743) (lf 203417839222834)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 17114603743) (lf 141303956250817))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 57731139051561)) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 688200) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 69826438324271)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 5704851481) (lf 8255266907)) (node (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 141302345490593) (lf 3416479))) (node (node (node (lf 630829) (lf 3195197) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 105565196386356) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691323553) (lf 1117020816129425576)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (node (lf 3557187603) (lf 16643981396) (lf 3557187603) (lf 3557187603)) (lf 990906280989769924) (lf 140203773485263)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 53332555817037) (lf 1720444884832075870)) (node (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 7181459523) (lf 3244303))) (node (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 12214550582) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 130857655943338)) (node (node (lf 828746454143238280) (lf 3539313) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103366442524836) (lf 138553498501216) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 13577312605488242360368)) (node (node (lf 106113677910169) (lf 16107044869) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 139103322218701) (lf 141304359002353)) (node (node (lf 127005875298467) (lf 15033573472) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 61029942616103) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 10201137176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117023) (lf 57731273498665)) (node (node (lf 1450129) (lf 3293529) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 4899528773) (lf 1957999)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 138555109113976) (lf 855785096552431766) (lf 855785096552431766)) (lf 1080987069898670224) (lf 17181909224)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 17114587343) (lf 9482770506747171700928))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 11274977320) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228145) (lf 66527500509225)) (node (node (lf 83417800140907063963435012) (lf 3539297) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645356941328) (lf 15435874376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1679437) (lf 132507192090855)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 8120967193) (lf 8389369917)) (node (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 1679505) (lf 3211583) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 123157382692916) (lf 4094009387) (lf 4094009387)) (lf 106115557105825) (lf 7449960547)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 15301640282) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 8855513644349823500462)) (node (node (lf 14966579351) (lf 688133) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 56628540203047) (lf 12215001142) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 57731139264549) (lf 3391763))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 11880144576919061954627) (lf 7584178221)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 141303419363537)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 138553499295900) (lf 141304358969569)) (node (node (lf 8486322021408760414342) (lf 15436226662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 13208364209916567371846) (lf 3178785)))) (node (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866543) (lf 66527500755017)) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4899528713) (lf 62129856897103)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 1826967) (lf 140754200363192)) (node (node (lf 29139809902627) (lf 1105992) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 6510338141) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 3178809) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779502624) (lf 136905372803303)) (node (node (lf 98966516703364) (lf 3309923) (lf 98966516703364) (lf 98966516703364)) (node (lf 106114751766697) (lf 16912449608) (lf 106114751766697) (lf 106114751766697)) (lf 630853) (lf 140203907735783)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 52233044189211) (lf 17181941948)) (node (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 1153045214430625952) (lf 3178765))) (node (node (node (lf 1417373) (lf 3375425) (lf 1417373) (lf 1417373)) (node (lf 401453) (lf 131953475846196) (lf 401453) (lf 401453)) (lf 7121298999747529801888) (lf 7181459499)) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 33538661834789) (lf 16643981402) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 1974385)) (node (node (lf 35736342749209) (lf 15033171973) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 53332555767885) (lf 141304358756543)) (node (node (lf 96218610196643) (lf 12886089792) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 13134550210374361710628) (lf 3277077))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 8389484621)) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 1153054011731804336)) (node (node (lf 8265006124671624773776) (lf 139271) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94905178115550791936065562) (lf 69825498701915) (lf 141304358772929)) (node (node (lf 26940786663461) (lf 16107315312) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 13208364209366475784230) (lf 3293473))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 17046683665) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405487) (lf 130857454854310)) (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 8389533773)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 131957099724906) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553901283135817486237712) (lf 1007715)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 104466222637226) (lf 69825364451359) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 138548666662936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 62129454227497)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (lf 58829979623499) (lf 61030076833871)) (node (node (lf 14832378013) (lf 3539327) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 8120967253) (lf 8523833451)) (node (node (lf 88255274378863047984037892) (lf 15033171975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977629) (lf 123710025212113) (lf 3293443))) (node (node (node (lf 237573) (lf 3506491) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 136904835899561)) (node (node (lf 10256524826167014998022) (lf 3539301) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691421747) (lf 15435874388) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 140203773485287)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 12765696389844702937114) (lf 2089087)) (node (node (lf 30239321546787) (lf 10200743953) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 7181492323) (lf 3326221))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 15973834922)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 128657893703776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 62129856716849)) (node (node (lf 87045020344130017658339344) (lf 15436128358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288604825) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 127005875314855) (lf 737297) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 127558718357668) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 100065759117336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372703) (lf 62129454243941)) (node (node (lf 663569) (lf 3490133) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 12027628456416746422278) (lf 13429734147099646853164)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 136355548954736) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353741) (lf 2039929)) (node (node (lf 6644097059) (lf 12214255623) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 15101321375) (lf 141303956119745))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 102265856147496) (lf 32438613270563) (lf 32438613270563)) (lf 9371806279240076607646) (lf 66528037642313)) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 737352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509478091) (lf 69826438291535)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 8120868889) (lf 8255266875)) (node (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 123709890896033) (lf 3449251))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 12080185396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 1117024664621465768)) (node (node (lf 12282175639) (lf 3457383) (lf 12282175639) (lf 12282175639)) (node (lf 3959873587) (lf 16912449620) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 140203773485231)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 68725987057755) (lf 1720444884832075838)) (node (node (lf 56628540153895) (lf 12080021521) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 7181459491) (lf 3260687))) (node (node (node (lf 647199) (lf 3342661) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 7584178277)) (node (node (lf 828750302635278472) (lf 3359091) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366442524820) (lf 139653010145376) (lf 103366442524820) (lf 103366442524820)) (lf 16040714443) (lf 141303419363561)) (node (node (lf 123705863954585) (lf 16107217008) (lf 123705863954585) (lf 123705863954585)) (lf 7084382990303170461848) (lf 139103322218653) (lf 141304359002337)) (node (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 61029808365607) (lf 3277083)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 10201235480) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 66528037642343)) (node (node (lf 1712273) (lf 3359067) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 12885491776) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 62129856929895)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (node (lf 104465886920854) (lf 139654620758136) (lf 104465886920854) (lf 104465886920854)) (lf 6241820693) (lf 140754200363192)) (node (node (lf 11476983971) (lf 12885426183) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 17114587295) (lf 9482770506746634698944))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 11275026472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356162593) (lf 132506789404901)) (node (node (lf 83418980732527781374738436) (lf 3162467) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 15704342600) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 140203907735787)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 8120770585) (lf 1711436586065559612)) (node (node (lf 125905692598437) (lf 16107044871) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 1153045214564941984) (lf 3383707))) (node (node (node (lf 1286277) (lf 3277119) (lf 1286277) (lf 1286277)) (node (lf 368683) (lf 125356405981236) (lf 368683) (lf 368683)) (lf 141300197728417) (lf 7449960523)) (node (node (lf 18143619768341) (lf 3178861) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 15435874394) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 14966841503) (lf 1089620) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 88858040197222780681601030) (lf 12482723857) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084401006900703232156) (lf 6778806341) (lf 3178773))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (lf 1613893) (lf 8389484645)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (lf 8781650092566125297862) (lf 141303419314385)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 33539064487963) (lf 138553297830044) (lf 141304358969537)) (node (node (lf 8486322024707362447494) (lf 15704342545) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 13208364209916567371814) (lf 3211553)))) (node (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 126454038577176) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866527) (lf 66527500754985)) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 5436416069) (lf 62129856897071)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 31339772813337) (lf 1630359) (lf 8523849851)) (node (node (lf 29140078370853) (lf 688135) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 6510338129) (lf 3195139))) (node (node (node (lf 756683911430455428) (lf 3211577) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238511067168) (lf 132506789404841)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 17046683720) (lf 132504104607917) (lf 132504104607917)) (lf 761933) (lf 132507192058063)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 12765696389844770185290) (lf 140754468700348)) (node (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 6913040483) (lf 3195149))) (node (node (node (lf 1679517) (lf 3408193) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 61030076801099)) (node (node (lf 2214797333) (lf 3309935) (lf 2214797333) (lf 2214797333)) (node (lf 29140480991253) (lf 16912449626) (lf 29140480991253) (lf 29140480991253)) (lf 7449731143) (lf 7584211049)) (node (node (lf 53330676293663) (lf 15033475168) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 100616656707747) (lf 589841) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 15571132612) (lf 3162391))) (node (node (node (lf 1695879) (lf 3359055) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 8389484589)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 93694038668630720082395158) (lf 131956831289446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62127843418185) (lf 1085498367650955440)) (node (node (lf 8265006124671490523280) (lf 1105937) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 94905178124557991190806554) (lf 53332690034719) (lf 141304224751857)) (node (node (lf 31338833174565) (lf 16643981329) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 131407277777095) (lf 3178789))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 17046839422) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405471) (lf 127558852591782)) (node (node (lf 139273) (lf 3391829) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 8389533741)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 136355146301546) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123709085573325) (lf 1007667)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 12913153249393756454942) (lf 141304224555201))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 139648178307096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 66527500738633)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695672361) (lf 138551351017536) (lf 62125695672361) (lf 62125695672361)) (lf 50033081278531) (lf 61030076833839)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 6510256153) (lf 8523833435)) (node (node (lf 88255274414894044026257412) (lf 15033491552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311925) (lf 141302345490653) (lf 3326211))) (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 136905372803241)) (node (node (lf 10256632912558071889926) (lf 3359079) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 15704342612) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 131407411994831)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 1810525) (lf 69827243532351)) (node (node (lf 56627600613411) (lf 10201735192) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 6913024067) (lf 3162383))) (node (node (node (lf 647185) (lf 3490115) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 12214403126) (lf 12684992683) (lf 12684992683)) (lf 4765294659) (lf 130857655943338)) (node (node (lf 720660063086346376) (lf 3457393) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608667668) (lf 131956428636256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 7584161873)) (node (node (lf 87046200935750735069642768) (lf 15704342533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136902151184553) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 100617059360931) (lf 1187930) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 1892455) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 102264782405656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117047) (lf 66527500755045)) (node (node (lf 1187977) (lf 3211609) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 15503843527) (lf 13429788193594112835628)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168982) (lf 138554572243056) (lf 104465954168982) (lf 104465954168982)) (lf 1008921229322190992) (lf 206716307046456)) (node (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 140202833862863) (lf 141303419248833))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 105564391079976) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 66528037642281)) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 15033172040) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13826097355) (lf 69826438291503)) (node (node (lf 2214846491) (lf 139269) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 8120967241) (lf 8255135803)) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 141302345474209) (lf 3482023))) (node (node (node (lf 1286289) (lf 3309885) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 12080283700) (lf 1417261) (lf 1417261)) (lf 106115557171377) (lf 1117024664621449384)) (node (node (lf 12282224791) (lf 3539303) (lf 12282224791) (lf 12282224791)) (node (lf 3691405347) (lf 17046683732) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 140203773452495)) (node (node (lf 14966579355) (lf 589829) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 53332555816989) (lf 1720444884831944766)) (node (node (lf 56628003266595) (lf 12080783412) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472861) (lf 106993846205060452603936802) (lf 3293455))) (node (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 125356540198966) (lf 846773498580123812) (lf 846773498580123812)) (lf 6644359235) (lf 8389533803)) (node (node (lf 828750302635262088) (lf 3391859) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101167217803412) (lf 126459138850916) (lf 101167217803412) (lf 101167217803412)) (lf 14966972615) (lf 132507192074449)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594024) (lf 138553499295948) (lf 141304359002305)) (node (node (lf 6715398561535624495238) (lf 15302008932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956079) (lf 56631493189671) (lf 3490077)))) (node (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 10201284632) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 62129454243913)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 12885590080) (lf 16040452263) (lf 16040452263)) (lf 5436416071) (lf 69826572574827)) (node (node (lf 85837127663781805736280084) (lf 3539325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 1531274456545656852) (lf 17181909176)) (node (node (lf 93469629776035) (lf 12886007872) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311931) (lf 1144037465621381278) (lf 9482761497348356702400))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 123156577386536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 136904835916005)) (node (node (lf 99516339658901) (lf 3228003) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 16107044936) (lf 132503030849705) (lf 132503030849705)) (lf 630859) (lf 132507192090831)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 1549304248150851608) (lf 141304224522429)) (node (node (lf 125906229469349) (lf 16107233392) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 9445746397716005126304) (lf 3211529))) (node (node (node (lf 1417349) (lf 3309887) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 106115288670369) (lf 7449960491)) (node (node (lf 13745439023113) (lf 3309933) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 15704342618) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 8191210140627843104918) (lf 737285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 68725718605901) (lf 141304358887647)) (node (node (lf 88859811084653856798556166) (lf 12483436602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 6778806309) (lf 3195157))) (node (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 7181475917)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 138553766936676) (lf 34638441930791) (lf 34638441930791)) (lf 1712209) (lf 132506789224625)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 94905178124558541550665770) (lf 1826911) (lf 141304358904033)) (node (node (lf 8486322024707295297670) (lf 15704662122) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 13208337187768711561254) (lf 3244321)))) (node (node (node (node (lf 1220741) (lf 3178801) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 128653061865496) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 57731273269289)) (node (node (lf 3422773267) (lf 3277149) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (lf 99135754491495030974873608) (lf 69826572574799)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 66524279136309) (lf 14966907031) (lf 8389615723)) (node (node (lf 55528894308389) (lf 1106004) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 6510338081) (lf 3219847))) (node (node (node (lf 237585) (lf 3359035) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 11806208974138999439392) (lf 136904835915945)) (node (node (lf 30238247673875) (lf 3391845) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607913) (lf 737364) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 132507192058031)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 12765696389844770185242) (lf 140754468700348)) (node (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 7181475939) (lf 3244301))) (node (node (node (lf 1679533) (lf 3440961) (lf 1679533) (lf 1679533)) (node (lf 368677) (lf 138550545711156) (lf 368677) (lf 368677)) (lf 9445602264933595545760) (lf 61030076801067)) (node (node (lf 1677893641) (lf 3342703) (lf 1677893641) (lf 1677893641)) (node (lf 11363464596172608782372) (lf 17046683738) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 7584211025)) (node (node (lf 35736342732825) (lf 15301640197) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 127004935774371) (lf 1187912) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808193998979228) (lf 15571132580) (lf 3211543))) (node (node (node (lf 1433759) (lf 3457359) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 12482838586) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 8389533797)) (node (node (lf 10604478619) (lf 3424633) (lf 10604478619) (lf 10604478619)) (node (lf 11437260579666835947558) (lf 136354877866086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192781) (lf 1153054011731607728)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 69825498701903) (lf 141304224751841)) (node (node (lf 57727112241189) (lf 16644186232) (lf 57727112241189) (lf 57727112241189)) (lf 96111964126363120197550110) (lf 128108608413863) (lf 3195173))))) (node (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 89462576903014139050622984) (lf 92369177608216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117051) (lf 130857387475110)) (node (node (lf 270353) (lf 3424597) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 8389435469)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 132505178595533) (lf 811059)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 15101321423) (lf 141303956250849))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 66527500738601)) (node (node (lf 46732801122323) (lf 3375457) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 139650862661696) (lf 62126769446957) (lf 62126769446957)) (lf 58829979607107) (lf 69826438324303)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 8120868937) (lf 8523833403)) (node (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 630813) (lf 3178813) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 1080992019110461608)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 16107044948) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 131407411994799)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 30239724216359) (lf 11274616849) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 6913024035) (lf 3211535))) (node (node (node (lf 647175) (lf 3195205) (lf 647175) (lf 647175)) (node (lf 11879686309) (lf 12214501430) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 15772237994)) (node (node (lf 828750302635278484) (lf 3482023) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447589) (lf 136354475212896) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 7583965233)) (node (node (lf 123705863954589) (lf 15704563818) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184537) (lf 105180088500219139439820828) (lf 141304359002361)) (node (node (lf 127005338427555) (lf 15033171985) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 57731273482279) (lf 3195163)))) (node (node (node (node (lf 10872733828) (lf 3457321) (lf 10872733828) (lf 10872733828)) (node (lf 89464347826477860678582280) (lf 105563317338136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117039) (lf 57731273498697)) (node (node (lf 1319057) (lf 3277145) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 126457663250566) (lf 13429788190295175299116)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (node (lf 101167352037526) (lf 139654083887216) (lf 101167352037526) (lf 101167352037526)) (lf 1080978823360118928) (lf 141303956185273)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 140202833862815) (lf 9482770506747171700960))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 11274879016) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260913) (lf 62129453998121)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 15301640264) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15705161931) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 6510157849) (lf 2072701)) (node (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 1153045214564942032) (lf 3514795))) (node (node (node (lf 1417361) (lf 3162431) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 12080332852) (lf 3020251173) (lf 3020251173)) (lf 106115557171361) (lf 1925227)) (node (node (lf 819742003801809030) (lf 3391851) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691405331) (lf 15033172058) (lf 3691405331) (lf 3691405331)) (lf 5436465223) (lf 140203773452463)) (node (node (lf 12819095703) (lf 1089608) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 51133398294605) (lf 14093884496544365527102)) (node (node (lf 56628540137507) (lf 12214255633) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 1876069) (lf 3326223))) (node (node (node (lf 9961593105864873607174) (lf 3227975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 7584178253)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 128658162139236) (lf 103366241058964) (lf 103366241058964)) (lf 16040714439) (lf 132507192074417)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405299277976) (lf 123160135041180) (lf 141304358969585)) (node (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956063) (lf 61029808136231) (lf 3522845)))) (node (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866551) (lf 62129454243881)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 12885639232) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 69826572574823)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 1827015) (lf 16712007864)) (node (node (lf 1351717) (lf 589831) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 1843297) (lf 3162371))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 125355600674856) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779568160) (lf 128108608659625)) (node (node (lf 85772108734596) (lf 3260771) (lf 85772108734596) (lf 85772108734596)) (node (lf 132504104607919) (lf 16643981384) (lf 132504104607919) (lf 132504104607919)) (lf 663629) (lf 132507192090799)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 12691900407449651839000) (lf 17181941980)) (node (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 1153045214564843680) (lf 3227913))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 141300197630113) (lf 7181459531)) (node (node (lf 1677910037) (lf 3342701) (lf 1677910037) (lf 1677910037)) (node (lf 31339638579237) (lf 16107044954) (lf 31339638579237) (lf 31339638579237)) (lf 7449731147) (lf 9372022478413690945710)) (node (node (lf 1318945) (lf 1089626) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 68725718605853) (lf 141304358887615)) (node (node (lf 88859811120685952352403462) (lf 12885426193) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401697948) (lf 7047258149) (lf 3227925))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 138550679928886) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 7181475885)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (lf 62127843434569) (lf 1153054011731804368)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 94905178124558541550665754) (lf 53332690034767) (lf 141304358904001)) (node (node (lf 1384489) (lf 16107044881) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 13208364209916567142438) (lf 3277089)))) (node (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 66528037642341)) (node (node (lf 10109040946669330530323) (lf 3342685) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 62125695688745) (lf 128655746220096) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 69826572574767)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 14899789974) (lf 8389615707)) (node (node (lf 55528894341157) (lf 737287) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 6510321697) (lf 3227907))) (node (node (node (lf 368657) (lf 3391803) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421881) (lf 136905372803301)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 15033172052) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 140203907735759)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 94300641405253634983526424) (lf 104576584825608357357895706) (lf 16980345020)) (node (node (lf 8412526040113757855876) (lf 17046683655) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 6778806339) (lf 3260685))) (node (node (node (lf 918828892453732484) (lf 3473729) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 499757) (lf 139650057355316) (lf 499757) (lf 499757)) (lf 9445602264933595480224) (lf 109412288176132714901618730)) (node (node (lf 84626873552489231146975240) (lf 3375473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464596172608782356) (lf 125359358771296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100949364644900102929465414) (lf 7584210993)) (node (node (lf 53330676293661) (lf 15301910628) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280873) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 100617059377319) (lf 688145) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 127558718357668) (lf 3227927))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 12482936890) (lf 4228243495) (lf 4228243495)) (lf 13691822212) (lf 7584129101)) (node (node (lf 12483526811) (lf 3449251) (lf 12483526811) (lf 12483526811)) (node (lf 11437260579666835947542) (lf 138553901154406) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192777) (lf 9445818464106941382832)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 69825498701855) (lf 141304224751809)) (node (node (lf 31339370061863) (lf 16912449553) (lf 31339370061863) (lf 31339370061863)) (lf 96114251527134608856825886) (lf 131407143297191) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324e00b80130c2e324615482108087010c4a48c39126a0d8438a8c338f1631ca5f9c6090c8618f462b895d12c20be42dd869717e62f0a021cc39126a0d8438b8715017600044928c331282031460e8ba90fb60f7c0e087990fe225345fd8043125b25d45cb892c97f70d8438a877d125b2564290895080871d0c21686091872010c496801700262fec49c820d101620343d487ab117a217464789690f260aa42cb843b025e0592647c6090c7218fc646cc8d12c130ce61c893506c21c5c38a8c3312ea2e5c639c95912a214844a64c3387d6182400b801318661dec3be896912b2315c49c82a90422202440687b30f56245c42e874d0b3a10ea62bc6090c8618f44ae896117861a5c460874b0f5a247a619c3eb085a182461c8935017624bc4938017002600445fd8939186625a41548211101a1eac42e843b0076055c0754c338c12005c0098c330c7218fc106896118ae25725fdc7430c12190c31e864512ba25843c98bc318e62fea646cbc312b9322e03783fd10a71f2c46c8852991307042fb4849920e2122643c3cf0e7132161d28970990706d45ef44d389a2134a5f3c35717cd32063d889028f9f0ecc17447a780de1e9c3e74c7f87360dda63ec6ab0e9131ee16182e098f30d2438b4c77877e1cfa62bcc571785204e3d8881298eb23fc4064c73979622ea638c38d05d2063c0074c6f85ca31b659a873298d70844317894c9787006400b8bc298d310345f64b35966a209a633cb35110d319634b8c638b7617c2630c5bb0be9317e2dd86970c1617ca62ec4010619316e0f1860298b3105c1c24c579886202a62ac59118a71b343ae4c518e922f2c4534bdd8ebe2f743b04c4f8526020a626c63f0e21312e31c871098930d2438a4847988a216a269c4d30e910ec642383b0988f0d6c38a4c45921a209261acc350e91310e48688bc98832d144044c3f86ca1c5a5e7cb2d0d2e2f3a61ec6a10bf120be4178c3b9232216261cc94d0a52254261bc7ab11f930d65e68b2c8fcb24143f24c338c7219144b081cb127130c63a684dd0e951f9e48387e6985f182400b8013039608444b082a90c7225a2615cc2b104530b634e874898571ecc48b874c98530af42304c27877e0e12407c80f086a1eb442f4c258a121bf2611c90118432dbc2f94c1f8f021cda60ec3490619306e1ca8732983320a41068c178f5a203a60ac76b0e6d304e3848823123223aa608c3b90e71303e31e8c0d86ca1c4a605c8230f66245c3a44c098d721d7a603c733180b23ec601c90d121530063c5871097ff2f2c4114b7b96f6245a5fec7710b1216dc28f84e3091d2fee3c3874b0d2e25a25fcc76f0e212fde5a2882297eb101c5a14bf3917a17cc5f8c7a9118d2fbe2bc874c97db0d0c1864bc19782203a5f5c3bf0e712fa60da85dc97cf0af42314be58d22180a5f1c77f0e712f863d8882c97bf19042ee4bdd8b261b040414bdb8f66245c3a54bd98796017a445c8fb121a209417047af8f5e222a5ebc77f0e292f563be8714977b1dcc3bf8bbc910b24344424bd386be1c5a5e8cb6710512f3e3a58bcd91f22f2e48c891697932e7c47c4bc78a961cca5e2c4870be12f0e2dd85d89783239c4804bbf8ee21df45dec9750e3625c25ddc77d0e71201e47b880697730d3c3894bb786ea20f63d9883c976b0b145d9c017002a0b8243ac34f0e29204643a8810976318d438848758f5e21d25d7c35b0f121c4a5d6c58b0b6d21be47b886e9757170c3844b7596ea20925d4c349061d2e9e31c8ba58f0e1c425d1c3c90e712e86162839b05b92e7e48c88c4973b131c02f4b9b88f217625ccc4c10ccd2e5e3b88714972b1a0c342804a9727130439b40d38586245c48e87b30f56208c42c883305be10dc06982fe971313bc5c44b918d9e13bc0414b8f848e19a25c6c1dd0c7a18125c5c6bb01052e2614b8082970f1dbc3ae4b85838206525c1c69315c12e0618b860b0e060aa40e5819d0be62dfe1048b7d918a2dee48c880886ff0dfc5718729159d2de620d841901052dde35f87690eb92dd648688fa96e70bf42f98b71906a2dbe47388ca96db26944ad800e96d7106c2c9876496c31ee45b04b698e3e2b3a5b3c7ad11812d960e582fc86ff256c4d2837f16c7091c0074b618d02012a5afc6b30ebd2d6e3cd800886ff26944f48b5d15d60dfc5ad866286ff2d74575837f08360e2a1bfc37f16be03f408e8acf0e3e1cfc5744b5f959e1c94575841b07050dfe567871f15d21c9457589a512b60e341bf811b07720efc54c8a5101fa053400786630d221acc3618ae515c22d7c57387670ec12d7e3828703065e184c38688f911f61ecc3d488c5104a17cc16e81c1032e06525aec725159d2d6e36586c901052d663e38b5780962d563ce87ba96a71a4c2f94b518cd62b8a5a7c799014e2d363cb8008969700240258797120a1ee25a4c2fd168f23e45a2c919105d2d0e1d9838496830fcc3a54b3f88f22ab259ec1cf03a22cee004806f0f36241c3e34b398f8e01ba59bc67d15c92cd63d5890e96672b9c55f8b318a4e2ab2597c1dd0c092cb6309870c9657078c3024b29832e1782593c61f0e192c9652a861314b12c8e1978a629643298c58fc33914512c765618613158d2c6e58c8a63065e291258cc31d0646292258bcb1715e62bf43058b0a962f2c5c576861315e12c5e306861f15f5) (q (ReplayFast.packedGroup 6 0x1ce438a8761087e33441e9837d1932199a6a0c07300ea1b4c3688767176134fe3b585b69a7b12b43334cff8f5a024c047897d13fa33fc69dc7810b6d25f604980910ef625f269cc3e50e9534de31b85da9a6b1c1c17e47c98f9201ba699c6330bb534c63c186fc9a5f33e417f4d2d8eda31aa456c8af1159346e68d870c9a5703f41c24d2991f62cb2693c6350bb934961a784609a471c841cd873298371c8460d4d218c8a1c4268fc70505f9347634886fc9a3718ac4ee4d198e92345e67685f69a2b1ccc0ce8d13922a2f8416e4917922e344648c88de9a1f0cfc3994cff99fe27a2454cc0311513436047808d1a17032c1aa80ea9a131a4c2e185f09a0f0b0c16e4d0587be1d7a681cc8505b934061ef86910ebd3396047808d062a0c8c19d8ce513a133fe29689dc8f5b014402687ad0b1215ba67bc19d0bb125f631f87008f5b1eb44be89e8999f1c8c667497d93c214844ee48c1815a0b823d9c1cb0be51eb65028cdf13c215d42a285a513ca1c9467589fd0e2a1c444be89f119ee273467f87ad13920da467a47ad93e227b42dd8609033a277423c8b9b117623043d987ad11d622243848515058602b44e8835513892fc60e587090be62fc44764cff8c8627744e48d0113a20d5467f4d01862a1c9416181cb19fa27641b38cff8a52271267ec3eb192a33ee17e8cf9923a20ce47f883299ef1eac67ac9c50a522772676c91d187723fc464497d8e2201d44be89330c7218d44fc89ed0cd627d461d8c99001e199c12389d5058a0b2c4e68c4913a130ee38a87110c12277431c89f90c7a272431a89ed0e720e3418a8ced19e630ec4e64cf3833a0b745e88b9a99db1c5418a85d50e720e3461d89cd05ba208c3d98cec9877312462389d113b20fac1548435187633b2678c0cb069a03aa676c725112623ac48b853b0e121d2424f865b0d2233b2677c69519db19844fa4ceb93c233a629389dc99cf028428a4ce5938a338e06580ea99c3013449980cb016d337e028804d0ae533760e589c899b7023c0468315067603ac4e24cd9871a1cca66bc1cb19ab0aa41074cd3869e2762668c715087e01cc03883bf189210825fbcbf705fd333e34a8748999b0d3c4e84ccb871a1cfa664c35f0e25331e0f48606998b07a43024bef87ca2fba661c7690e7133063b4873690c3248c21b87b18f62218265fc6a10be132f616582fe99770d241744cb9812202340f1821e996f0f7c1f9845f0772275265ac6a10be532ce0fc843496b70f8417f479b920e1e6a3cec79d08ee2d6a5accb5900dd32c616182fe995f056c1f4843a995b02a416f4cab871e10da654c32f058a0e3c16e4ca783c60c4a3dcc7b900952d3616487998f322d32652c3a50e65236e05682de8e9f01bc35787cd1146236a116c22d046214f429d80f101ea129c2518b4a87af0f943a743d587ae01641ea4ca38e361ccc48487b3122e2d02650c50b0e012f661e68bd8993f1af40f38602993b0d2c1854c9b993615a439b4c9b8e6e1ce42b58bd899332e4c2564bbd891a2ef264bc4c708fd32066408c97145e188c5574c978c5e188451b4c8199022bc2649c609003e00844a78629191f177c4af4c81956a18a451e4c7398e22ac43148a3898e3183c3088a2e98df050c0a7845e98d710343b04c5787920baa61ccc9705c130ce2c385ae97171af45c5482d905a32043864c2f929a0004293895097f71c9464a4bf3835617725dfc1db061d2ef635d8600926b0704303492f83d20c3a496c1af0bb922f6135805e8f530fac3a540438382180a000c96d00860c5438a896d00022efc6394043800225b461c893500861c1400b80150e221eac49e82e1104a1ea438a880b06aa0d9c1b48941129230bc49c47ab86c21c5217cc3610e25010e4b68001177a252438287030032005c00a80430c120be449e82e1104a1eac41442f992da000461c893512a20be44a647ab8f521eb440588c1191e17644b4895d0c6a190c4b08c9312710be65fd852112e2256438d877112e9010e4b6871712da00045de89490e0a30e449a8017002a004c1b0835506d224f44a0893905c220943d4880b10b60be44ba871b12e21dec4b482a918d500064b68043000210c618a87148003010c4b68001062a02ec00b8015101a10c44a4878b0efe1dcc3c4895912e225d44b488bd128231744a282c507360b8c41387ab121e1ccc2ad8950917b0c645f989388863182419589390c8618f4322895d12c225344b48bc3117a1ea4470867d12e21d9c3be897512b21a5c27f86e90862315a406c3150e2d0cfe5e58908800325b40008c331291031634b8bda800325b40218315127a1c5c3048c39126a02ec4978927002e004c0088001124a10b44968941018a30745d487db07be07043cc8839067e07dc63789690552082c40687ab10ba00ec075815718e210e2637cc39126a02ec497892700221e1c01d80eb01d2047c0a28178925b0c5418f89390c8a25344b48bf31259010e4b68c6f008532161c68738808730e449a8043127a1c5400b801506aa0d9c1b48941129224e416182e1104a1ea44058c2f0e212e1e3598b86985f005c0098609185d0be600b80130ede25a4154820705f21d9c6428434992f0b0c4a04c6f92da010c49e8951129a14844ac878b0efa25244b883a518de15444aa4c6f802e00546374c9587d61d32617cc2f0419) (ReplayFast.packedGroup 6 0x240447388cb11f62434412890b058637b455f8da903ee26744ef895113c2254c22d8461071a0ee40ba8acb00721c6c33e8da515821f0431b8daf15852d8e5b18df29b6336a41d98da1158219f46d84df5891a13ca3e2c7c500dd37ce5668da91bda37bc55f4df1898e17826f7c5890ec137b66ce8de99bd22b226d4cd9d159236a45638deb8f1a374a6f4c52d1551379e2b08de5875a1cca6f1c28305020bf26f0c3fb0afe1d326d4cd9d15922aa46d48ddf86c614cc5094ddd81520eb416f4ddb875a1ccc6eac11305bd36a66ce8ac91552376c6ea8acd1b3a1c6c5648d9114ce07dc4ce89530cda19f45628ac11b422934161831d0e1a23ec486890b104a36a433e899d13be25444a9838d0f8205f40074ddb95961e146e847c18d0a1ccc16e82df0346044c40087c11729376602587c191461f026ebc6371b052d8e3488695158a26744a98b630cc537566ce8ac915521de46e84dd3955237462968abe9b9f152c55e4dcd9b4229326e3cd81158136761b28dc71b3a372e1b28dc99b8e36646d6cdad1581371e1b28dc58f121dfc5638acb0cfa2b046e1c6430e2d37062dd8ac096ab19b4565479b8f36002240fc2ab00962d5440f486991ee21a26dfc27504e60bf26dec2450705369622d8da5044d219e48388669b772b2c1dc8d6d0e7906f60c881bc9b73064c1c14db78d221d926dac6910c0136ce3398ac49b631ce45654daf839e171c2f948538d321a6c037885307fd36b633e8c11159536ae35087489b53003c6d3c247070536961c68da3832e0b726d0c1b50f9d367e3358ac49b2f2afc3c28d969b3b2b1c6cdc6450e25366632187129b2f19f45654d95958e364e15e86f89a2319b456248c59a2223126c8c34b0616076c6c7c99d12a6003a6c6cabf1b1714bc5544d89958e360c56548e1980623826c3c28d0cc53616197831d152a10045334d838cfa2b026c0c67d158d35fe0f1830a919323fc46485f29afb0b2c1f983769af72d043a58d7987ca298a212c1e90625108e212807d0845347e2fb88c9119623fc473891d106a347c3a54d77946a2b945758a8305520f9421a4d71882a2e226b7cb7505b935b62b4856b00bd358602d805d07a53486306870d179217d2666c2ed05d2049405b4cc38816031c1864cc195120e5454f4c71803e10fe0d5800e86fb0df421f802f006201dc03c8989175231c466183c9199931c64d2843f135a00bc018837d13122ea44c6876f17ba26140e589990c3a1d7c34886b31362170c2f988cb11ce20d466183c9077e26544c88c4f863e2ff616583e105f92f763228cc8887f33046b7876f17ba10fc14486c10ede35bc3ae8589198235c437e4b7991da1c2221fcd6f198226940418593029e123c28f437d934a1dbc1be843f18e233046b7876f17ba33046b78b7917f926963b78c4a879b00c4627437d99821dbc3598cc30ebe0f341be8c990cc910fe6b28cc10ede35bc661838d087e0ee46b58d611ada26b469089a49ad71b0420c875e998316445bb4bfd998610fe66081291ad61dbc6b783cd0d7e1b046b086b30d720e3421f805d07962ff44d689b10b862694638cc4d1351269663889a497fb020c2c98761028a053c5fe856e934b26544cc8d79130910fe6608129079a1b0435f82d51ade0f4c21f85890b26020c4cc89a50a42267221fc76f0ec210fc38a4d6b8ede34826b0c2c5058635821e6c76f0e221dbc6b7875f0eba16442c983cd0b120e3430486390c7e19146b88d7705e610746b58083058a26b44ca8999135226142dd8d79865633cc4ce4d77884235d614486fc9ae70b141618a609ae314342628736879b103c1e583cd0882020c495805f0e6e131437e4d6f8e6a33026b0cd6b1ada00bc0188d61131935b60418b791acd35ae4c88a61010635a620f8d678b261d826b2c5bb0b7a2be23e2c9050f89358e16282dc9ac3105c1894d5f8ece1d726aec2470ccd356e35886fa910f23fc4434d598d861d7245fc8ff117d1f8e47f87e299b7336c48f4d578ee61c526aac3eb1a7d354e3c48c4a9aa31e246234d3f8586329418b8d3e9a9f18fc38b4cf78b76184467b4d4d8b861a843d94d3f921e338641982fe906f218c41b4cdb96de17c2669c7230e9525f6382874a8e6b1eb4049808f011a013402889e512fa27b44f0856f0ae616dc3c08d3f1a821e1439a89f9140a27f44ec861f0e4a334c6a6874b123a23fc47e852b0e1a271418a832319b603b467089d09a9b01d40288cef895a33ba6a5c7691a931ae43ae4d47979a1d2266eccdd0e9933361df8420996f024404783df196e33342304cb78122023c65b4cef8d2233ba695cced0e9133fe60d8cdf980a1c324bec97d19bd110e22182e899d718d4301497d92fa277266ecbcd0e1925f64be89fd0a4e2782669c3df00e201341f28d2b13a9334624f866092fb33444f287ad0126023c4be89f919d627d43948cff0c1218d432189dd13e227242e186931a8227a427f8d470e2a1d744fc89dd09fe190c4e4863513e2182450285790e92247448f88ff11ce23244728cdd0dd227441548cd29a8f1d9c3bf8a0513b215e43a482a91a8b247c3748d4391ce23926a0c77d0b6d33fe02680511a853376304864319ba17ca675c07500a212b43304cd18f5a01cc026807500a233fc67589fd1a82334436a86351a871c443be856e99a3013c02680750ece))) (q (ReplayFast.packedGroup 6 0x8a42bc01110ad06f600f81bc8077006c01d4039803600e2009c085004a004a041c92b010500360068082801f26d400748ff932a003a47bc98d001d23d64de800e91e726e400748f19382003a477c9b1001d23ae4cc800e91cf262400748d99302003a45cc9ad001d22de4d4800e916b261400748b39322003a457c9a1001d228e4bd800e80f301e4007407780ee003a019c033001d00c6018800e805b00b400740238046003a42bc927001d01ee03d800e805f00bc007404b90ae012a004c857001101be451806e8f47228c3d14891914622423fcc8a30ff11fb646c87ec8f7f23643df47a591b21e923d0c8d90f411f4647b87d08f3f23dc3cf47ff91ee1ffa3efc8f70fbd1f5e47b87d68f6f23dc3db4877920e21da40bc907102d1ff648387fc8fab241c3ea45cd920a1732427c905109d205648288149007241440147db920a1f6a43dc8ff10f522564868b78813f243404f4893921a225241fc90d107d219648c88648f9724643e548639232224a08ac86302292116431884488e322bc23847c3915e1f0a44cc8af1131137e47384de8e1323d4384487d91e61c2243dc8ef0e11219647587088fdf23c438445cd916617323f6c8b70b991f4645a85cc8f9b22e42e644df90fa137a3e5c87b09bd11c64328470822b1fbc08a47c38fda045204fc7d1013d01be3e6806e8f7f1f2c037404b8f86012a3dec7bd00951e963df804a80131e9400447a38f4600223d0c7a100111e7e3cf8008845b1cac11640d38636034a429c69710a531c63148cf2967b00a459e4797802e1e5a61fc5bb1a410f5e39383d6987b170c61e4c11806635c2606c64318192e461a68cc2968300cc5c840c3804e030a157c089055d0ab604482ac856302241584163810e058a0b2c08702c902ce00a80b28a031c9c5a042ab81120aaa0d2c0170349068600b81a08347005c0d141d5805207520e9c02903a5075e01481d6891700ac245447d803211f201bc08b0a01004e00980368a07022c28140b1802a02c25cac71b0e9506f613181bc97171dfc6084b8986b61f3a4cec3571b4123f60108c968a23024c288448f8066123a240c021090100ee016803a8a1b024c286450f8126143a05bc01d016d02e600e80b8857f024415f4177811e05da0bdc08f02f500e60168038919700cc5c440cf805e033a0f9c03103e507b601881ec88ff008423f42c181220b020dfc01f037d05e6047817883e300c40f841f5806207d20f7c03103dd06ee00f81ba8373007c0dc47978b7617142e3800903461e5c48287fa8f83058419684368dff01741ee443f887e26744f08403080a020c3e088cb11fa0af45c5863b0dfe14245548abf181e14b456448fd958e232c3e0843f080e2b344ce89e1080610140418b95062a0d941b184451592284c2988abf18e223f447f891d187d23f647e8d9698e31a446da82190c0e138c27685b6972b2b1c3e08c7118222e526c2c48d0c0d2e56564843f0802299c2038acd07be2b2c38d8d850e96247447f88fd0cfa2b045ca8d978e1a18ac5544d85887e2b2c465899d13c2100c20280831bae36d261fc3df187d31c66e48ac69757245c3a548ed921a23b45d548cb91961f0421f899d13c2100c20280831b5a2afc6cb8ac91b0a26744f0843f080610140418509057a101c56683df1a3a31c43048d909b0b10fc2008a671b0a0ca45268a13076605d45f34d97857a365a6d6cde9087e232c15e87c1133a278420184050106365e3228d918df2139c38048cb958e372c56487c11b5a10fc2038acd0802299c1ef8b951b211f0621f87c1119618ec4ce89e1080610145de80828f8310fc22387c11592232c2038acd133a278420184050106100453383df1b2e18dc6d08b95149a0b0c6da848d1b6136d62468db49b63180430286c503822b1417e8cf919a5365e5638ac11b2e1f046f44da98c7a1c5a465c43f0802299c2038acd07be1f0456488cb15822e546f58d9195862b1c58e869718e31c3447e88ff123a30fe3a587251579232e3e08ac91bd61f045648ac7155214b46cb47c1887e111c6e2443f8f8218244ce89531552232c15e8ac70c422b0421f85dc91972aa44658ac91bbe36445548da915861f044658ac90c562b1c3128ac113c226745c58c3f0c12254c2308169007231c41134da98f82185430c860f158e2b2456083650f123662468c8e711a136966888ac69b3b15d42d845998b321d226cac1b3044d36463e08609187e2aa46c88ac90c5636526c8caa90c120d946cc8ac10c42365261fc7c111962b24554862b158e1e346e84b95862a0c746e64b6385ba209e47f8826919f2434467490b8c121c5a3e3c11708b91eee38d8de70d4e01bc3e389070f7619ec33c804a91cb198425f85da91971f043048c3e904b08fc1c147c19b3a2b245548ddf1b5236445338d9d159226744f089531bda2afc3e08ac7057a116c230838d07660edc1da8175149a017c01c82c3063a1c3428588fb12022434473882511960b746d281970c8218ec37e821f15822b0c34881c10baa17ca3e0cded157e36745648df31b5236445338aa913be25444cd89e112a636c4526831d0e1a23ec48088fd121a239c47f890b104a239448e8b630f820a6c15c86e909ee36ec18e82c30e361d2c1fc83fb00de1f1c48387bb1bb62e523e0cb631b22299c6ce8ac91be636c4526831d0e1a) (q (ReplayFast.packedGroup 6 0x80e70a820315962b6c5888579099a1d346cb8dc587ca3a22266c5790a8e25c44dd82c5123a246c490892310f6224c45687b10a4a14ec29e80f101ea03cc2668af50e221c54753863f062a0f941c7843505522c32101ce15040637142bc8abd15b237445688e9f0a4a2852234c46908f93a7e38887150c6a18fc1aa836715a62b5c34b8d7a9ba315e44f1899f12aa15f42bf82c50a4a285438a831506aa0d9c5348d7b152e36c44b9838f10462d1441e886505fe378c1bb85bf0b822ce404d879a9b8b38543a683e507be0dc46e28ac91ba22a8c2928e6d1441371670a874d07ca0dc474f87150a4a38b46e283671c053a7e3a683e51b2e2a5443a8a6684072484456891b11262474162837104062b244b689b715b2151c2bc887b0a4a14f429d80f101ea03cc24f84cd15e6195c5828e570e721cdc333812904ca0a442b78249098e27960c885e0899b11bc61585bd0b821e6c00487f310f2058c2d084b3099a12a2101c91f1a860b1410185790afe15f455e899f13c6255c4f28e9f15a21c4430486350c7e3aac5698ad715561a5c27f86e904b20aa414f8739152e1f145ec88d309621a3a755c91b0c6a23b45694e9f923a209c4b98e9e8407080c754cabd1d4314845554e9f952e149470d8a148a9318a45cd42039d3e080c2a48ea10a4a3a9e38887151c5a3a941b38a19141618d47268a1a9d4b3a8c7268a629d432b0472a8ea10e29152649187b11236224c41f891d104e0b141f2838f06560ddc6b1843706ea10d45d980f101ea06640cd808705520a7411a881b103237642a4853b10f611bc3cf89a7136618fc72a420384060b1438887151d4238e42928ea306ce286431a8a1a9d472a6c31a8a9c9d432b0454a8635069e2b0c7268a668407248c3d8891d187620cc41382c507ca0e3c19587c1086a358c10182a903f232d417e87110e2a260431a863f15f53a7e218819d1d3b247474dc8271d3332146b14e978a42284274ac5211525362e6c58a129d1f28c47478523147d3a4e06580e69d1f28cc51885471d1e28b438a83670a4a281a748c0ad140d3a3e2bc898312720b141f2838f0e9a247448d8923106621ec41f88930f620ddc1ba853b0f8203d4079818d08de281c3cd87dd0e2a030c18a835505fe28a266ec3e506723372746c5d9167212e45ab4d03988a340a745c52f14453a26552887514ed3a1e3358ad69d0b27bc4d58b589d0718c45574e818a5a2aaa73fc5c9112939f60e481c5167539ee318870c9cf3065c6544e778a5a2aea6a3cd470e1939d62968a4a9ce732a410184349ce328fc7208b0a9cdf0aa421a4e6d869a39ae065830c9cd30e5c733c19b05b93996108820f02fe075a731c2a91255398653c8e23154d397e54c838f1aed3976549834f14c9396e5338a95158e1be430185dd057607a40dc4e59958a333c5634e578cc21cdc39c8b931ca5395639b87390bb6131c729c1290add39460c785dc9c9f1ec44914e4d9b2e0fcc18c8e4b8396391a724c1970bb9391e67c8dfe9c8b18fc2ee4e4387e62d92720c2a9065610d271fc3670e3138f63eb87e89c770fcc17f4e398b861a8444a891b0e9138de31a86009c6b2ce43388b569c67138c2864e3187ee0fd45ac4e2f8c721c4a716c715069e0d545074e2b871a1d02714c3550e29389e07a8b4a9c4b279400688ae9c470e3c710c2a91231387e41b82fc9c3b0b1444a4e1b86ce1c5270cc66b1619385e3cf87e89c2b1c9c3968adc8fbf1f7c3e44e139b2e384644a891a9c1f151439b4e0d82c61e943fb4e0b801221c2610c1cb184130ae1f28c2b12e5382643b84a89c0f381c19c832f144d381e516833314913816702832706662912702ca27063a28a2701ce011af125ce1c789729c031c9c3928a809bff0b2c17e4239847219926fecae70a962b626fdc3e1072a10d26fcc4fd09f22d626e2cdc5144937de6fb8a29067a282a6fbc329064e281a6f9ca710ce629b26f6ca350a5a28ba6f5c14d01f9377e575854b15b9376e14882950329375e0f386069ba329d45468d971625373612386629b971c8438e8a889b9319b450f4dc5941a365c5054dbb82c216826dac71f0e3a2b5265ac5c319693686571854b15a935e66bc8da09b630f941f98a629af31d346cb8d789b5b2c243398af69b4329ec64a8a60937b26f4581867315e1365e1f9874c9ae314bc55d4d21950e29bc16583f306e933ce00f801d05d9330e390871b1521325e64b8cc30a5a14cc50b4cc3955a14c45084c9795ce28842978ab697072e0c5714c65811a00ea5bcc03b01d927064e08a290642281a4e0c337063e282a4dec66d0cfa2bba4dcc67d15e526d656f8531143126c65368989148926b638f8721150126a61308662934322bc2a58b6c9333348c4cac67d14a5264601980310c0d249e0c88926931b18b43864989833a2e824c2c60b147126065368355143125ee17682eb04d606ea4b9c2c50656067416e496787c20c7c21a492b82c20cdc21e492784c606e248cc2cb07c20c7c0e582fd121b20bc21a49078f0a326a482c60b18c9003e4b5800e91ff252c47f48f7928623da47ac97311e923ce4b788f291e325dc47848ef92ce23ba475c94f11d5239e49f88e691b324dc46c48b992c622e245bc95f116d22d649d88b49167251c45948af92ae22ba041c9330105228e49888a2805b006c01640239252) (ReplayFast.packedGroup 6 0x58421b44b3939a003447340d7840612cc5218f0b14860e6c6ef8d23058a3cac48a87b1121e20cc4138aeb05be262457b8e771626157441c8a7901ae0bfa250c4a10a7520e643a8aa712560aa46268b0e89670dc41018cc312f212cc51a89c7130628cc2a58bb91a460fdc1f983f507ca24244318bcb146215e43a485250a76135c29187c510720d02259c97904060c64199833109663cdc1b88cc317723c8456c44b392f20cc4199831909663cde5358ae71c52285a790ca691c4738a450a44b392f20c5419583330662080c1b88cc30e2a12ca6e7c55b1b9d12ce1fa83f7058a2b646fe89b713f615e4691890f1212244c43d8863179622b429d853d0e92135c32d846f01e21e9c3df88790fee12a40b184b30b4125e61018371198625e451a8a3317720fcc1f28f2092f3080c4bc8b33157e2b3c162839b0aa2348c711890e9e6b23ec47c883f17960ddc29c874c913b20fc44e497986e2080c66189789e6318242ee4979858a0e6c4bc8bb912aa267c4f18abd0ab6348c484883d17960dd43a5874d186209f42bf8f049773152c2bc8d23067e1d324bcc3f307ca3cc44bc8abd14ce2a542a585791a46243c4848827179626243a48ac1177218d431f8f3395861a5c563497987ca0fd41fb82c50736156c691890f1212244c4138863179622b45d98d631d76374416f89890332029c0568f330af21d2429d887b09ae196c2378f35095221e4025897900113cd602084b30b4214840b187f1132e1f12799c0ad0ab6348c484883d07ca267c4f18f151d4d3cc66f483f507ee0b141cd855b1a46148c487890915b225b44db89fb104e218c5e585791ac60b7c3a4853b10f6066405384d708de2cea795caeb1cee3cac5894f2f839617da795cf2b1e5b35c45124f2b9c5229e41f08e1b154d3ca62dd86110bb1227e09b8f0c913b025c1bc889504f63c6a44dc2c50736348c25d8bb70ace0424089837705be209c42045678ace1e9444e47ed89760b141cd85671136227c44e87e500963744129867b10462f841bc890301f21c3400280070c361fb44324f27801a22d2792c00d11e52fde0008bb317ee2502791cde7166a37725dbc2c5176d3c865148a2d1bda21d451f4f1f8c7e2ee278ec6a115f91f460cd82e28f770e6c4138d630332262416282df1ba22ecc1fa83f71a46379c2af8f0d0f4a1ef43dc87d9102a1f14059800710f63c6c1bc884512461d2463e87bb0fa13c561fa83f7058a0e6c2be8f149e37196411a4f199326386c4bf4f17819603a278acb3916ae19e47594f138a6226da788cd631ba23c3e0cc8b4a9e1b0b146e882df0f4a025c3f580f89e170ccc195833116262a9c70d8a248abb15745124e23904e0b7c4c48e229e130b141cd869f0d5a09f45728ae106ea18e442088271ac626240cb85dd15bd3c1e162890f1212209c43d883d06ee0dd40c6865d046a01140cd80f9014e0b8a77fc2c507363c14618891d1236209c601883f1d76374469183770ac63bfc3f287b89e0b0b141cd87bf0f8a1fac7828d230ac615943dc8bb79ba2094c5db88229e0b0b144878909104e20f477f83769e07197411a4f01815e0b8a77fc2c51d760b7c05380f89dfb16ec6384efb9c5a282a77cc333058a0e6c47d88f91806311441f8d231cae358c75d82df0976066405387b90f7a1e7c43287e5102a172407c8ef7846a0de2770c5231dc13bd652c869714a93bce52b869514b134be05d8d2e8f3b3bcc43285d905a21e72779c5c10b7e1e6a711cadf015a388c50b4ef1871e0f9439382c5104620f45e5837706ea1d2c3a6813904fa1374452c7a7114a1612777c7df027a0bfa776cae50d2a2b8a775c7270c7e18d45868aff1c8f1a5c0e58e470e953ba60c982489dcf11fc2f04ec1871e3b02772caa707c229e2771c1e900613b862908ab69dbf021404482109dbb09dc14082089db730dc42047df85fe378c3ef80c29db33b0c11a4ed78d2e2a7276ac525141d3b4e578869515dd3b4654f869515413b3e1b3834f14153b3643a89429d9702b4764ce1b126d3b1e39a87369d8b18fc3894ec38b9221ea760c0ad0f823afe42382de9d7b0e3c0ad84369d770b141cc8eb9815e0b7a75bc53114453ad625a865e9d671f9c40b823506f2025c07c4eb1902e2ce2757c1c104113ab631985dc9d1b06742dd86ad1d193aae0b185a0905b0674313882d1ac53a7e2978ab88407080c74cca51149a3a3e2908a4a9cbf072c67e42038406397c5994e898d62180272fc203157e28d470a8e5f15be388c7304e818c6a176a711c7110e2a18d431f836706aa2b845728a991c4629aa734c8451245397e51a8431058a0dc47348823188a219442d85bb15c2396c50b871518960d9c72f4e69833a10c416282e112e602b454c8e1b142d398650b8e5b8a522ab272cc6350c7e1336570869715c9080e70a8203159a13342918b12899b2b3452184cd15ee15742928a248abb1c4438a86350c7e0d541b38b011cc22c3a266c2c50a4a28943888715062a0d541b38a79154e0f844b9838f10463114432885b0b7610d458082a90c722c3a101ce151d1e080c26685791d0115662ae855916ad395e1998dd1858a39a2266c5231d1e0ccc56584cd11f623e46228bcb0e9a365c3a483e51cae37445604e578d22395c5628e59199e1a8456186331cb53746199819d1d31133638686311551)))) (q (q (ReplayFast.packedGroup 6 0x32262418c88838b171c0e285f29e1319f457b4f078a422baa454c8a90b413bc60248ecf95d6338e56688b18a422aea447cc6519c5196e3d888b081af09d41074049858a035c39389990092268c4ac89e7146a196c574839b111e1e2454c83e506562afc767874d18621d2c7848f071de2243c4848915104e20f43d88ebb06ee10dc09c8f159e820592778c9e70656268c69185511de225cc5d08adf032e3912767c32b07360b1448e891b1246209c601883f0f623aec6918377086e15442b1812d1e19223e02480d71332196c574872715ca223c767874b0d2a2b8c348867d15be198c72c8f4a9e0f0e6c1628331072e208c5f0883d122a0ddc69181390aa23c12767cabf1236300c6918eab8aa22b3a72dc18d1e3538261a787169bf3209c16f488f80922afc72d888e913f376440d839b058a227a6bbc72710462f845e589150e92348c34e85630aca3dba447cf3b142d1b8633e8ade8cb728d44f389a30e4e0b141b8877f0ef62a6457283e5071e0cac6bb885d10b62164413883f179637446b1837706ea1d342afcc310e96066409c827d0ab32ce434a8f0a80930124518822d8a4228ba024c22d1332035c024872717720e6c2ac857f0afa157c2ad8d2312122f2c3a5899f13c60b14484883d06ea09f403787bf10361fac783455f8e4e2ee455e45598e4e1d3448d8c031b9e348a234cb351a4501261f280491ea90e5e19888da80931e2402485791b9e2af44f1899f0af22b5c162839b1a46243c4138909107a24446a18747072e11a434282c51a46242441e872707360fdc057857d1cea1f9c2bc80a701f20de448788271ee63c54281c18d10f511a617182050402166c29086e915690e5e162839b1ee615e43938ba105be374475d8f6484572cd416f41ff8a4a277a024c3f307363c8c76781ff122622b46fc822b0a963de4393890917961d24162890f104e3dcc48988ad10c620f41f283f507ee1c2c1cb85210a9a21ec29d85590f7611bc32d80491c1239d21cbc7270e92209c1f283f507ee2b1c667869d111d08ae7bc81ff122622b46fc872712122f2c3a4883d121e209c63a83e507ea0fcc1fb839b058a11a4022804903360e5c6e78abd014e14843dd8e750f4e1f240b187e711061edc40385a101f2004c28183790d2e0a94370822b03ae082a234c1ff122622b46fc872712122f2c3a482c50736243c4138f73107a157c7558f7b008e02bc171819d0a4211a43dd8e7488d3221c433887b08d214527bdc7270e920b141cd88271ee60f941fa83f70a4215663dd855915693aae3938749058a3dcc1f283f507ee2b1c667869d1cea1efc40b87f71d563da436e85a08abf15842af4f7993363db629089969bf3277c2ad8f6c8f771a7455a455f8abe156c718869d158d07fe1fa83f70e4e348c6f3855f0ab6152c4a889df13362b1c342867d1bf238c4560869d0e92247448f8c3b0f76350c48587170dd218d455481ff15863d9e24385f69e470fcc1cd8727058a0cc4791890f1212209c5e5898905be1d240568a67158e2b041a786971ebe2b0a791c727058a0cc479183f50736348c2af855b0a9625444ef899b158e19b43428e311bb21a7440d8749123a246c413883f113f2e8444f8f6699b71aac2438cdb18f93d463418f509eef001404b839704693dd633e8a189ee7005400b82e29ee314bc4cb4f6f8d0a38c27b2c1991e29223e3df8e75111e205c7b28f6902c53db604580870b413dae11486910d3e08d440d8dd90cc627ca6fcc08b1bf13da602282c50216040c1718f6786f2066411a4f658b4213fc29a4f638cfa2aba7b0c67d15d93d7e31a87169ebb14bc55a4bef8cfa1a5c576422d9332035c5f78a41146208b42bc8a329bd30cb46f4422d8efe28b41c783e5130624e44e38727058a1d3448d883f11260dd41148a330a8e14ec116849f0cce28ea7adc0e901d6047c0bc4bef9332035c5f78f579eae2b2a7acc3550e2d3d5e2908ab897df1c9c162877f0ef62fbc7aa83e5071e0cac154843510ba216c42c8827107e2f2c16f8d631ba20ddc3a6874b186204140cc81390af21a7c34a899f13c63acc59c4bef8e4e0b145638ad7136625a44fb8aa117de15e42a383e5071e246c41f889306ea08b429d82291606127c333455996721efc2ac87f71d553d5674a8a949ea7065c6934f51866232b46e88b569c830e3c7204bef8e4e2b5c5f78aa08fa30f943a64397858a0e5c3e84ee195923b845734c05980a348a7a7c5e11e9b249c3334f4b924e17727a1c815046915362a68f429e932c142de8af29e8f0e3c3e04f458c5628ba739c38f1ce53d0e078853c9d5737e4755416382c63d063df87f69e7f07941854f3d907e216a79bca691c862b4a599c2c51e6d26664cc8b329e770f7c1f983e514d639b454c4f398a462b6279bc3991ba93cae25d8b569e432ce4785c81704693b061f9898b1ce938ee11a837a995b0b141cc8cac9bd30b147604b4992022dbc2fb49999dc237a2101c3790452198a06bc3710406330c06b8a5f144e2944527854b169238ec48e891b1066266271dca51149e15e471d4e77873a094c1ba4e7587ee0fd459c49999806306c52487110e2a0c541a78a4507e637fc0e58a55189618d44cc8a589c77365c3a68a4507ca21d45244ddf859638ea5a4ca5b12f339d452848e78c36072c5a4870c907312f4286455d872a) (q (ReplayFast.packedGroup 6 0x1c9c54b8f8107ca3e145d88859018a2b4a678caa106560e3c1f289f713661c9c1628ad70b02160c6788823188a20f45e5885b06ea1d2c21a827d0546219459c865d031a3c2a678c77d06560e3c4fb896913660b144b98d6305be2bc40cc8bb115f62b1c1cb80a7143e38a4539891903960a746ff8b3910621e6c64dc5c51129255e3c58957161a326c57a819d0c462bd44b889ff13761e2c39382c510ea386c38a8a7714460c541f98ecd05c220a44118b67168a2f2c17f8fab186204f405e8b390f3a2b2a65bc727167239d46a24c9b8e4e21d45d88a7715fe0fcc18c8e4692af3e1c3c588751cba0c641628cf112ae24744138e9a92af0b143c588750e161c9c6788e5d07e62fdc3d68fab186232dc0ce862312ae160c74d882910462d9c60b8b451dbe3edc17f8b3919361e2c4a98ec9017a1e7274dc78b0f5a32dc0ce82e119363b2c4a94e5d8f5a250c64d495792ae326a65bc95f19351fe61408ef10ff232dc5868edb154932de65b8edb0efa1c9c1b88e5d1536067474e8e2d1af2298c48e83191d353a7665b8edb1cba2a6c0ce877d0e4e0b141988e9d0662188c0ce8749152600d454a80ad05c220a460b86df0421397676d877d0b9e39747524edb86563e52752c7271d4a1c4272ec77d05e61c5418a8f951c5a3974738c529152932de3be8727058a2a841f2838f06561d3448e8923104e20cc3d88d6305be10d40fc8dff14e638a450f80ad158d1fe61408ef10ff232dc7388af5033a1e2c39382c510ea29dc18c8d97123a209c170871506ce288c766c0ad159539c63c5887514ee0fcc18c8eeb0e2132de6788c810f1632dc48e8e710f5a326a738c94f12be067449889290022209c45f878b10ea254c4a1867f17360c647384cb78f161c9c3a68d97196e3b1e7668c9a99e31e2c7638f9c8ff31e2c58689f912d6326a140c727058a3bc42cb8281147e28f46788a2d1c0e0f941c787f90e961a4434a8a3b0cc628bc114862b06ea3b6c38647f9871e0b1448e891b1246209c61b883f0f6232a416f8b2706ea0ddc21b8181049e041409680db034605943fc880099e30a046788a409ecb21fc01b4cf1995a3bc249dc93b1392326a656c93b1392241a1ccca370cd628ea140c3991f161c9c16282808abf157c7c2439998ca33c41628ef11f260e645888f6f15723e3c19988f90aea2d142998a2302ea3e342d985b714ee13141f982ff0a1e02ec271851e87333bc465683991ec93c8e6e88ebb1e451fbe5b387ee873331941cc4f99955e149c5604399866618b44c68901182e3e647d388f9179623ec62287271f660e643a585010a4e3e7c2c08abc87330ccc4c688f917963eac26e8faf0b06149c1cc4fb7804a00a44d38fb5833a08321ccc3330c5a26344808c171f4e23ec6228e57058a2ecc560899b105a2ce41cc8f229f670b146228bb3132e2abc554819d0cfe39c444a4f998aea3e647ce4fb1811602243744faf8a4e2af27d6cab30a4e2b127d5c72707ea3ea634f874a9f4f3b7c0ce89ea9f4b284c7d1c175069a1172656cef1195a3d92760c331063228847c68a74995b1c9c199898d11f6240447c8c45182e2f2c3a68d970e921a7463287ad1f3a395c19982c5176618b47cf8ebb1f420674656867f1dbe2d5c7188ec11f1a25fa7d0c527155d3e7e5608a67195a3e345094f9d9f36241a3d6cf99011e024c3d685b89efb149c5634e718b7e17047384cdd9f161c9c55083e519ba1d3448e8923104e3df27cdc01f004217827ccc08f012616da7c9cb0d1f0f25ac4fc89069ecb25bc4fe89069e030b141cc8f009ce30b146e88ebb05c22d3e5a787b89c7732141cb4cad866232b41628bb31ba2067476f82e1015a266c7b24cf18e4e0b147788cf11f160a0671d8f93050239c44db89fb15460f947c34e718c5a2634480890316de1ec47388f851f232a4c7c4c527152939c62ba83df07ca1d1c6d88a0f0196147c241831311fe07040f48f8885033e4c7c58727058a3e444db89fb15462adc1f2838f055218bc01a8e7110ba216c42c8c75104e20fc5e58211041e37441bb837518621d2c0cc8281027215627c8c98d12061ec47cc8f851f213e661f28f909f273e2c39382c5161626cc4b489f715422ad41f2838f0c621c3447d88f9188a20fc5e58dd119520b7c1bb837518621d2c0cc8139012e09f40378b390f36206c73f82349c773e2c39383711c763e54551894b131a3e4c47c8a0f17961d343a48d7907be1a4434b8a9d019610944c84f9780ba11fa7cac72707ca3e14727874c9f271c9c3168cdd1f2314cc5494e3b8e4e2c2c5508ab50c623372678cc650e4e0b143c289bb13fe2c445868f6f15720ccc47d88f9188a20fc5a28bcb1ba23e3c2998a2302ea33c453b83f305fe37fc28081c3186204f4140869500de1f7c40d809b1c753e3e7b788f917962ae45888c650e4e365c53b853314463e360ba8cf09f170ccc1958aa29f1317dc54e4f879ce20e3c2afc85d10b62164413883f179637446b183770abe0dd27c2c38f1cdd3e0e54a897315813e0654b8f7f92e62b427bec7b11ce53dee374838d05361162738caa3071e39c2739cb0b1ce62a827b7cb11161a0ccc4c64f658cfe38c27aac6390e2d351634f829f1a893bc67788e989e8314845264f3b87ea0fdc3d38e3111ba19ec3574d459a8a1d2a791c67f16ad3c6e19b81610875) (ReplayFast.packedGroup 6 0x1c5c3c58ea281bb0fd41f983f71db60e6c39382c519ba383c23680dd121e2424413883d10c62f2c5d082df1ba21d2466781990d3a2ce440b823506f2041404b8b571d661e6c2aa84a088db275c10189ce81bb1c9c1cd866d0d06348c3428edb07e6383c66e83f5058a20a471887a50f7a376434e87d9100e206c3a4891d1236247c63a8827107e2e8416f889f033222742a8879f0166129443d846d0b8a137c0eb86e50dce03741074e0f9282080c4a44cdd9326080c4c5482987ea0fcc1fb8727058a2ccc08488291046305c41e8bcb06f21d2434b869d0dbe1b6c66e823510362064707806e99bb06640c3820891b70e6c39382c5136625a44fb87bb0e9a247448d8c03107e348c73b837711b6156619583190ab1236e08484bb1bb223543de882707360b144c48ba105be1a2c0cc80971d861e7a3ddc3f307ca15665398aa104071e2c43a403b818a3bc410187bb19ba27f42ac803b1f15156646d87bb19ba27ec4db896d07361c9c1628e4b0b02160c72e890f1212209c41e8bcb174237441ba8fab0e9606642ac4e5d8b0616041cd8727058a348c34285390aaa155c1bb8b57108a2ce44918faa9c971eec66e8ad89c8f0e6c39382c5107a2f2c1bb8fab186204e478248db8f7633741ef83f314ea236c18a83311cd628826a2c66d1609236e3dd8cdd13f626dc4b688db17c22454691868515b2160465648db99ba0f9455183f314ea0e6c16282df01422b241cb88da99bb0e6c39382c5066618b44c688fb120223e46018c45107e350c5e58d230d0a3dcc16e8fab16661a0c336819919ba0dd47b5874a99bb2ccc162839b1ee61c9c3a38fb10f72227c40a85391ded30161ba86550e9524ee47d8c031a461c9c1cd84bb188a0ccc599883f105a0fdc1fa8e310b023be43f647bb96160ccc4fb896913660e6c39382c50b2e1eec49d882317c220f45e5891506ea0ddc3a58d2304fa04e429c8eff113524ee58587bb06660e6c4fb89b3058a0b7c0508ac7072e287c49d8a7315ae1544691890f122a30dc3d8870d100a39ca49dc33307360b1416e893b07360ccc16282df014e0e5c393874b18623014691890f10663bba602c33313730b141cd87f98a260b7a3ddc3330ff20f9455083f314e60ccc1cd82c505be02845638397100a287a101c0c50f761c9c7c589b91db6080c55189d7131a23e45e5874d1c8e1d224dcccdd1615236e510880582ea236a3ddc0c507361c9c1628ef10b2e1eec402874d123a246c63a8827186e300c41f8d230d0a0dd41bb86830cda301408482c507363dcc3938ba105be26340cb819913f626e45ab87b90f4a220440a87d90bba08d4304806900da0a7c6a282791e1a00dc1078551006a255a402c805180b0ccc4fe803b80763b02402c3f50e4e0b141018bb31ba2201448e891b186e300c41f898d1a4627ec59986830cda227c2a88ac8900b080c1fa83f307ee1c9c3a48ccf0d2e392c60288049c971a741628bb307e6391c4db8a751cea31947c68f511441391e34e86971ba20b145d983f507e618b44c688fb1202300c60b8d2316661a0c36f87bd1c62383e40380251cc933862b285631c6132b62aa85571c6130164fd89df131a15446024805974206646e889fb195a26340eb88fb19c22012678c84512293386162839b05be300c41f8d2316663aca101c39b0e4e0b144118be1107a2f2c48a89030e9a1d246678d230d0a2634348869d160a1a0c4b689b713f638c40848202995b021404489fb0c5a26345e0820e92af03d407880b29023204424e47bb8e4e2c2c4d9896913ee0ccc563895710462f845e5891512061d343a48d230e1a15942b186310c361eec79d495786660e6c39382c517420b7c1cb80a1143e05d446d8a7307e6365c49dc91d106630dc6ff81fd0e19236e1a68e928ff32f84481870d0abf18c455a4281986e1c32062cef1050203145208a3d0abe1df44c189c70e4e0b142cb8cad145a0f941c78431146616042c18a310ff2208c622883d1796219442d83751f561d2c0c6843516721a541538f0a8ff30e3c1f28983138e1c9c16282df1d7602b40538a071c5228a43fc88330fbe0bfc3a580c312461f843d887bf054210d23fcc3e510ba247421b8fab1e291f6e0ba85b28f3b0cb446d455f8abe28b41c783e50e4e0b143a6891b107e0ddc49187b1123a20cc413877d0b2e10c416f8437020a025c0968a31015a281c0b28e290fe228a43ed80c305fd157e3be893a818b0a0439382c51de21fe44ab80c5137627fc5868aa507ca0e3c195855e818b33c43be8727086203144148823188a2d9c4318bcb10b63eac71d894913ae264c54b8ce10b02160c54d8b39033a188c3358877152a19fc3ce800701ea12a470785409c770f947c24ce18efa2ec421880c510462f2c3938a9d0d2e35ec7168a930a52391a062c77d0e4e0b1406285810b0638ec7c18ce107ca0e3c4b98f8505be0e5c4d389eb10ba21640538a1910662f2c714874b0fbe29b2670c2c51766275c4c98a9b033a3c8c17087dd167239d405680a701863eac716891d19c2298a71dc5830b0237443be8727058a2ec47238e3b07ca0e3c7c28d6310ba216c42c819910f620fc5e583751f561d2c32e8697046a26ac4f78eb09c772ec43938a9d0d2e38ec7168db114c6392c6bd4e3b858a38ea723c727152a2b0c1f28f850d2e2f6e5ed8858818b))) (q (ReplayFast.packedGroup 6 0x142461948818c361c32252cac908db14cc55443cb80763bc41e5846d0f0e0fcc6e2446d87ca0fcc23684a48ab3099c2ee446d8f0e0f941628c4b08da36c454e8e2d0e220cc4056863f15362a4c0ce847905c22f44794446d8f0e1eb41f98ec688a316043a443cb87ca00ec39382c51de215641e5896f13fa2c445518781018a0e345ec85690a1616bc2dc857508a205d437e8a210d22302c1cb43cb87ca0fcc1ef837108da14ac1e58a0114ee2a94511878d07a705d41a6846104d20f6c0928b7887970ccc1c6852b105a0f941f983d30f021eb454d895f14320f2c44081751ada20a628585b887a71e043d682c506660e3429583e507e61c9c1b88c1f0ad204a444083d304ca09ac7568a9d0c361c3447d8829153e199c33184eb193122065ec801b003a250c49b8175069a03b2414cc45112a0b742e181970fb73ab454e446d87ca0fcc1ef80c50a5611b23e1c52b14311eee28585ae8dcf23ec386455987ca3bc456589e112a6241c54a446d94ee2a94511878d1f45081615d86fc818b1e0439c403b9de203140018a3d00761c9c518846d147e08143a586910d2a1a5c51d8a390cfa28dc33186351e9511b64c189c707361c9c16285590dce243c4848827186e20f45e5837506ee3eac3a58c3102721a5459c87fd102e11b426f8e071c0a0cd41718a0701422012373c9831272271c72e8a328b9b2dd416f455994621c9c3a682059236300c10244df8302093c11a446d964e0b740c0824f0345019e7038e05066a0374503403b87e60f945148a2d040628fc01d83f314520f7c51e8067062a0cd47358a0680cf0f9451683f314520f7c1cd82c500ce0814487882705be02b47368a06840b348c035c5511465019e03589831272271c2cb8d230d0a1a0c2508b3317c2240c033418d830a068a01dca3f147a00ec19a8a0707ca28b41f98a2901bb31947c6403b807601ae4878c3700cf3d14386403b930624e44e3839b0e4e0b1469186850cfa28dc01d8749123a209c61b82dd0e1a065c798403b8d061a7436d8e310e1a2dd45994003818a3bc401d80dd040a137c001832b0632383c236800306560c641cd8727058a3374033890f121220f45e5837506ee3eac3a58c3102721a5459c881710f60634342823480cf000c195831919ba0cc472e85cc80071b9c2ac87c307361c9c16280670f7615643e18003104601aa001cd230aca1c9c34285631bb2206c1cd866d0aa20b1441e8bcb1c8e0dd47d58003046901ae2ac89b91a45019e393806b00ce01b42c08efe8ab31f0c37385588f871c2c1628bf717660bcc6228e0f10b638ea373c67d0e4e27ac37389ef176218d43c589d71c7621744138e4917411b9e30b869717563ec22acc39b0e4e0b142cb85590dce1eee4878909122a209c419883d17961ec45d08dd106ea0ddc7d5874b1c76066409c8695046a206c037802705fe3372373c7271136266c72e45598e4e1604618833f1135137e06e82050dce0b141cd8559121e209c7b98909107a244c414833107ca0fd41f9872719ba11b426f86830d0a19b43dd87db0b0239d47188817015e3da407887c28fb720a419883f307ca17362e68a968f7715d42a285510f761f6a414c3e507ea0fcc3938e0f19ba11b42ac890f1212209c41e8ebb1ba21a0c3368e310b02227a2acc3e507e6348c2a885588fb70f9454b47bb8f161f6a373c3e507e612922e6c50309bd156654b8537840629a2281c78b1c35137e507878b1df5129654a820314cd12862b385811c61081606e87bb13ee25a44d98ac70ab20e6c39382c5040a243c4848827107a2f2c5d082df1ba20dd41bb874b18620664053813904fa1f24037879f10363b62102c39b0e4e0b1469185630aca2edc6ec8b5711aa08143458989104620f45e5837506ee1d2c618813904fa2ce2102c727058a07ec4138ec305be029c78841fb8e4e210448e8c0481bb0e6c39382c50b2e236c76d80dd0e9a247448d891f104e30ec601883f1a863dcc691868506ea0ddc341867d0cda042425287a51bb22d5c3dc81fb0fd6206c440831919ba08142a884a10a0608d4034869f04f221ec07c80070b9a185c2fb8cb7092a00da250c06b00da3ddc07c42059db60c6466e8109094a1ee461d8727058a165c25085670c2e1a5c0e28204894b1c9c030806300ca275c23689eb0f1639345d88e8483f7209c162839b05be2e840cc819702123dcc63a85970f4a37645ab87d91036220411a806900da1a7c14f82791e1a15444ab81fb0c121ba41078035006d07ee2ee87110f162a6a06ec8db03f61c9c4848bcb0e921a5c06e8edb0cfa12820fdc0dd062a0fd41f98edb07361c9c1628d230d0a1a0c33e866d19ba383c23681fb0aae32b46ec87b90d3a206c3a4890b0942247448d8c3b107e071411a8379040b03d43cc82018b8a21ea0fdcedb07e60e6c33e846d1c1e337433686830d0a348c06e83f507ee08142b28ce11aee1e946ec87eb10361c9c34e8749123e350c48d883f123a30ec18a8edb058a242c25081c5046a0de407c80a705c607ec10085f7099e1ba2102cedb08da383c66e83150e4e0b142cb85670226042448584a10d2e1d2448e891b104e30ec41f82e3038a0de41028f2089430cc418a872709423a9a102c20103320814198870b0e4e0b142cb869d0e92246c48f883f1a860de4374823509ee206c44885368943) (q (ReplayFast.packedGroup 6 0xfac0418575115e1c942d385a9192a34bc07249338e12072c70f45a781c625dc0058083115e1c942ba8f691296250c1f58ecb126e0b0c18b801d0036325448e892310661ec417f80bb01ca055c2d38e2b086d020e7b4894b1286038c4bb83eb1d9624dc00582c3062e007400d80830efa1e04479800f1e761c3447c8903168a1ec417f80bb01ca055c2d68f0a8107250c16180e312ee3da44a5831707d6020c05d82ff106e240c41889331d9624dc00580570a3622bc39288951c9616ec2de896311de18043038609129e1c344b7871506d203840f685b70102143a4a7c63b1b0e07b2041c93301c625dc76589370016007400d80e501d2147c0ab816b0906323c041848d09c6253c45c4e9b870a22ca4a7c94f1ed2252c4a183eb1d9624dc18b805500163a6c45a82bf1926072c68f86970dfa25aa74dc00b06d23c8c4794c8f81c625dc00588af0e4a3da44a5894307d63b2c49b82c3062e0b540108057003e020413784ad1d3623cc1b681f71ed61c343048ef7191d3dae498892911f623e444a8bcb168a1d2c61882fd1f4617ac3e4818b1e0b201c0ea4e9b810225dc16a800b06d222d474d800f0552000c21d88b310ba21ec7b588ef1d9b09143344e9b9896123a499cf691296250c071897707d63b2c49b8053003a006c3488ecd01ca147c499815702d603f4277808305223a6c1c58923128e1ec46554ecd9ed2038c4a182c312ee252c18b83eb01760bfc419891d0d223a6e00588af0e4a1d2a5b9c2970851038e76589370016250c16185890ed61d743b08d41052e2dcc47980e3126603840648fbb0b6d24ce499801d0036039428f816b1195038e4a182971d9624dc00582c31ed2252c18b801d003603a407180bb01063b3417f86cd001e20dc45c890316592dce0058057003e2e5c1b488b516e63c1474d4d419ed2252c4a1805300160f7c1f087610ebe22cc2c6858f1f652dce3b887110c12015c3ae87610d220a5c5b9896318961b34041850f02d635027e2c3a507d60b0c18b891d12463f0e41388330f620b7417e81f91f830e9421a4f0f83363c3a75cc3a31d7132ae18b83e119553efe14880830d92092a7dec69519a53bde0058ef69f77139c04149a1801626827dccf691296250c029800b07be0f841f588b312ee1d9c3af87610b22164c7d9cdeb01060a441c54f818c8a0daa7b4c00b1b1e3e044b7800b11d61484294895b1ed224da353c6a70f893e96010801f0c12177a7d1c3fb05fe04f43a64f9f812e03da7cec3fb017e0bfa7cac5bb11293e4e3c187389f1f03bc1c24f87870a3e0e0a480fc9f03002c79188ea9eef0bfc05d80e49ee7002c6c74f6f91b214a44754f6b8b7a170c4af8bb112c53da61b3801d003626e27a8c52b12a53d2e0058f458a46363a425c7a510960eba79dc6090042007c30f8c8e99b333641774f318e1a3c8643288f89847072c1938c2313192dce0e58f2116e53c8e29389529e430c5418c8cf3127d3c7e34985c317e13af61f18ebc9e2f1e1439c40d981b210da086c43b021a10d2786c76b0eb9332e66584349e17332c21b4f05801616f42dd88ef0d86258a725c021003e392a726c021003e393277fc3f91bc61d2a77dc2450cc503660ab80bb003a006c06c80e5126d3be61f582fc9def18944754d398e4e34e2777c71b19493bae291895a9db716345bb40e3803a006c0b5814f01c53b66479852711d53b3636086bf01053b2e4a98529129d3b26029801d00363a72763c5bf0b821e62760c3690e293a4e00587871d253ace00e801b1e2d3ac634485bf0b822d2a753c2a912cd3a963c58c469d3b03b4074814302f13a6e773895e9d2719f40074e73815e399623d84771695397615488b49c9b19f4725c5e112bd391e43289089c77051c0bc4e0f879e0f4402f4b9d8e721cdc1e783d1173922f639c87370bba04a445e4dd1906e1c226e2c26b02360f726bbc38504ca0e2a670c3951c41337e07e8deb028216c266ec2a90c5a1ba2667c70705b932de0a381769933105c1c14c3386fe1cb45414b6d93d200345b64c0b8b820b1c44a4c0586920c2a5bac02b16ae2dd23e7c3590f9d2fde2c886cd0ec92ede3b98e1a97571de46f74b798292033a5bac4d916a704fc59c493b85fe09fc180447581460b2416f40a9874a0cb441388bf05ca0b7405480a30e0e0b1c2ec86870d1211d45a5489f8f123c7a252c5c316a51286313870c87a7003401743cb80763bc41b883cb0e5e12841ea878d0f5a0fcc1ef84a5113e29d41e98a20913f129401d8ef106e20f2c39784a107aa1e341f983df127631942938a65113e284249dc4a500763bc41b883cb0e5e12841ea878d07e60f7c632893a937305d4076493b87aa299c509889f869a05d423080ed04d204941ed44a5913e129246dc58118f9128625083e507e60f7c01d8ef11276236c551878d1371236e1f283f307be00ec778852715261e3446d493b8942227e295882d8a522ada3f6c47f0bc51f6e358860289430f2c1cd83e507ee00ec36c87271de2165c44f8f8b13ae264c5518949105a2a6c5498e7b0c6223ec47c8c03188a20fc5e58d231742374459987ed195a12840cb893b19b61f6a44fc03b1de21e341f983df094a227a4dcca751f46288246dca651f46284244fcfa514cd227666f8d22894312ec3938dd9094223543a486510d15226e28485ae9123) (ReplayFast.packedGroup 6 0x1a2a4e2c5d5199d24d61f9850105fa1a4449a48d9938a003446c4d8785860c5c17e4b9d8d26295a153c2a716b1002e0058b9c9adf002c70743d380160f4a45ec00b117935b60058ee280f3002c03c4077801601da017c00b005d01ee005807a8063002c0184033801600ca4c8c00b132135060058d6c999b002c6664bd980162f6202fc00b00bd34fe25f84ac9a5f098c1244b53823a03f24afc31d058635bc386495b89a22d4a483c00b120d254e0e48edd0be50c461a5831092870334186493786a6366a008c40d1755002e0058f731db23dcc008895312b500460088525126e0d544a149539a5e3e6c4af800b0e2a1df44a94d2f9ee6004400583551edd33ce3228ba488d311a45d04cd98d8e3bea649c6c30ebd323e3b4875e98b718ec62d41158efa1c42055c15d015604525a5c5830e992686066831292ef07bc14a8d8692df1a84669496b8a121bda4a9ce9311e9252e1f78b58928f1da43b049439d66004249fc77f0e2504ce09881330e9924c63b286eb0ec124a61a688f381963172459c29303dd22be1a78bd688f7300c42d42fb8e3a1cca06cc27f01b109ce0c4817f05b903661398434803f0b3c44a401d812a2d2a00dc5150a5602c2008c00b003624fc4a18011059622cc00e88f501b2254c2a888ae803b007400f80db877e0bba06cc00b1b1e0044382801b127e007400f88f319b2256c06d801b127e3da44a58943003a007c4878915106630dc3d88d3f12de11ec17782fb071a036418148f38016036c00d893f003a007c479890f186e34fc4b7893105d923ce0088705003624fc00e801f19b1004600d893f1ed2252c4a1801d0016007c00883e1116623cc17783bf11ea268449488f3003624fc005801d003e254c4ad82ed01b6243c61b8d3f12de24c61b0852511b124a61c6800b191e1cca479cf691296250c00883eb12ee002c479876b0eea23d4726800e91e700444a18f6912960fac4bb83df1bdd22d638e88ec88f7250c7b4894b07d625dc3b88d408023004406dc01b127e0c546794011803624fc7b4894b003a002c00f88f3106220d44198837110a2dbc42e89031a7e25bc17682ef06be0d841c688b511b210dc21a829d05520a8c0ac816102ba25ac4ad82fb0f0e324c62588b9189a257c2dd8d8f126224a400885f50be6136c59c8b5708f612ec06d851491e7002c4a3885d186e34bc4798d3f803624fc00e800b003e0bb47a8893706ba22d438686271f4a257a697c01b127e0074005801f05da0d8476588d892c7154438f8732928f250c17f801b127e3da44a5801d003e0bbc1c680d885f7006c49f8f691296250c00e800b003e0bb4177835f071a22d421a81cb0552258c5d3896a84ab0aa4041c4ff0dd1015e1d08e6680ab0e8416e805384aa10d2010c55b1a45006e7b48ecb126e020c02b80c900fa252c4a1831705aa01540298021003a006c005801f01ca055c71d81450282147c2418d3f12ee1d843b28691128e32ac70b88b307160e1417d824b07ba240435986c30bc23ee45b788b912be2c5c631494780ae3b2c49b80c900360074072814500a63da40418e3b1a7e25dc3b0876512a6256c00588af0a8e050403e894b12860c5c16a885d10b630dc60182fb128e348c47a87671a5d0bee02a805300160e2c1c2824b07ba1acc3618767001e0bec45c4e179ed2252c4a18317001610dc655838d1d3534fe7b48ecb126e020c02b80c912a6256c005801b003a0394457854702ae04ac4a182c312960c5c494801107d61c942bc8c95123a246c4918827106621ec44987b11d720bfc17e818b0a7614f4655846f0136385c07b40e38ab63bba02bc05712ee002c0718725115d038e0058f691296250c02b897707d6020c4ad805302f23b2c49b82c3062e007400d80e501760bfc419891d0e9a15e445740579d9624dc7b4808300a605e407180569a5f148c4794cb3848a0e2a17dcb2d11e5038e00e801b0a32039202bc0e30106014c02b82fb071a32cc4b787670ade1cea659c95301063baa477c7ff03450bee0718f690106014c0bc895b00160bec7dc8f4b11e51fe626c85f085f7020c765893712860b0c7b4894b062e007400d8f7712b6252c005883310ba10d417d894b00160df4764800f06d23972071cf690106014c0bc82d500aa002c47a83dd1a7e3da4041895b1d9624dc00e801b00163b2407280bb01c60bee7a288f281c73da44a583a50106256c765893712860b0c18b800b06d2254c45a855b01c6329438e82ff11de20cc5c3885d1cde003a071c2c3062e243c48a882710661ec416e8cb305f5020e02a805305aa3da404183dd01c625dc2c48ecb126e34bc3fc8d3f9ed2252c4a1805500160f7c1f088b307063efc3b24d2f803a006c0b580c901c91fe6005808311ea1fe4647c71f115d1fe64a182c31ed2252c18b800b010623d41d28ecb126e323c05d82ff1a7e20c462287f912a5323e1d2801d0036002c072815712a622bc21b8551129f216c6018ca481c73da44a5800b010623d41d28ecb126e250c1618317126224a400e801b07d61c6c07182ff017603940ab843710ba21644138bcb05be1d2c6188fa30b4f02543ef40e38e360e944988929002220c44198c03188a217448e8eef05ba3f0421b874d0e9630c412e84bb021e09dc0998b5881073b2c49b800b12860b0c7b4894b062e007400d80e312ee))))) (q (q (q (ReplayFast.packedGroup 6 0x13439b872d0e720f3c6a08abd159e412479c504b8faa1f72824c04d0e6e0dc470a872d0e720f3c1e48d6f09824134824904b0ec21d7c27886cb0b263892825c04d152e0e341b886670cc20a4482586c90d860034569841f14d23884519905186be1c52827c039043d41363598660a0970a3c124504995161cb456b5047839618742fa4d9b86ca1e246cd504589d212b2821c63d0c0541060d58ddaa07f1b3c3b2503d8c66180a81dc23f0cc540e63068a54a06f14cc5255017a02e296281ac6a114ad405e80b8a52a0670ca452250318f1a364a817c39512c5200e40187faa05b19ac529502b82ea16da814c66d14ad3d0e40a87b8830f240c3d888f9168a23ec41f8c030e420e541658c1b0d0a37fc1bb83750976042433687b901b2061c7a14f9f8a8214ec09c8f9ea04f1634812c6bf0eb9408e02682051a8120e62708838a043246c280430587e60b2c182501f8a1e16ba64ec1df1939027604e80f6a03b07ac301501b912a406648d8752a02f19f452e5015867e1f42809c6a112f940463398a56a01f291c1658a4496b70c5c5ad500d9542402e33e8a9aa0132a140ce8a2a936326c45145007862e0cac5145005829e1082801ca8b200319f45424fff949229145048a471ffb0c841f0855c9ff7183c3058ab49ff319f452c43d3809a0f4a78fcac31e3e2b825ceca59173a2952755cdcf1d562afa7fbc1df06153fd61a9838b032607ba7f9c28f0cc53fc60a88fe29f0b25cc4238f849fdf10747f44fed8b223fae364875c9fd31b2c3af4fe7852e1b427f2c14f11953f8e14a89dc9fc3149450549dd809a277270cce1915e93f7e0268593001a23dc0188fdd805e0c4a78fc525143524d6165893487970b541e545718c2e3c7a001c1f7000500ee3a1803a80930b54024456d8ada016c2b84e178e0e385a1e5c1f70795000e3a180029e6b1c9c79a4c2b8e4e30aa611c61b184500ee16a803a9cef1c8473b4bb98e422ee2024c743009138e63918e389cfb00a473e4163810e058a742c9611d0935ee3938d7a8fa31c9c3e840578656015a2a6c72d0a9939fe3948e7e997f170c65f495b8116256a46dc72511b5365e3938d969afb1c9c6be4e5b84a6396a7edc4e9091d34be0c88d2e9fb32be43368afa9173013400688b8932b265452c4fd78cfa28f247fc04d001a23fa70cce19160d3f56026800d13213f4e51f81e315f90f3602683cc93bb0034018404d809a277239ec3b90e793f461a1840d06153f3e1f98dfe9f9b06bc6664fcb874a341e18b8d069f930fac0e58d869f8f1dcc6234fbf81460b823d6ceeb0f59084601a83370421306620b830a93d3032c1a3830e93a300d460c88c0809b01344e889e8985b15f46164fbb8c7e2eba7dcc0ad06360b7a7d9c3951d4d3e963218f769f370d741764f8f836a0d5c1744f7786d21c5a7b9c3eb1b0d3ba612d825704112f960e08be49b3b06440dd4d1b819631a2686c1db061532f61f08cbc99eb10dc21e8275055933be359877719d3101c3af4ce585860c02668c6ad172a09fc5004c41860231041064bfb90ea386c0674a059a1e1d2a500c5bb0be527f619c84a093c319fc3e2810d16c125f618f83eb0b7618440e585f3119a2dbc41b891f12fa3be2464c1cb119127662bc8bfa93ab19145e949d18a4227823d6c69f0dd1013602689e08e6b043c21b4093874a0b0c16f40738aae15545ab404d809a27643d6878b00e5023e1d480758aca1cca026c04d00e733a44fe407188e61452026ccd1140a33d402683eb1a1a2742026c08f009a28046688a050e6a024c2d885750e361d3448d88931806023c39a809319ea16c42ba8cd1140a0134500842d0e3601cc03880751a1a10a4712855112c6306c29e838d1f1e275266fc32306050a9e15082a699a3024c04787350b1216c265cccd10a75324631a8712979b249c7734b2b8d3e0fe45ca49f9815a0b924fac34b1afd27c60d782ee93db1ab45ca49cd8c5e272601a83371921024605b82ee809b024c04787350f5a1df43c0876b13fa3674026408d8c6e2caa028c2a90879013e5e68cd2809b1e144ec8a0513f201d4028804d07ca2754027808d19de1d22046c07300e201d466f404f8e6a27e4039807100ea247461b873f077e12cc1978d1a809b281402689ed0f0a27644fc8091011a01cc027807519ca247461d8c371a360c541918339065e27444e489cd036a089c65c82e9043e18244f886d5077e07047748cb50cc627d2672c07300e201d43a68cdf8e4a3892026c9f90f0a276439a861f0126023c039807100ea16c4712872519ca1c3448088f9182e2f2c64a874d0e9227441ef83e50d2e27544f88519062607040f189c905520824026819d09650136049804d19be309a7b7c2590869332e36f8cca84330c4c10c830c88f711ec21b4f6b99da1d2a7b4c4011ed204645a14f6986860baa7a8c39514c13d2e1df83829e8b29845488d4d15113cf63d884349e770c3c459830c9e470f8416589671e7a0dd2785c2e91def0eec1de805e9dd709d47d44ee38e661a0c1cf87b8924322644904ed98cfa29b2765c11701f93b2639b8d411d670f0439c4e9b917e209c66785d883c307843014e9394e219b45394e6788221d8272ec76d1c9b1b3c725c40f0ebd38ae3b98c0e91ef274400688f69c3f1d2c618813304ee2ce270bc01f059a1e7a707c04b11ae) (q (ReplayFast.packedGroup 6 0x2a1c34b8a8aa29b2a34589803b14b5452e5728ae115c629ac5918a34a293381c3865147951e2c5401d8a5ca28b19b45635143953e19b45505141858a0e3c1bb513f961219b45874bb5976a251289eca9f12de2a7289dc081084144e63508752a01340245235035a06a295289bca79063a297a89ac78910e942868508af89647072c2524b19963229d418b8aa296332c645915133952a0c8c5335131908a1c22897cd45162144b6565852315d144ae02d805d07b144a654d83a514a5449e1548a9a9d172ae47458ae8a24b0a4c891c2410329448620c841b0019447e51b8aed15de29b44b78ced1a99442e87e910a9fe70a5c7f9510ba2162c5288ec78d0df9446e20f841d001944663c4871498ff0b1463f5117958a2d54563511581d203ac08f80b8a227170c2f95111958a170c5614c238d26170c611505fa0be28d2401c40d10053ade75b8ae8a21f35942ec867314ae067451d510d9c0a1c32885c71b0e462c1a884cb0515e619cc5884f1d9e3a2c12883caef0d422bb2882cdad1629420e1af9082a2070d7c174510195ea26ec4ff8aff148229dc52e82578586095a695cb0f15f634ac5814dc99b92287287fc7231a5535966b28aef0b862bb287ec71b0e3a2c226a2cd45161543ee5608ac50cd62b1a87cca5d205340a452c50f7952a14ac50750f5937a3862816ca59205a295a879caf3161619f458850f1898611fa877c14f02920e2a876caff0aa22b4a875c0ed1b863192874c19d06560832873c78d205543963068a0117932f2438650e383921a942f948f18b16161c00688f090531e3441450e18812118286fc2bd0c76089286ec6fd0dee0a141308641057d436e11e8666a1b304742b980ff0982357286bc6c30ec93b6676c8a76a1ab1804303863703d9434e31b8bf2a1a306d431b85dc85e306c417850cf81920f4a866ca730cfa29da864c6370c05389e0788e26a17f0ce4737509d852607b27efc5931fbd37ce6f98a769fbf16444ee4d4b8b12352a3adca890eb319b4545451da13a16443ad87590eaa3f7c0f583131fba14746eb475ba13a16442c9875b0ebe10747ea475ba13a1644367875b1fbd4276864909d0eca42fc865c42500620c4a84ec41d083e1d5c84e807b1fa943263b0875d083e42fc863c8cb0a3d4316065851f1bde1d7420f88caa1871a0c7424c8f8d82323a860c58d1e1936ce6d98ac09d0f3a1c56a50bf819a423285ec52b0a4e28424d0c41f134142ee1d28436a17312346088413082a3f52854c48d0816102485450b78cda2c5285acaf7216719f458a50b188020e12856d0ad161d42be2788153052e0032856cb090cd62bda855c40b079a0d0c20483d3061d42a60068032a14f1b1c36283d28e83142c6b78740a14b1ffc3de50a3819a107c2128076a14319cc576509f8d721ddc3b14f3d9e7a245284ec1e9001a1b346c25085824205da70fc3451c3d15761ca855d210a216a84dc6c90ec942661a28ff6a12f0484094850f0b61425666680b700b206ea849caaf157242463398ab2a11f06bc176508d8d9a1b3c1e948038f2a1d7213cc4170ec9093e0bf8279049e200a845c36302ea039a628cc510b411a9e35486a69e5735ac3af86bf07a5387e0f1830e878f15442a043c5878e0f1402f4055874a036421a82dd00aa07e4401c1d51006068a00ec71b07d617ac2e2801c908f0e9438d885d121e24747e08437194a096470f810f1e55209621a884705b90f061e08824a1131dac6f74cb7996e283c1918a0a996f0cec1948a628b7316e465b85aea10f1cac3948a80803b0e9418b82c30e96247448d8923104e20cc60187b105fa0bfc652805505be09cc08984bb003934ae3508d2b196942166018bc69e370aa478d508383520ba2656c9730b76304a039c72d11f623e46018bcb1f5601cc656869d08a132b61fb86850e5a32b43e28ee280e723e45e58fab11f6300c342872d0e9a30c42c187c5167201cc771505b87c2416a840c243001941fe3ae875f02a61634207800ca0fb1b3c3af507b83d2076c32550798b621bcc2d95077871241d60a580fc876f0edc1da805ea0e70f0c1e0805ea0e31e047644f6f88020c2a3a7c74b18621d3a12dc25f1edd014e12d8052a0df0c7c16681c31df12f1e4d68bc69e173c2c51b861b15d93c2e3068627147101360268f0a9d930134764400b809a002a6b7c04d1add22f602688bc801b01340064c11809a30426a0c04d1a81241e026890697b301345ec4b41809a2d0201cc04d0071232e02688ca80bf013402f506d84be212a5a9c3890706052c5a9506b865e2cb2790c2c5065e3c84596504f809a413a834c11b01f9419e3ba8dee9e4b013479250658ebe3f8c1895063961e0fac55050618e0e0c0282fca6b03962b8282dc32320b541762d985b7098a143a82dc1870e193f9602685891bde1d7420d88cb1e4f033c28f4ef7809a3bda4a9c7d50fe5136e0268f26885f013418786051fca180a1d8c66d15f1095e18c81cb0c2216ec0ce85d91176230c5cf8b4510262f8450085f505fa0c044a9820905ba0b8426d813b04ae10bc08887c50761416614a81ec9c2f1c1470b505799da280282ac3eb0ea1414e8268b150e3e2b72826c71b0e4a2b6a824cb0d0e362c3a79cc04d1e721cdc39c83cf077e350453f904915050926333866105220922824c5230a4a2a343d58a0c9e73) (ReplayFast.packedGroup 6 0x353444a88c6a5770b144324933859624ca95cc83105f908e635b8238a56f0edc201845e83630d5c0d8821ea56b149c4ef4dab8e4636aa188c34b1a1a0c42959ca83058a294267ac10f19e94ac615e83570f1a0f1422d52af940209fc3a552ad88f22a52955ca4b2553149c52652a786c605d423152a5950e306c54e52a3a50e149c60d8a92a5431c6c487884712970fb44a5529f86860c2a94ec41508263c9294dc929148d4a66043808908754a5e6b7873e9dbb148c54c42759dba2e5413a827f04114a564ef852313cd4a4e0e486ad14014a462958a228e6b240c3d888fb18060ea439a8732a51f00ac01485f480eb0eb403a4d9d84c636724a5c08f1295045e0a0811702ed3a363558e8ca51b28dc3d98a6c88db42f42368a129fb33f6457f528b8f1a0d0c28586f50a120f14855845aa51342ac186528794fa149c53f528586720cec5035283950e1a8454452818a4e2a4a930d261157549fe53f8d39152949f6165914116b604d404d8b3ca4f72a2c2808a72a4f315942b187b8a4ef06ac2f0527594960c745325273949a0c7453352718596239a937c39b058a0dd2936c333067a282206bc1c901ad49ae06880c2a4d305745ac50558736328a824d26720921c6c57f8a77154a1a5c82a52678e9a1d248ff869723f949968c3874aa443488458952638d7e1bf2930c5271599497e20a8413001949760e58d4d05862dc477c525b9f461f7a684cb071a122c3292cc66d2415495e2d784530b61495635b8efaa4a73fcc6de522d880648b2928c3ab0e650abe3e2881d055d274618c82c303962742927c26b07b9493686b90f4a49718d487a52498cda3df2923caa3074a296a922c07f2487050c82e4db19b623b92920cb13151a0cfc551523f957e13fc554523d9462072c5335223a2ba098c911522fa45e2b7a91dc395152148e66c58abea46f2c045218b09154e29e45488b2316e2313a695ca3d15f629cc0e58d2aa46b28f45868af11516296450f819d066211a2919ca7d145e2ac45328c4f15252d4656f8b5115c93df67be8ab4a4632ac42938ac2a45f19cc5715091a1222aba916c2b708bd48ae5578ac10a52286290cc7490d424862914c2bd06961162913ca9b153e19ac5504dd3864e299a598cb311ba54896526819d1461488e77b8382a44329d41f58aa2a43f2a6c64a8a6c9663148c598521d8a4e2992590cb2106460c9c516521b89ca13c437e5219953e325453852178ede35aa808d01114a52d7e3b78b5ea42b0afc37e521394721a8451d5211a30e1d22907cacd241b14ac512520b94e20fac54f52098e46351a903c4ed09e2181a902ca03137e2bdc5218a5f04ae29e2901cb0f148629e4900c2c30ae147fe8318a72a3fb2a741f58a6ea3bf477c56351fb848e0e2a88fca6d15360fac88f51f9953619cc54f5123801a079489151f7958628c454a8ac52026299a891d123001947d633091ab0da947ce2938ab8a3e3263c4e98a8514562a1c12b8a60a3df1a5c4be4ce199c22c528f6c1eb061547ae5148e4114c547a634b85f6a3cf289c3d98a44a3cb2a7c5388af91c4228ea670ca9116022c3c5218aa719c229e28f1caed14722a744b98a549ec33d8457d51e195662c8c5175161a2c22b928efcb0d0ab62b928eec2ef05d20d8405b5015a02a306a19fcc1b067e34e28b3ccc30e66459c5488a471dde29ea627c1cb189d476e3999167148e329453d51bda2ce46f452351d98e6633043368a8b18362a828ebc7270fa23b5c3a451d59cd633328e9ca7d07ca2a4a8e8c10f087946560ba9194a39f2a2c01d8a58a39b2a2401d8a569dcb3b9454851cb950e0f9454e51c987d629ea8e3c91d0e950c4601780310621471652f832f154d3b5e76b8aa0a3870d1417443db84d20f6a8e0c375026e03e28dfc31313ba46e40184051946a2b940288a9884b309643744e63942628c47318a94846b0de41bb827b046946663909198a37b0e9453d51bb976624f23e3c11b0f8d061e4ef895114fe2b1c5338a95235a061a8dcc1e5062546de5468a3f15fa2c2c5518ce114e946d685281a0a3672a841f08a72a35b46b45335127a24e28da8d8c2cb14e946be7ea89919bae26422e6c5cd0e1946b61f08a949b3f367c56050cda19a29b28d5c6610522199a8d4c31d066a282a8d3ca850a0229b28d2c1d90329468e0d38194a34301f436a519f8e661c84801519d966e2b7a8cdca7b07d629828ccc39b06f142068408662a32f33b469c500f9ae6403a8cac35901d5464e1f98a66a3231af415b911ca31f2a3c1f98a76a31b2a141f28a9aa3172a3c1f28aa4a3134594399867319813ffe7ff8a50a30f461c34b869515f1461e57d86a1160546161ad82eaa30729b418e8a52a303053c1e9517f891e147a473c32711cd45f62978a12a2f72a0c8bcc52114f945de2908ae6a2eb14b4574475ba2ea1d6a8b9cac522e62b328bacd23205145ce4b78ac2a2e3049c09482ee8eb32a243ac8a8ea2df0d14176516d8cda2a22223c2970eb9111622284470b6d45ae53f8acd00762932815c779205545a61658570a2cf0e6c1ca8a48a2cb2a1460d8a9a9aeb0a5c6ba51638f2631228b0c6e115d1457e3bf8e1aa2bb3bdc177515b805e00cc28f515986461c328abc05d04914556676896e80ab09cc02a5153a27e2c527a2ca871e8a28aa779cef314bd454625f847ea29f))) (q (ReplayFast.packedGroup 6 0xc5c11553f1880e1d829f7c2b70df14c2e9858ac2a7db25944d789f316b14fae4ae89a713d62d629ddc3651b8508960658355277639aa0efc2b503be08929b2ca8326ca2a629f4c6451eed4f9e571852514393f2657f8a5d154a29047e48a76a7cb1c0437b828b057d4f8e9f1917d0a52285a9f1d17d15594f862948ab8a2032b2c57a8ab908f244029efc0cd07a54f7650e86731431486690c91fd0e994f6e1d280d2a2fb45f45548525142145f6290917ca3930bfc6ef91c8a7b32a0c55f8a99142e29441c7879c8ff71fec0d153d78c861c429eaca9514260c8453341f58c860d7c0fa53c7a78e19ac9e653d3952a32c452653d1a7962b0a9e7c52115694f362908aaea797148455853c9a6ce2bec51c862f156136661a98d989fef104c7fb5155a2aa32fa9e3c52115654f1618b831f144d32c618b8cb0a787231459153c1a4ba2c0a9dfc52114c94ef613581bea0931cbc38d8d0f20912efe0658bbea7770f341874cfb99f61d2a115c22b0e653b163c48ec4a20706d488153b995da2bc457b8a370c2e447a9dbc6450e2d4ed60d792c6a76706dc2ee53b186c2013677b804d05d606dc05a805e810718540414d779aee092a150c3e7054210ea9d7c4ff054e1ba29d6c7071df14eae1a98dc2a75318fc2ed401d85860c5c00e9342a74f106c3b053a594620cac533923d05863be27fac30d1fea0c4a9d1c7490d2237329a1c71b05860fac18b93429c270c7c77c42278e421c9c58a42238e4e0b2c70941f5836a24b41138223050e07d29d0c35f1b854e7e33e8a8ea73b10749c8539b838230129ccc78d056e1adc37c5397874a023c652868509764e0a00ec01d1df14d6e322935aa72b1df439b539395361e7450c4fe9881e3fa29c8c76f0d821d7a475c00d11d54e3e1b48d98a71b0e3c162879d12e6281a9c5c2690df94e263bd8c4ca70f18fc5fc538589ce1d729c1c7b90f7a1e643ff80a705be0b8c19581a2a7030f8c8a04e8d8c223a329a0c3a526813b8e3428ee28abb0dc42ae4b238c2e2c8a993c6d9264d3da61de8f689fab1b0c6498c550eba164c7ea537f8f02321e643937d9a821cda8ecc6c30ee21d742c6875f02a63f567f98fd492971c6c4a54ee38e423b8a00ec0290039243618b890c9b97372c8ec51899b964622887c5cf221d0f2e3a183ca9cd31c9c73442af81120aba92ec32b24b9408e3c6902299a31834668400385aa000a0e6c5c703994a4e3089292a447017491150e38b86438a1e3c71f078d2d6e1618b5aa6f71b2c77d52f18b1e4bc20d8c2b903614c9e2f29326a3330b148cc4c7f8e4231fa83fc77920fd43162c490c49b630dc46d85359885a4d62972c77725c92c6616a8b1898af0d0c62b48f18b1223c2765c1411d954de6162855b0e42391c6915377810e022421e41cd8d3607342f940d98d3603642f953758d322ce29b9c09704694dc63358aae9cd30f9469c8e69228148de58092370c2e290a9b7c7011b2214329b6c2df0e56208a9b5c7670e214da65778ab318e228ea9b3d3670c3a185451e5367956a185c517536594d6313c51a5363836a470a9b0c4c70bb54d7e35088b51236334a69ac61703960c7c69a87b2a6bb209c7248d06a6b70da438c534d87ca4d329acd34b06422822474c81311d14d5e2ee85db22a24d568d58d2f0ccd4d4e3b88710a6a30d8438b534f8f1638fa9a6c395058a4d029a5c3170636283a9a4c82f1e354d1e2928a18a68b0b2c6e88c4ea68721ec4235341865a02b46fccdf9108d02de08c80b6a67f2a4c2948a0ea0272b7c5758a3515322b8c8098a6aa67b187451b533b871e034a99ccef1150d4cde3be8c48a66b2b7c5758a3514d647bc54c490d921a361a93ec3e124f94cce2109331828a4172997cb0d0d2e2c52996caf10d2e2bda8d0c07f23414cae0f982950cc54ca68d38af6a64f461c3498b08a64b06bc2f0400f801a003a991c529144533066608a88a6431484572531f8cda2aca252cba9183a07041ef915509494c761b080b502e243aa98dc479157520be4178c4e99f333e41815319831e00c298bd17b14fd4c562908ae8a6270b141c78c70a327464c53f5311a06a297a987cab30d422aea986d10715ed4c2e56286a115994c26133826b08bd4c1e18c8a5a84db06cc1364de987c237a2982c84106ed4c0e20784111e494c060d685e0a5ff295c6548a9ea5fb2be454f8a71189e28ea8b7c1b522dd44ee03f913aa5f710743b24edd9dba2a527f0ca6b1fc2299a97cca530b76295297bcaa1071e2962660ccc123c94bd603f807d0da14bce3bc8c6aa5e31de4733480390061d92977c5bb10c94bb6331826507b14bae4ae89eb15e22a1454d905b14d94ba60a2814f01d54b9e8b28733200619f41ca8aa088cb11942f852bba5762bf2972c6c1081e1d8a971ca7f247a37fc533526f8e4249ba95dcc4f14e91cae39592baa5c30b2c44a506586662622795c4171e56419296fc00d116d0bde2fa82f710c94b764b98a30a5b710743af52d9946e2a6c6278a6ca5af0d8c23052d5825e0592705ce0b09152186430896e970b08a45c252d38e4e3872968cc3b19694b3e3358a88a59b148c56352c9a5922b1a965c531143d4b262958a1ea58f091c0ca4121823e048417552c5941a283c60d8a22a5874afc58952c18382439295fc52715752f462ec8bd11a0d4af616187230b76) (q (ReplayFast.packedGroup 6 0x19143c94e9f9d3e2ba2a7fc1290ae553f626184c70b692d3e19582a9033a0fac64a82c319fa247441281c3104e21ec1d083a30cfe0b842df8b4ea9f707a44bd54f9871a258aa7bc3611a1639ac0a28120a83719f456d5059a0b21812820c1e30c6e502c864941b084a41049ef54f58b5e16dca79c12302ed301e603870ca9e31e2470d4f978c6a349c0c782151f2d53be1c68d0ea9db064c2148db907160ef407e54eb8a5e2acaa74c57920290e461c98390a9cf2c542bc8adaa47748ec55354e3a9c618e49a8917ca9cb026c3ef54e38c722e9c9a894e1a7c62afaa6fc77b17d53d465318f5114ed466e1c4838302962dca772c3df070636c67728db1233553765688adb29b719cc56a54d9957211e457a54d794d20fac54b54d1a9a206bc75654d5954a154454a54d39b6237faa68c639283532ae1618caaa99f072c24386990bed41b638d8733096a041c836542d992a0faca16891ca99729ac2bc8a689d7f292ca658a0899570e3c75f8caa9af735ec8cd874aa99b1c8c3928ad4a99714bc52854c98ef61c425b0c67f16c1531e0659114a98b342c2258e6aa98729e458081cb19c953060db805e918712142438b3a81ab0b0c45d88c3168a204c5f08ce5041a035417054bfa6320ba2755ceab15b62ba42a38acaa97b1df476454bb8b9622526fcc3a51bf152e631e8712a96f18f46bf5269886a10dc14e9268a96b2b44a59c67d15ad06c60d8805ea33f3aac8cf4fbf866a0b247df54b189ce13c42db54af857e0a14144838296ff0c7c0e58b7f0f652f8e1e48be2a95b1df464354ab8ad235ba796c35f14be2b341a98a7905860da45128365154e2b747968aeb022a2c5482983a50f3a208c4328bd306a629e41b48365062a1c443818a5f05862b3451280ad154e3cb4575877d162a0e942a8822a929f0e94154894f08693f0e1d283eb1dde211c7e18914a95320cc42354a78eaa1d5c0aa54a58d921b0c24754a38bc206dc0d782490982017a027c3eb009e4562097c131025e0bfa98dcacd26362bdaa50d47b1591527e1908a20935326a437c52fb8d964beaa4ed21d14cd4ae645a92b8825b04b40818f14a9370b143ce54998c322a4aa4bc6790cf61ef2a4ac4170ec1524e516833d141d524632c8374a91f059421d404380860bf2223c4471bdd416e367875c963b25444ef8a7f14ce2c7482d52d782d24b5aa46c6c125b5522e0c98662a913209c6834e3da2e24772058ce3d0161231646287b2a8eb1afc87a53d3a7a6299a9b2d36515c11476179851ca4f329aca3a82fe9dc71a1493c8ee2a90f064c0f64f47957e2a545268f47142552160e5820ea9072c1c58686132225098e07c83788497098c1255481836a0d7417450c983c64322a26c0c7289951fe54483e114e151f6315862d145d51163358ab2a887510c5858af10c4a2ad2a21d44528862adaa3dcab708f22bca59fcabf167e2b7aa3ccac3152a299c560860d22b151de73c8a54a8eb2a0c53583e11531511630f9444a8e70c8c54d547195c2184c57241b38366017a58fc323163d0e461c88b56a8df19ac3318ac4a8db18d4a0641e18c7a0782a35c22906f551a6a158662a8cf29ec3958a48a8cb2b8430c8aaca8935124558862515d9518e2938a7ca8c316f4395523fa47e2b1aa25d44b156218ac57d545f9e161c32a2ec41d2371516e4e58fa7138d516696c8a849faf3f5c520492b95e22b7c50c8a37224e24ac54d4c6395ea318c57f4b1b96322c6c52d5033a35240cc5045457a5ea052c3b2488b91161c32a2aca5d12be29daa29cb070b7a2bd2a28cd610e7d513e20786cb0ec551361a3830ca897184c30c8ab48ffb1ff459c4d9585723652a1fd43f14b951263068619155d511e309944687b711741ed8460a88f18ac55854458c562abaa21c62115e551065498a651d4e28baa1fca8f22822a92a1ec6250c4e28ba286c50d0df550ee0af8436a8731dbc7174f85954a290457a8a8f1f0a2972a1bc32b140d50d61d293f2a8672a84805d00b15493ffe807890f122a209c3d894331ffd23164628254a3c7478c5435433874a0b7284ac36b0e29078636381e09f2f17742ed8f97037135fe0f18353085f10bc6bf497ba12a25eaa18c76721e904860908178a85f2afc7318ac6a85b20cc6584c9f993e0032687c71b1a1e1d226bbcaa507d629da276c4ed09e21802145cd7707150a1e14582870c0550ae14682910c0550a650f852915695046a088ac6a84f2ad434a8ab2a84b3b4c57b46ff80b61bfaa11c4eb09d2331aa10c23b0711507ea0683cd1196180aa0ec2970da5506e01880330c0950663bf8c0e8e7b1dfc39e541794a60b0c5365415959a2aeca09c5291449504634a8ac49ddb3bb4575540f87d633eaa06c6051fc61802a05c60309de1812a04c361172d4c3e9878ab099db1e1c9ad4b23a7f2288a3d4d10b15fe2c545868aa5148229dc58387a919da2c8a7e4caff162a2c345528a7714ba3f24520932f278a0b0c41a861703962dbc2f9870319f538461618e10a67b072c34b8cfa98e731cc557933d15d94af654e8a2d14922a7c95e8a62a80f0a1c37c540595964c8c55c4a058e362812a01c2bf04c209a41c154018b764d0a9ffcec10c8e1c429fec8231a0d4fee7608646a4072c249018a5e9f730b0c7dc53f99eea287a9fbc61522a94fd609984368f53461c3d453f38586) (ReplayFast.packedGroup 6 0x182c2dd854f0aa61a043de8e65100e17648da82d9031246d416182d701b2074a5aecadf15d62d7455694e1030707dc2dd887b117e182c5e18c3b251e11e45cd86810cfe060c7cd8e0b0a4229420c1c1830a8e154c4f38aeb236a1ef448282c9090a1e7a5a6cda90c4211e40fb86d90b9e1e2c3b8877d154a414c58a897113fe26ec5118aff0d2e16ec9d7891d117e30ec43d85d918c6060c340867f090a506c2a98b61169a46d2a0dc4790b9e382c7cd9016a75f1d2c1ef83eb1cd643327cdc8bf110e176428a819701423e6a91fc67d15a148462908fc7956a3d8c55c4e61a8362b42458c56d11fe3a6491f88b10a8a15b47e38d8d0ef61d9c5678c331cc22bac5728a9906d21c5c5568dc31b52182456f8b3f15c21a5c2dd8e0b123a1d2c1ef83eb1cd629aa705c8bf110e21ec5cd82db0a2922c68be923f0ada36343b3877b0a8a0da46e18da91c1622c42bc8ea09c1722c475087251c1648449d180789c174f3c392891b112614ec48e8c3b0a42265c4a68aaf156216ec4828c0b10f6135423582c91c1548fe2b68d8d0ece1dec7e385451336277c4a88a95157e2af45638acd0e4a15e491c83690e2e2aa491f8dc31b5218245608ac30b761a5c66d8c510e92056c0af891f1a8619fc9d755398cd62b42214c3890706052c214553786d236a2a9ac4c1208943ae48e89d89b1b43ac6c6553398aa452ca62c41b083200328a5cc5522954d9631e8710a2971d8483e85930019442e365938c9b1b36347608a12a1d73b049f14fc7971615b27c3c05b0dfe3e1a651d10b24210a7e31a81f718ca3f1c5758e5922960d6c623829f14d61ff6a62835b0f9f3334152c1af00f10a7e5708aeb0c5e30ec0e282d50b9e07dc632883318ea279c4d181cb299e1ecc2fb87070f9e0a7c1528ca3142e00d4192820d1f3a1ff40d24ca386b62f5c5758833110e3aac55f8ca30142124428a4ca3988e0d6c87580e902de05a422580bb01fa0c145a18a828f9f2b845758c3b039617dc3d9870706b62f5c5748c7526ca0c9450b8eab0f9e065c24c820a8f9f1f3c5418ca3275b0e341745365839620cc63a820f16ca082401a83f3032e285c3e78a82a2973f1c5758e590c6a2b8431781f7187620cc63a8a990552452c535905f063e4eb43d9514b953207dc63293649f8f18d40fb8c650c5e31d436c8fc715320aa48a58a6b26cb53dc1a48a170422065c666514b95322b840fb8c3b106631d417981cb063e4d948a58209032e4dec03c81f3258d54c61238388a3471ab41fa874aa04f1044207800c84c31dd481341a7834e09848d15241a4822c42a97c1e71bb6180aa96c1430b6154ae5128695143954a6853866119b212ac006540d89da5032416c46d144220b4564527ba4f62c3aa93c579157d549655685791575548e57b8adf0af22b42633cc670a2954862028382aa3f1b14363800caa3b1014006551b8d2a2c2aa8cc6b10df6545e25e8660aa2b1ac431d95138c0600c60ee8030aa23142c37b550f8d621be2a86c3b7080a117aa85c1e30c761f6aa84cac90aa22b62a83c6bd0d760032a82cb111a1e2c4a726c7791c99540e1a38e6aa9e71dd4a55c5890ec55166a7985aea88b063c0f64b71816a0f62464cd4d16e223229c9d0c92082078c04688cb029e0c3a9c6c5930b220032977c027005233944c542838e920a0c3a652df8c7218f401d4c2986c630a28f5c8170f3603d411a4feb801a16347f5515b8efa1c443be8ec914c229e43938a6f14e61a5c6bd89230f6236c432191eb295a2912223cec921121624223890722764cca5ffcd731af62ffc16e4f7f8e6e176c45ec4c711793c9636f843c9c9f241c3be8739071a3b246b98f2510460b542948a7d1c9e0452792c79d1f72298a727c0d10a521c541b5863d15562ac439692ee9c7b107c0064d6785aa0e3c16e8d67271a4892712ca971efe28ca6fcc52914f9363e3be87370ad21ce46a082650cc61ad469e4d67a7262b026abc83310f616eca2c4cada2761d7c278876096a7020421447518ea22d4c3a64b6d86920baa47fc8ff18ed2d4e392869715ad27767fd85f291ff0efc5a98e3d032201e203dcda91ebe367203cc07b00f201dc00648f79b3a0ba247ac7731fd23fb400684111acd086e9a894f713d2086c63248f18af21f42475c589088d2366a228aae91930c9c0e58fce89b331f435584d90bed22e63b58c1529561ce245bc72911d9228e3b58ec890af12d42a044db865e211a130c261044112ce2a88c0687a7072c3a58cfb123a1c1c46442258e96393c7e0402d858a32b2011c86512123292007c3eb062e0b0c6fc400d801a363c0068f2522b615d4016800f2a0a1e1c4788ba5189623ac31f8645117214a445b84db11b216ec23c822511ee088c38a85bb001a228c42b802306ce0d8447f84b32686095a016d505005a3c941e988ff06ce355a1e9c00d1e4a38948ad88f10e4a00b44ee85751146215c01188eb0a522364112836106d223dc25984db192a0b0c7e28b4f19fa23d496f81cb022a18d445c402d801a3c948ad802d07a61c545b685a901d6355e46c852911d52db60068f2522b600b41e98b6d0b2a14946ab8f5b11b127760068f2522b60f4c4ee83150e2a0c3c47b95032a0b2db429088eaaa070c54792800d005a0f4c3c585a911fe03ac19088d89e4b3c9400688eb0a4e363aa80c7150e2e)))) (q (q (ReplayFast.packedGroup 6 0x1c9431c8ab127122abc2dd877b20e229f48e99571189224cc5324493a99211c45558abb0e4a18e49c486450ef6124ca6f8e291a05124e3d5957088e311c49bf93e308e21dec3d54471a7121dec2388e2924561dec2388e29299218e4615849319d314a450a4c2b8a52286a249d4c90c8a1dec2388e2909261f862948a0689271dec2388e29282a1c9473884930a522822249c529005a28348388521142d11c69c494c90c12191431c90eb18561dec397847112c2295457689ab14de2a7451c8b0123fa0b0c23c9047033a1c942c191f119d2478c1c7884110462f441bb8b450b7e03d43f04471a992191430493890e5e11c454d899313ae28b45318a4908f2072c18c849329a6095a238d38929921824322863921d630ac2ba877b08e2294ca0b8a3714da548c57b90710e4a0fac92e8ce9150a1c545778841071e0dac1ba82290cc61bb435b816b1a7511c6a6486390c8a4e24397847908e228a45228a7929961c94838802d23e111c62dd94c90c8a4f142388a5f144e1c942bc83eb039629446e89071148d11c6a648645278a16ec23c86390c124e2439782c3240a24e44e38a430e4a16042bc83eb0e1221f451a8837108a41c417e91f1071e49f46c79369090a129c238520585864f140e59573189e3be490250eb95a228cc5348ad315ba2a5c52782c303960c7cab98ef89c27299c8758e12aa4f549c55e521580ba4852956c52f1435464e8c98acca4d7359484388949857532431c86450c124e243bd837d1856294c51b8a6d15362b445768af70396497439283eb1b0e2bbc4198737123a1ce44ec875315be1a446a08f4184ca198a615c77b27125324322863906fa340c7a08a55153a28e4580904718562a1a3f0c3eb20de32c438a87a106d61f849355047a99218e48388ae10a422b0a7a0c77b27125324322863906fa340c39790471e8255b44c989d7145a298c0e5831929a64ab412b556d86fa411c7a085bb0ef64e24a6486450c72340caba8a792aee55b45305577a99219148388a6b0a424e92abad4c90c8a401c1be93890e5e55d45218c4f26364812abac2c307d62d94a6486451466479e3928e0a9e831dec9c494c90c8a18e46818a27148a29246278a4720e23d0452850478b76532431c837d0c8a182441a883316de24748238a5f149e291452491e713b240d46c78a50a08f20c462185bb0ef64e24a6486090c8a18e41be8d03092655d4514819d1736299a249c83516de305c4188c430b7628b453181cb208e067418c8493041955d6419891d06fa532432286092ae628cc52183eb0e4a27643a986a1146a363c51d5573906a2dbc60b8831188616ec0e59047033a43a4249c4931e51340e5578a4b145e2a4c5328ab115760b0c0ce831903963be46818830aadf2af4396956eaae32abc5258a7d145e2a4c0168ab0aadf2b0453f8a31158629340168a94aadb298c5228a29185629e2ab5caab142a14a455e4edb80fe01f436b4c8f9db6323ca468e3c9ce339c45075569952e0f945404c8f991e55144a355658ebe054c3ae5407823a0e1290fc5291525421e8438a890e5a2b5289cca71153e2b8c4ec8ad49aaf0fcc89c4ce9a01e209c6ab91e2917b22f439b4c87852a501a640c77319d12726323864d2ace32045688af114322abc54d8af70e4a321c28f85750b0e162c03c800d03ce46bc14b8ddb0626065c4e4921e990f193432395672aca2bd43be87150bfa123428b905d203e05dca9e8c8706d5559e3b885890eba17ec28f556594322a6c19b8af105522b4457b89bd15821544ab2956707be0fac8658a6caacf154438f8a19066e0aa44a78a531f363cf61c68f3d12c5559654d8a85231a45941ca8f3ca03f417402d8123203d558e3b08411001955860ba878d08c5557ea46858caabb0adc2078460aab71c7c60188930e6614f41c680ef070d553e51d8673146d019e6f68067144d438601d8a2a98d70adc870458d98d64bc42c65059956a2acc8e98fbc9e1b4164300484386f6210c2a0458d8b1a00326b4cfed1fde35a400644478ece3c342235549aa92553aaaccdcd00f14ba61b086430c6a032c4f495031e76064c97493af0799552e317954aaaaf30ec8f04921924214ea4e4cb7b139133263218cc89ca71cdc7298738aaab099c15f50eb906643aa5f5c0b517d51d063c08d410e824f92a51cd4118292fae1a382ea80172fac39b8739001604a4a5155458b1a5512999d0890b1223aca998c551e1a4ccaaa9c92d00f109563178254aaa30d847af4b55958e2d545624f0d8ee237bc2c4841f0e2a3c3418390c69c2728c4533923d1c252d563bf8b54a9835304174480f8c5e0cdc154839507ca203c4e4554f8e721cdc094805f2a9b09ac773554b84aa245c69c55498e6e2e4caa3c4c71e9d55162c7800c90872264421442f83c618ec21755438bb617749aa89272a8334fc27586628d6f1ad435b800caa7f1df4714553d828a050c18941d58b7617040ea4dff940a1544a5a4b5380fe2d4a6e8c2cb1ba237fa9d7c66309d6199a6c2c6c51b093e6e92993af1f360ba29d7d3af0692506ca9dc24700f1506e1c183890852052c5bc800d0b221b2428f84e90cd14ebe5c483b306b63e6e6ce82eb016e0e22705ce11192932ce3ae875f1ad6054c00649f9874a27e25e1c34b18b9182e2098cb285b30d9c38b42d780fe020421340d98312) (q (ReplayFast.packedGroup 6 0x1e431c86350c7a55ac1b589330e2a1df44ca85fb0a362de433182471b6233146e38551246a1f8433e89c896f30dac78f8714932b18f40de8635282a18e416b80790a3e033c5bc807d029e265430381930cc643d24cac9332ad61a4436991fb1b621d644ca8cc59f0a2c324cacdc7132a15441d28a0485af01fc7934117837a01e408b81e9198a18e431a8ed505ae497c2468d851d163c7e3be90f49dab18e403c81e9084a0c2c28d80cd0e1e331c091c1232962139ca2c42d78c7201e40f482d71b921c3c187851b019a331c14b800c9b934cc40914cc5822e52dc03c81e9037a2e9408a8cc52816180c28d8691084a42e4a0e83df0eb2451caa194151b8e26541d28dfe822f045c3c3877d1b924eac591cd8916463afe2948fc69b9306f45c68dc9143e288c3368e2d143937260de8933171a37249f08aca9c5b3afc03c4dc980f23724563866d1d7e2b126e4d21f00f2414c6e48e2d0aa22b5c3368ad51d7f091c6ae8663275e3f6c25686d5052e3e1c28f4e2d815a32944878887104e14544fc852908e6065c2f08fc69b9329342948a4a971b451c8b5875902ee2e348b3890f1212209c5e58dc514be291c77a8d389b8b0e943ce82c51bf124ce4998a0f286e2822499c93306620cb4516493394920cdc513456d942a2824506855108d113866e2838a82ef2824512803b1419045e38a8353095e3a2c28f80cd022e048c1be81bd0e2a0d4c38884af0a3e03347458117024618fc006807920a605dc02c81bf1bb6448c016c5111aca24cc71695710a5200b4506417782ee41e42db850b0ae5048e82e901f02ed045e38a83150e2206f409185af0b661424270850509ce045c842864708fe1cec1c291470eb215b48b58551142a2e362a88955133e278c5278add269a2a02091c715062a1c440de88fd024605dc2db8509098a191c8f18572824715142b58123023a04a42db94b1070a1424270856d0c8d1d6699f8a948adb19848a385e1032e1d642349028895f123c271807f29e906f603c90c7037a12bc6e4856d0b1223ac3ae8b8d223613bc7454b8d8b123f94802913b22fd15b603c90c7037a12bc6e4856d171a105c6154e8b8a3e0c1c38a4de995ae1ca45814b8d837a431c03c84af1b922e3489085910eba106c0678bf6971b431c0de856d00f212bc6e48c2a8adb01e486381bd095e37242b68755223621d2499cac312662ac243ac7111f021c523aac591204915b67558079218e06f42578dc910ea105c6b48ebf171a209c2b68754971b243c6f48e8a90eb3c7c75583df00f221d45c6890f1fda3a2c8908de89b931d9c3b887571d5637244878e8b1bd237345c64de9935a476a6e4c7711e3e1d9c75583df10ea105c7458dc923b624543d893e31e8e29fa43acfe110ea3afc41988271d561d541618cb125de2d9474583a51a0e0b7c6e48ca5012a21ec48a87970f62014a6e4c71f16d228542928abc9b531ca456d4d7f8c1218549b38ffb17e62aba2b6c759071e445c162879d1b92288a257c4af0ada01fc2c880cf0eca2fde277851e971b3aac4878ebf1d1636d46528755952a3b5454c456d895e06f48638079091e15b43b087650ece1dbc3b88eab0a3e033c5bc92f523f6403c3aa89ad23b6243c413917d27b11d565528a2314ee29745748acb1bd22a3a2b6c4af218e01e42c9800d272215b43af87110e2a376c10e836a8adb162486385930ece1d5475585111d1640a46d28db50ada2a6450b8a6b074a02b49f94b4194d628d4571920115c915b62928dc88a23420403c44af895e164c2c88519237d132636486cb001912be8f887608903033428f41bd80f242548a58bf7090240fc00681bd03d226820ded09522962fdc24081bd0ede1d9c863836b1ebe4932240c5170b261d548d741bda12a452c3b887670ada3aac3b78bf70a22431c01c80790c7a434c5c681dd1afe069c2408517208636a481f90d716820c5416084af044213240cb81bd00be3ffc91cc0fb07153ffe9138e191ffe372a902d11b091a331a84ad09523e31dc48c94f27891a3c9a84ad0c700f2315488d93652129274650a8ad3157a2aac5278a6913a228ca863d19320ff1dcc03c92f11756162483f8bfb218d34aea668ad70af234aa8f1d1930efa4e5439c85692a9a35028e9cac714622b14561857114cd464e8be94e0a1d711fc47e9450a08f3a5c7a6c5db0bba4d5c8a888ff1e993a5e3218f77022a48e432181151eee4f8a6c7c64317e521d69ac934b149107d63218f77007207d23bdc5251d2d11c63b3953286fb1dec1be887506fa1dec6248d8f08e2532431c8645271238b6ab78a7e9b1f1dec1be8e2908e241c491c402d9432281c716802d14110df687590471b1e11c4a6486450c124e243bd8ac1155228c45338a9506fa1eac5668a4d2ae64e92875d15f1b1f363c823d4c90c7211c45614e7187e637426c7cd8f11fe11c4a64864527122b0455e8a3114ce284c53f923d0b760c943968dd106fa464a6c7c471299218e432286091b1e2aa455e8a311586299c5098a4d244a48f42dd8331006a0b0c106880b112a0df439294149b1f11c49c48ac088e311c44838d8e8fc31f845174d8f88e21dec69dce1b27c5340e2b48bd898571ce46b08e52926729545768a9d14722a1c195931289270f846e8447186fa124c9f194c90c8a11c45178a930926284419b8aab1576) (ReplayFast.packedGroup 6 0xec64282a9104a3b248044445805a1df438a8315022a0df463284e100f229245278a55144e18d499982a903c2297c3928ec90e72291c1c68ea71e4621741148833032a0704a69414b805a31942708239046e034403c814b148a29245278a55144e297418f8ba714b20aa4222871f149a154452489871396291452f81fd0e66459c1c6867d10ea294a0fec3eb121224545e587b1192a30c43a5843b021a160c34f8f14829700b463284e101a2052c5148983145a28c44e38a331472290416190070aa22e9c22a83a50e3e28f4521896304560fac4878909014e28144198bcb0d3a496a0a5c02d18ca138403c87590ada052c5338a6314d229dc537855106561c7c33e8455129e29b41ef8db10c6a21d42ee924f0322046c1c5414b805a319427087590ada1d6c0a58ac3153a2bfc4b089ef135643b4160414b8e8600ec18c82c3005a3194270807902962a5454b8aa514f619f454d8ea310ea17741c681971a26258a0a5c743209a0c640168c6509c2034403c82a903fa451c3f082d7071a21d40a58e1890eb18d42ee93190322466c67547e1832e06746938af483fb0fac154831905860e9433e8fc51f820b5c4868c310e9621740cb802903fa31d441388331a4e3e9c16f8fa30fbe029c560475b86321d6c22a9053159a2b745538b150aa20e9433e8ca515ee243c31a935c8eb72b4c5618a9d15fe43b4580871f129e16243b883df0ec11d665d28787174e182431f8ac3153a2ac457f8aed12c227bc4d58a6f21da0e9423c819d05822f445808d650deb1acc369c5890eb915b656b8aa112d226cc4fb8ac715f62c3453984550aa20b0458744e186aa531a22acba7088b4d4c2c48771172e559c62a80e120b90b06161832b1f8508e611b8c65005a25644f389a3159e29445708a35153230cc195823906aa29ac16182c11d562ba42228ae518961dbc7e18aea888b0e94195867d194a2b7c4878635104e368c2ee42c1805a319451a823906aa29ac5288a99065601e41be8ae505520b0431a8bb1208e17743b38197263206445758ceb28160b5ca0e8ef1071a0e0c54142c195320df457282a9155a18bc535832b167e2b7c0ce82c117a216f457182d715d61d9c7ea42d785860fac41242c186fa2b9454c8079071a0e3c54184710cd62b8c0a5d5311b4e091c0a58b730cc508e65288a99065600b403c8f550e2e445438a8f5f15ca0324065851b15be0aa4535819d058619f4574876715d619ac1f58ae325be20948538a83071a375c1238428846f00b470d915f06ce1e243c58ae90e2e2b9457086350dc106f64498cb8805b00b48c9417787e62ee2067c529143900b60de8079005a30043c582030c121c5418a836502ee0df431c863f20a65054a0280cf091e08dc2ba858b001a076480782c1032e06fc02e84ad0472359493587091062231c5f08f45174226c452a8e43144d0b06807800d00f2376c288926b1aca231c48d887b0e123d144208be113620fcc6e8875303824c440ca822924dd08de1be878b1802147c5fd814320f216dc28586f529fe31ba067c07f0b0e1424067851f0b6e13bc22a86fc82ef00b4483817683c34ef439c4177805a1e2c0f0871506ca300410181bd02ee18d411b85170b0e00348d786c721e908de067851f05ae17ec28890f483c301fc0b6858b20b905de3239053062a182406781e10a3e3f6c24784e3088a16dc2d7844f1d96151447e8385201e17849aa819723a6451c3ad8177121e24244138c3b179623047a28a5f148a3bd428041e1a0a6182403c85750b0e00340ec900f03c214443488ddb032e27448a3916b02ee154411b853b093e4d5211bc8971126209c48d88c10e92297a0f0d05303c2295410ecb0100762a1a0f0d00f240638e48e641d98482100c0d3c38b20d20e0a016c1bd00f2069c28b85190b16161c0168ba5022a503438b81d909c22e320ecc1e100f100b60d385870b16003403c802d0c8619140ec8b230efa1c5410e8195046e4df2016c1a70b0e162c0068519037a01e4160837d0c7218fc3c3905310ea46fc92f829700590b060d385870b1615b432391e3058115b60d385870b16003428c851700f251b48d790af0d8e10945bc42c1837a182400685190aea01e43238b8d095e0b04270c36b24be46fa257c0790a2242bc8fd90691b4d0b065c682410582065436991251b710b065c69053032e4c6418791530f5248644e8891d123620cc601889305820e341c480ef0a7a53542a883a514990b063d491532092258c87c94d5274a2b0a0d3c1bd00f2045c0d382c1095e0dac38a87870efa191c5c6856d0a3e123c271807f01022d4c0f98759032a13842144759924e1b4c1c28ecb01fa501c2d846d38dfe3b9a2b6c0cf029e43bc7c38bcc895f0b040d381170c861914591877d095e147c92280ce8583045c03c8ba5022a1c5c1b581e197e62c8a0d3c117037a01e416b87e1174a045438b831506d6434c0ee90431e5a1a440d3941d0da650aca97819712660e0c2b641a780f2045c3f0871706d607748218691037a3cb401c81a721a60c5408a8ba505ae07841608221032e0644499941b0adb3b943ac90530ada288c52e8a8f14ee4cec28049338dfe425c927456da01e26542b689c90aa2459c4998909179649ea4e4c955133e278c9a08a4e932b29341d28bfe9267459c4848bcb0cfa469a3f0c117037a))) (q (q (ReplayFast.packedGroup 6 0x2306513857114ad21d6a5e821c888b292416184448fc31ca43498aab14664f0c12a473b9566095451d456d805a457c36c80510b2e115403c876709c61cec2b68a95159a2af45268ac314ce0b0c709473b95262aac55d8a4b145e54945588a650e4a401c1618e5e8adb148402844e389c63d7c18a8ce30c6a177498c8ceb0d2215b474a86350bba4c6467586910ada4f3c2cb85210c6a17740cb8a4b145e299416182a907d62094778838d10ea29f22b6cac7152a2aa455e8a3114ce095448b89d889c7338c1168ac7152a29345188a671582401c161819d05520fac412916b21f60e34123919b28dd08b674a8ce3279e4efc9e6822d1d1e165c2908997129a276c55595250e4a2d3a0ecc051005a01e48af8367176e1c5c271873b18ca445406481d90c6a15b20ecc5972672076400684e11fb11cee028802d00f2363ca9b93cb1b11138e016915f00a201e42718d8f0adb48446c444e3805a2edc22a83670e2e18248af805100f2319488a80c907a6076400684e122a62d542f28d2b09c615e4a73866d15a9138e2f28ca30a422474aab8a6489c3091c9d743d38b2e3bc48bc916a80a3115401680790296014470d915f06ce2edc3c5878920a645845288d8f18ca3bc45a09115150603240ec8247275e0032028c14b005a01e402884e107a64fa47608d8f15ca29645508969136627dc3b88af10efa2c3c2dd934316190f4e2708051029617941e9837d15ca29645509367147a1df422381e127822c3a1e9c14b09c20144016856d09c6296456b8aa112d226cc4fb8ac7161a28f416183170aa20b040e58b0f0b121dc45cb8def0eba0f7c1e992b91605138e2f28455005a2e943c3863f0e2a1cec2718a431272260c51389c7148228b4a008a3689c7179439d905309c62a545498a4915360b0c23c87598b76067443288bb1e51138e0e585e50e76414c18a807909c6297c52992f907d625f46e88691206a373452344e38bca1cec829831505861d6427186b70dda05ac5d644e3862a179439d905305861d64271848f0a221d6e064858b0a3d138e18a85e50e76414c161875900f2161c2718dcd2ae11d660e585e51aca22544188c4f1df236b488044e38bca1cec3ac851f091e138c04084ef0b6e16bc0b892150ae51d660e583150c1202ec0708ce520f255cc2a28af715ea25744d389eb05811cee130858911d6123c00680c90a3d15b64ac89e713462afc5568a5115322b947558ae9146a0b0c18b82c1074a3bf4575938715bd13860288455005a034411b8a6314ca291453993e91452401c5358a6714d229dc2a883a5174a1e1c304863f0e2a260423c819d1d36243c7778a791be616245c34455805a01e41aa84e1177e319211bc37d15ca54fc53940518296179401686d900a208dc63284e114d628a422a877d088e456c9ff445594c629141958a6914ce29dc38f8551129e0f7c22a87711bdd11565338a6914ee15445318a45074a1b642f28a791b62412474985751c5908de03c8ec11b1e0da45df8a6b0efa4332028c14b005a01e402882371d82363c3be8767157e2b3c54c8aeb16ba30cc34b83eb238d08de02882f300f21b640a58d7f0bca08743be84470e2a078418a8ec9210e403c91b8445046e08e2222ca2d0ae22a7a11bc6d900d600ec0e58a2a843b0bcc36c85e5159e294454c905f18660b0c18b8b4103c21d9c0358aea83c31c44aa4864680d71a5ca07405182961b6401680d100f205f4035895913462afc5678a5115323aac5748c3305860c5c65283a5121e2454115883310f61ec405780a70cfa17143cd8adf0fe6363c028812f02c901ae36c85e5005a01e40f082370e2a0c5403585890ec21d741e98fe7296213bc10e43d38b123fb4a52905d043b038428f406b80f21b646bf85e520a608e4161821d0d2e00ec0358a2d14f6072c2b88cfb153e0f7c8fd8da71d96046c86c8deb0b6508e62f28a49144e297c77a8238846f01e401681e10db235fc2f2877120a608dc5248a2714be3bd49e2823987d60f4a11bc77120a601e401681e10db21794161821d0d2e00ec0358a2d14f6072c18c857119f62a7c1ef91fb1b4e046c37f924f1dce50ca035c2c320a60bcc2f2900707d63f2467d83a5247a072c0358a04843b0bcc36c807922a633841238e2d275e162c25741e18db235fc0be8ec11b1e1dc482990171b1242d416186d928661a5c18b83eb0e9633ec48e891b123e00a4413887b1806350c8dd85bb0b8a3ec49cb8af4829700b4068807902964fa47608d8f2a6e0da45768ae115a62b0c57d8ab10cfa2d320a5c02d00f2319411b823909c2052c1be81150efa182438a8315088e087458791ff147a2b5c55a8ac715f629cc392863515e2078423c8445297a2a2a222ca59033a0b0c55092f712e63a6c4118841168a0dd45c28d86843b111c016877d0e2a0c5408a8c6509c208745318a45145229bc154863514da067476487391b62403c1c68824843b111c1be8445043a290c01d94bd1455087622282c3088e1df438a8315022a182403c817d043a25244c989d7152a2a4c54b8aa71d4611e40ce8ec90e7229ec1c68e9b18e21a0433f88410b7e389c6be444786fa111a10ec445005a1df438a8315022a3194270877d06fa115476486350439115615482c308aa2bdc0ce856d104a3b246d8456d871a0e3c39d8a911d66350222ac2c307d6) (ReplayFast.packedGroup 6 0x191418a836106aa28ac52391bd201e3bf26ebca7f14fa375c6f4c5291419375e3b78e1a9b6b0d9c5eb8a8f2232400a6d1d17914fd060e74b8a8715222a042238a8306fa368c48e8a8b1c022a1453e818314fd111e2238a8f1b5b1df476044478e5e33b45478fa520050f4e21683d30ece111c61543d3a7560df46d683d3150536b653f877d1c5237e45064c2186560b0c1f581cb16ca33ec41a8703184136a63b38c2a9b4738042bc8bfa869b05d41a68460888f111c9438a8c982b363c60a90869b1f26b45474c159c022a443b58c151a8215a439c8d8f04ca1b2469e4c159c0230526c7c9ad151e1ce47a094a2982b30545484d7f89ba09dc3e24d77811e19e43dc894b0d4e1d2a6abc6ad1aad2d663438cd116b1359e34f8d5787da1d2a695c2c9014e0b8268ac76b16e23fbc657d5450ec127861548caf13c1344e536861f14e5340623e851499c71d9c3af4ce1866e49a24cac317132933162168d6681ab0c9406a42d7862e0b5a661c7231aad253e195894e99570c5c6554cbd8e160f2a4eec5bb13b932e60a6945699471c9c8d148c98c3623224fcc32d13f132663618660992f284c50a8963144531be519855114612e5ea6a8a9682f301e4637830f061a51740ed9319081a105c88d8fdf02f23334a5f892d18ca325c5cb94f6992f3b9c83d8b77225505e603c8c6f061e0c3488d8ca3083e103422a80b9193205e40738c9699334c6403c82611931328e637830f2632016c7734c99a0f61772637c07901963f3422a882c98db2bf462bcac318ab14ac50d4c338356413a2c9c51f0b26164428844f589ea055c2d84bff965a1c3430d8a3c8b1b1de47f7858c97f71d248eb914e97c3048450f4bcd94664cf45694bb99aee2c5243ac87514892eb604a8ce4971b29bc51c8a9d1d4e2a1a5c2d38d17034e9c0064b7982ae10f25b9c90f18ea33525b8cfef083e3faa2aec3e10ab927064e08a0f145a0c945314b638ee2245c20d84191fd52d76a208a7c964706bc0ca49178ee21d843af86cb2a891d465658abd14fe284c54a855d157d16568768ac2899f343403c4299899e17da113c22719862a3a11bc1ab2349078605a8c5682431d440908237279e2b1a090c751158e2ad414c8917161e1d440908ad715f6078438c831506d20d841b38a3d1542072c2ca41e18c121d440908afb0e2a3b043d581e0922f1d440908afb0ece1c4471487151d821eac3048a7303c30d9c0f089168ea31d445638ab50a422b949a7935114b24d4c5914751958e2ad43a893210b2e50240284b5581960d5463294f722291d463a88ac7156a140c9904751961e18240908ad7158e2c342a88aeb156a2a845aa875114e62d8c5ae92672092405448d838d1516224c29e80ef2a6201e25aec121156a2b1c56b8b0d15d615443048aa116aa1d445398b63164629642ba807916ba123c28f80c9001a14446ed81a9035e191a5aec07906c22d725b1cb0f15f627dc4d989691606461c932915526be281448d84850752385ca4b4b5da75e08f40c8824705da2dc4174475182422bec5878b551646296458680cb13d21d442ba851f00f2120c7ed848f09de064c8aa866916051d460908afb158e2b5c58789e906c21d4448d8c0312c60e34a5f4b55964629641ef91ff019630725a9c3df1cd52c8e4b489f7161a26cc5508b0f158e048456b8afb0aa23bbc4878833003a29cc16a845495d72c3438f8ad693df18440e5880b1062231c48d82091f464a4c26c82ae9393072c18c86111f6926c60798b5888970c7c2254995a952361a271c31f0586138a49cce7305c9165652c82c30e4a3be44188895116e16ec581954915e1138e0ce814a88af0b0c0ce845390ca4ff2225c3a50586345214cc77d2641076663682dc8297211c1d28b62824304841b0814a824354dc51e807912663d7c38a8af10242032428d81d90c0e375c0c9814b0cc637a458185bd2862112c0e08a7315420c7ca7690631ba22a2a0a5cab5158e1794290814a83b302ec7af8715147a01e453985e50d22423485382990296076427142998532112e5eb90f485332bc45818b0f1542418c18f8cd3123a20cc3398cbd1c3223fc5454121956a2b1c7af953718ca1c5438b911501d203ac05a89390b2a147c24685fb053204840b59320824304842888f1e8533114c225816908ae47740068d9d053116562d481471c76481c5db8594927317f4a5f851f08a616a471d493386aa032c4978078921b054ca0f487594920fac52f47e186d252e210ed08710ea0dfc238821c87871d84629905b083600321bfcdb51b522c1a10ec875210e0df447f876717160f0c1bf8af914e22a7c3f08e9704391f861bf887515f20df48438767078629c45c58a9f11fe295c6f48aef0fc228eca5e837f10ea1d9c5628ec127cd1f8615481cb0c2e0c5c382890c86ff421c43a8b8b0e522a5c1be8767078629a45698de90fc20dfa486c19d1702082434888090ebe2d141ef8b648fc33a5ca9c43c3882e52543af84f125ea1b441488c9907160f0c07e437f8e521c7456d8ec90fc20dfa43ad4cd16121ca456e421d86fa17949e49087299a37a43818875156628ec52b8b090552072c3b38ec9043a243446248758fc221d248bc37d1542296456b8a3d16064f1416188b7039649742e18831118e2c3c5b285f30ece3402486c6910ebe1ce41ef838d1219)) (q (ReplayFast.packedGroup 6 0x37a48844981937a24cc4c0802c9dcb2e9c8844deb8072437a6f4c52d212134163bb92628daf1be46c886d696a72d4c4de8bf91a092d4e5a9954f058a0e6c1b890870e5e110ca6e854b03b206744de86392122047c6394d0596a60b542cb8ef096a742445a98c738a5e4f725a9d3e9137926061a48f549217148484847b3937a1ecc31c8c008f67047c915471d823e3d544de411f8e1627ac4ae89a7137a1cbc6b2871d1be6047c6cd864526b62a6c3b7910526864d44808471d937a1cbc1aa8db329ba15443d9890b0e3a44a44ea8dea92170d5488c89bc8f670d543d9471d8e5e44149868b531409047eaa7872f15da37cc0e5872f22122bb4577890b023e0d541b094171169047e485872f22122bb457789bd29ba22dc08f871d13aa505a08fc9bd0e5e032c9f48c651a1603a408f80b91aa237a2485c72f2212242c48d88c70e5e44245768aef137a2604676935b0ede4414a918daa93032bb4397910915de31cc65a87b32209242e463883115da359406889bd06ce0da41aa898106c22a6c639928d20221a449868d870ede34123d9c7b313791c763979109137a1c7488287b38ede1c5238ecaed0e5e37cc8848d652a9e2bbc38e89bd220e242c3c48c730f66231c3d594171129242e39791091216447a745cef100d525ae3c6950712d63a2a76ac411213d3b2e6d9852722113ace3c685870b163a2ea8393ef0019327e24680cd193e01e2739c5291b65397e16694ba9c774f743978dc51eee44226e2cdc521212cbe59780789c5b385c577868927d9385e33d867327d537162938db28887385c6e28e3b2a9e397c88483271be6110c6eacd6d13d1110e71d8e172a9e397c88483271be637546e2831521ea540c4f488b3031e110c4f495031166063c7168e7308820ba2739c6491b21397e6ea8dc529e243d271dce171baa43d4aa79011066644243c484309c2f375418a90f51482385c52e83332232442270bca411baa371487a8e171be60c9c88487890f5538e6204840b001938b685595029c2f2ae463290f51b8a375470b91091f1a45d270bc7891c5137566e290f51c2e29045528339063e0cac8848df314ba31946ea4e179b8a553c7168e17153538b6aa78dc50ce62a7c70bc339063e0cac8848df3202237ae6328de9a1ea37563d58dcb8f0e53da6e2cdcb2a9e4f7419b91f91b8a37cc6e593dd2a9e0cf4884913521e9372e6e28df321ea29045118331066e0cf452e8aa522121e246244dc59b8a29041928a229b8b553c19293dc9b6b1e341e2845d08b605cc15d805e9b4755143b14c7d9b9640f48c447f998fa1aac3fc4d1f863a0b0c7d14c298d562f125eac2c3063a0eb46ea8c0689b70fac26d4a818b060fbc3a645a782ea1e346144183874a258a035c18314c229fc0358a7d126637a20c1ca7f14fa38e42258a8b00d6060c31e8a2b1a3e29ec154831f14fe29f431a8a8508f218241798bd51b62368c547877d0e720e3421a885d117e169c2ec94ad2011169e60a8bd51522347c1798db114f601ac0c1863d14560c7c2258a8b055229fc53e8635150a11e46d18a8f0efa1ce41c6843510b22f2c6188d7b10ba20cc4438a8113a6263c38385151f46472429485a69b47112c545806b1b46060a5eac06b030618d4542844b17aa2a2a68fc1831a3e29f470b8a7e9a3f01ac31a8a8508962a2c3bf939e830736d40c18d1f151e045498b4d1f8896400c53f8d1f269e45ea68fc72f1b1e0b0c16a8a8114f646f418b8e4903b1112e540806b128a274c4c7863906fa2a3c6e28a7b089653446fc8a4717f237ac5488a0d1c763e941608a2a889701ac22594e3148d112e6e2806b1c5a283471d8a8514f60df46c78a8f1502112c68f4e3b80d618e47ac8a609c5b01ac5d38dea9c273e5c6754deb9506149453f4dc59aa601aa6d1c63520012a065408a7e9a3f54dc5154bd5a3b24b3a540d179150615149ca8a8f0aa22a02223c61707a72d9438387b283074d44523406b80d638b453d8a8114fe060c22385510a8e2a3c541933707a5111e53e84471c262a0a223c06b150229fc22383491a3e368c1c6896317aa2a3a6d1c06b088e0d2453e8a7f030632ec88181af1e7614a40658a0c9a3f01ac1a48d1f151638b453d8a7d0306243c63a8dc515221dc4a048cc91b4537164848bcb121e31d40358349182a347c5458e2d14f629f40c18a870d2e1d2c1ef95032756368e6668a0d1456065c4e64447982a347c545806b1c5a29ec53f8183148e0f4c54791bd194a243c48a88270f623714506844714563194154832b1bd5347e0c1863f1b462e94541406ba62e165c0288e2d14f636d42238a2b030637e454582a914c20c7c54381cb14fa18740688c150b2e2a0453f894513a6263c3d594090efa2a446d88a8f0d2e01ac0fe86851a3e0b3c166808f0d061ee424287989c7314845414e2d94fa29fc7098a830f16385e70d8de89c27148453f4b7196e2245a6fcc63f174937ae21e81571a15308634b86171841375e1a995008307060c6daca0d1bf229fa0c1cdd7152229fc5428db5030645ec53d8a870b7625144e9898f088e28ac8f78a8b06fa1e1c54787ab2686291a0c1cdd71b6a29840c18a8f200638a49f4878716a9060e0c1953f16a9375e53f8dd714fa14842948a83141a4d4c3b893fa9baf29f453f8a85150e375c2948a0d06fa2a3c3b78bf90e2a) (ReplayFast.packedGroup 6 0x37146ff81211d821eac5ce838f0cd64792737caa1153e1a4c54e4e3b97061a4c51d8a1d269229c270cc69323c937fe2528117232537266e48ab49323057c34884a51abe4e3428b899091b3236455a4ddb894a057c3488d5f0ece4b6c9c64dc595da2bbc3498af0894b2c3c5848dfb0c6a19aca12415fa496461c6858dc51b9237ec08b8b8307621a4c6ed415b94760aa465283a50656244448a8d430f6210f40af815b094937ee9938b009bb714845624dc995621a4c5594dc597c22ad48c38b0f022e34d62978ae49a172bfc5868693160d33e69978afe997f0e6c7dc4c6f8d62198a14ec3ab04ba333a112c32b053a0fb4354822488a32a043e286a708a12fbe08b8f5d15c92e06059800526e52dc6254853a96c71c9434e85811a8d2d3631a95528f53152c928477183ce123400644198eba1d7c20c938c8ec755145c0475ba06e282239dc52914991c7667c89d882472954513874314b2185c091469b8a4a2f82252c73b0d321a6c341868527d9089e77b8f9a80f708e43d5877d06c2140c03d8fa5263a31943b1822700f206bc174912b1dcd089eaa88fa526a218243d5877d06c2048408b82270196307420a89e91a164ba479d83df01fa064c0ab8389071a1c7458a8aff094a2c1a38ed13f230e4994502892318de2e5c3d882a90871089e2d482270f5116a603c81af048e37346ed93af0da9089e8a981fd9d2649648c39265123a19b44198c3b153e2be469a8a3a80f708e43d5877d022e089c2d481fd1c3201ec88241fda6a2556436386c50bf61d6c006407b8b5224cc11c93510c7a1eac3be8117044e414c28181210cfa0d8406881170b2e27ac4d38a9b224e28dc5368ac115a20c7c0fe89630e3a0e3466c82e900f610a22d4c23926a21eac3be83610a06048406881170c8e362448b90cd216a50cc7e383eb0ee23714576932d1bfe0e348418078844f08e43d5877d0242045c85a806b044e08e43d5877d06c24d443238d890a06048406894331f8e16a43b84917977e01e23b8c77d15ea2d3456d45a987ca0e545f78dfe844f08e43d5877d0242045c85a823926a21eac3be83610a06048480589330c7a31943be8121044e3b6418f8fd7146d089e499863d00d61df40908117044e449c57a8a6d1bf6217438e88330b51089e11382a90cfa2902113cdb1044e03442cb8771072a3d441c989bb13fe38642d4883310ba247421d8c311f5604cc78a45a985963be46ef81c10176361407585a902d6147c2fd85108ee310d442e885b10b220cc41f8bcb0cfa26ec4ff8a770596377c6be8fa30a0230c4a724763822e414a367c1191f0508e62cb80508247292452a8a45278a08e208bc5970ee2045c3d58050822f41fc36787711bf2045c5b1891716e244ec7f995451b91045e3678771176237e42c48cbf022e1d8c97a8122822f16243b887150692045a65fc771197e3f92716c69b26e937ce03f93309b8b19f40904297852e4602367c7711b8a4d4c6f985891c5a1b3c366956724860032716c7711b8a4d4c6f987150b2e191c1af80509be7162436086bf0dda00342db81451bdd1d8e3b1913b1b9137a63af875d083255126f2d0c12aca4b6c0064dc58ee21b4a6d9c66b15a932fe3b884171bdd31ce19b8e6e8017002caa44bd1a03a368a5d7c1c119d52d9e50a80ad157922260e584928f67424408fc72f023e3b2a23dc3ef27e90be623d873283d71dbc90b87551709047e08f8e7327b9047e4de811f20221eac3c38db30a4248ba08fc1eb023e0be423c8db285f30be48fc83a5111207ac08f860f0e5e1ecc6f98d65137a2f440ce93e92a9d1ece3d9845492171e1c38a47b385f226f462489d50f0e319491794f718e50be66d982f9121648ba17ccb670e5e371488487b30ce636cc0f594dd0aa226f43c482f921212d9e9ee8db30a5242425a9c67b1b5625bc5ba8cbe9373155c6f2488983d64282225c5091a090be657c860f08f20d9c6768c651372028428a888916ce1eac88741eb83d647e43978dc52212354c4de41eb8e5e07ac6f989bd05f21ae488286911b8a442410e83eb0e96112c80883a51f8a034caa7953727b9112e39789bd1b8a538c88442f98e5e3714884821d03d637cc4de82f9220a2d4c3c4878723f248bca6e854b13b2246c6018ca508952d4e4de872f1b8a312c884444ba9c6404217cc9bd0e5e371488486390ede537437b8de9245e0f0c2258b53202250e417c8baf27b90f0e3b783c309ca32ca5d7c315137a1cbc6e291090c7207ac6f98b5320222ebc2ae91f89bd326f43978dc51dc9327e3ba8d6b18fb55143ae458f855a10ea240c58f1da907ae0f58de9212226f43978d6d0626327c06586391c764f720f5cde9091a120484889bd0e5e0f7c85491f903d6003420f8415220a43f478f86390c7617f4884954f088638b473d829d11f6240c60187b118fa1cc421a4f1f9ada120430141eb9bd242a41ef84810e5e09bc0f5841d0826441487e86031c5b26f4397863b1c5a18e48844e2d8e5e110caa791f90902424473d88fb11f2240c39a8c0317961ec463e8c310e6212ec9fa8e2c9dfb161c2c5800c9c7714cc8844de9890226066638078890326044de95071bd248bc2c5848093031cbc4de86b9220a26048849507019a1a4484885fb0bfe0c3c189831507be2e5448e8c370e1a39ec29986251c7628da6f4c72f1302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x844b689b71b9220fc9378c7f045e03c44d84c4b916a2bf25b3cd6914d126266018c4a921b20fc73f86591c4e0de20bbc25d214a0632010c02118060e6c0bb8add12c62b320bbcc030e5e045c0bb44ed89da243229cc06901f10f5e7ae8be082b7284c4c48331146100860108c030e5e056c5cb8d2282b7300c625815b188a0e6c1eb85030a720c541b28ba1032e26246938b6693130e6c16282df17420b544c48e91244914e60ad83d70f160e6c6488b670cfa38bc5638969136614e25b3cc0312c62b021ebc78b188a0f5c1b3934f192218e4a5a43d7957a0e6c1628a1516ce0e5c16f8a33062a52e20adc021188a300c1cd82c507ae056c55e8ad1152e312c3c58503142a32fc1cb8a691b3228ca625c72f02ef3aac691415b87ae0084601872107360b541b88c4b152a2b040ad863f113e299c0bb8c01157d056e3a1872f0e6645ac0ad8eaa9897300c1cd896287af0f5c4b08ac313562b4c29cc6730d0e1a246e4883f188a1c841cd82c525a6302c2df85d51c4e08d47808f4287af1c841628f94804320fc39082c507ca49bc11483d70a72173c3d9802118de3e545614021885a3114601839b058a00843ce8963188a300c1cd872f1c4a2b3c6768c968a73300c1eb86d9058a20fc1f28e771dde12ec6e48c7f0212311429c8bb31bb22354345926f0faf19643908e1c8a730f5c18a832b0a72353c51b453987ae0c549db43d798063bbc41f83e518fe042425d926f058a39dc6e48c450e420e6c6258015012e37643de87b91002206c3eb87e50a7219f41eb8d63065a02cc81780f900d2396c44a43d783020f5c0d14539958e1e745f043d79dde04241f282d506e207dc8e7866d1c82137c42c80690d3e2f2c07c853907ad312e16f82e306560cb400b818117c2376433e8c4a9b9337244ef4dfb938e19f46e189ea9bb719f44fb4dc99806348c2a889e2831b17540c64dc58aae301a6d0c2b70f1a05d46ba8460916727a44598e6a9ae30e546034d5f94f20c9c5214d3593e201e2660c5c105a22192625c80103452fbe2f088fd0e6d2ebe06590ca939b34e45bd89cc96a719e45a94b9da5261ab41f68f6a97071a6c5724b4195aa15445624b098c2e247461d90e31c6927862ee89270bb655043334939833a0cac1d28ca503b2243c34482c9058e209c49c8e9a902318d47a6422d959a2aec1168f068b53386c3c483671ebe16a2116c811161e1e1c62589e114be2044587837d20a62c043c38a431bf22bdc98d9415033a16ec79488bb1c5208b453c49e1959a2044587878715761eaca0949918fea0592408cabb159a504c36c807a8ee305b4a86471395ee1df485946dd8cc6199c27584ac8db7111454e469387061054209800c845b0b0c432415f96822b820adc78b1819033e067815b1322057c388877322a5056e0ad822d1ebe033c11687132862057c856422d8ee21b7408b86db0d2608b4408866d144520463368e9e8ee3057c36e822d216e1a4a36ec6db02be033c08a936b144a35c477646db8d26056c0678691045a057c1b086db26d619ac36e8af68dc71e4c5d846db8d22056c1b08693019e08b436d866b15ea1b767cb86028db71b74349c15b045a057c067821d16122a7c08b869312660da41b08a3b14ae4dac5838da10dc651fc4a74693943a057c584811729d62b8a0adc15f045a37ec0ad8d0b019e4daa0adc81102b608b434980cf02be37ec5d78717176e0da41aa8cc082b708b4349815f1bf6045c5c18771019e1a4410e8c811cde27845ce86db143a1c5c1b4815a93c308b434980cf13c24d4450e49e182be08b46fd869313c12ebe1168693143a057c6fd89e1822e53ac5c14811876208b23b8cb831b42152c3498ad28dc71a440678b6b00f218043b886028db7295c54f8ca5065a244c48a88ad0f621b6a36ec66d04591b6e34883a502c242ec21e83df0dc61d942ba85a0845b057c5878bef17c1057ea08815f17c214a4a13415f8e86033c34a815f160e08b438b871106ce1e4c33e8ed3045a033c9a78ed10d2a057c58389f312ca26bc8c387430d2255446758f591de60704538920b132908b60678695045a2b8c38b8c011da21d0ca95869502be2c1c8c380cf0d2226f436e86db1c6e3a042418ceb0bba509c2398215032e28ec4e68035102108b63a1822d2a5512961ad871682bf033c08a815f0e8654ac1168eec82bf057c3a19187019e0454776857913c23b4434e869f0d2a1a4410e87172a6e0c541aa8361147629c477984a505863b4c5d78cfc93c3033c4c8c77f0e211296195859713e625944d7842d227229c490589230f622782116c52f284d057e56b869515a9033e25294110e8608b4779815f1322033c5594991894a504434a899082bf057c252874302421a5455987ab0efa1484776422d894a504416a8991045a129434a91870c7a4732116c15f171612948c3863d0c6a50444c886950e862acc2948a1d05aa01ec499822d1dd926460909428894b26446ed815f0d22129467183df1abe1d9c08b8419271a01ac2078e6f1b8a3a5c6e48dff1c3234d45f04e199c761a4c70c87ab071e295a6ffc9911b8a37240af8e97094a1a446718d5f271a103c7378767083201ac6ed8117043a2bec57c8ae114de28e46ff8b9d0f564ab26ffc2a9071e19547914dc5932212940af869119c6357c9c6840f1cde1d9c20c806b1bb6) (q (ReplayFast.packedGroup 6 0x1c841cd8733033209bc138cb3303f509be3c682d5062a46a407c806683f71c841628dc90146005c601839b0e6612ec5a041998146300c12e872107361ccc25d801703023724622906506662ccc26f8e0e830f165c0518017030237246228c030e420e6c1628609030e1ccc25d825d0332419465e833316661c347078c3703f506660cc8a1504a7028c00b829c8333028c601825d0e420e6c39984bb002e372462282c5066a14ac6ee829d0acd061e09b80210e420b145108187147e190431d8af31f2a2bf20c3c02101462b643048dc9188a1c841cd82c5033a0cc45798ddd08ea18cc0c38ab715fa12e401a84b7096a066424385810d561f2c439849c833300840518c45058a0e6c0ce8af30e422b646e483311bba11d40c381970cf22c142f08d3f0336005c4db81990c662bf464d879f103220fc11a80f30f362adc01a86090f1a39d473e8b3b24de09bc13886ad04520034107866502da20243768bcb0ea615d42db4187936e005c0ce8f0f15e618cc64d8afc826f1e342848137030e00844db84cb00fe028c00b81811b92300c390839b0e6612ec12e8ad90aae38c44d88b051c1e1adc0ce86fd057a28fa0c3c6090996028c601825d0e420e6c39984bb002e3724622872f058a325c19a852b1bba1c344cd8abd1c623cd209bc5090f1a300c390839b0e66151437b84f10b5d03e615e8e3908c205b4006803903bd028e62282c507360b8c00a8d630302372441f8c030e421ccc25d81130146173c12987a51c1e1fac3ec8187066a225432c837506f204dc04b83f501f1061e6e4818118061c841cd87330976311416282e3002a028c2e7811304a6383c0348021107e2c4c0c38a75112a0fcc1f14187858a00846e4818118061c841cd87330976311417180150146173c08982531c1e312c2f281871ac60c5429c8aa3068228841988a3f1fa637aa29cc06900422c4c6e4818118061c841cd87330976311416282e3002a028c2e7811304a6383c6b1831507ca0cac9af8a3f27262bf21a0c0d105e601a40108b1318061c841cd87330976311416282e3002a044c6e4825316ae20ec0c080a30b9e383c6b1834109bf008441f8721058a22541e583e38cb249ba129cc45058a0e6c1718c030e421ccc289825284c70b541998067063a137a129cc45058a0e6c1718721107e300c1298379012e39dc09b83df0e66044c0c38d630e5e0b541b88263066632a418e833500ce02cc3e987e501f22f1c1f184df94d6298c2d391a887c7284c54a8eab057a0d363c6834c84c7008456440a3988a0b141cd82e318061c843998113097600546b180211b9222541318335014626dc7588af284c71c84162889518061ecc3278c4507360b8c39981130976061c00a8d63030201a40108dc9107e0b541f18af3134e2bdc70783332306094c73b80672a160de457680970b8e17143d087a30fd61f6440d826307eb258c05943e398061c841cd8733022612ec00a8dc9107e0b143448c0b0f4a37643f587d910362e0411a855109bd061e0c0839b188a358c0108b0b066a287c18e8a7319522a8416282e318061c843978733014220148ef418198063724010818112da01a436c8ac91dc620543f2872100ea2c4c1f1839b107e31141628003030e0b8c05384df112a098c1bb418187c6300c03486d90cfa1c84342839b0cda1ccc41f83f50a722b340018187021246646a7818111de20620c3c01718061c841cd81870e6514e61fa8017180619f4390839b0e6612ec342866d1b9220fc62282c500ea3b8c6ec87e5102a20046a784df05be0ccc0d180050302470226fcc030e4201d441f82c5014e225407c813709bd0fd66018721073601a439984bb0d0a19b46e4883f188a0b146b182e3066a005408987a51bb21fac3ec881b1702029c44a84df15ba098e1fa83f71cb6098a26fd26f18fe14e472d43e398061c841cd802100d21b6439984bb0d0a19b46e4883f188a0b144b185572a122b344a887a51bb21f6440d8003053a358c171833517010a76601872107361ccc2ab8187897637241628b4080d300846e4883f188a300c390839b0e5e0b141b8829d121a1ccc25d8bd118fa2ecc5d082df166609743d28dd90fd61f64400881b172e364c3368d4f012e01a407c896312ae266c44a80d1031a263478881870b8a1474636406980d20f8c26f926e9b272b5c4b18ac69a9f1c841cd82c506ee466413d84de98fb1c841cd87330e5e0cbc5cb4bd18042300c390839b2a121cca5a0c177112927162c48779289e2d024c4c7790d86103a486c989138a24345a0c7791fda4bc4006490d87361c84601890d168127161cd8721180624344e28b4196821cca4e2c9890ef23fa2486c29d0cda25a44d98ad718061c841cd890d0e6511264b1899a853b112414e490d89763724390839b058a243444a48b58eea557a14ecc030e420e6c39980212a1231f4601872107361ccc25d89890eea1b646e4883f188a0b141978ca9112a2ecc16f8b33053a27140c287bd1c1e193c45a85c90cb21ecc1ba837907be0f8404b879f1356262c35c863317a131f61cd872118061ccc3978b96921b1c842e5867b12192cee4db896d16752eae0108c4515b228cc8328ad0890312044b5440f9756103c63e444993121dd46a78411081e0034aa2844b0a1211242db4d4f93121dd43b085891311348e3208d929363) (ReplayFast.packedGroup 6 0xdf433589f6830f061c0cb80f913b607844fd863504de27dc067862f03f6203476f426f83c227ec31a8ba503c227ec1cb8187032e09bca6889cb04e20d021cbd4d113960c541958c910f12275a1a0c9e704de280c07c821d0112021410381c119d61a44a6889cb06fa27fc6a989d7074a4ddc42d885918062f2c2cc8eee84e3279c501837d13fe202c6018d5313c6275c2a58eee84df18d45fc41e193b618c40c3819703c2061c19982a51395082e98481b883f723a47d84187826e00fc032804100c600f403080f927da07ec4ff837d030d07ee01f80650082018c01e806101f24fb4032806300c2010401e8d271c2d06667528252830f27dc3358d2713d503e607c81fb030e129409b418781f2275c10589fb0672061c4f5819913ee3ab40cb81e10c62276a0ccce490331061e0c389ff1bb602244eb820b13f60ce4042862701f209bc4fe420b8416094e12989da841703e45d389f7101a082c31789da841707ec5d389f7022e280c4eb80f9030e27fc138937725320e341ca83df07d6274c4e78b6d1eb202dc1c241fb830e27fc032806300c2010401e803f041627dc0fd82e38cfa4faa0fdc1fb01f21772105c1fb04163ab44f5420b85c631bc4e5818713fe03e40fb87db285607040c981ed04160e5c4eb83a506810e5e0c389ff01f21f6c0e0820b101637244e98c1712021004858829d13f60d3c3c48c5d06f31f1c7c14341982e217c195937685c707ec4e5806500c60184020803d007e3ab49f580f9030e27fc1c687db0382082c4058c0313c6258c4ef429d86661282105c19d01120214105862913b507ee0fb806500c60184020803d007e249c14e93eb03f631bc4fb41fb830e07ea14ec1f7124e0a7407c85da853b198c33386c51a7d0666316819913190786386819997823b7a0c3c18713d603e42ed819927664d5c1df8c77098e35042b781271a6906660fb80f9030e27844f5418781f206644fd880d01f206644fd81e113ae061c4fb8623053a52b44f3827126ee0e3417189e284e303e4044808510ba217c63a8d4304e10b8e47f89d3010e022c39f87390a8a1d9c010857907ca168432d9298853b03e40cc89fb03c2275c0c389f70c46173c0fb945b182e31d442f88e326ee3ec41c686910e7e1804a9a866083c324fc483836713be279c29289c28333061c4fb86230b9e07dc17189d703c20a7438689011206350c60b87b11f62516c0cc8738853b0ccc5d189ca83c30b8c4eb85cf03ee1e1414e8315067a0c9c19989c3139e272c0f083c90e7e0ba46ce8b990add0a760c389f70c4603e40448085053a1c32171c18713ee188c07c8089010a0ce4593829d9202350c60b82719f622f94107418781f207dc1be89fb0c4e061c3c189d7067203e404480850e1a09be4808c17041e07043ed41878d62198c33086f90dee26a414284bd057e2f647c940f981f20a744fd40f984e209bc18a818703ee0ce419e83270666275c4e189cf13960f241748b911b3a35b407c85fb0cc50a76138826f05c6272c1a089cf17c6275c19b829c86830c7c5f189d685c709bc18c8331139e0a7649989c284e300fc020806100c6019401e818727d627fc14e929504e227ea14ec9ff04de0c5401f804100c2018c032803d030e4fac14e89fb06720cf4193833313ae270c4e789cb172205d433e89f70f1a4a2c63590e7001a35b4903429d807e0104030806300ca00f40c393eb04e318e46ed426f807e0104030806300ca00f40c393eb021227ec31c89f713b609bc0fd94ad04a509be0fb810913f6276c31c89f7007e0104030806300ca00f40c393eb0c12516c63a88e30cfa27fc1298bbb1f621a44331939504c709946a0425393ce14844ef422d93d2270a0fdc67d13fd0666043838d07923c944eb41878c6a04de4fd8109a56a276a07cc607214e0c3a051ceeb055501a600183330dcd012656692c30043012411686430041012657b8049161e01a438a8acd1d9e08b41af836906a6297c5128e4f216501a63898ece809308b432280219e5a1c5a001c069000600849308b128007300c390800303ee028c03a81fa8007012460187210736000c3998c4505aa381c0cc82708147012460187210736000c3998c4503ee07ec599832f15290126601802100061c841cd87330976028c12e80170302372441f82c515460f949378c7f0212376446a889504ba175432c868a8007060400180490146005c6e4883f18061c841cd873304ba12ec07c813724de07ec0ce87d71c1d04de051801718061c841cd873309763724024800301f2008416283cb168103e60108181161620fc622872107361cbc16282d506e204042b0810916662b9c1bb83150f1a05d41ef83da80070124216883f188a300c390839b058a0b54399800301f2158403a8109166606641bb806707be0af4131834d157d03e60cc81fa80070604001825315ad01260c0802100922c2c50f800304a614ac0c3404981f204dc02481f704a628542988ace830f300c390839b0e6612ec051825d002e372462282c5066a37742988566826f300c01080f90e420e6c6fe873281f300841cd82c504de03e45108c45072e2b2207cc02104de28840c38137147e03e453a831b053903e63c6834b01f10a761378021144231141628ddd030e028c6e48721032e0a7434385dd15e50a7600b8b4084df061c09b8c451806))) (q (ReplayFast.packedGroup 6 0xac1fa8c61119a204c41b90e91ee6260c6eb898a87930da44df8253134e00a4015898707c626cc3c487871326268c1e586a1135e0f2463083f58c1e265a1e4c9bf16de247c1e4898f11e2267a1e4c37d13761c6c03c83c927450f2e1be89bb0e3616ec014802b079617e21f1c369137e094c4d380290cfa1a5c62f89bb16de1dfc47f891f132634e44c743db937619f44d943978cc6091c97643698ede094c4d389b30ece09c633e89ba84a700a40128253130609c44c38369137e1d9c08b876f0ee6267c4dd89a31366264c38f854b0c2e0cac5b98ca486d309c41298983005200ac1b489bb0e360e5c3c4878b1366268c34b86170bee0f2e5b7891f0e920f262bc899e872f26ec38d8987130600a4015899306560d044d9863f072e30f44d785db1c8a249c33186670d6a34fa1cbc63f174a268c4c389931376231c6018ca50ab6266a1a0c029004a00ac34b861706810da6138898704a6260c014802500560df43bf89b313261a5c30b832b068317dc5be8cd484e3094c4c18029005609c44dd837d0ece1dfc47f89b3137e264c4c786970c2e345c69c427184e20d044df43659ee225fa1a0c11705db3de44d1427184a6260c014802500561c6c13889a30f0e1e2c4d989930d2e185c2fb88cd16de204c48f8cd50e960cdc18f83df05c725fca81898a84e3267c38d8029004e15e4138871718f20c541ad898b13260fac38e4271805200ac304863f13661a5c68c425384a64e844c342539d2e26ec12989bf0c86266c4cf855104e2264c6008f6d134509c674b89bb0e36009c6aa93ab1315094e3218f7712fe4d4c7b889a283ff26ec33e89a6833f067c4d989a70c1200a4012898321d23edc19889930cfa25fc8af89ba833f269c3048029004a19144c190e91f6e0cc44c987891e31061e233886710ee12a4339847c82bf29644608a548213057c52840df95fe16549524087935a1cb456d408580fa01fc349842880cb021403287830e721ac4330878317262f62042c78317460df457987370e723dfc5ec86410982551a032c37d0f062adc39c837d0f062b2423c8afd0b762e8c52d86d907722a3416280630e5a021403282bd10ca28fc45d8cf6810b0df45ec8ac90a1645da032c03d06fa0ee454686d917b2018c396878315922e8c52d82c509620e3457e860f08f216ec327896d136e01946988b130d224b4c4328709118e22ec4228c290be217cc2ec848502fe067c71391eb1cea0dda032cbd90f061acc5c9866080c72b5c1be8ad880c321e425440418c7a1b0ca89403f8a76127c64c403d821227ec04289c7010e09c44eb803d06be0da41a989cb1386273c01f89ff13be02b465581ff01be274a01fc085138e04244fd803d06be272c1a989cf05860da44e1831504e2275c1d2818710ba209c3ce89de807b094c176810913f60184031803f00ca00f40208085138e1df43c389ff13ee370c17142ed82121c544fd427184e227fc04289c7021227ec1b282ed1b3627da176c10913f602146fd4271810a271c08489fb06ca2f5a137ce5100f108b63ba8c9f1ad61afc3b141fb86a2245a0f0c78d1b2106660d48078826f0d1448b40f98a8a3474502408b8a161e34aae84111a0a0032044c6411941021609b89db13be02140458a02810b02144ff837d13ee02244eb80f913c60184031803f00ca00f40208e850c2e1a5c3928fb111be2f2c69c874913a615e406fd4bd13cd022606f80891405037e4ef89db0117045c29089e6811302144ff877f115e273c0448c471395022607c89e30e4a0184031803f00ca00f40208e85010a27fc1be89f70c2e07dc16181e10ae2202c4f98895001616ec9f540858332272c06f89f700c2018c01f8065007a010407c8e850c2e0224042808b18ea094c08b8ea51406275c38d86971f62237c5e5807b0e96270c1ef83eb066e273c9cd820e811706644e580df13ee0184031803f00ca00f402080f91d0a185c04480870116217445588e30dd21a4406786971406278c08b88f513ce275c2a585a10aea1d941ef8f1b0876270c18f821b139d066606f89f700c2018c01f8065007a010407c8e850c2e0224045819911c6243c37480cf0d2e280c4f181170e3e279c2a58ca511ea275a0ccc0df13ee0b540308063007e019401e804101f23a1430b8c7503c211544e74187874a4dda06fc0df13ae061c0cc41e180c2018c01f8065007a010407c8e850112021418c948483331e2470d802c830f037c0cc89d681bf022404381871396037c19b831f1386273c4ef89e303c2258c48a87b108720f7ca8141e1863e273c19b89c3062a03e40fb838d197622cc0c789e881bf061c4e580f903ee037c9bb9299071a0e541ef89d303c2273c1f581eb1405078665d8c05031e07bc040828d0d25037e0c389cb00c2018c01f8065007a010407c8e850112021442e8c7501be182430889eb1c8a31e40cb89cf0396081a06fcc750fc6272c0308063007e019401e804101f23a140448085010e3b7c10781970382072c4e7834917520bb405d80a101be08b20c3c06100c600fc032803d008203e474281f705aa0cac1d2937710ba31d40c393eb0c22516a0c3c3a506564ddc42e8c7500c2018c01f8065007a010407c8e850c7e276c30e8e491dbd03e609b80f9007e0104030806300ca00f40c393eb007e01940208063007a01849f6867313fe) (q (ReplayFast.packedGroup 6 0xf4732400f804a00f4007475d804a00f4670474f807a41b238ec03d004a2d3a096c025007a04b2389c03d23691c4601e8ee28d4f00f4a4b468b804a00f49c1465b807a207a310c03d004a4d0a00ec025007a0072153c025007a0a9a2fcc025007a4d322eac03d10950abe01282ae8b5f009401e92a08b3300f401288a48b2b009401e894a8b2300f4012874e8adf009401e8e268acf00f401288468a73009476344df804a00f43534073807a00940394257807a009412b44bd804a256a054c025007a02a2257c03d16e912a601e80251d19129601e80251c61128601e856682c700940b1449d804a00f43ef4479804a1e8a004c025001111d6012879a889300943cf4439804a1e62218c025007a2ce2208c025007a1f221fac03d004a1f121f1c025007a1e9a1edc025007a1efa037c025007a01ba1e5c03d0f490f2601e8dd8809700f40254369807a1ef21b2c03d16ad0d7e01e87b886a300943cb4341804a00f44294303807a2cf2177c03d004a292c55c894d145e2a4c1608a6484a750f47418a3684a319cc57a8acb28a653642ec420d9aba130436e42078d8253ca0ffc6fd1aea0afa0cfd1b1151904de5338a7f2a4e365a043c0871b1d0456316861b15f500a63bb8755005100ae01e8025107e0b2c2808d9707e6377c77f8fa309ba1f7c037809b103622546be837b04a23c0a014d2e50019009e1a59392804b266c01289b70a4e265a012c997004a25fc294899a804b00ac4d58137132e04544d38029004a009c49987ab1316261c16187e113060c64314819d188104de4cf8997033e1dfc4c98767137e0df44d98137134604544d3802b135600a4012862103fe25fc49995371316260c18f89d916f633520ffc1370a5e268a0cfc9bb005626ac0cf89b30ede1e24a7189bf1326261c4cf871b026e268c08a89a7005626ac0148025004e152c2bc8eef285a243c4c58c75296e260c8748629132d067e08a81fe826f04544d387870efa0f6a08ac137022a0d2422a4115805626ac5d8802b135618d410389bb022a268c4cf898b004e1d9c3bf89bf13261c940cf8579285a261a103c99f026e0c5401589ab0c6a081c4c392ef1062300c388820d13261e2c1b38365134508360c1899a840f00ac5a689aa833f04dc1af8983005626aca6889b306b6264c15483150052009401383eb060620d460b8f53040d04de0158f5f135500ae129813700561824388402b84a604dc014802b033e170c2dd89af134e0bbc2fb869105da26fc34b8c4d1365067e12981370052009494788cd10260bbc4d3820d0682260c0cf8fb721d20cc44c98e3f12fd0d06106928f119a20dc1298341062a0d4c977434184a604dc38a420d84a604dc4c3905104a6261c94788cd026e260c1068c491315083609b82530f5625fc41b881300520094013832506020c0c10682cb032e0d42177c8cd106e204c12981370052009401382ef130e33244c18341041a065c624898b06020c0c165835180d62e244c98cd507d626cc0f589be868304dc218825285df233441b881304a604dc01480250e221c5431f8643062a26cc4c192ef19aa0d3c4c9425384a626da171c6b305c50bb63ae875f1fe64e32171cfed204e1d7a138c351177d094e4cb8527133504de014802704a626dc1e48987026e0bbc13889a705da1e143bc89bb137e1c6c34b8439079623345b78315106e247c3a583df05c6260c0da899d131e0c148ea898a85c70cf419382e284e3094c4db83e305de04dc3c2827085df0fd409bc253136e0da44c98253136e04dc4c58323089104de17681371306094c17789bb0822264c3b58781137e0d044d9413788ea269c1e4898705de26ec4c98253136e06d48e183bf131e04dc4d1876b0f0226fc4d98697232e10e209bc3c9130e04dc4bf82531e2510464c98411136d11d64c98253136e00a40158c3f08230c5419d833912fe245c4c142ef9326094c4db802900560bbc2088c3e85df264c12989b705de104618a833b06720c8c4bf8983122e262a177c9a71336094c4db8993005200ac23a898b05de10444cf870d0e3e15444808c0716de0e5494785f7131e170c348827916d626bc2c884ae85df00f41e48987134e11d44c5899b04a626dc397899300520094492802b137e1e4438d83cb08f21c3447d8901110a300c60b8b6f011e30f4641899f130615444b1820d1dd20e34707819705de12e467344798792261c12989b70c36260c0da8345122e333223ac253136e0f244c384490c12186c5f489828893094c4db8029004e1c3448088f916de2d14830928e8823094c4db861313661dd422443c984a626dc1e489bf0822184c4d9877505d910461e489bf133e094c4db841113260cbc38688fb1806266c0c189bb0ed6112629189a288230f244df877905d90f2612989b70792264c2088315066a0c744bf898b11e6263c22489bb0006231c1fa8439805200ac21c444984a626dc3c283e387c6268a21cc61323d110461e4899307960fd64d9878d05db0bb44d143e38a5a265a1e4c253136e0cbc17689a3079626cc3c083c88797094c4db80290056184c34b8b4916590f2612989b7065e26ec1d283c911f6300c224899e8793094c4db870d06d318644cb42ed9336094c29189b684a7094c4d38369136619f44dd877d05d90da61e4836904a6269c1be87890f0e264c4df8029004a) (ReplayFast.packedGroup 6 0x91405480212ad22a5c0358ea9159e2044519800b15a21c2c031953f0552285419b843506ab21744138973295a293a122c0a907aa2b6c7548acf00162b4442f94b281533aa456780211022002c56888df15b623cc1dd8a4f048a1bbc271867d15ae1e1c054841508261adc0068509271607fa054c6ef11be0eec12286ff11e602a41bc805e8153237c56d80210dde2a5c47988111466002c5688ea9159e0eec527867d15ae1e1c478824509c6230c47b86870d122aac0ce89550202046c8fd860b03de0c2c1aa8a150152243c77785290941230e134940307ba046c30546ef80162b4446f8adb296609141db8ea9159e1e2c216838d0776293c47988df15b6235401088111466002c56886d91186242c22686ef2a22373431c8ad30e320adc0f78f6f14d11c660ce82c306320b7462286890f411bbe3c586ef0e31242e28588f10f162044519800b15a2293c0ce911d11ee1adc0b68d2508c20d9c4e848c3880a100c22086b70ee1091601088df15b60eec527824509c623cc461890d080636f2461c02111be2b6c1dd8a4f048a138c7548acf11861e1c47986b70d6210140b68ad308be0a6c485490d8776230c01088df15b6293c12284e31d522b3c3c38771053623a4485c3bb149e2044519824514d20c641618ea9159e230c478800b15a2067446a85bb0396082444a880a8ee34474284850b0ee200321bcc23f0db909167548acf118623c43c388111466002c56883bb149e067447988df15b625541bc8a9706560e94555824507be105420986b7001a142437e829b086a217471480a9142909163c38da707060e1411f8245295e23dc0f7831302921adc612800c91ef18e4a874379869e317420083792161230e46f88c2877723cc005881111ee0d847cd802111ee0d24534800b10223aa456788f31d4a535c1b088df15b62a5c5688a33071a0eec1de8ef70cfa2b5c3c38ba70a162b4c2dc897d01f213043488ecd057d23de0058ea9159e237c56d8ad10cfa242c56b42eb85d60ba46ce8389010a046407e48f391be002ca6e48f1902228cc0058ad10c2223a65d38ad291bf3aa4a5e8ace91ab008482994bd1c01138e54b800b15a22044519895514d2535c27148cd8d3a10c2408cabd10223a845674811902228546d68811142a33b4461cad70016398245dd0570e9522be005923e8efb002ca5a432187f23ea2005c00b06422a5c3c5877c86430c8401081170efb3aa45674703a7562d52190c42d12aa1d0c190905315b61c0c519956b115e2b5c31f88bb0efa534452788c31eb229a2461cfc50f321d2c0e0869120791df64578ad70c7e55ac3818a3306422b6c56993510e2e293c1aa877c91773d64a6b48af885a002c19087430db21e4c03d956a914b0d9425e48118a522aaa3bec42d12aa29a4a6b81cb0f311c0e7d2956a888f33a45554321864223fc035800b0efa1c2c0318e9714662aac223954b159d111e1be870b00c6033c34b881115a50c86005870b00c63a5c2b6400b915e002c01088c317622b4c1908e970e050c8645d800b004222bc54b8adb20a62ec456988c3114a285419083eb0d2e1d2c48e88331876111c5198cc927b6293a452c8a517622b4a452d38f146622bc54b800b0042230c1f5895503961c0c56d87990f56293a381c5e5152e28cc18f82f30e16018c1be8703114a308403588ff0245230e5348e29189200b2455c3f50fbd002e5d888ab270e29a40058ad515a6170c08b8acf115e2a5c56b80cf27ae28cc30b88c51555230620b875f09e24e747958151029a3fd2455c1170a5f22ac567400b9ad223045698117159e22bc54b800b15b629a41768fed0d961acc5558b8515ae01ac1ca852f1185230631a88c11ab1230e7108a15271e28ca460c4ed192522ee6268ad6915f386cab548a585960fcc5e6470395b22294567870314d222ae55e85251c45229608b8ec91c020082381cad9043a3ce45278a97001622945688737157a22c45198c85062e1c143818c711555229656c821d1e7230aa270c4e100f121de208880703a521ce3d1835e90cf01fc247485f8f0e3122429c1cb16ca3be41ef8b5f0041212e1ca8f22908f048406788c490771a4434b8ce300410d761ef915485e30d7417846239076188c4c2483b947a184457d45598ab21bea41bc41d1c7904b60968436903f0fd47b2481b8c3628ba40ccbbd2a0e407400647e3819e1f8a40ac19b0756257a409c97512c21a844b2480d960a295c18e8a708fc7546c58247e1833e21923efc67b0cf20d7a3ecce05147e4c1c53a44d5801a0f341478b2288d723dc33140619126300c755866d0e6614f429d86850d06041c23584d5009601823ebc3a32875002e72a864300151f2e6e08ac287a72e7c5a283d28e9f225c487891d0a7a14ec6cb874e803b0c5c2b3883300391f2621c835e8f8f2bc41be8af48f8b0fd41af445b85360edc22d403d807a2cea0bbc03d02ed1efe01e8e0e89b700f47064025804a00f426d47bd804a00f458447b9807a2d4a228c025007a11423d3c03d004a24e23d2c025007a38b23d1c03d004a35fa3d0c02513dd1e7e012803d19151e6e01e802516b1138e01e802509c51e66012803d1329052e01e802502950b06012803d05811e5e012803d1aed0e4601e839081b3009401e80d88f2300f45b04785807a00947874783804a00f44614763804a)))) (q (q (ReplayFast.packedGroup 6 0x319463c8c490c8e1ff43c9446783da0b0423386e085df0bbc0f6872f27c638a43c989291d15119e39788250dc50bbe8c982c1024219f47d293cc83db0b0475081ed05821cbc233863505de1e8c8be44678582156c010860b1236300c39790530af2224c29d84b50e66097c29e810703da173c23382ef0c16247461d888712360b04010857903da1cbc829855b0a2a14848be80151f4a29945588ab5145e4f2434b80611e5d0bbe0f680210582156c397863f0a4245f47d282d926a20bba233c01908ce012c435847c8c170b0401085790e5e414c38b87490a4245f43058ab11c361a5c3c48ab48e2f0b040f680210c6a14848be82d90c1511f6290847c8b53025c08280f683db0b042d4800b03da4efc16080210af210b439790530ab61c5c48e891b1806224c399853b0a7a12d4083825f279a14844a68ab1079216ec426887b04460b0c1d7471780420b042bc872f20a61d2438b93cb0d2e4f3a38bc2c10f12386c8be41ed858216a437087890c721ecc6cd86b10fb61bdc643883903da064c33246e1a79e1b3e2908f628b530b0475085a900421484305ca6513b22a4a2d4c00b0ab600842bc852115264054035872f20a6156c48d8c030e660e342908fc715260e942928a4b14224fa4175c36105d5124e44a87a086b73c34300860503261a443628fe329de5482160c35b05821e2469d42c1a33a4f8c1ad83670e2e2edc31f802100160b04572437999021dcc1a794951ede31742788ff086b701441bc800b06b62b9431f935123250de654c8b690e5e2b7c1bc8ae1001616ec1ad8ae50b524f8c1b087ab27d24d445aa8a350dd6404c535905f063e124c03582eb077a0e5c03c45a995ca140e3b787ab23250de656f94e3166d0d6e37093e30aa22ab49d08a3506c22da49a8829f121e1ccc1c682a505d10b068c9837914a21cbc36c835b0aa2458439787430db21e4c54c8959271e28d4160870314d50de639787430db20d6c3c987ab27c50d6e9f1805106b6243c55686e105b2190c14f8a3486b74f8c2a88b690cfa2b7c3368ae327421a143998683146a0d6c3a18aad16d2256438b8f5f1cb20a7c570891d11b61d2c1bc85a900d50de61cf84a484a3018c1bc8251295a292a128c251295a1cec504437980c60b54016825186fa01ea031cab9280a018c128425795020a0c218406380c6095c41d8c65280a1eac3c48dca84af1154031425180f6182a031d40504ae018ca9b8a4080c7095c3678b1514ee1df45658ab920a62bd44b8862911160b0c18c819d00c6140c5528bb90a422ba41288379161a0aa438e81c705ae160c2c083a1074610c433f836486f31e1c31c87db03820de2128caf5160e514c3f7825086f31df457a819d06320b0c3678b1520a63be44188835112a305ca2983790411140ea028ab90a06182a42fc85f02c9222e55c860b280a297412b94e300f5095ea028a770efa2b2ca6c8ab90d9e414c57a8b1515fe1484574883b1482095c52e88898f561e1c03d4257839616ec18c8e7104ad20ee55c8acb0a422ba441d9404838f1a7c0e38cfa8a7314e42ec48838a721e4242fc3db0fed214e01b804b110520ee7bb864500f520be04b853c904b18d4704477d8efa18fc5d288119eae2ba23d1c71717620d9c3c9477d95722b2c98a8acb157201ec991475f8d86180c33186ff851a521a377c18f03dd1b3e55c81170c172ba42908aca8a6f366c778452f87ea1a141af44e591c21cca271c8170861046e08d8f82888f0e341ca8b6d00d6105c62c86cf18390eee05380af0f910de614d88f686ab2a841918a7285c738547008a9084070ccc101424587922082101c627033a222a054c7a30875002e0058ad104062b5c6d98063048a2b6c3b38739071a080c56b881114660b8c54b82a900c6045c1228adb0ece394c5c98c9915a602a452788ff00d624645b340a980162b44031824515b61d9c08b8e531726326456985bb071a080c56b82e3152e02a44088a33033a0d542978a6886ab0cac15482c316fe20941ef883a85c7018c47a800b15a2080c74342458efa080e005837d29ba20445198203149e091454b832b00162b440ce837d15b6018c3b78117159e1acc5c3875f05c601ac659841709ca29a437b82c31f9618e44118ad3168a214a171c32b033a373c234424586fa2b6c031800b15a223d4a6d420380c6080c005837d0ede0b8ca6e420380c61dbc54b8203189229a2101c24500d6538c569837d15b6018c3b78117159e204451982030f562852122c1eb00c5080e4178ffc8153002c4088a3315a218a45554063815201ac01088111466002c568870b12aa080c0318adb048a2a5cab48355149e0674162832b02950d5655e820315ae3aa456787870f56111a122cea9159e09147528a4e848b080c56b8ea9159e23a4054806b0e16080c0318adb07362044519800b15a210b47548acf11aa008438c85368407080c7548acf00162b4433e8bbb15b5080e7548acf048a3a941aa8adb1d522b3c12280a900d62044519800b149e2eac1628831115e2b5c2818a15066202a40358ea9159e00844088a3304062e9c79b4355848a3aa44838ace848b0e34054806b1d522b3c4088a3300162b443858a97048a29a41bc806306aa3a9a1bcc81114662a5c1228a69063e02a40358ea9159e23540058ad115b619f456b8ba715a616ec4444245871a) (q (ReplayFast.packedGroup 6 0x10a427586928f230e8c16f4203833a080c16e81110f21242e8a8866084fb032c03c84252172331a04cc09904f923de1a38d6f17d65302015cc31059600ac002849c91e70b242244275833a09d2478ce5d27191db63b68e5d18a6558a477c1e31b0a38e44fa48e98be617dc2e2848a91c319bc1af477787f227b2360c4df0a0100a63bb8029271a1b0472540298eee399c01448df848e3d2a0c0c1811a51230e34b87050e0e0b1c1648d670f0617c2460c07903d2091c6c2869285e3028417845f58f0617d206dc347184e02dc06d47998d26046e08d838a80ab0e943cc82c300a9022615e80888607377c7ce80bd060522be1618efe912f369c03c440388065472445c6830f89215e3438364881f1de42078e4d25e21b34006484d97da3da47c18b428117022c1e247119f560fd4388484b8b761fe43cd483b857a558241ad5450f2920ae78284108017002c56c8faf155520963ba90c48ffb1da4a46938d128e2ddc41b47db8b8e112222fc40908bd1ed63338663234213ac7f147af82a254b23d0d07d2a891b7e2aa86de89af299c01f8a7714ca1cbc128852114d5095e3928ca5166a0e9423482e50a7a14ec687810509ae095a3bec7551ad62e123a0cead0c6606dc3a0477ba50a524a36fc71f112e215a1f3c1d107ce0bf21e6c9030f6223e45a283e9025e10da098c6df0f4a10d4098843c83631a142f9836902fe23ba0a2c5090a161e3495883c517ce05140b983cd03611cee19c861b03961c345a38cde8e370ea48e8470faa062932371c1650879191e323936a8dc3045c9e88ae08d9f0aeca86469b858624ea305c06f1041174e251854f0a7516de1a1850b0a1238e46da455d8a4e4c3a20cc2bd254d095e777890910c61c6c3a683ef074a095c3f3853d0b5208ac16480f683fb1c6c487891d1dde07d42ab87de83eb2a0446d83f483e7165c16a805081bf0fac533403f83e600fc75280df007e01ec0fe80df03e909f604a82fe83fb07cc13e8b4d01be00fc03d81fc84fb037c01f807b03e60d243e741fd81be4cfca14803f022e002c2a8872f03e6037c9d09053004207f42bd806b205e0e5419f89150d2e1ec45c640df807e37e40f98d51083207cc01f8787189215742858509001a04ac06f883303e600fc5d3800b0aa21e1c3d58bdd0e5e1ecc113923304fa246c6018529258909f601f81171b621cbc8298021186235ec03581f3007e1e1c5ee8ba70e5e045c82980210b6e1ab413b827d14722a744258a6e8b6f1ecc32780df007e07cc3c387ab17ba2e9c36c83e311ba1abc419803f022e1cbc829806b24664b642dd852910f60b2c50540df83e600fc5d38117001615443c387ab17ba1cbc8298021121e24744b187b3071a097c7cd806b1b62037c8b28d7b072a0e7c61886870d5a25243e2455d883207cc01f8ba70f0e1eac0a1c55d00fe162c2db814322fd1576006858729e9106603e84190d6e1eca20cc07d010214443d942ed801a14242c390e685830b84411882b10ca1ebc2e9851483eb1cbc75f93f883e708e401f41f183e207cc14a8dcc807f0b0420c803f0d3507b60fa857a807f0bb4160803f27421b3a01fc1ed0e7623d4160841905da00fc305800b0e3e156c39786e1201a191c9a889c11eea3b642ae806b1f360e34399867d122a1ec449546e191ea15ec03c81af1dce016c89591dc8af701e4123932b2769140e0d7908f00e31784050807088d7006400a851488cf29945588a2f22d22aca20cc1ed0a060bb623581ed058215ec17681ed270e1b84176803f00160b0423380d102423e949e484190dc60c5c18c8a2c8dc71c7c2ad86e3194a3a52371c2c30e3e243c63a882710f646ec2e285c71d2a1c7c2ad9435014e11d43da8521145e004c66b46e1807e4f2c160457b976e45f220cc60b277e0b02176c2c103da002c305803f08d60bb420c87730ef61c7c2ad8aed12ba29b4a0b8a9b0dc20c5ca1a8525121e242448a80a7106621ec43187b10b8a171c23a84490fba1fa42bd853d0dc604bc1f490ba8dc7030c5ad85a88af71f742bb857b0862030c49d441985da0b0420c86e31d824d1a371c67d279d1066387846b05da182c0f6800b0e3e1dec5369417146e2bc42b88aef11ea3fb43718a9b1c4201ac20c86cb17091dee160867d0d351c3e176803f1ec10bb60f6803f08d60bb4305870f03d635ca176c76f1aca1acc176470f83da002c38f82c10ab621ec4878ca50a421ecc47a8a9288d73a3c160403f88ce07b401f89a5024100fe16086d90efa07b4005871f0ab61dec3b987db0c6a18f438787a1201a1b0c86b846b0aea2424431803e8fb707b43be873b0d86435ca34938c8ef71df40f68c930ef51e8e3b78c088efb1e8c7bb87a303da1df43ab860303da1df430587570f461f6c14994451a4e1eca3edc603291642723d1c1ed0efa1dbc09087570ee6182c00582c10c6a18f4387900d0f4211ac48a87b12ab201ac1ca852116b911ae2ad89630dc20e3423547a18c6a1eca3bec1ed1faa1dee5d887b28e770b04290931e8e3b1c7438bc8370d9a1c5a38ec349296e30140bc94fa8e2f481403c46e3874a4032370c71f0e6632947fc91288c17119c0f68bb703f62d52233c77b05810bbe3b788c1292907b617781ed226a07b439782c10a4214946eb8b5514210bbe0f682c10e5e0bbc233847d2742484223ec3490e5e) (ReplayFast.packedGroup 6 0x95c26b870b145a28ec51c8a27146a170c16188951236276434987671ca502567d285cf000200b410e825709ae01441be88ff1716048403c85e10bb602e40c881970c120e84632838d1d3a0c5404d8095147628e451385c30586114a04dc02d043a095c26b84451d450256090802d019e000410e825709ae0aa404a8a550dc20b5c010409583962dfc10487071016057c6228cce80c32b0c8888a31152a2314554405180c601067d2803f04ae0004561923d14622aa402882d90c7e0102028c001007e2b0c30e8abf005a4444562825709ae2a5442381eb0042549c87f40018002018401f809a8003018401f80631716018401f8251026a018401f806306fa094404a825709ae008401680cf11fe002c10e83710e160fac3a5891f1a86249402885470af200041bc405180c200fc03188ff00a102560108061007e018c74b8061007e018ca0c802d06fa489c31e8061007e018c016837d04a22d4401f806311fe095c26b800b06e21c2c2a385790a4a00047bb8a0880c3002c016825709ae018454a809500c609441be8abf158e02fc01089d9123e350c06a8e971b3d035656380cf152a28c412a8aa8817f025404dc47100c502560168ac5012a451431c86b90ede0f0c37b40958e5e018454a802d158a002c10e825709ae008404a8abf1d562764336891b158e300ca718ca51499025601680951bf21eca04ac02d1b49018655480410f120df4031802d1762047a020c02d158a2b1c5c5866d00c500b60208061012a026c31a807b0bba0a94016409b8d62242c9d4409580c2095c04a857b0472010204ac0610082094401f93a1127501860208251007e52f40308d8903e61e1c5ee8a4c80c30104128803f1582095c0308ac31b021ac43c386392a221804097860280c30104128803f14622b0412b84d7022e0084a5e85e51b121e1c03081f3152a29344be87ab0d223e6c11383bd0a1616e437e8143050a0e1a030c04104a200fca5e8117004236243c38ac10cfa28c43088257247a254426b88d5085a3a945268e1b244a2aa416183190e32284c1d683ab006a03544e48c41101202fc5cf84a914010106005825709ae026c031803f0e3e0104216843f146204140308ac1012a16ec526922505860c6433e8ac719de008438c83ab09250186082809b00c600fc020843f0232008403086910d2e198c6e68ac7047e3eec0dc8e44823323d402040618136018c01f8041087e095c082923d12a2002c38f95270e92247448d8c3b0232182431f85f700c22b1a08cc09b00c600fc020843f020a179412b857b05b200b2082c09b00c600fc020843f1d56095c56181190042549c082863506b6058434886c51a1e100c1c6889682c318d467588e5025f1bfc8228668820b026c031803f15862b04082955882331b0c64041058d62360204ac09b00c600fc020843f07662e248c28d9d07120e0c08c90748083010404d8063007e08340f58ac704ae02540f68d82812b083436195588083026c031803f041a07ac5638a95157e2544005871f1d56095c26b83710e1629341618ca5074a0c5ca1a890f12222424489891503b220cc6a18863115a1ec40208ac307ce04bc17581050aee104421887ff0fce16a404a887b0a8206142378448812b20cc18b82c30e3e001404a887b19ca16ec0e58685034504164178105086636ec0b084fd09f20a82219c43301650416082853c88671f4c3ea83f5111a1e9427c85350b4210cc04142eb952a293418b93d30fae02643e080b32096030a097c12f07d20be2020c197008248946938ac0841b026c031803f1d56002c38f8a9504ae135c0109527192a246c6018ca5149a1ccc1c6820d29c613044ea82eb1f35130612b91030af50836031803f0e3e2a546528a4d157e1e4c3d58d8a826b3a5454c40ef8002002a04dc0ef00f1000639282c3062e3254a1691e719fa247448d80010316209c449853d0a76026c09a846f08921fa42d4879101ed03be12388ff0016083439b8767004203bc2bc805081df002c123820d0e6e1d9c01087251aba127c9d78dcd11fe0df49d1891b112624942a180ef23f63fcc36a802d2a6e15b2223c4f109ce16c21c3c4c10cc90de65248a4b04aa289a1a9c7b300c50d2609483dc8237064c08d8db88657018c1be86230f8e2bb430b8a3685df249c927838684af2464031803f04ae2a542008929109a00b212bc91900c600fc12b893f12760d2403d87cf1b11095e216891900c60bbc0108353007e28c40058eab2a4e0de4526832b1dde242448a8bcb10c61ec412b8703032e48945638e4515810de648c82ef06a6458c1a4889f18f231245aa863f0dd637344bd42ef9232018c01f8353022e0de420b8eab152a0bbc56387a3122a1ec43818a4d0e1e111ca174703807e2a5455f867d074a2b043818e628f4700fc005871f194a1ccc2238a4c85df105c3d182ee925700fc688489f86a62464031889f125624e449fc03f0f0e312449dc1f3149924e601f8da4925710b4217489f9232018c01f8ac5228a00fc54a889f0f6524965c18ac6885f2d548c9435392320d4c492842f00c600fc21f892519e60d4c1779500924b018c01f93ab1b8d246647f8454922f0b14079887b2609243600a801705c90e8683b838285430a9c18b843d05420e843e247c980d62a32349c0211625128e25384a30f9113ae92986670cc6))) (q (q (ReplayFast.packedGroup 6 0x18605f8abf006a1e2c05f80cf1c360182067c2510e5e045c01a878b00021b6404a8c0d22d5018605f800100d6094452682c5006a01845638df91b361f2c5608c1302b502fe01f825100c600d43bf8d3a81375064778409580c600fc6c4407b8a96224c6018061000201ac3428bc70a7a0dcc64d856e80c30004035872d001500d60308035000201ac04a807b1de1025604a81090c863a5c7bb810480f7033c030807b0135025606785e5012a046405f8647017e046409180e8817f0004035800b0e5a042426b809500c202fc01a80631d5600fc8de919f235a293454a890f122a0c5ca1a88330f623af417541238ece3b0208cc00100d6033c2f2800b0e5a0424030900f017e00842bc8d79123a050c43d40cf817e4f4404a80610246033c005812f0c6a3d7c9b58e1300c61b0c08c9142825f048c005812f1faa1d9c031803f02322a52097c09500c200d40008da921e9048e05f953722f9026e04d80628233042426b800100d60f84396809500c202fc01f854b158e29344a78a308213018422a40ef94ae25cc51d40cf800201ac01a80611de102561be8063007e018405f8035000201ac3858a4d1d562a5460d82c50016243c41394e90d261dbc04a810514260cb49c38937198902563b7837d00c600fc000806b270e4d6c96e8ac080c30424074806127d20252030c0e926a2042408c80ef01d2048410e8035000201ac0308b5508cd018608481190c1203bc06780e9024202fc01a8b5509ae148403041198c8603a409080bf01de0462082c063020a00fc9ea40ef81de03a208fd4a7099103be09180ef0212018c01f8ac326a201ec32293a1023d048e05f8035000201ac010800b0af2048c09a81092742008405f800100d60df4090814715861a5c0974147800201ac05f8109004204d49d0837d0e4e002c2bc8bfb1236224c48e8833110e0d842a385210a0614ec919849f22ae23da09ac00100d6008408480bf001615e409a84d70446050e3e58521279616ec5574135806a086a091c0631d5600fc80a8a94821302fc000810906fa048c34880cf026a18f4074863506c21eac49987671b62008400582e30af2380c48d883f0cc6000403584d7059608a46ce93ad06e904d6348837d019e180ca4580788247048c31a935101d104be0978ac6824704241be80bf07ae042405f800100d603a43d5953712661d9c26b80210a02247448d88871126002c0978547024504be54a8aa92a9628c2091c5790e4e148429e822308d6153455780f5110504669e38d9e821300d408c863d18ca0424a7b871d29c600d48b18109823218d4a718063007e042408fcd830241042608c863d0211046663c8bd326a204264e0810580c600fc01a800100d646b43a840bf817e0344074c03523250356001891a817f035405f837d006a285c54c800100d654dc7608e9715c21d9c56f82e3004216ec2668d39123a21ec16592b30436135a06ac0bf01aa026c01a80d500023a2a06ac035157e02fc1be8be1153228d41548a1712b20004035836101aa319408280210e4e0f94a7b93511ebe135c56f8b3f05960c7c0e3866b15c6002c0848887106621ec340906f24f216fc05d80e901d63d6c0508157028e145421d851f0a9e216c2fd86630ade20fca35410990ba2474086843b18622a0442f4105806a02fc1be8a1701aa0d843b38fd519222d4206ac0bf006a285c06a80ef8ece1eaa06ac035142e02fc06a8aad15c228d41be8be11532000403580210d2e34e448e829f26a1035601a80bf06fa2f845708a170f561d9c10d9334817f00d4031803f157d026e3b38035000230aa04ac37d00c600fc561837d00c601ee01f8035000201ac54a8abf1462373c60d890f1066313c21784d680a315f466d403584a200fc01a81f3149a094401f872f19e64e846c4403584a200fc49d8251007e28c4000806b152a0e5408b802107ca254416a8aa91112284c19b803500a22b1c33e82a90d0a18bc407843510ba216c63a8c0319aa306c341817f034a2004005855707910146128803f14622a544448a13066e00040358395022e00841f289510e42538c6fc893f15862b0426b800b25c625f434488330d56217448e868715021d72020c191049500b62718232800300b4020807b012a01440208001005a095c04d811704a200849dc803f23ed026e04a802d00a20104000821d04ae02fc87d803f00c623fc1b581090e2a1d9c04d40bf805a048405f892b00c502fe0288257000200b410e88ff02120104397832b0242033c6b284d701361b8481682c317e20e6204dc00b00020144020872f065623fc04a802d1aca087412b84d700424ee4091857923ce4af204acb8b008200b487a405180a2010401690fb008200b403dc37d06a5014601f806304a2010402887671b19014612b84d7007e018c12888b10e7a00b41be88ff000208740108d65244e0fac8168e1124c90106016804104a200fc6fc8da48083464c03d80511f4a0104031837d11fe026c09084c70ada1cda03dcdf900f5014604a805b00a2026e9d88fa5000200b410e825709ae0df48af812101361b6c000837d024200b4067800b043a095c26b83710e1602fc5618ae114aa151c37080210af203ba05fc109017e0de412a82c30ae22aca05fc1cb0c2e0aa418f88e318ea30ec10785f70932478204dc02d27623e940058001043a) (ReplayFast.packedGroup 6 0x16c0bd80ff023d151e9c6876504f220dc9d780790cc234bc11e84ab00be45c494b40e1959647cc0a4407b8a3a150c06387fd0f6602fc3fe8029154a031c043800b159615c441b807b2a06419c5748547213203822b8c7fd0eaa1dd4408407ba71a20dc0068765019a01ea2afd47d0abe28f22b6c19102b619ac090454d8ed615322a7c33b096515363d087608a87292c9548136813b224c3948e5f116e0b3c251809c8a6f258c1c6853580f21384a628da68a4b1dac39c94a304d62fba0dec5510379146634886610cc645444f280788a073a640148a59120e1b6452e89c520510bae33682ea89fb391c4b1431f963e057c18f81e281cf0d8c231812501cd13e6162936c896f12dc37444e7818e1eca149c9e90526540a158c6151185028e05182b089c71ca42e944d78e5e00d46f344c58e5e00d439944c18e5e00d465241b1802e06c207cc4c501f100761f5801c85ef2e7c17b409d8e0a027218ec31d115d071e1fc81c688a31c8c22841f58e4a07d2254c71f0f51126609494068927520c0a4447da8f204e2238c035287d11b69758120877700541dd41878972061a233c34711650216a90808488ab054c6f944538e4a2a02223c0170f09111630b94ce803300643b14433802e1c4a217d2ff03210c5e2048c9c81270c5c0494177802e05da20dc34325110f8e35c903c86ab0d540ad418d84ba06321ebc76b1bc90f0e689815e877b1da464743a1a592056a1ccd46503710e26a3881b8870f49d40a14381a30604821bfd27302710df694387c886f344dc349436f9f5a06421b6d1c50d250dae4da812086cf2c9409b406780ce078a1b0c2e31c0e292419a81fb141d0d6ea838c5a86a725e41978edc869f292419d8a091c0e07ec171434994ba05241978aa48657184c2f943198e4e1d32000c0011e390bae000880c85c7000458d42d980021f62152c0010fc1067e000819e807b000401e42a180023d2214fc00124810a36000950485170004a214285800220b212bc00129410956000947a84a3000494e424b80024aea11cc001100508ce0009302844f000491042238002491a10ec0011631086e00090f2841b00048974209800246da0f9c001229907b60008f8a83d700041b741e3800228fa0dcc00115cd069e000896c834b0004551419180022c120b0c00106d9057e0008a7482b70004585414d80021e3a0a4c0011621051e00087948287000455b413980022b2209bc00114b504d60008a20825f0004325412380022bf2090c00115e5046e000864c82330004324411780022c5a084c1a923490416066892e813b14ec2a08139013903a612d858e81c300d47858531250a288c6b88a0c818f00040638998819f000465b8a75293e2a8a063c7750de9026e0008ee0810f026c043809b0102018c20b8799052209e40658589018e1ecc75b40c78002018c884409b8136018c28c827928ea4f7a05fc0012211026e04d938d082e0c4c0f1806304f21ecc03dcaf500f62bfa04dc001082e0c3418a83130382018c04d81ef0326069c1c5814d04f21a448848d6528be3c2c4808b6f0be61ecc57f409b882e432a031c41700c60c4c04d8db900f1026e20b80630626026c0c9828d07020a2a04dc09b082e0e2c0d390a31971026e20b80630626026c9c6893104dd026e0318087a8ba01e2031c02f082e021c1208062810f43bc0d34063819a105c08d8c1900c60d1c043954525e609e40c8800d0136421477b8df1088d026e62c80b713e1018e043954525e609e411d84170236306404d80c701c2018c006409b810e08b4000846d225d021e065919280d700046a24063888e0d24a0380fd18b100d61bf9053006a021c264841b017e414c01a84c9029201e40009053006a1b24043800b0e3e1b0c264841b00c62bd46ae8d3f1b4e0e3457f8b110d662bac30985e1032e063c0d7831328a9018e04d800100161c7c82980350d862bfc58880870992106c074806b00c60524067406b8002002c38f9053006a1b0c57f8b110d662bac30985cf0d22120c03540e9a0a6021c01a84c90836225a067c07b14ee0c8c18e8aa50766297204dc09b20a600d426480cf029a147a067c08720a600d4264841b017f47ec03c409b810e414c01a84c921de091c03b4095819a1322031c00b0e3e414c01a80870992106c18a8063128629da031c00100c62c4203dc0010d222c441868313062a4b02035cbc918c5018e191831d154a2fd452e4035806a01e2019c03321a901860008c93106a435a01fc3e311b900d66e68086804300047c88aa2800300d40308d51006a01845f18095013604840358061006a000405f8063007e254455f80cf0ee600849a893a10c1218d45188ac308fa002ca938697026e247448d86831876071403d40cf81361eac03040bf806a2f8c030409ba32601ae01a8ea500c300040358251007e045c07480350f160184607916a80d7018401a800100d602fc04d8061019e54dc8c940cf81d2018c01f80cf017f03a40308035000201ac715810509ae02fc0318eab007e29345188319012a3d4c23440bf80c202fc01a4105806a1dcc030834f081a32446498105017e018a082c9bd01d301846a98034817f23c43b6406180c200d48be8367017e4eec7628bb701d102fe0308597006a45f41b38bd700c602fc000806b0f6623d429b8d8881d302fc067c00122d5)) (q (ReplayFast.packedGroup 6 0x40411081230b860a9402f850b056a0ddc3048bf102860b0c09b8529076604d49168efd21cd0dde285878d0e021bdc15b8edb001a13c40a190e7057714a409a42a58202017415d8573054a0ad60ba8284854b1e3495b950d0dae1dc400686ed243616d2110c10100d6026c04c878d0f6608cc319896b02da0884367805e8443026404d806b0f6618cc4b5816d0f1a34cc75994fc836701ac04d878d0f6606440d38691000218cc4b586f90dee04ac15d850b09be017c08087de813305cc1278693027215440c8806b0f661ca41198371034e0694113831f013200043298d3308e606cc3ef808f0752243c17c810b910e042c28a41b38d521ca426f84510b06248204cc227034a1a4c2a8867b0e52057c0d382a5140a334c09183a9123a246c69987df110e20cc4498e5f08e61f9428a809909463e7a0b9c24f0d2601ac3d9823302be026c0c881a70c8205cc000865121a20ad45de8137001a18840d981a482e701ac3d98641049e1a4c09c85510466026c0b990d1056a2ef400681b3044e088c50241b38c821e3415e816d194254320b9c06b0f66190412781390aa208cc1b8809b0322048c152878d057a328436b83b7245a08840b981b2854b1a4c33d815f034e06941138a0519a60ea448d87df0fca0272127c06b046608b404d42338272057c04d8191034e421c3e4819f049e0a941f180bf02920ddc00584810246170c432887d104622641bd83c7057a320c2258137046632fc2d38134878f078c20e8bf086f71a8c35286530a9e0f1a1bbc69307c6052405f82a5049e067c3e4908702be026c0c884890c6625ac1bb85c90b96194432c863307e6140409c81a7123a246c443883f06f60dd408387310bb61f7c23984390a4b025c28a43778256069c384887b108a24741bb83f306f60dd408386c10fbd12263e4815f0d260fcc0c883e30292067c9af812288af0f1428590e686370c6c09a437790f624741bb43e38136241c12743778caa1402152c24f0ae2026a12ecec310f6172c32c86570ade210a117c841123a08ba127c19f0f92421c09c815f013606440d381a507c20ddc09b82e3071e093c2b6806b02b6173c0a486710cde149434987e31f7a33ec48e88271d863aec139868a849f0ddc171813702be1f240d283e10272064412780bf0292173c001885b1236097400188310cf6173c1c7815f07c2069c6c381c107c6048c12585c3039e1cac27c8823015e15dc7e5425d829206940af81a70d26159c4b7882700a9093e00587c9034a0ddc09b838f05c6057c1f0819f210e04e40c881a708ae093c09185c3116e0a9448b84f910f637444638823015e21040e881cf1a0e0dd40cb825d0caa15ec33a85d707760d7c2f8848907e915ee5ef812085430974661822f0b0219d41fa87fa849f115c0fb87c9034a0ddc09b838f05c6057c1f0819f210e026c0c881a70bca352c34982a125a61cac43d8dd11236208c4208d0706ea09741278675045d0a863e481a506ee04dc1c7815f07c2067c8438191054219647568375032e522442044578f9206941bb8137071e057c1f0819f210e06440f184570af6048c75681971a0e208c41e94910e55115e0f187c9034a0e3c843815f02420a8422b43778136163c05f937f0ad908be1bb837501e603c432a822f06be1d4c2c083f48b1f1f2484381910b5216e4756858f1906078a2dcc15f0f9206941f0819f210e026c2cb819100d6056c0a486710cde22e43498fbd123a246c49188331d861ec42dc90d111da048a2dcc15f0f9206941f0819f034e078c18f82a920de16e22d4c15f0f9206941f0819f210e026c2cb8191034e06d40db81e3063e16a4035815b029219c433782a929461a4c3f18fbd19f6247449181c310663b0c3d885b9a392259c086843b07220d7c3f98439017a4b522d4c1b503c606dc0d2819f0f92421c09c809b0322163c31987411a6605241ca800b0aa243c49f2877509fa194414f458f82be0694091857b8b864d122bbc1a30ffe1a9a2b8c06b120e0522110c78d0832190415e8d2300721b5c14a8220890318cc240454f81e203cc4554547925a119a15ac6370d7a0ad437d90f10bb514c61c6838f26c604da259c1e3083b18740a1402d84f600b2168c4b105a23ad21c1c38d074a1cfc0a4436b8b2a25ba168c22920e60e0a11cc67111c108c6494815e82f718243198d4d0245047e03e80410109038611782310079036e09a81fb03c502560dc80918a42050a03dc729112601ec253853a80f7224c44a853d05a215ba02dc51d00f6150c02d8293012222e404a856d16a24b2c2b6811f06d5025603e80810d961442048c41d213201f404090f50d9635a497d90810b12051c4bb8fd080b701ec28e854301b643d40708d6900b607eca8189e908ce1d5ca45405b81b643d49c680950b1a00d408b800b00b609e480180910cfa056c50f8aa1158e0cec2a88cfe8123048454d8a1915820e542a7405b81b643d46b48035022e002c34886c909921d5c4d080cd061a070418a834503de1bbc0c98667095a016c048838d02f604842598ac082f719f40ad90e515f502566b481470472025463440dba71a036c0bd86d10a6222e48c9453189de032c28f417b81b615b41eb8b30823f19ac57185311439036e68a8d69271a34b42a386c909921d5c4d0944d019a0c341a286ef03de036c0c98667095a) (ReplayFast.packedGroup 6 0x6ca070c3951a72246c601800b12c604e203ec07d01821a4c39183df08261d2c3e4891b000604dc26a8078818b030439b81490d2600040c887230246069c006812b028603141ef82510e961f2448e891b000630ec09b8c8303c618748aa90e3038a1e0c00582d3116d031606086930002048c0d28191018a182432080e1038207bc65a819316de247c69c87c9071605042d940e1aa7a16ca062c6d70bba099c15f821303563f72060c77504c2523441b8cae80b3016405f80c5018206b403c40c180b202fc04d8071013218cc06280e1020234cc0b3802d03be17fca9e80c109da16c20fcc58b0b61077e02c80bf0c6609bc3024173a1e234ca0b3c09b00e2026402c80bf0c660314070850b00be059c08086f1005a162c2d941018c66038403e8c5b057e1bec285847f1a650386a838c5b203a003428495550df5031602c8ead017d030687885ff0f5e0c4a03dc07f07aa0f74128923880bb0b9c1864059805a307c04d402d80e2026c02e8509005a1aec0408efd1bea508c03c402d813600b400581391a821e040c880c10d261c8c02e85090996151404c81a5024600042e180590b06050c83887c907ca01ec1c683cf04d204dc38082c525a6182443d88c7108217c48a08375090a03d4070407b8136031401640598b8609340d3805920e21f2202cc72307ca1d4c48d889309c601ea016c09b00ba142404c8071017e01642c3802c80b3020435d863321921bec2ac82be805b026c0c880710132017406080bf02461a4c00080590b5a050c2e181490cf219ec39184cb0a8a06940d381390252002c43d802d0a5204d40fd8347111d00b60a48693034a0cfc391813704463bbc16482c7051a2814488858307da2344016803d094e197a02cc5450d260a7c0058059034a132c0a4807f0a8a040448d8c031dde04dc284807f050a032c0fd95030a3e232c0ff4101834e06940a4845312de0f7c1f683f50fbe04042b984c7050a07eca8180fd05de1782094c90f123a0daa060c09b00ba1424040809900e21dd41de86bf017e368c37b864100b207fa02ec09b00ba168c2d285750a8a02640d280710322069c00585891dfa162c39486931aea04a46a0824d05661bf4348950705220a5409185c306260c2c0658173024219d40604173836601e2094cd750d2602640388191017e05240948123000236ac14f891b2ab60a4486e40c182e61f241f2807b203101762a28099034a01c404d8191034e017405f8121077a1e0400586750cee1a4c394907126fe1ce43e48137071a0f94162825d045d0176038805d0182077c47e8d3283bf00340bdc0cd22fd0306038809b1a821e0414280cb00f205ec98090f11ae9017603885450132026c02e800d025203043498001053e09440bd81b781960a120d9cb23046e07aa0bdc31303ca01e202ec09b00e202640a48545034a064403e80cd00ba05ec2b984c703661dd441b87608367048c0a481910d26000414f825106260c340e081b305f6243c61d91130c1209ba0d9c223068a1bbc2f0417b825615140d3810102ce04743ef815504a2107c3e4869309be0cfa02ec071019a04ac04d8099029215140d28191034e01740808167023a1f7c0aa83df04a21c5c3e48693072a137c502405d8c664d842b9405980ba01642b941298c662062060c837040d026609c80c101361e3404c85b3013605d415a81348133026c483809901361e3403880bf025205ec319896b1c7205b4914845d068605b4319878d019a109447e820b0bc504a605f809901361e3403888b5044204a438086d70b56117a094c2bd0439026604d80710132340c05f8129043a07ec1a58641011200e46ca805e813301c4060809b0f1a06cc11980991032102c0b680cd208216d45f684250a16082c3f640998466026c3c68071116a06dc04c81fb06960af401c81df0dad06de20484410dad0266119807101361e3404c86f70df2142415b844d013b250c0064099813601c404e88b5071a3b6c0fc82b7052a0d3404c8135036e1f220fcc0c1013607e400642338366026c03882218c8208766328f8d050906de0f181910246170c0db409d8f1a04dc1a185b723aa4a7c04e86ee83f31e3444d41b7815a0cc427c41b38182026c3c680bf0f762f620bdc09b0a121e3435d90230dee18cc05f40c1813601c40608409056e0d3414240c19dfa026a044c78d0111027615b82950df902661db8f6f089e20a2038c00b046604e40af809b0b2e06440d38099029202740d2817b0ada056c4518693044e3ef448e8887018204dc63b85451a8215a40db807122b903067de89230f621ca448d8e5f123a20cc413866f0ce20b0c10e8f731962225473f8eb9077608e41b282e108721fcc0bb81f9018202f4a47417b846602640a48173a0e2026a04ec2330132052404d83b91e2d026609c823306e2057c04d8191034e1ecc035867b0aa2093c349817303c602640d987df0fca05ec110816d12d60272110c19102be08cc1b881390f6601ac33d8551049e1a4c0b981e30366069c3ef87e502f6026404d822106ee04d44b5872f1d660a921bbc139056b14a40a142a5880a1e34873850b0b6612642b942218322057c1b885510d26078c0d3809d8246072c04e88c7083a32d20bdc1a70c6605ec091809d118d06ce1278693013206cc035809b0f1a05cc0f1813903221cbc394823302be))))) (q (q (q (ReplayFast.packedGroup 6 0x20e070814902b6027404181df05c603840a4815b02820b64175937b02ce101c9c693f10eca13240b480c9294e03ec02f8211042749dc03c4211897e07f2105d38d22163bea0fecd5d00f1077e07081df024207f416c82078c6e08065f98078821b0384086814283fb03840a481370f92000c463839b0106002c01a814302b603140d382e30246185401686830d0a19b40fe82070d22198c11482012331081e3e48003118e0e6c1618daf040e466463f823504f60bd41f888171ece10c2103c7c90736002c100c845122a2f1c4e281b883ff36bc0ff85c5089107fe6d785f30be207443c141fd8c2a03cc07880f506ca0da43d28daf0892171424285f083cb080422441df81c205240e2c67d02b5020e070814902b60b641bc80830d221f8c34b8123013a18dc33091510bb506de2a8800a8107020c07081490016154409c412986421d2425e874a810703840a4814302b6020c04e80e102b61b94070815b06f2002c27d84f7029200d406281370586069c16c81290e9219b4146891b03220eac1d68893036e012c64d887916e104a6070815b06f2002c27d84f7018a04dc0a48035034e0b642c18163036e071409488c716de300c48f868513720c84452874a838b0bd40e88a0508621a141d6836482c70384016408381c2031409b814906f205041718083006a050c0ad82d9062a058c30a828b005a06de091814920aa1f240d9c0790356077496341ad800a03da0b1c175034e07dc216800b035a058c48d891f1806350c7bd873282c70c843a485830b02058a0d6c02d20aa1f24270840282cf0ae41da823f04d9058e342868300de10c4410836505560eb427286e8820701b42c2408385c6038409b837903720b640628141062a020c08181578af2002a081c15b028606e427f8149006a069c081855b0271054634f88cc8207040c2d08c51114e1a7c34e8bcb0d0a3784445410389ae158445440838372052401a8083075a135c08781031212218c2ce828d0d221f8c330849f0a7e002a041c1b90292056c0d380d1085a020c2bf86830d0a136a041c14d0372050c0ad8157029200d4068842d0b3e19b40c8808302460544399828d12121a7c34e8bcb1bc2058a0a8c38d0736117423187c9080612346c28217165d020e01a8697051a1d241c6891f08c6350c14d808282830314819831b026d00c60188d84825312542fb411f8afe15f43a287470dd20964775860b01450436290837e81c30e1c293837e818b0e1c0af852714cd030615e90e70a1616cc0738bd90ae5027633e83808103185c30981e280fb0b54199806680f72c0c0c08a8880e329dc0438a8e808300d40a48aff161a0d2461a402d827200b42b6809b008201c40c8806b029201ec0db85870a3d01ee0ad8483091a13bc09183d702861854349835d00b204bc040828480b307ec142404180e20164020807b091d01768f6809c80830164016809b00e201ac0a480410d261f8c2b6815b0322050c02e807d025e14a409a8081819609bc189407d80e2016403dcbaf05090176020869303f6017448381a480bb050c04681230c2a10b402e891d1a721f2403c810117e60034066821880bb10b409a8827187632d40e08077026e01743e48313019a0404006405d8a62526a02cc02d013601c4035814900821a4c3f1819102b619bc2b683df04a238e4a0e87c9034a01644c0812312de2474413805d03f614c409a8077293604da03bc1b5068a333202ec693024625bc49187b10286056c9fb8487034e078c154812f03e6151c09a8337087604340ac87bc80b3120c0208e39034a09443e483df0d26056c0a193f7024643240f182a90c5e017406680cb06120c1c03c800d026a3f341478337026e06541c7819700b101761ef8e3904a21f24020815b0d26120c0a193f7024643240d2805d00ee17f414289e921d501de137860280bb050c0ad81e30c5e0aa424193f7024617842ed81970bfa0c3c18a8059071e04dc1a389cd0269016621a885d18ea209c1088d63026a27a409b4041906e4222016c02d0136307c05f809b00b201c406086930002026402e80770282010203bc05d013200b404d80710182064460f81490cf219ec02c86930002048c0d2850900ee01ec2ee85e10dd6132c04085c3034e04e48a88129187617c42418efd09e501ee04d8071013200b402c8191183e052433d867900ee03043498001024601e40cb80c10d2606940be81ab035e078c09b822303da04e426585c3034e04a44138c3b05ca17c41dd8485028501de091860900f22fcc259405d813200b404d80710182064460f814900b21a4c00080771122010604d807101821a4c02c812303220174020407781821a4c040807c80bb15d4006815302a20c3418981c121fe18242ee82150ddd010602c809b00e20304349800103221c8c091802d013206940d380c50f0205240a0800d02ce010430486f30c82078c07087c900ee04dc112805d21de0c4c00581c125a207f203bd44d0509017602e819300ed0176a9e85b08083052406086930bba01040d687c9023e43bc135805d00f506b607081a482cf030434981a504a2059a0a0c7810292030434981a50282104c0b3c0e10f9105063c081490182050434940c580b2026c03880c10d260004016809903221cdc0a480c500fb01f40a0c1a501c21f24080c079048246e40f28f3f0196) (q (ReplayFast.packedGroup 6 0x5f40ee82151046341c0cb8195047a350439f838f058a05046b0850f1a7a08a4132837500be210441f81711066246c2d88517126903fe0428037050a05646b783d10ad207e407f8dd5084507e62c386c5095614146fa41598e7e35042b4807921b608f40ac40ff83f21b1c77e800d02d6032407f815483f3545c288816b03f1021601b8043024204e412a828b02b61a4c0d280b7026e080c0af8051010a078c03c82a9033a091c16b838d09d5021600587252ab21a4403c874b048e02140ee891d032a0e340cb8e9a8407080c12886c5042f12344c042158e4a2f2c5a28c311ace114c4158f72816f0efc05b955900f2091c8cd4043808649820f5d1510cc246ac8fa8d5d005e3bf45fb41d5a64a01e2080c32317f902de1df88c080873e4402183e5250e00dc05b804307be07ac2708079020200346e688df03aa46820f5c3eb293902de02183e51efa00dc05b837d05160fac1f683ef07be07ac1428527155e0854532890103f6032ca818c17145e381c1898a4b0552067475741eb94ce08cc47d890111f20f046228b6f1796350463b8a4d02ba07ac101c1d52ab107ae5608681155225441458ac30f9630a44ee82b10cfe10c41fa820306ca21dc1d1827283ab1b1c362805d001a2ebc0f580cd194d02de02183e506fa00dc348955880873df401b80430a32066448e8c37050a075429380b7042b1c348ac822083ab2aa4315870d22b20ce410b404f8a4e2ac2021c04303aa3e8402181d5009e23e45e5819883af214c37441d58516066448e8c3722b208cc53341998e961c9400540439efa00dc0ea8fa1009e23e45e58049008505063938c14809f0a2c293915913fa087c14240438d3e1a7434b86910516010c02781990672149c10e814083330bcc20888070f6e2c9c293890111f229f460b87271982075c142852b03f6004c66a8a2e809f149c10a8ab080871a7434f8411100e1a5c348804f00860c8c90e4043964e149c47d88f914fa2ac45328b450e4e0b2c021404f809e0c5418f8051077e0664174404f8d222c9c48187b1009d075656081d514ce08cc47c890317961ec41178a7f0092089434e81510cfe25441c890bf010628c40fd8a1284672b044fe8219050908be34886971586299c10ac27d05090756554828b0646456447d88f912062f2c5a287b103aa29fc39382cb1f4614cc01541d58d22013e81d8d411995010e17e8895008607540fb811a8093114c005403f807e1aba01bc36f009200dc10a8189005a013c304855f0c562a4c53e9059123a209c2ee8197036a32a4525404f8d2a08bc5499059009e24745328c370e1a0a1419c821c845f3e2434a804f0a4e49fc533891d186e1c34112c285067208660fd8a30842b00dc0c4802d042a4984142828b0e1a1a5410c85271526013c110c339043f299410ec1fb145d08665608a9513fa013c10bca3103f6299a10ad0ad11f22f2c7de866b231906267be815a806f00dc016414f80f241040f48215084900de1b7803724c1021639f8d410ad6021201bc217006e02de30482010abd00de7be86950e46085c05b85970432149c5258a9302ba013c386920914ca23ec48088f9119e350c5b78bcb1f7a359c0a783df027e2ac400585c30ff2444c0fa889505a2062443b887f006e337210cc6950e4625445548a95149a013c0ae8a670e1a482447d890111f22dbc5e58fbd029e04fc56191110562225210bcf7d1b3e149c9b840b79efa002c10b821124c21ca41df85970d2a02dc549804f14ca4d8c5178339131a0aa45b19209120223e42c18d43179612dc66e8d67103d02de2938695077e2a540278a6726c628c419c898d11f22f2c7de83df18ee540c1c28d41016e488a10bcf7d1b3e149c46c414f8e4601e486981e9029e181c348874b07be432c10ac30b019607aa0a7c48d0a36053a108c55f21a2512a0f0d4c50d9a37a20d4ca87151228ac6118a60830b13a486a4169858e23ca0b3c72d01e64e020b1c0c7005900260c28351001211d415488d70f4a12dc347415d865e0d820acd3af095903f60c987b4810710d421b81590105021611d9421010a03f20a7d25f084903160d480c48283284419d8a9281c32a9c19c8a42818b076c686830f043e053c144842681830c7c59081a4813316ec34c8bc48107057415340658e4a15e46a3405185c6020c0708051018e0262028c2d905c6020c15e80c501c2050418a816300ca00d40a480c10246014441d85a702ce0e040b4911d0a1614241db85bb026e0f7c1619131026e1f249378229095a19920b4c5a70d6e1ad414b858b10ce147a0b3c5a70f1a030415e86411a464e640f082971dfa45fa028c0e1062a0b8c16c81410106058c060812300ca0de40a182bd026e03140dc816902ce1824320838100a2002a0efc3f90d5a074445d4051806a16ec0a482c3034e014472389b880a315e42dd868700a2077c487891d0952378414187c483bf0b0c2dd887a82cf0af40b386fa82d301940dc81490d221adc35a80fb02d21f242018459071a002c2a585790519059e0328149057a04dc41c81670a0e077c3e480fb0d2219820efc2bd0806198435b86f125ad059e41c936f0de21982060c2bd0c760304086ce892a3238cc6ad40c18c760af40ba883b0f1a169c81881e12a0e0a5c2c580c081f7000c810409d99363402041c0e1010604340dc890705c5) (ReplayFast.packedGroup 6 0x5454016419d8242073c0af81210062050c16181e3033a07440a481b7006216fc2e0814905861a240ce80350d0e0eec16041d1806a1fbc2a441cf806200d40a18149034e07ec0f18c65001618a47c685510f4e069205fc0bf0d721dd43694195806247ca05fc031006a0a140e88951149a2b045668acb017e2aa4312870d11f6240447c8c450ce6000c60b8bcb168a1a245628a7f2a2a06549128c6514ce073c3438c7b1f96257c5ea8d1f01422a541c6835f07ea1e340ba84cb01ca48b486741d1806206fc06c80bf0a4e545455c8aaf129a28bc01a8627033a0a7447d8c4318063114605868900ea1a1c695835f003214e20e7c035063a09d451441bf8062149c84940bf82ba014405f807c835700c494841958d62542c81d8079037e07a4963418b8d62556205fc78d057a0d2c0b7835a814b00c405f4035806a00c60188907014905fe598809a82df05b42058460814b029404d40b586b205bc05a80ec82fb01f494d405d9c7201720acc2930dde27a205bc079016e0414a8f406580ca002a07fc523087d02f6293843e814b03fc5984067a4da019a04fc2cb01ea02f4052809e81ff241c018409588ea1f7421880c30d3500c60188095013503f62c9910b0a3d036e64d87db112902565988031812a036c018876b01fa162484488eb195a40148bf40fd914600c206dc0310ed6153406d88eb1a96115421040db8ed607842a6409580621dac8628284810b32648a881d48063021409c8031012902de03c81e9198e180c28d8e1f023502165988031806202dc0168031016e49847c88031010a036c83880fd01fe149c987837d1a72246c5588a4b06de170c9694141950e186453e40fd8062021406d907115864c2c93f891d186e4dfc526815d0e1a03ce30c8aa881df0ce444040db8c661e0406d4085810a00c483880ff1f22421c079805904a6452447d88f9107e2f2c0778aef150a294c8c68d39071e0b14969865d06e903be622946301de16f439580d881e72b145608a7f149a2aa42de815d0c4a1c3496988fa81b3149c5254085806202dc0168031010a02de9bf878120e21ce405b8d610db9034e3928bcb168a02646bd91c905fa17bc2f585e905ed02de3c0873704c61ce204ccbcb168a114c77f8590810b498401880d9010a421c6d8809914e229bc2e1896f123a21ec9bf900e813300c404c80d9001602148438db10f0202dc4a48a9f14f62a749bf8739059623242e188b728ce29241c687091ba2246c411891705ba09cc42281d1054102de01880b7013203640058085210e36c42cb80ff201e03f4386860901a6149c9878cfb1af62474413887b0bce1774a3b8a8681a7421c4a88ac514fe2b0c526930b22e60e3c73480d319f6247443080f101e603d40e781e5132103f684388fb11f203f46228bcb0c8235ec2ee92831cf24c4207ed0871b6223ec47c80fd17962d1438384531af630c48e482fd1dfe4a0c409802b0316104497e80bd0b92112205bd49d01b235940058085210e36c407f8051201e02dc4a48a95153e2a6c53d8a49153a1cac3508dd11046406c33b867503a23aec2c085830f8902de80780511aca421c6d880fd08fa149c386852b016e29f444a88651c160e3c418891b104616042c182df1af6029c24e40ffa6fe00c207ed08711f623e45e58d7b25c24a0a06cc0851b6200c4930878101b218cc06dc8bd1a650366005937f293a403c028908701b21c3430480fd188a1c3484380db0a4e225455785bd0ba210bc54440fda01e0144418891b05fa2f946bd40db9582189455440d9a01e01442f290870db223e45e58b451f463bfc2c880d9153629eca308a4881b30c8c2f2908711f623e45e58b4508a603643838eff0b2216f47cc40d9a10e2254165837c816f40e45294099a6fe0142042d071006101de0d2805f865a07b406d4043945607ec5064037896e075a018c03700860694349815b027200c402f81230d2e02140a093570f9204bc1f28d39123a246c413883f00ee04dc162838f0f3a0dd409a822903f6199c0af91511652341a03bc05f0086056c34981230d2e069404287c91a72246c41f891d110e0f94018803726ae04bc0a08139036a1784239915100ee1cfc2a28d410a2a0bc414240778cce08a43e4838d079e0dd4124819f04e201da042c0370062017c0f585e10bb604bc041c1ab00f1017e01b80310086056c34981a500be4d5c31b81e3055207cc9ab863703c605040ea915102b246ac33086c5001a199c11486910f920f941c683cf1e4609240af8105062a2f6c21a405f8d2602dc0fe91510bc234dc7a78927275e017c2b484ac80bf178469b8927275e04dc0d281e30552065c1c182d700f2057c92f814e8063010c34981a5006e00c41ef822707ca1f241e08d4118ee080c14280cb062603f403c40318086048409c82550516056c3498143034a069c018812300be04dc00585bb0d2e1c943a5891d124622fc4438c3b10f61ec45cd89dd05920b6c0ce80d90a29017e02181210062048c2dd815b0d261a5c09c828b028606940d3803700be05043e4874b123a248c45f8c3b0f622e6c33f89dd120a0264340819702fe0704242887b033e0b4c4f48ccd089204d418a83690726020a02fc3bf18ee350411f84ea8063010c0ad8693034a00dc2f280850f9203fc09b838f001607cc0fb8285006207ec0af805100f2))) (q (ReplayFast.packedGroup 6 0x1ab421a805303ea2074156807f0495039e0a087c9026e01240bf816d0f1a05240018831058a048c349858b050a439c06482a70b66142c15e80e7063901fe03f858b02f5050693092ab06fa087c0ca404982fe165c0a081370d26048c3e4804906c204e2024c02302fe04dc0a4800310620b140918693050a0a9c3208048854f078c6328e431f1a057a024c049005905060a082a704810cbe72b8224854f08e40f086190e1a23ec293834882834aac153854502822c045488abb0736186415f4141854e15140bf8023065e46f415f860902823924234432f8a8a0df4162839b04560afc05082852462201430c832e862f1c3415f890111f20e7c5b78bcb19461ee2153c00b0046173c36c8375054e24f452f824114aa291c5258a490c320f943868cff11f2240c14b855506b50a9e1538b01046a2a4455d80030c321b9a153c37500160c5c12e8239048a088414481e1058a186438688fb11f220fc5e582a702ce236c65180f506f3036c208431786fa087e1429231000623ec38686190c360c5c10f4375a55649841ba819486ef14cc11f437582fe1e341be8003050a23ec48d81750e1a16cc3048575009209549878527261502263c68089076e10621b5c78d0c820af40b7804886c30524001891b10b60e6c16281a7034a06742fc83e51a72075421b826f0d5a217a1aec29719fe23e4481856306b72f2c3d8825b12de1efa1a8ca7b150e03bc5154195832a08f21a6c61b0c3228ba1a4c23d000629fa19dc40106210cde00188fb0e1a0e642968abb15620cbe18b8a6486431bc42d843198b060c6218bc003106203ec2f48fce81332f0c18b93de806b00d404c409d806a0272094c0350251077e01a81de808300d41904031806201020f2c03503c90cb601a89b8863f00d427e41bd806a06f218ec0310ae50c6e0188348810f00c404340638062018a030c03100c100ae01a802a838f00d40e3430f806a2fc2185c031072d0c2601a874e860f00d466040a3806a028a17fc035179d0bee01a8efe85f300d468f42f7806a0be217ac03108850bc601a87f885df00d45ce42eb806a355a173c03119f10b960188d0a83b300d40ec42e1806a359a16ec03117710b6e01a879685af00d464d429f80620a7a168c0351ba10a36018828c859300c47e342c1806a136215fc035180d0ae601894d4856b00d417b42b3806a35ea158c0311a110aae0188492845700d411542a7806211c2152c03528690a8e01a8cfa854300c480b429d8062362214dc03525cd0a5e01a873480eb00d403a421b8062086a106c03104190a4601a8d46851f00c48c742898062462a141c0350b2109f601a8f9e84f700d46164275806a3c82047c035011d007e01a801e84e700d47d14271806a3cc2137c035186109b601a887a84d700d444a4267806a3482132c0351bc1098e01a8c9484c300d4269425d806225c212ac0350e91094601a853c849f00d429d424d806a15020a6c031029909260188a76829300c40a4424580622a92120c03114b9051e0188146847f00c4511423d80622b2a11dc031161908e60188afe846f00c4574423580622c52119c03506e908c601883d8845f00c457a422580622902110c031151d08763448856826714b4009404f806a183438688f9179624045b7804f0d0e1a2448187b1043a04cc1f78735048a03a210ec0350c1a16ec3fc804f037e01bc1d4882119ea301a10ac0350c1a1c3447c8bcb12022dbc10a839f1b89085601a86890c1a16ec3fc86870f3612945a54203a8921c32024c78d0d6e1bdc37c8509009107e601a870d11f22f2c0fa835f07523712038c03500622c1c47d88f9112a1cac161807083db04ec1ff41eb806a1eb20f0c0311571077654c8a6b07d6159a09ecbcb006a0fac64a874b186204f424e405587d60152059c63b0165075e018912c833754543d940b3857a02ca086ca93004a2992059c10d0f65015e31d87b30d6240c2022c04503360a8c02b82e5087a0b240b289530165012615b800c804700c40118049043507160e2812083ab00d423d40db806a036a024c031004601246c441d38b8e33740e941d1938a1eca01bc03500da3bac01b41bf806a212a024cfa10046065433e8f7c80470124011809a80932cc4011c049026e008c028828500ee02fe7c681fb18c9008e01880350092048405f81230b7604e409b8149034e050c12b82850c1e06fc0d280230586057c0fd800b03c615443d341bf806a048c14285bb026e1e340e781bf03c6169c20c83df112a20c40e8812501710746845880501760bfc0af41cf858a0b0c11887c8804700c401a813702920694111802318260b7a011c0350a26008a0dfc0350eb1067601a83ad0aca02bc115404f806a1ab49574049806202fc0278ac115961f2c0ce8ac3149a0a140e78031006a2b2c30689510e1a23ec48088f91806000c5b78bcb168a1a2453f87f9037e1e6c68f8a671252012454a41bf806a26e4005419d89ce2b3206cc035075a301c08985cc809f013c06381be809f3e8405f80d928920654027819d0e1a0a140e7c05103f601f20cec8fb120223e40018b6f17962d14142852706fa2aec01a8c0300ea1a24a248c43191a16ec3fc879b1a3e29940fd8929001601f454980350e1a23ec48088f90d12300c5b78bcb0ff2114c047879a817f02fc09c813702420a140e78051033a) (q (ReplayFast.packedGroup 6 0x1a0c03a806905860fe45d985990252072c160410385862ecc0944069928205ac081406380f624a462b807b1252004c011806305e60dc42e780ff0b2e10b459688fb18061a1419d800b065a1a0c9078b2d11f22f2c4808b6f182e350c47d8c450c261a5c17f88db0522160c3cf81cd04fe0cac38385c517660d7c427817b00d2281a0b5c6850d0601d41b24103827e2144450810307f901ee2a180ff002601ec0a688fb120223e46018c450006350c60b8b6f17962d143428bb5150e28ac005832d0d060d940b5900f14c206a40e588e7138a3394548813b11b6071c218416b8d060d944288597085a0114179816b02f7184c34b82ff0522160c1fe81eb039200dc06b84970bed05364c68b2d147101ee07f801303ee05340bd900f085a01143098b2d0d06036447d890111f231140018d4317961a145da8a6102522a444e2807a8253184c34b8b2b0251053607f8013029a05ee543800311f605cea23870c829b011459688fb000605340b5ca910b1a01ee336807a829b0bfc0a5c3df0621018e2c68062823f1de42038dee81ff01147be409985ca082c6db406987920da440081a31f7e1122025c34b1fee021c2068099271a426a009d19303ae03fc0688045085a052c16c811f0e86140c009895915c22b941c48a6b146a417c5ff8683102a0b0c473806911f6240447c80d905ae350c60b8b6f168a0f24025830110aa21c409d834107fe17dc0368dbf01ae122c099c4970dd1004e21680d101fe052c08f850300160b642a58173002628e43168069057e2a1c336838d0a6a2be2009c04501fe052c16c8bff11f22d144808c1711f6311421680d1023e140c005854b02e6020415f839b075a1a1434187430a5a29941618bb307920da442a87b7002628bc0e588e701ae07b4180411f85b201147788ecf023e29444ac84cd15c22b941c48a6b146a417c1488bff05fe0b0c40a890107f203645b785f70d0612ba08fc2d9008a04cc77a836714aa2964148910d05fe240408f88f882670b64099814d14de28e4161898d0c5a071c06c88f9102a2f2c132827b2185053616c804501022ffc34b82ff120223e4148811f9a862dbc5e5857d0afe1a5c296859b03d6047c208879f039621bc474413385b2011457d8a73147a2ffc30d82c30396239c48088f9102a0fec1fc8c1716de2f2c1608411055e1edc099820e829703fc022814b0a0624a40a68a83071201a451a414d81fe052c02285030016152c03e814c829703fc778817d1252011476780ff239e4ce417f83df1cd903fe0eb814b0a0607ec0288023008a05ac07f8ae115ca0e2453582c301b2002c3418959165a23ec342804b10d60da444285cf087e149c2a8809d014e036a07fc0ff02d505ce02292cc82d7052c28181fb00a201140b58ae115060604572416b80a2002c2a58503008a0536296944b113a29f20a5c1fb00a207dc022842d1d9e052c1738237047208ec30982ff02d61c320a5c1fb1d9e01440a5817314a1052e21681fb029601140a68ecf00a20d8c0fb817b12b213345708ae5071229ac17f870d05860fe41ef890111f203646a18bcb0d0a04a4258845b096d04a61b2865b02521ba20bdc1fb1d9e01440b9c1f7085a0114296944b15622ad4386869705fe05ae48088f90522350c5e5859b023d052e0228ecf00a205ac0a5828f02db08e417f823a82d701440228a55148a296452383f305fd052e0228ecf0296133454180fb14d5052e028852d066e29f2022c04500a205fc0a5813700ee04dc0228051062a02fc09a833103c6008c1b5802c82ab014405f875a829701140bf80f3024f014408ec0bf050903ce0ae834e8173076c61940458172058c02240899806258c04440b9832a011459887750b123524142804516621dd43be80b9237a150c063800b218a403c1be800311f61c341b792310b860c7c07940e58a962afa05cc029008902261a48a4c808b008c022817f01120a142c5863302d6032403c90d30bba31940c780e5207a02e409383210b6502260118633177a541c0068287004618cc0b986fa8093065c0ec404582fe012402281370d2602240d2802d0246069c0a4801d02be01fc92a84e1001902260bf804502461a4c09b80490016008c14281cf011222dc0c880e7a4aa0bb420280e68113231c4188143039e24a4044815f03c62d9430e8d4d07be0644073925505d9014e066841506190116029800b008a2c0411a8a5f154e0e9455d8619057e03a62a88acc808b4aac029800b01d2011411c8a9d156228e41d28631057e1544561404581d2014c005817f032a0a142cb80d1008a154494083a5057e149c40d40e9a462014c005817f023a09140f086190e1a23ec47c8903188a2f2c3d882eb08a607d43f8881d06ee09140fb85970db203440fd82dd049208f407482c31d72059208ec28503f60474293894d15260074532411d9552047430c8280828307e421884b9096a1f9c13e8514808b2a544a88a31074a186c07782bf11f623e44818555188a2f2c3d882eb08a601140fc411d952a25440128a6680a701240bf8053080a0a14073c58b02da1e3406490e70b660554285811d0639014e0ca804902fe0a143c6817505da0adc91692b7071a328441486090a8a0afa024c00b02fe1b6402481410292069c09b869302461f241628003073620c442d891b01ce069469c83e50296) (ReplayFast.packedGroup 6 0x1449e836714aa292452c8ef5149a1c3434282ff07da23ec48088f91806350c5b78bcb0d06023c2ca836904c20bc4160880703a500ee008800501fe01040a688fb120223e44818c371806350c5e587b10d0a00ec4b08a9d158628e42b383a503aa1a0c0b582a90c5a16540a882610dd100ee47d8c030d0a240c3d888f9179624045b78d43188a0bcc2cb86970c260bfc01d83a50982243425d801d0b2a023c13082f119ba010a01dc045000a23ec601868511f22f2c4808b6f182e350c01d82f30b2e25245168a9500ea05ac05e800a808303fc0b980ff002201040fd8c56808323ec601868512061ec447c8bcb12022dbc62281f705e6165c30982ff03f601041d284c1121a12ec00e8595011e0bc4021c177199d010600290f6803b0e940ea82e10d2e184c0fc801d09420aa438d401d83f2128406c8707058e0cac1788876802b00740af4011808a3b3c008815b02461a5c0dc8149000a088c09c855b02ae0a32008cecf000a0d4c0088015007b001402282dd02d90056767800506a6004400a8037800a011452a887505fe296200ac00500220114767835328961c3447d8c45186e00540ee852d0219009e002804523fe159c5504011a32607ec76781d7000a0d4c022801106ce294477a8064802301146f68115000a0d4c022870d11f6240461b8c031a86009c34286830022256454c84cd157e337414884d10b5d004638688fb18060194002804500223b5a013c005008a2b9455080e3158d00460718f32800b01f4093801102920114002802700fa26240354027800a009c02280110292271403540278022010401b803d232600440028407001605240dc854b026e073c49481f1004e01e201ec0110292011409c8137006e0014025815f058606740fb800b0372152c0ad8535071a1a0c0ec8177063d00de0058011027205240dc854b008a048c0ad81370f920b14234806326f2067405385c5006e078c3418446806f00440d381230b8e171423c880103ee0632013cda7258e0e34024400780860522002c0110146009c0058095007a01f4022815b026e0524002813900d6052434981e30d060dc42e781a7006e057c16181c7033a001c2c085830a5d001e32785510bca09543418685123a246c1e483cb04da224c0de87eb04a2093ca8f846f025606b43e6400580221a4c022807d007a025400580270286028c0f183710b9e17940ad8137034e05243f186950d3e1a7409c803702be0b0c00287470b060544037816b121e20cc13682fd03861f34003852909390016161819d0aa21a7434f86950d2206f4418891b04e6054403787e702d6243c484826d10c6094412780f708de00143e640a3802200f40138095008a05240d9806a804f025401e804500221a4c09b81f30f92052400188310c6e009c0af80fb17ca3f3a04ac011029201140e240438cfa0482020c045041900f60088139008a056c0918137014601040f180810286002c02181490aa21a4c34b81a70586072c0e3819d061e0a8c2e285c707f602542c08431007a05ac053890f110e30ec28a84910bed02560a485510d261a5c0d38255051a24741d5868318760d7c22283f48087057c494828480830a140fb8011027201140ad8123026e10b406881fb039e057c0a1800b0c2a05240ce86930d2e069c2a880d70b02160c020891d1236209c4198c3b04da0b5c6d78683012a05dc69540418c2a1a5c020806f082210c4410816b121e24444438c3b1a8607fc02180a70936145206bc1490aa206743498697034e0954146891d12360eac341882704da0da40bb8d2b01b5028e0088693008a056c0918697026e05240f987c9000603ec48d815f02960662048c66d032101f600881b9027200440484063858a0e6c115401180c62cc4207801080c7018c0ca406787ee0c62031c045166200440318051014601f403380170541028e0088027004501ee161870d01b223ec47c8c4517962d14342801500f5018e955800b01fe018c93080450022008c103855f0e1a23ec47c8c03188a2f2c5a28685065a0054a4e807b80820be4009406d8aa21c345b188fb11f222146018bcb168a11ac0b5804105f210c2031c0111662008c01bc285002f009c06e401396c6222a008c1950022005c0288a5500fa0cd40fd8a1a802300440098155002d004600b801100fa005c19d80508023005c0288013006e01f40fd83350022289201bc017066a0ccc03e80ff00a20c5401b404384b2028c37440378d2e010c001891b172a0f7c2674017806e150a00ac015002e30e201bc01301fe002c01b806314de01ec08f8b01288e0b0c386868316c6036447c8bcb168a1a1459582f91d0900de009807b023e002c031837101fe165c2168613165a1a0c47d890111f2300c6a18c1716de2d14342832d006e040c52194c312ea29e40e5836505860bf4428886d02760ffc1a0806d1b7e035c2fb813311d1040e59688fb18060cb434288f91796311430986830d2e2d8c12a858302060b0c3bb8bb30f89040e59688f9179624045b78c171a8625045148365017b21440bd4037823e49840fb8b2d11f6300c196868511f22f2c4808d430c261a0c1b88597085a1a5c17f8b6304aa160c08189410f3e02f401b4103965a23ec34288f9179624046a18c45020501a617f86130d2e0a4409f8b2d11f6300c34288f9179624045b78d43188a)))) (q (q (ReplayFast.packedGroup 6 0x29fc05f8ccd032e2e6c53e401d842a002a00ac29d0027149c164400f8d6e1bf2004c067042a236c536932905960fcc7e7802b05ae0c0a002c2d5000700140018137034a002402f80508013000c09c8137008a0014007815f029206940058551054a02b409a80a10446258c48a87b10046056c004820703c6058463282a916f203b2007c003001e1a4c28e8008801f1d0c022800302b600140d28137034e052400485e50026057c11380230586003c2b385cf104e20cc02a885b10b2300c5e584c10d0a0b8413782730d06044c3e2401380460114001815b029200140d281370026078c154801510b63f041ef8005029e002200ac00318060072009c003026e052400490c92082009c34883df0f9203540cc40038a8606540118009008a000c103855e8007004c07f8009002a000c1d2800502ba008c38682bf11f619b4020800b0aa2022456286c319b23734019401381fe0054001800502ba008c2e780090bca004c3158aa914ca253416183eb0049004e07f8013001500560058003074a00140ae80230012011401b803d006203fc002815d00060e940058037007a18ac31680090a3a005201ec009057e154428e8acc806f03fc0058023001201143a180130c5a18ac00a80318abe009e864808d18224102009c003074a00140ae870d057e23ec47c89030aae31145e587b10d0a24340ea82e1002500565548027002a290a013c1fb2179005602290e0800700140228aa1000618ac5494003808a0014550800902ba008c38688fb000629ec00a8a63001601ec3368aa7153e32649bd86c300c237340c294c4802b00140ae804515421c3447d8c03152a000c53d800b12c619b41c68a9f0012001428e8011aa7613aa004c045000a002c2a18009002205240d2822302b6048c0af82c30272154418f82a50b8a171c3418685077500460ca8011000a00241718543001601141d28015007a2bea00ac54300220e94002800905c6008c2e7800b004e184c8358683057e23ec48088f9120615442ab8c4516de2d143d8895114ce1a147e58093058600ec00a82d7088e072c5d640278022150c1d28009000a0b8c005804512d22b1c53981830aa214ac161890f057e0a9418f8833014e17142e385e708ea0bf467287dd07d2030a00ac17703610046002800905c6008c2e78543001601141228a9d154225245318613165a0b0c34188fb01b22214342836910d22a5415c80db0a4e029c04e40098012048c022815b029200140d280110a86002c01181390306243c4438827004e005418a8178804f002c0a485510c1202040fd813513f202b40cb851508e6177a00ac045001205240358011002a162400280090292150c0d2800b0272060c4878c3b0246009c3e482790d2200c2013c0150b2e011400280090292150c0d2800b0272060c48a87b1121220f448788270aa2048c0ad8223034e0b1475d806302ce0c7c3ce80a70b8e04d40f281fb0fea00dc0f14015801201140ad8149000a00440a38d69012100260088027008a08ec11c8613002a150c835804900120e341c78535044100260088005008a009c11d82390c2600542a1906b009235a40a3858912022dbc0048221082e09e404c8030801300140228027047608e430980150a8641ac005823d0092193c4808d4311f620fc622825d02ba008c2e782c504ea32a40b382d70a560b7c11f80a703f60cbc004404992022dbc11c80110a86011417282b1055617b4038403785521b8a013c543002a0e94002815d0016009c01b803d95861544a2382be806f009c0088543002a0e94002815d0016184c8358683057e23ec48089030a9615440448b6f0f622afc4a88685082e021c2c4803b0eca00c626489a1019a07042fb848301f9009e2a18015074a00140ae800b008a2b1c2a8944b057d00560088045000a150c122815d15422a7459688fb000629ec0438c03001614dc54a4011800a00440a481a7026e06940918693002a004409b800500ee00443498123027201140ad8149000a088c0d2801d121e242448a8887104e30ec5e587b103aa009c30a8142804f0114002815b0d2e06941708149026e069c342800b0aa2236c21884110d060d9475c80af0e0e05a42328514803b04e40a48005034a04dc0c1800a80230114002803105c6008c2e78011046a297c5808b0f12ea2a9c53c861320d60e94161890111f2240c1e682bf12be03646a18b6f168a1ec434283e70d0600ec1b483651b5e1ffc21881a303960a6466e4011800a00c417180110b2e00dc01e80270092009c018800505c600f401b80230b9e00442cb801d12c22b0c53791fd05860096012800f0a56209c41980a700aa32c409e8858803b0e9400282e30d2e184c835868505fe007414882bf11f624041f583ed0ac615946228d4316de25041b48365095e1ffc25e85f119ba06346674049800a0b8c0228a9d14c63b5c54a861301f601b4034401d874a0014171861320d61a1417f82bf120223e448183eb16de2f2c3d889410d060072013c031000a0b8c01e8037008a25a40138c370087512c3864031808a0014018823506da297c5808b0f154e184c1d282bf008306dc566403b9e4a04c4087836480630114002803b04720b9c11e8031000a0c6c022823b05fe0914120906b12022dbc2ba83df0c2614ac11f80cb0626322428f403b800a03cc179803b008a) (q (ReplayFast.packedGroup 6 0x2400680238c66554a006c7b3006200243618023001a0a2c38688fb18060a6c41f851d00a211b2018c02305161c3447d8c030016003414d8551005725440184023801a031c005802b04a60df40208023154d0106005800d0056094c38688fb18060df448187b111f22f2c36c864f001217940208c1b1f210106033855105721cc493f83e50fa210d426e8277007d00aea8a8008801b00340048041023601543af8009001a0154015900280ab000c1a180b68083002400688ef200600ac4c48b3080570a2c38688f9168a2f2c005864f00523c2447c8b45008100a600485e5161e017c545400d80161b64004802900c2094c006864f0e1a23e45e58b4500aa0df401592be80ab00242f28acd14fe0154533400d8006002403086b106862cc43c685b7017e08148c88ccd1b3a06ec332810528460032031c55101c90186358863b057a2ef481895190a19017e539805585960fcc17d82730505014680187310cfa198c8d98a7304520b2c1194031959a00c453f4041808201cc6178dde806301cc563401b81e2154c1c980aa8013065414280310036512c005870d11f6300c0048551254500ee097854680132cc400485890062006ca258f7d0e1a240c3d889011a8600f401d8218807b2c7454a403b803600f4316868316622a54561895114fe0e541548cff0d0a00ec21e854509ea337201ec01b0062002c57d8ac70c36154401a401b966200244e2805f001200f40288055001645b400d86130761006e386868311f6221460186851a221544235801b0cda0da450e8af914e20b2c04f80da80bf00c402883a080ab000c1a1817880a300245988031008b05d43bc858920564e1482e403d8062002c08b803d0e1a23ec601829b0aa2371a01ecb3103a2002201aca8b19fe2a82018c031032900ce30495528063000c019860900622fa40224033850a00f401a8031008648c4005837d00a2154401940519462299c8d692708087320c001403d80122094598403580520022018c4e70011007600182bd06ae05d42d3808b107500260ca803d001600740048b0115222a9c5878613004703a467f4009803a002c0048961150e2bec039804280130074005803d0012173c011803507ca0bfc4b4944b006100d64a28a8b0c260bfc341868507da07e2011ca7b12922a840398b2c803b002c01e8009003a2c045488aa7159a154467f86090c360804521401d8db2002c01e80551b6200745438a9d14de0e541658ac30aa2258c18f833f121220f401a865d04cd007601e80551b62002c004805f00c20e54011801d0e1a0144484896314ce2b14165935e8047000c02f83950db2173c3278c83004603bc5148a310596258c069890880bf017c001406180060154530894500c200f46d8800b0012320c1a88a2b008a29f447c88e70e760f4c5e58707059a0b3c15a86ad08a61e0a030c003007a01546d8800900bf29ec53182cb11ce320c51640558006002c01e800900aa2a1c54e8ac30aa233fc304852b0402151c50d4055801600f4004805500c2017c00e870d01de182410092131462154419f405f8006002401e800b00aa0184641805e80c329ec4a48a9f0572526418b401d87ca23ec47c8903003a300c5e587b11836236c4b780671946096c25d93ec80ab000c36c800b007a00242e7864f1906015402f80230e1a03bc3048a310bba14ac0ac8a0680470f941ca88fb1206007460187b112c6306c4a8802280bf002c01e894514fe0d44515855111f623e461b861b057e22145e583a70752236c22982eb03f20f6c36f84b90fd6149407b405594f6252451682b90c360afc386839d073e23ec47c8c370f7e2f2c36f88db00ce328c07a837306f101465e58b45056625bc89e85e925060404538403187ca00c2025c003078a3e3a01ec03d24c101268ca8002807b00f4a258003007a00246418045869a2ac43188a38808325040398a72807b002c1be8009166200dc015c2850e1a23e45e5806701a200aca4e403780060d0c05f87ce805723e45a28bcb11f60fcc015850080630bfc3868cff11f2240c00e8bcb0f6225bc011c25b09761efa00ec3e5052d006e2b2839f09890026004801b0472088411780310491002600d8b310b2e00745768af7150a2574536820311f623e45e58b4500120fcc1658bcb168a008c6cb401d803600745808a9114f200c62dd860d059609c200ec01d2461008e17d826f004500761be860d0e1a23ec6218c8d0039008e13985988037008c11e823504422cc401882450512001411782390c1a1c3447c8bcb12de0bfc2dd890116de0bc465189030f6223ec442823d04ba096c005806703ea0c1c13584310fa6234c16984750d1a11dc02384bb003500c605f81aa8047008c0188aed15ee2a6c542895d231a2b0401b8f0b03f61f0a01bc2ff06ba1c32018c02300622c045668a91154e18340db8cfe8063008c0188961150e2a748e58ac328920e543868cff11f2240c14b856317961ec434487d11a72075443984348063183438688fb1886323400e8030806733fc940403180461834386890116de23e45e58cd111f6310c3448c8d0d0e29ec0fc800a80472cc40118ac1017e1f0a011cb3100462b0c05f8c54804f0af400740239662008c5668025817e4832007c0030b6e1e341a1816f001e1eca011c60d0e1a23ec6218c8d1662007400185bb0686) (ReplayFast.packedGroup 6 0x3572006c21d086100261428195003a003c02d802b00b60074004800f001a081c01e8b210052240c3d8855f00163df401082bf071a004402a40218aa20ae43988a31159a008485f405b80b60074007805d825e017a02dc009001e007404185e122a201e46ae8054803b0074007c00f001208b4598400382b2000a02cc0b50005014e992800280a3151c001404fa6c6000a026c2930005012e2338002808f540c0014005800a10ca022d16f000500e69da800280670ba40014031800a0682012c1af0005008e1ab8002802f0d1c001401386b2000a007c19524c2000c00780330006003c011800b001e010c2e786d9002e0034590870d11f22d145e5890116de004c54a895114622aa45338ac30042114c3bb81cb20de2d9438382cf0be9004e2938012802f000c0058009001e010c006834708ce05644f48e6b00a60ba4891819307be0e349d78025123a246c61b8c030e1a258c00b4025833215748b9402181be2a52009c0050e1a23e45e588fb1126300c4428c37001a034400483710aa211ac4b1825f0026114c047802104de0b6c3df86df097212d428a827d012e02c2010c70d11f6300c04788f91796114c4b1825f0aa22214235889300120dc41f691fd11b60502009c00511f6300c4b1825f0aa2221423588f91796224c61b800906e2298c54e802506121ddc46d80470b0610c442483ae801f0654930800d001e094c0108b210e1a240c3d888f9179624045b788fb1662165c004800b00620afc3d9825f03163e646218c8d001a3e449188453002500c600680d10aa2155c15c855512a22b04533868908a60f2c1af83eb04c61fdc0cc816501510086598800f00164984010803d00060d1c00484671cd6032c149815900a60f7c77e82e90a3e0e347ed88cb140a2e3c91886a106dd0086001800d1baa0082012c00504be00241b88a95153a298c2ea877711b60c2408881070b0614541268187086100867858551057215544a88a311582005c561868905de07e2009c3a9037d003e0ca9261001e066ca24400f83f607dc36c800d00da3e440cd8f990e1a23ec6219231191a013a006c195000600241d9800f290200345988c6502ea0d640758055000603241d9948106b2013402f9529025d003e009800f047900767be80391b05004e0068dc7001f004c006c00d18ca000c00483b3166205d43c68049245a0324176400d800600241ac83b310762cc2004c00300120c54007800d0ef6033c00e916f26c604941188269017201e200ec0050012003c0068025019d00360108009062a00740078b2102f20032010c1fb0042003c00485271f220c8c5324021801e44cc004401d801e002400e80170a4e3e4419c8a2e803b002400781fb00d20084004800f03f60144034400f80060034004801d001e37dc2068fd1006201143bc88b5081e04bc49681ef052a52aa022c00f232500c6004801d001e00c4006805909ce012a007c01d0012003c02e401d850a0074006804516610076006801d16610146273800c804b016c006400f8006346c006c009001e00343bd8b21004a00f66ea8002804b0024007800d00c62c843bd806500a1005e0338a94801b0a14001801721a2002400781fb00d20034010c35500420d541e1861f28e5008633e846c802f002400781fb00d200341aa80210646487401e400f8006002418a800f0f9e0094004801700bb01742938a2f064e299202ecdd3146100ee00183c52981005e007803b002e2cc201dc00f004a003401d8002809719f450f833d147900e62938f62804b06541428b31001e00540068054802b000c0da81750096178426184c70b6201e477e82430211003e00a800d801a0094007800300122c8403490d103350096001800d00120c5401c8df71abe319402e8b310f1a05d4012405d844a0c9c12440398006003c31d82bd00ba01bc3c68039028a1c02037c009001a0174037800f040e02ca037c249065208fa02ec00d00120c5401a8b30801b000c02e800f001200346ea877a80bb003c004831500ba1aec10b4059844a0cf411f400f801e0164004806d9f220c8ca4e4069848a0c8c1244059801e0024598805900ca1dea033c3391461019600182932a0601fc2134063848a0ce4112405180120384005806300124c5c76e9015067215e451a400f801e0652018ca37067a2862007c00316621e3400483150062003c6fb8d5f02ea3194012c0eb01920bb415b846308c20e341e283df01f220a2007c00300622cc43c680090b6e00dc08c82f5001e1bdc15b86b5004900c65988009062a00c401a90bd14ce0ca450940358006169c41d803502a610ac1e2850b1b4100d60018457107500c60018c83057a003c598402580064f7c20d400d80060d140fd8039018a01e2004c195001a002401280310057010402a4025804a0034018802911f6300c005802b12c648ec0018009001a00c401488fb001600ac2a8802521a2157c01a888508d60142030c63300bf554c0014025966200c4004802513120152022c045050900a600182110e1900960018031001a0024868855f0e1a0094005802b06fa4924001800d001243442af870d11f61544442846b11f22d145e5802900e64afa012c0030062003400490d10abe1c345988025001501567be866d06dd009647d88850056154423580251efa0146039837c8083021400140318006))) (q (q (ReplayFast.packedGroup 5 0x40088009000e0014007806b001a00040088009000e01ac09c80830bc2454400585510cce08a40fe8009002200140af800f034a1f240cf839507c2306c6788232801b08240f8800c802b00240018c730349001e0018009000d003e0008009002201ac00080090436050c02e8009027214840dc80150575001600080090016086c0028001025e0144142400580120044022804f042604e4050838d08e61544633896280070624000c00100c200240b18009002200140018693000206940af800b0242029433986b12a2a030400785810b0655640048011000a000c0d2815f0272002c2a880010bca1b643e4819f053e306c01f890f1066378a007c0090022005c09c4003850a004400480a5000205fc02b86b12ab21f2463280c70d2600140af800b0272012400180c903823614840802e800b000401e8284800300240b18009005a00140078000801b00e403c40058012004400580010f9204e42a88005034a306c021809b121e078c419824b00ca0a12002c0090002010c0f1800b02721f24349812302fe00dc0af814318ca00240e582bb000700443c6801302ea012405d80c9060a0bb441882b7180653e42314001850a002400e8011001a008c0d2812302421a4c0bf800503c6184434482ef02721a1c00585510006057c060822712fa1a4400086ab04ae00642c1843106ca023c1d4890f02160bda00cc00900221a4c00bc263037a246a001c0090246005c02680cb008e012c0018c651dfa03ac28f83df182200cc0b88483061645540c840058012008c0d2812302421a4c0fb81fb02be002c00285830b02002409c81210b76050c30781df082210c43ff801d00221a2410e808f0752243c18f88bf059a00c45cd40058022002409c81fb02be07dc2dd8263123a246c3448687117e09b4601801f059a023c00280190286183c2ec400d8012004400e801b026a048434981230046069400681e30d121f241f2839502721a1c005855112c60a7c80a89150d56160c3d8875c80370024006817f0b2e1f2401181210d26034403280110012069409181e305de0f941ca815f0182092c4be883110661aac41f885d025a35f2006c009024604840118027026a002c008801d001204e434981a50f920e542a88963053e405448a86ab0d5a160c00d800c804f00240088139004606943e48395024604842dd81fb033e0c7c0054023801205fc011802d01ce0a12011c0090046078c3e4817f024604842dd8693023a057c0cf83f3039609ac1688831064a0c1409a80bb18ca0122011c17f0046009c01a8284804f009c0084021801200b200ec009034d00460048148801f01e427080531a7e) (ReplayFast.packedGroup 2 0x21644198c03179609bc13987110271003e142800102fe001463280070026012402c80c92a3e00ec03c802500a600cc47e91510986495c33282431df90036008800900021a4c3e4800503c600340d283e5072a002c09c902f122a1ec400a803d0269003608e817e800b000c0088001001219f410381208003)) (q (ReplayFast.packedGroup 1 0x1e401c8247027207a40f38429044e030479e400d8002001c02080030022007400487c9000a078c349800d02be067c1f9800f034a03047d9885d10b6) (ReplayFast.packedGroup 0 0x8400080070082000c0008009002200140f1800f034a0aa400680070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h105 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,Z4012,Z962,Z962⟩,Z1561,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),(R Z4081 u109 109),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R (R Z1743 u97 97) u100 100) u106 106),(R u54 Z2766 54)⟩,⟨⟨Z633,Z3862,Z633,Z633⟩,⟨(R Z1346 u59 59),Z4157,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2033,(R Z2911 u118 118)⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2396,Z3304⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4029,Z1000,Z1000⟩,Z1581,Z2659⟩,⟨⟨Z421,Z3752,Z421,Z421⟩,⟨Z1172,Z4098,Z1172,Z1172⟩,Z1857,Z2817⟩,⟨⟨(R u70 Z673 70),Z3885,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u44 Z2234 44),(R u57 Z3112 57)⟩,⟨⟨Z866,(R Z3962 u109 109),Z866,Z866⟩,Z1492,(R Z2459 u64 64),Z3323⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3593,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,Z1615,Z2686⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨Z1213,(R Z4116 u106 106),Z1213,Z1213⟩,(R u70 Z1940 70),Z2841⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1400,(R Z2301 u41 41),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z898,Z3978,Z898,Z898⟩,Z1516,(R u57 Z2497 57),Z3378⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z559,Z3827,Z559,Z559⟩,⟨(R Z1293 u58 58),Z4141,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),Z2865⟩,⟨⟨Z758,Z3927,Z758,Z758⟩,Z1417,Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z931,(R Z3994 u106 106),Z931,Z931⟩,Z1535,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z4016,Z973,Z973⟩,Z1565,Z2647⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3712,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1758,(R u54 Z2771 54)⟩,⟨⟨(R u6 Z642 6),Z3873,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4161,Z1365,Z1365⟩,Z2045,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2414 107),Z3308⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4033,Z1004,Z1004⟩,Z1585,Z2663⟩,⟨⟨Z433,Z3759,Z433,Z433⟩,⟨Z1181,(R (R Z4102 u100 100) u106 106),Z1181,Z1181⟩,(R Z1875 u5 5),Z2821⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u44 Z2238 44),(R u57 Z3122 57)⟩,⟨⟨Z873,Z3966,Z873,Z873⟩,Z1497,Z2471,Z3331⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3599,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4050,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1621,(R Z2697 u100 100)⟩,⟨⟨(R u107 Z507 107),Z3787,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u57 Z1226 57),(R Z4120 u106 106),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1952 u118 118),Z2846⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,Z2331,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z905,Z3982,Z905,Z905⟩,Z1520,(R u57 Z2505 57),Z3385⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3635,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),(R Z4068 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z577 u108 108),Z3832,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4145,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),(R Z2884 u64 64)⟩,⟨⟨Z771,Z3931,Z771,Z771⟩,Z1421,Z2369,Z3292⟩,⟨⟨Z939,Z4000,Z939,Z939⟩,Z1540,Z2601,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z977,(R Z4020 u100 100),Z977,Z977⟩,Z1570,Z2651⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3730,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1801 44),Z2806⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z4165,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2062 u100 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,(R u107 Z2425 107),Z3312⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,(R Z4037 u106 106),Z1022,Z1022⟩,Z1592,Z2667⟩,⟨⟨Z442,Z3764,Z442,Z442⟩,⟨Z1189,(R Z4107 u100 100),Z1189,Z1189⟩,Z1905,Z2833⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u44 Z2242 44),(R u54 Z3178 54)⟩,⟨⟨Z882,Z3970,Z882,Z882⟩,Z1505,(R Z2483 u108 108),Z3339⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3608,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4055,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1627,(R u54 Z2701 54)⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,⟨(R u57 Z1234 57),(R Z4133 u109 109),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2855⟩,⟨⟨(R u71 Z730 71),(R Z3917 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z916,Z3986,Z916,Z916⟩,Z1526,Z2545,Z3403⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1661 u41 41),(R u54 Z2757 54)⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,⟨(R Z1321 u122 122),Z4149,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2893⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1428,(R (R Z2378 u106 106) u109 109),Z3296⟩,⟨⟨Z948,Z4004,Z948,Z948⟩,Z1546,(R Z2615 u59 59),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4025,Z986,Z986⟩,Z1575,Z2655⟩,⟨⟨(R u1 Z376 1),Z3739,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z4094,Z1158,Z1158⟩,(R u44 Z1808 44),Z2812⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R u107 (R u105 Z2209 105) 107),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z847,(R Z3956 u100 100),Z847,Z847⟩,Z1487,(R u44 Z2436 44),Z3318⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3581,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,(R Z1611 u64 64),Z2678⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3773,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨Z1200,(R Z4111 u100 100),Z1200,Z1200⟩,(R u54 (R u6 Z1924 6) 54),Z2837⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,Z2280,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z892,Z3974,Z892,Z892⟩,Z1511,(R Z2487 u108 108),Z3372⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3614,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4059,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1634,(R u54 Z2707 54)⟩,⟨⟨(R u44 Z534 44),Z3823,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1274,(R Z4137 u109 109),Z1274,Z1274⟩,(R u7 Z1976 7),Z2859⟩,⟨⟨Z745,Z3923,Z745,Z745⟩,Z1413,Z2340,Z3247⟩,⟨⟨Z925,Z3990,Z925,Z925⟩,Z1531,(R Z2565 u58 58),Z3417⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1122 7),Z4076,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,(R u54 Z2761 54)⟩,⟨⟨(R Z602 u5 5),Z3858,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1339,Z4153,Z1339,Z1339⟩,Z2019,(R Z2907 u118 118)⟩,⟨⟨Z789,Z3939,Z789,Z789⟩,Z1453,Z2385,Z3300⟩,⟨⟨Z952,Z4008,Z952,Z952⟩,Z1552,(R Z2620 u59 59),Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z964,Z4013,Z964,Z964⟩,Z1562,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3696,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u54 Z2767 54)⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z4158,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2034,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1476 u89 89) u125 125),Z2398,Z3305⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z1001,Z4030,Z1001,Z1001⟩,Z1582,Z2660⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,⟨Z1174,Z4099,Z1174,Z1174⟩,Z1860,Z2818⟩,⟨⟨(R u70 Z674 70),Z3886,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,(R u44 Z2235 44),(R u57 Z3116 57)⟩,⟨⟨Z868,Z3963,Z868,Z868⟩,Z1493,Z2463,Z3325⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3595,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,Z1617,Z2688⟩,⟨⟨(R Z496 u43 43),Z3783,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 Z1220 57),(R Z4117 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),Z2843⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R Z2302 u41 41),Z3211⟩,⟨⟨Z900,Z3979,Z900,Z900⟩,Z1517,(R u57 Z2499 57),Z3380⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4142,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2869⟩,⟨⟨Z760,Z3928,Z760,Z760⟩,Z1418,Z2346,(R Z3262 u123 123)⟩,⟨⟨Z933,(R Z3997 u109 109),Z933,Z933⟩,Z1537,(R (R Z2593 u118 118) u122 122),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z4017,Z974,Z974⟩,Z1566,Z2648⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3713,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1768 u43 43),(R u54 Z2776 54)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4162,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2051,Z3052⟩,⟨⟨(R u1 Z808 1),Z3949,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2415 107),Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1009,Z4034,Z1009,Z1009⟩,Z1586,Z2664⟩,⟨⟨Z434,Z3760,Z434,Z434⟩,⟨Z1184,(R (R Z4104 u100 100) u109 109),Z1184,Z1184⟩,Z1881,Z2823⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,Z1386,(R u44 Z2239 44),(R u57 Z3123 57)⟩,⟨⟨Z875,Z3967,Z875,Z875⟩,Z1499,Z2476,Z3333⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4051 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,(R Z2698 u100 100)⟩,⟨⟨(R u107 Z510 107),Z3789,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u57 Z1229 57),(R Z4121 u106 106),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,Z2847⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,Z2332,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z907,Z3983,Z907,Z907⟩,Z1522,(R u57 Z2506 57),Z3386⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3641,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),(R u54 Z2754 54)⟩,⟨⟨(R Z578 u108 108),Z3833,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4146,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2890⟩,⟨⟨Z772,Z3932,Z772,Z772⟩,Z1422,Z2371,Z3293⟩,⟨⟨Z942,Z4001,Z942,Z942⟩,Z1541,Z2607,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,(R Z4021 u106 106),Z978,Z978⟩,Z1571,Z2652⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3733,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4090 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2807⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4166,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u44 Z2130 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3953,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,(R u107 Z2427 107),Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4039 u109 109),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1595,Z2674⟩,⟨⟨Z443,Z3765,Z443,Z443⟩,⟨Z1193,(R Z4108 u100 100),Z1193,Z1193⟩,(R u6 Z1909 6),Z2834⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,(R u44 Z2243 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z884,Z3971,Z884,Z884⟩,Z1508,(R Z2484 u108 108),Z3341⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3610,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4056,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1629,(R u54 Z2703 54)⟩,⟨⟨Z528,Z3810,Z528,Z528⟩,⟨(R u57 Z1235 57),(R Z4134 u109 109),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2856⟩,⟨⟨(R u71 Z732 71),(R Z3918 u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2336,(R Z3237 u59 59)⟩,⟨⟨Z919,Z3987,Z919,Z919⟩,Z1528,(R u54 Z2547 54),Z3412⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4073,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1693,(R u54 Z2758 54)⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,⟨Z1322,Z4150,Z1322,Z1322⟩,Z2005,Z2902⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1434,(R (R Z2380 u106 106) u109 109),Z3297⟩,⟨⟨Z949,Z4005,Z949,Z949⟩,Z1547,(R Z2616 u59 59),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4026,Z987,Z987⟩,Z1576,Z2656⟩,⟨⟨(R u1 Z379 1),Z3742,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,(R u44 Z1810 44),Z2813⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1378,(R u107 (R u105 Z2211 105) 107),(R u57 Z3106 57)⟩,⟨⟨Z856,(R Z3957 u106 106),Z856,Z856⟩,Z1488,(R u44 Z2440 44),Z3319⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3582,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,(R Z1612 u64 64),Z2680⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,⟨Z1204,(R Z4112 u100 100),Z1204,Z1204⟩,(R u54 (R u6 Z1925 6) 54),Z2838⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,(R Z2297 u41 41),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z894,Z3975,Z894,Z894⟩,Z1512,(R u57 Z2490 57),Z3373⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3615,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,Z2712⟩,⟨⟨(R u44 Z540 44),Z3824,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1277,(R Z4138 u109 109),Z1277,Z1277⟩,(R u7 Z1977 7),(R u54 Z2860 54)⟩,⟨⟨Z749,Z3924,Z749,Z749⟩,Z1414,Z2341,Z3257⟩,⟨⟨Z926,(R Z3991 u100 100),Z926,Z926⟩,Z1532,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3422⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3680,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1124 7),Z4077,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,(R u54 Z2762 54)⟩,⟨⟨Z609,Z3859,Z609,Z609⟩,⟨Z1343,Z4154,Z1343,Z1343⟩,Z2023,(R Z2908 u118 118)⟩,⟨⟨Z791,Z3941,Z791,Z791⟩,Z1454,Z2386,Z3301⟩,⟨⟨Z953,Z4009,Z953,Z953⟩,Z1553,Z2626,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z4014,Z966,Z966⟩,Z1563,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3708,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R u54 Z2768 54)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),Z4159,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2039,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),(R Z2404 u43 43),Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4031,Z1002,Z1002⟩,Z1583,Z2661⟩,⟨⟨Z425,Z3757,Z425,Z425⟩,⟨Z1176,Z4100,Z1176,Z1176⟩,Z1863,Z2819⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R u44 Z2236 44),(R u57 Z3117 57)⟩,⟨⟨Z870,Z3964,Z870,Z870⟩,Z1494,Z2464,Z3327⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,Z4048,Z1045,Z1045⟩,Z1619,Z2691⟩,⟨⟨(R Z498 u43 43),Z3784,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u57 Z1223 57),(R Z4118 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2844⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2329,Z3227⟩,⟨⟨Z902,Z3980,Z902,Z902⟩,Z1518,(R u57 Z2502 57),Z3382⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3629,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),(R Z4065 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1644 1),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z575 u108 108),Z3829,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1295 u58 58),Z4143,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),(R u54 Z2871 54)⟩,⟨⟨Z761,Z3929,Z761,Z761⟩,Z1419,Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z935,(R Z3998 u109 109),Z935,Z935⟩,Z1538,Z2594,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z4018,Z975,Z975⟩,Z1567,Z2649⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3726,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1789 107),(R u54 Z2777 54)⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4163,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2059 u100 100),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,Z2416,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z4035,Z1013,Z1013⟩,Z1587,Z2665⟩,⟨⟨Z437,Z3762,Z437,Z437⟩,⟨Z1186,(R Z4105 u100 100),Z1186,Z1186⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2824⟩,⟨⟨(R u7 Z688 7),Z3899,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,(R u44 Z2240 44),(R u57 Z3124 57)⟩,⟨⟨Z878,Z3968,Z878,Z878⟩,Z1500,Z2477,Z3335⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3603,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,(R Z4052 u106 106),Z1057,Z1057⟩,Z1624,(R Z2699 u100 100)⟩,⟨⟨(R u107 Z519 107),Z3792,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1231 57),(R Z4122 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),Z2849⟩,⟨⟨(R u71 Z727 71),(R Z3915 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,Z2333,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z911,Z3984,Z911,Z911⟩,Z1523,Z2511,Z3388⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3644,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1105 u118 118),Z4070,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u1 Z1656 1),(R u54 Z2755 54)⟩,⟨⟨(R Z579 u108 108),Z3835,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4147,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2891⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,Z1423,(R (R Z2376 u106 106) u109 109),Z3294⟩,⟨⟨Z945,Z4002,Z945,Z945⟩,Z1543,Z2610,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,(R Z4023 u109 109),Z979,Z979⟩,Z1572,Z2653⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),(R Z4091 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1804 44),Z2808⟩,⟨⟨Z656,Z3879,Z656,Z656⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R (R Z2142 u41 41) u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3954,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1485,(R Z2432 u109 109),Z3316⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4040,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),Z2675⟩,⟨⟨Z459,Z3769,Z459,Z459⟩,⟨Z1196,(R Z4109 u100 100),Z1196,Z1196⟩,(R u54 (R u6 Z1915 6) 54),Z2835⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u44 (R Z2247 u43 43) 44),Z3200⟩,⟨⟨Z886,Z3972,Z886,Z886⟩,Z1509,Z2485,Z3352⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3611,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1630,(R u54 Z2704 54)⟩,⟨⟨Z529,Z3816,Z529,Z529⟩,⟨Z1269,(R Z4135 u109 109),Z1269,Z1269⟩,(R u7 Z1971 7),Z2857⟩,⟨⟨Z735,(R Z3921 u109 109),Z735,Z735⟩,Z1411,Z2337,Z3245⟩,⟨⟨Z921,Z3988,Z921,Z921⟩,Z1529,(R u54 Z2548 54),Z3413⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3658,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,(R u54 Z2759 54)⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,⟨Z1327,Z4151,Z1327,Z1327⟩,Z2011,Z2904⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,Z1450,Z2382,Z3298⟩,⟨⟨Z950,Z4006,Z950,Z950⟩,Z1549,(R Z2618 u59 59),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3545,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z4027,Z992,Z992⟩,Z1578,Z2657⟩,⟨⟨(R u1 Z385 1),Z3746,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1168,Z4096,Z1168,Z1168⟩,Z1822,Z2814⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1379,(R u107 Z2214 107),(R u57 Z3110 57)⟩,⟨⟨Z860,(R Z3958 u106 106),Z860,Z860⟩,Z1490,(R u44 Z2442 44),Z3320⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3589,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R Z1613 u64 64),Z2682⟩,⟨⟨Z477,Z3776,Z477,Z477⟩,⟨Z1207,(R (R Z4114 u106 106) u109 109),Z1207,Z1207⟩,(R u70 Z1935 70),Z2839⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R Z2299 u41 41),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z896,Z3976,Z896,Z896⟩,Z1513,(R u57 Z2493 57),Z3375⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3616,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4061,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1636,Z2713⟩,⟨⟨(R u44 Z542 44),Z3825,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1291 u58 58),(R Z4139 u109 109),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),(R u54 Z2862 54)⟩,⟨⟨Z751,Z3925,Z751,Z751⟩,Z1415,Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z928,(R Z3992 u100 100),Z928,Z928⟩,Z1533,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3424⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3684,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1126 7),(R Z4078 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,(R u54 Z2764 54)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3860,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R Z1344 u59 59),Z4155,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2025,(R Z2909 u118 118)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1456,Z2390,Z3302⟩,⟨⟨Z955,Z4010,Z955,Z955⟩,Z1555,Z2630,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,Z4015,Z972,Z972⟩,Z1564,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3710,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u54 Z2770 54)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,Z2040,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R u107 Z2413 107),Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4032,Z1003,Z1003⟩,Z1584,Z2662⟩,⟨⟨Z431,Z3758,Z431,Z431⟩,⟨Z1178,Z4101,Z1178,Z1178⟩,Z1869,Z2820⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u44 Z2237 44),(R u57 Z3118 57)⟩,⟨⟨Z872,Z3965,Z872,Z872⟩,Z1496,Z2465,Z3328⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3598,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,Z1620,(R Z2696 u100 100)⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,⟨(R u57 Z1225 57),(R Z4119 u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2845⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,Z2330,Z3231⟩,⟨⟨Z903,Z3981,Z903,Z903⟩,Z1519,(R u57 Z2503 57),Z3384⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3633,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1095 70),(R Z4066 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z576 u108 108),Z3830,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1306,Z4144,Z1306,Z1306⟩,(R u71 Z1994 71),(R u54 Z2875 54)⟩,⟨⟨Z769,Z3930,Z769,Z769⟩,Z1420,Z2351,Z3291⟩,⟨⟨Z937,Z3999,Z937,Z937⟩,Z1539,Z2598,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3512,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z976,Z4019,Z976,Z976⟩,Z1569,Z2650⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3729,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1795 u97 97) u100 100),(R u54 Z2778 54)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4164,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z2060 u100 100),Z3096⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,Z2418,Z3311⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,(R Z4036 u100 100),Z1019,Z1019⟩,Z1589,Z2666⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,⟨Z1187,(R Z4106 u100 100),Z1187,Z1187⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),Z2829⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,(R u44 Z2241 44),Z3158⟩,⟨⟨Z880,Z3969,Z880,Z880⟩,Z1502,(R Z2482 u108 108),Z3337⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3606,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),(R Z4054 u109 109),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1625,Z2700⟩,⟨⟨(R Z521 u73 73),Z3803,(R Z521 u73 73),(R Z521 u73 73)⟩,⟨(R u57 Z1232 57),(R Z4132 u109 109),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1965 7),Z2850⟩,⟨⟨(R u71 Z729 71),(R Z3916 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,Z2334,(R Z3235 u64 64)⟩,⟨⟨Z913,Z3985,Z913,Z913⟩,Z1525,Z2541,Z3390⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3645,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,(R u1 Z1659 1),(R u54 Z2756 54)⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4148,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2003 71),Z2892⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,Z1427,(R (R Z2377 u106 106) u109 109),Z3295⟩,⟨⟨Z947,Z4003,Z947,Z947⟩,Z1544,Z2613,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,Z4024,Z984,Z984⟩,Z1573,Z2654⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),(R Z4093 u109 109),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2811⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R u107 (R u105 Z2207 105) 107),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z845,(R Z3955 u100 100),Z845,Z845⟩,Z1486,Z2435,Z3317⟩⟩,⟨⟨⟨Z163,Z3579,Z163,Z163⟩,⟨Z1031,Z4041,Z1031,Z1031⟩,(R Z1610 u64 64),Z2677⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3771,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨Z1198,(R Z4110 u100 100),Z1198,Z1198⟩,(R u54 (R u6 Z1921 6) 54),Z2836⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u44 Z2249 44),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z889,Z3973,Z889,Z889⟩,Z1510,(R Z2486 u108 108),Z3353⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1633,(R u54 Z2706 54)⟩,⟨⟨(R u44 Z531 44),Z3817,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1271,(R Z4136 u109 109),Z1271,Z1271⟩,(R u7 Z1974 7),Z2858⟩,⟨⟨Z739,(R Z3922 u109 109),Z739,Z739⟩,Z1412,Z2339,Z3246⟩,⟨⟨Z924,Z3989,Z924,Z924⟩,Z1530,(R u54 Z2554 54),Z3415⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1120 7),Z4075,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R u54 Z2760 54)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1336,Z4152,Z1336,Z1336⟩,Z2017,(R Z2906 u118 118)⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1451,Z2384,Z3299⟩,⟨⟨Z951,Z4007,Z951,Z951⟩,Z1550,(R Z2619 u59 59),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3546,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z4028,Z998,Z998⟩,Z1579,Z2658⟩,⟨⟨(R Z391 u41 41),Z3749,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1170,Z4097,Z1170,Z1170⟩,Z1852,Z2815⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z863,(R Z3961 u109 109),Z863,Z863⟩,Z1491,(R u44 Z2448 44),Z3321⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3591,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,Z1614,Z2684⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,⟨Z1210,(R Z4115 u106 106),Z1210,Z1210⟩,(R u70 Z1938 70),Z2840⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1399,Z2300,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z897,Z3977,Z897,Z897⟩,Z1514,(R u57 Z2496 57),Z3376⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3617,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4062,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1637,Z2726⟩,⟨⟨Z548,Z3826,Z548,Z548⟩,⟨(R Z1292 u58 58),Z4140,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1979,(R u54 Z2863 54)⟩,⟨⟨Z755,Z3926,Z755,Z755⟩,Z1416,Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z929,(R Z3993 u106 106),Z929,Z929⟩,Z1534,(R (R Z2591 u113 113) u122 122),Z3425⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),(R Z4079 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R Z1741 u97 97) u100 100) u106 106),(R u54 Z2765 54)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3861,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨(R Z1345 u59 59),Z4156,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2028,Z2910⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2392,Z3303⟩,⟨⟨Z956,Z4011,Z956,Z956⟩,Z1558,Z2639,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
