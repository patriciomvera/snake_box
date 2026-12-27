import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 12685025453) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 5570207763) (lf 1785863) (lf 5570207763) (lf 5570207763)) (lf 105016045559963) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 6241361941) (lf 13423149128) (lf 6241361941) (lf 6241361941)) (lf 55531042021443) (lf 123710025212113) (lf 3195139)) (node (node (lf 8412490009117514285188) (lf 16644751446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 113813212455107) (lf 132506789388489) (lf 3342663))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 117110136283283) (lf 17046683655) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665325) (lf 123709890977949) (lf 141303956185305)) (node (node (lf 4228112407) (lf 1786036) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 9445746397715736690848) (lf 3178765)) (node (node (lf 128104447402149) (lf 138553498501216) (lf 128104447402149) (lf 128104447402149)) (lf 6241755205) (lf 61030211084331) (lf 3424597))) (node (node (node (lf 630813) (lf 1785861) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 1540278906820018198) (lf 140203907735727)) (node (node (lf 963857191877664902) (lf 15033171985) (lf 963857191877664902) (lf 963857191877664902)) (lf 8523341871) (lf 9298167940976811278492) (lf 210015244632158)) (node (node (lf 123705863954589) (lf 128655343566906) (lf 123705863954589) (lf 123705863954589)) (lf 98531217785703672605851654) (lf 130307766132933) (lf 3277077)) (node (node (lf 10994520702001000833058) (lf 139653681234026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436465223) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 319511) (lf 119311307448473) (lf 141303419363561)) (node (node (lf 120407060603027) (lf 1474712) (lf 120407060603027) (lf 120407060603027)) (lf 499761) (lf 140202699612375) (lf 141304359002361)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 119311039013061) (lf 16040927463) (lf 3178801)) (node (lf 1053944579064422562) (lf 1712209) (lf 110016824881924623630434348) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 82814444134824463330082835) (lf 15301640199) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104466222637210) (lf 53332555767885) (lf 679987)) (node (node (lf 12684861595) (lf 15033761888) (lf 12684861595) (lf 12684861595)) (lf 55531042086981) (lf 141302345490649) (lf 3293443)) (node (node (lf 56628003266595) (lf 15302606948) (lf 56628003266595) (lf 56628003266595)) (lf 129207314784459) (lf 128108474212521) (lf 3457353))) (node (node (node (lf 319495) (lf 1245189) (lf 319495) (lf 319495)) (lf 16040452267) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 117110136348821) (lf 1376401) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021021) (lf 139103053766861) (lf 208915598770236)) (node (node (lf 12819112095) (lf 15704948842) (lf 12819112095) (lf 12819112095)) (lf 8412670172895966150788) (lf 6778806339) (lf 3293453)) (node (node (lf 128104447385737) (lf 131956697071716) (lf 128104447385737) (lf 128104447385737)) (lf 13758980293) (lf 13355929156955920744490) (lf 3408215))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 1080961228892078224) (lf 14967038103) (lf 140203773485231)) (node (node (lf 119307280490633) (lf 15435874321) (lf 119307280490633) (lf 119307280490633)) (lf 69823216705567) (lf 69825498701911) (lf 1720444884026638398)) (node (node (lf 1008894837821505680) (lf 139650460008506) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7896134315035445444742) (lf 129757943210180) (lf 3244315)) (node (node (lf 129204361732267) (lf 16913465468) (lf 129204361732267) (lf 129204361732267)) (lf 6375989319) (lf 59930565189709) (lf 3457381))) (node (node (node (lf 1187857) (lf 1245191) (lf 1187857) (lf 1187857)) (lf 4228177943) (lf 136904298930329) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 14362542166) (lf 120409073868947) (lf 120409073868947)) (lf 4765294659) (lf 8265145767599913156766) (lf 141304358904033)) (node (node (lf 1315075282931302404) (lf 126458065109076) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 128106595131529) (lf 1071984270166769830) (lf 3359035)) (node (lf 4094009387) (lf 53331750395977) (lf 132507057873101) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 5704933443) (lf 1957999)) (node (node (lf 84672462880915) (lf 15704342535) (lf 84672462880915) (lf 84672462880915)) (lf 1548349) (lf 68725987057693) (lf 2040023)) (node (node (lf 14832378013) (lf 16107503728) (lf 14832378013) (lf 14832378013)) (lf 117111478853827) (lf 123709890961617) (lf 3449251)) (node (node (lf 96218610196643) (lf 2031834) (lf 96218610196643) (lf 96218610196643)) (lf 981897982156300482) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 1368199) (lf 1474693) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 118761551593620) (lf 110620845065368920025317422)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 1135011022429913260) (lf 123709890928797) (lf 141304224653501)) (node (node (lf 14966579355) (lf 17047126142) (lf 14966579355) (lf 14966579355)) (lf 56629748359235) (lf 6913024035) (lf 3244303)) (node (node (lf 8560081976655523119240) (lf 128658296356966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14832771277) (lf 131407411765419) (lf 3277149))) (node (node (node (lf 385055) (lf 15704563818) (lf 385055) (lf 385055)) (lf 3959840803) (lf 119311441764505) (lf 9372026984762097385646)) (node (node (lf 972861642219094152) (lf 16107315312) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 69825364418639) (lf 17249067199)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 3195173)) (node (lf 102816082649251) (lf 16040730831) (lf 68727060930661) (lf 3424615))) (node (node (node (lf 663569) (lf 1474695) (lf 663569) (lf 663569)) (lf 34638710399019) (lf 9150593986187843141784) (lf 141303419314385)) (node (node (lf 981886983818403986) (lf 15436284006) (lf 981886983818403986) (lf 981886983818403986)) (lf 6644359235) (lf 53332690051153) (lf 141303956250849)) (node (node (lf 99517413499043) (lf 138552693194836) (lf 99517413499043) (lf 99517413499043)) (lf 7969930299079227113608) (lf 128108608659625) (lf 3350935)) (node (lf 4094009381) (lf 101553310987325458780586000) (lf 130307900350637) (lf 3482023)))) (node (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (lf 7449468967) (lf 1744981) (lf 69826572574823)) (node (node (lf 99516071190675) (lf 2031623) (lf 99516071190675) (lf 99516071190675)) (lf 68723570860077) (lf 12839492374438441746460) (lf 139654621610198)) (node (node (lf 8117414157133615939732) (lf 12483723322) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377182403) (lf 9445746397716005191888) (lf 3383707)) (node (node (lf 783718705347707014) (lf 126458870415456) (lf 783718705347707014) (lf 783718705347707014)) (lf 6241755211) (lf 9150634525732254580904) (lf 3211601))) (node (node (node (lf 110512261243017) (lf 14227767301) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914795126800) (lf 52232641470535) (lf 132507192090799)) (node (node (lf 87421443301523) (lf 14362001425) (lf 87421443301523) (lf 87421443301523)) (lf 1564735) (lf 139103053717661) (lf 140754468700348)) (node (node (lf 8191210140627843104918) (lf 14631256122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 47834057990211) (lf 1603340847750594596) (lf 3522835)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 15906611405) (lf 129758144315562) (lf 3375457))) (node (node (node (lf 1695889) (lf 2031749) (lf 1695889) (lf 1695889)) (lf 12617949332) (lf 123709622493385) (lf 1657386792662171696)) (node (node (lf 32437673631771) (lf 16912621692) (lf 32437673631771) (lf 32437673631771)) (lf 139650795946142) (lf 123710025195727) (lf 17114718399)) (node (node (lf 6644129827) (lf 131954818023496) (lf 6644129827) (lf 6644129827)) (lf 1477220814650114056) (lf 1612349146651181094) (lf 3162411)) (node (lf 837765199746654370) (lf 14966972615) (lf 68727060930605) (lf 3391851))) (node (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 11584834534455803985946) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 4093878299) (lf 16912679036) (lf 4093878299) (lf 4093878299)) (lf 13624729795) (lf 12986944728738600452128) (lf 1157564758855909600)) (node (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 136904835915977) (lf 3195205)) (node (lf 11611234469) (lf 132505178595529) (lf 132507057823949) (lf 3473779))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 1812127763) (lf 1785991) (lf 1812127763) (lf 1812127763)) (lf 103916399583387) (lf 120960977551514) (lf 9445818463007429755056)) (node (node (lf 6241624093) (lf 14228455508) (lf 6241624093) (lf 6241624093)) (lf 46734412161093) (lf 141302345490653) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 120410416455883) (lf 132506789388457) (lf 3375433))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665309) (lf 121510733455565) (lf 140754200363224)) (node (node (lf 6375858207) (lf 15033860192) (lf 6375858207) (lf 6375858207)) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 3195149)) (node (node (lf 128104984289447) (lf 139653010145376) (lf 128104984289447) (lf 128104984289447)) (lf 7315497029) (lf 59930565173291) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 1785989) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 797232803100295312) (lf 1540282755446259734) (lf 131407411994831)) (node (node (lf 963857191810515078) (lf 15033573472) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341855) (lf 9298167940976408625308) (lf 210015244632126)) (node (node (lf 123705863954585) (lf 131953878499386) (lf 123705863954585) (lf 123705863954585)) (lf 113812943986883) (lf 130307766132901) (lf 3227927)) (node (node (lf 10994736874783114616866) (lf 16644964464) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6376005711) (lf 62129722712141) (lf 3375461))) (node (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 4228276263) (lf 136903762026649) (lf 132507192074449)) (node (node (lf 120409073885339) (lf 12483493946) (lf 120409073885339) (lf 120409073885339)) (lf 499745) (lf 122610245099679) (lf 141304359002353)) (node (node (lf 93469629776035) (lf 14631469140) (lf 93469629776035) (lf 93469629776035)) (lf 128107132035269) (lf 15638257831) (lf 3309873)) (node (lf 1417261) (lf 53331750412361) (lf 110016824881924623227781164) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 8855446076609906933904) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (lf 855787295844155546) (lf 68725987057749) (lf 203416228479026)) (node (node (lf 14832345243) (lf 15302197348) (lf 14832345243) (lf 14832345243)) (lf 97926090784102505085681668) (lf 141302345490641) (lf 3326211)) (node (node (lf 6912532515) (lf 15436824678) (lf 6912532515) (lf 6912532515)) (lf 120410416439491) (lf 136905372803273) (lf 3490121))) (node (node (node (lf 581639) (lf 1245317) (lf 581639) (lf 581639)) (lf 12819226791) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 6641530511650192507012) (lf 1474577) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100905971885) (lf 139103053766813) (lf 208915598639164)) (node (node (lf 14966595743) (lf 16107602032) (lf 14966595743) (lf 14966595743)) (lf 8412670172896167501956) (lf 6778806307) (lf 3326221)) (node (node (lf 128104984289417) (lf 16644866148) (lf 128104984289417) (lf 128104984289417)) (lf 14832738507) (lf 13355938164155175485482) (lf 3424599))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 483379) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 720660063086346376) (lf 15436226662) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341871) (lf 53332690001951) (lf 1720444884026638398)) (node (node (lf 1008894837821472912) (lf 116561655005256) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8486430125394151096454) (lf 129757943210148) (lf 3277083)) (node (node (lf 102815948431523) (lf 17047683198) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 59930565189677) (lf 3506533))) (node (node (node (lf 139273) (lf 1245319) (lf 139273) (lf 139273)) (lf 1396149972701069334) (lf 136903761928345) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 1786008) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033730115) (lf 9371954918370892693662) (lf 141304224751857)) (node (node (lf 95119098552483) (lf 128657088397396) (lf 95119098552483) (lf 95119098552483)) (lf 128107668971721) (lf 132506789404901) (lf 3391803)) (node (lf 7315234859) (lf 62127843418185) (lf 132507057873069) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 5704933395) (lf 62129856929895)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 4094124077) (lf 68725718556749) (lf 2089191)) (node (node (lf 12684861589) (lf 2031784) (lf 12684861589) (lf 12684861589)) (lf 125907571876035) (lf 141302345474265) (lf 3482023)) (node (node (lf 127004935774371) (lf 16913219708) (lf 127004935774371) (lf 127004935774371)) (lf 1053955576194228418) (lf 9150666052579048063176) (lf 3293515))) (node (node (node (lf 1630343) (lf 12482723845) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 5838659603) (lf 13422960712) (lf 5838659603) (lf 5838659603)) (lf 1135011022429913244) (lf 139103322218701) (lf 141304224522429)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 47834058006599) (lf 7181459523) (lf 3260687)) (node (node (lf 1044928033423917192) (lf 131956831289446) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15906513101) (lf 130857723322570) (lf 3277151))) (node (node (node (lf 9961593105864873607174) (lf 16107044869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 123709622509769) (lf 9372022478413690945710)) (node (node (lf 972865490711134344) (lf 2031633) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015844126878) (lf 69825364418591) (lf 141304358887615)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 1646665) (lf 1892455) (lf 3309861)) (node (lf 129204361715875) (lf 13893198023) (lf 62129722662989) (lf 3457383))) (node (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 33539064487979) (lf 9150593986187708924056) (lf 141303419314353)) (node (node (lf 1286173) (lf 15704719466) (lf 1286173) (lf 1286173)) (lf 5570650179) (lf 53332690051105) (lf 1157564759124410608)) (node (node (lf 125905692565667) (lf 139652204838996) (lf 125905692565667) (lf 125905692565667)) (lf 8560226109437932765320) (lf 136905372803303) (lf 3522881)) (node (lf 7315234853) (lf 101553901283135817486237712) (lf 139104127639757) (lf 3359091)))) (node (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (lf 7449600047) (lf 1531274456545771588) (lf 62129856897103)) (node (node (lf 117108257235091) (lf 2031751) (lf 117108257235091) (lf 117108257235091)) (lf 68723570860061) (lf 123709890978005) (lf 17249018089)) (node (node (lf 1302559) (lf 13423247432) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3178761)) (node (node (lf 1035920284480454790) (lf 128657893703776) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7315497035) (lf 9150666052579047833768) (lf 3342673))) (node (node (node (lf 6198790635083801870468) (lf 14228168788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524526761) (lf 47834326425623) (lf 132507192058063)) (node (node (lf 118207768879251) (lf 14362484822) (lf 118207768879251) (lf 118207768879251)) (lf 516155) (lf 9298167940976811344076) (lf 139104060407996)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 56630687883331) (lf 1603336999258325028) (lf 3178773)) (node (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 8707854109071898132676) (lf 130857655943338) (lf 3408225))) (node (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 12148048020) (lf 136904298930389) (lf 1657386792661942320)) (node (node (lf 32437539397651) (lf 17046683665) (lf 32437539397651) (lf 32437539397651)) (lf 1144019321196232862) (lf 140202833862875) (lf 17114587327)) (node (node (lf 87650737709102135901454371) (lf 16644636744) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1477224663142154248) (lf 1612345298024710182) (lf 3195179)) (node (lf 1053937981860438178) (lf 16040714439) (lf 68726792429645) (lf 3441003))) (node (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 11584825526706189451290) (lf 122610245001371) (lf 9445818464107210014896)) (node (node (lf 2214830101) (lf 17046896766) (lf 2214830101) (lf 2214830101)) (lf 111063963566275) (lf 1585320401457250336) (lf 1157563659344281824)) (node (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 1663051) (lf 136904835915945) (lf 3227973)) (node (lf 12684992683) (lf 132506252353743) (lf 132507057823917) (lf 3506547))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 8265082710607389065360) (lf 9298240007368016167116)) (node (node (lf 3422740499) (lf 15033171975) (lf 3422740499) (lf 3422740499)) (lf 105015911211163) (lf 122060489179290) (lf 811091)) (node (node (lf 10805813403) (lf 14362673238) (lf 10805813403) (lf 10805813403)) (lf 55530505183301) (lf 123710025212065) (lf 3227907)) (node (node (lf 8412526040113757855876) (lf 139652339056726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 120410282221763) (lf 136904835899593) (lf 3408201))) (node (node (node (lf 73735) (lf 1187845) (lf 73735) (lf 73735)) (lf 11745452199) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 117108525703317) (lf 1245201) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021045) (lf 139103053766869) (lf 2072701)) (node (node (lf 10805829787) (lf 15302295652) (lf 10805829787) (lf 10805829787)) (lf 8412634141899923931268) (lf 6913040483) (lf 3244301)) (node (node (lf 97318121808009) (lf 126459138850916) (lf 97318121808009) (lf 97318121808009)) (lf 7315628109) (lf 13355938164705535475786) (lf 3490133))) (node (node (node (lf 1286289) (lf 15033171973) (lf 1286289) (lf 1286289)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 131407411994799)) (node (node (lf 119307280507017) (lf 15301640209) (lf 119307280507017) (lf 119307280507017)) (lf 8523341883) (lf 1826911) (lf 210015244501054)) (node (node (lf 123705863938201) (lf 16644522042) (lf 123705863938201) (lf 123705863938201)) (lf 127007083520195) (lf 128108474179749) (lf 3162395)) (node (node (lf 10994736881380318609451) (lf 138554572243056) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5302214727) (lf 62129722712109) (lf 3391845))) (node (node (node (lf 1695919) (lf 1105937) (lf 1695919) (lf 1695919)) (lf 4228276247) (lf 136904298930377) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 13423018056) (lf 120407194820755) (lf 120407194820755)) (lf 1441185969645944864) (lf 140202699612367) (lf 141304359002337)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 128108608413863) (lf 3359031)) (node (lf 3288703019) (lf 62127843434569) (lf 132507057873125) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 8855446076609772716176) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (lf 103366643761306) (lf 53332555767837) (lf 2089209)) (node (node (lf 10805813397) (lf 15436415078) (lf 10805813397) (lf 10805813397)) (lf 97926681079912863791333380) (lf 123710025113761) (lf 3350935)) (node (node (lf 6912598055) (lf 15705260138) (lf 6912598055) (lf 6912598055)) (lf 129207314800843) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 1122439) (lf 1376389) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 7822122132367603810436) (lf 1474705) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100905971869) (lf 123709890928845) (lf 1711436585126035516)) (node (node (lf 10671579287) (lf 2031796) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 7181492323) (lf 3162383)) (node (node (lf 792726454291169416) (lf 138553766936676) (lf 792726454291169416) (lf 792726454291169416)) (lf 15906480331) (lf 131407546245323) (lf 3473751))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 417827) (lf 123709622509781) (lf 9372026984762366017710)) (node (node (lf 7969714099905612644488) (lf 15704662122) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341855) (lf 69825498701903) (lf 17249067247)) (node (node (lf 1008894837687255184) (lf 117661166649416) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8486466154191170060422) (lf 127558718357668) (lf 3424547)) (node (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 14027448523) (lf 68726792478797) (lf 3359079))) (node (node (node (lf 270353) (lf 1376391) (lf 270353) (lf 270353)) (lf 1531963) (lf 9150593986187843240136) (lf 141303419347153)) (node (node (lf 981871590655615122) (lf 15033630816) (lf 981871590655615122) (lf 981871590655615122)) (lf 5570601027) (lf 9371950412022486253726) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (lf 119311039013001) (lf 136904835916005) (lf 3440955)) (node (lf 4094042157) (lf 62128917192781) (lf 139104127639781) (lf 3441009)))) (node (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (lf 7449468971) (lf 5839151171) (lf 69826572574827)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 4094124061) (lf 68725718556701) (lf 2089175)) (node (node (lf 14832345237) (lf 16912810108) (lf 14832345237) (lf 14832345237)) (lf 117111747289283) (lf 141302345474257) (lf 3514795)) (node (node (lf 127005338443943) (lf 17047437438) (lf 127005338443943) (lf 127005338443943)) (lf 1679437) (lf 9150666052579048063144) (lf 3342667))) (node (node (node (lf 1122313) (lf 13422362629) (lf 1122313) (lf 1122313)) (lf 7583703087) (lf 990910679573102740) (lf 140203907735787)) (node (node (lf 5838725143) (lf 14227767313) (lf 5838725143) (lf 5838725143)) (lf 1135011022429847708) (lf 139103322218653) (lf 140754468831452)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 56630151028807) (lf 1876069) (lf 3293455)) (node (node (lf 1044931881915957384) (lf 16644882534) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14832738501) (lf 130857723322538) (lf 3318163))) (node (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 103915996881045) (lf 136904298930391) (lf 1974385)) (node (node (lf 972865490711117960) (lf 2031761) (lf 972865490711117960) (lf 972865490711117960)) (lf 139650796044462) (lf 12913153249393488019486) (lf 141304358756543)) (node (node (lf 2886000675) (lf 126457259802696) (lf 2886000675) (lf 2886000675)) (lf 44535120453701) (lf 56631493189671) (lf 3326245)) (node (lf 129205167055019) (lf 14966972619) (lf 62129722662957) (lf 3506535))) (node (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 11584834534455804051498) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 2214830107) (lf 16107372656) (lf 2214830107) (lf 2214830107)) (lf 13356277955) (lf 1585320401457348688) (lf 1157564759124410592)) (node (node (lf 125906229436579) (lf 14631485526) (lf 125906229436579) (lf 125906229436579)) (lf 8560262138234951729288) (lf 132506789404873) (lf 3547567)) (node (lf 7315365933) (lf 101553901350691461298487312) (lf 139104127639725) (lf 3391859)))) (node (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 1531274456545771540) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 8389107757) (lf 123709890977997) (lf 17249018073)) (node (node (lf 2080595991) (lf 14228553812) (lf 2080595991) (lf 2080595991)) (lf 125907840344261) (lf 9445746397716005191840) (lf 3211529)) (node (node (lf 1035923583082487942) (lf 131956428636256) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5436448837) (lf 9150666052578913616040) (lf 3375445))) (node (node (node (lf 7379382255801213173892) (lf 14362001413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849709) (lf 1540282755446358086) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 1785873) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 6509830175) (lf 125356808634426) (lf 6509830175) (lf 6509830175)) (lf 56630687948871) (lf 13134568224772871192612) (lf 3195157)) (node (node (lf 58827831894059) (lf 16644915306) (lf 58827831894059) (lf 58827831894059)) (lf 1695823) (lf 1941613) (lf 3440993))) (node (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 103366241058964) (lf 123709622493337) (lf 1657386792527724592)) (node (node (lf 1270031589472165906) (lf 17046839422) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4228358193) (lf 123710025195679) (lf 140203773386943)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 1477224663142137864) (lf 1612349146650951718) (lf 3244331)) (node (lf 1053944579064430763) (lf 16040845519) (lf 68726792429613) (lf 3457387))) (node (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 11584834533905444192282) (lf 122060556427466) (lf 8892402629997261095088)) (node (node (lf 4093911069) (lf 1474728) (lf 4093911069) (lf 4093911069)) (lf 1613893) (lf 1585320401323032608) (lf 3162371)) (node (node (lf 125906229502117) (lf 128657222615126) (lf 125906229502117) (lf 125906229502117)) (lf 58829174300739) (lf 128108608430249) (lf 3342661)) (node (lf 15906218155) (lf 123709085556937) (lf 139104396091597) (lf 3539315))))) (node (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 8855378520966094717072) (lf 9298240007368016167084)) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (lf 104466222637226) (lf 1810525) (lf 811059)) (node (node (lf 10537361557) (lf 1786024) (lf 10537361557) (lf 10537361557)) (lf 55531042054213) (lf 123710025179345) (lf 3285391)) (node (node (lf 1368103) (lf 15034171488) (lf 1368103) (lf 1368103)) (lf 129206375243971) (lf 136904835899561) (lf 3424585))) (node (node (node (lf 188423) (lf 1089553) (lf 188423) (lf 188423)) (lf 12819226795) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 117110136316053) (lf 1245329) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021037) (lf 121510733455517) (lf 208915598770268)) (node (node (lf 10805829783) (lf 15436513382) (lf 10805829783) (lf 10805829783)) (lf 8412670170696942895236) (lf 7181475939) (lf 3260685)) (node (node (lf 128104984289445) (lf 128658162139236) (lf 128104984289445) (lf 128104984289445)) (lf 14027432139) (lf 13355938164705535475754) (lf 3359063))) (node (node (node (lf 1679505) (lf 15033475168) (lf 1679505) (lf 1679505)) (lf 1080961229026295952) (lf 14967054551) (lf 140203773485263)) (node (node (lf 119307817394325) (lf 15302008932) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705583) (lf 53332690001999) (lf 1720444884026638398)) (node (node (lf 725166411895472272) (lf 138550948364346) (lf 725166411895472272) (lf 725166411895472272)) (lf 127007486189767) (lf 130307497435301) (lf 3195163)) (node (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 7449731147) (lf 68726792478821) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 1187975) (lf 927837191354318982) (lf 927837191354318982)) (lf 3422871575) (lf 123709622395033) (lf 141303419363537)) (node (node (lf 120409073901723) (lf 14228324436) (lf 120409073901723) (lf 120409073901723)) (lf 1597507) (lf 140202699612319) (lf 141304358969569)) (node (node (lf 55528357404707) (lf 125358553464916) (lf 55528357404707) (lf 55528357404707)) (lf 128107668906181) (lf 131407143297191) (lf 3424567)) (node (lf 3020251173) (lf 62128917192783) (lf 139104396091627) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 5839167571) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 104466155389082) (lf 68725987057741) (lf 2040039)) (node (node (lf 12684894365) (lf 15704850538) (lf 12684894365) (lf 12684894365)) (lf 112713432342723) (lf 141302345490593) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 16107913328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 129207314768067) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 1237127) (lf 1474565) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 851282596235411612) (lf 139103322218709) (lf 141304224653533)) (node (node (lf 12819095707) (lf 16912908412) (lf 12819095707) (lf 12819095707)) (lf 47833655337027) (lf 6913024067) (lf 3211535)) (node (node (lf 1044931881915957412) (lf 139653278580836) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14027432133) (lf 130307900137643) (lf 3490135))) (node (node (node (lf 918828892453732484) (lf 15436128358) (lf 918828892453732484) (lf 918828892453732484)) (lf 417811) (lf 136903762043093) (lf 8855513644349823500462)) (node (node (lf 972865490711134356) (lf 16107044881) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866543) (lf 69825498701855) (lf 17249067231)) (node (node (lf 1335331) (lf 14631370824) (lf 1335331) (lf 1335331)) (lf 8486466157489772093574) (lf 129757741613220) (lf 3178789)) (node (lf 129205167038635) (lf 14966989007) (lf 68726792478765) (lf 3408231))) (node (node (node (lf 401425) (lf 1474567) (lf 401425) (lf 401425)) (lf 34638710399027) (lf 9150562459341049888920) (lf 141303419347121)) (node (node (lf 981886983952629915) (lf 15302066276) (lf 981886983952629915) (lf 981886983952629915)) (lf 5033746499) (lf 1843297) (lf 141304224686305)) (node (node (lf 125905424130211) (lf 16644735060) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443769540) (lf 128108608659657) (lf 3522875)) (node (lf 7315267629) (lf 62128917192777) (lf 130307900350669) (lf 3457393)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 4228243495) (lf 5839151123) (lf 62129856929839)) (node (node (lf 1243008891726479364) (lf 16107233392) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 8389107771) (lf 12839366271999003951132) (lf 1892567)) (node (node (lf 14832607389) (lf 17047027838) (lf 14832607389) (lf 14832607389)) (lf 125907840311491) (lf 141302345375905) (lf 3547567)) (node (node (lf 127005338427555) (lf 125359358771296) (lf 127005338427555) (lf 127005338427555)) (lf 5167996997) (lf 8855486620552901755048) (lf 3178833))) (node (node (node (lf 1188959098322862084) (lf 13422862408) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7583703085) (lf 1761367) (lf 132507192090831)) (node (node (lf 10256777031044682629126) (lf 14228267092) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1135011022027194524) (lf 139103053717709) (lf 140754468831420)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 56630687899719) (lf 1603340847750594628) (lf 3326223)) (node (node (lf 1044931881915941000) (lf 138553901154406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15906480325) (lf 1071986469458493610) (lf 3342687))) (node (node (node (lf 1433745) (lf 2031621) (lf 1433745) (lf 1433745)) (lf 12617949348) (lf 123709622509721) (lf 1657386792662171728)) (node (node (lf 1269787) (lf 16912449553) (lf 1269787) (lf 1269787)) (lf 139650796044446) (lf 123710025195735) (lf 17114718431)) (node (node (lf 3422904355) (lf 128656283091016) (lf 3422904355) (lf 3422904355)) (lf 1477224663142154308) (lf 1612349146651181126) (lf 3227943)) (node (lf 129205167022243) (lf 16040714443) (lf 68727060930637) (lf 3359083))) (node (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 11584834534455804051482) (lf 122610379350171) (lf 141303419117745)) (node (node (lf 1946378261) (lf 2031768) (lf 1946378261) (lf 1946378261)) (lf 13624713411) (lf 1585320401457348640) (lf 1157564759124345056)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 8560262142083443769480) (lf 132506789404841) (lf 3178821)) (node (lf 11879686315) (lf 123709085573321) (lf 139104396091621) (lf 3424627)))) (node (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 139103322218715) (lf 16712016089)) (node (node (lf 6375596059) (lf 14362771542) (lf 6375596059) (lf 6375596059)) (lf 125908377215173) (lf 9445746397716005126304) (lf 3227913)) (node (node (lf 1035923583015338118) (lf 16644833376) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6241787981) (lf 1925227) (lf 3391829))) (node (node (node (lf 7379454313395251101828) (lf 14362386518) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 1540282755446358038) (lf 140203907735759)) (node (node (lf 963853893275631750) (lf 1786001) (lf 963853893275631750) (lf 963853893275631750)) (lf 1040447) (lf 9298167940976811344028) (lf 69826438225983)) (node (node (lf 6509830173) (lf 126456320278586) (lf 6509830173) (lf 6509830173)) (lf 98530627489893313900199942) (lf 1603340847750348836) (lf 3227925)) (node (node (lf 58827831861283) (lf 138554169589866) (lf 58827831861283) (lf 58827831861283)) (lf 5436465227) (lf 62129722712165) (lf 3490145))) (node (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 103366241058964) (lf 136903762026697) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 1376408) (lf 120407194837147) (lf 120407194837147)) (lf 4228358177) (lf 122610245099727) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 128106595147973) (lf 13208364209366475784230) (lf 3309867)) (node (lf 1053944578930204834) (lf 8781650092566125297862) (lf 110016382146554406048989228) (lf 3539307))) (node (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 105016045559979) (lf 122060556427418) (lf 9445818464107209818288)) (node (node (lf 4093878293) (lf 12483625018) (lf 4093878293) (lf 4093878293)) (lf 55530236715075) (lf 123710025212121) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1486230763086635074) (lf 136905372803301) (lf 3211591)) (node (lf 11879686309) (lf 132505178579145) (lf 139104396091565) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e19b8b6187de0d5a5afc5f700f201dc375857f0d052d760bd85710a992a1619b8a8496b7186419b8b59949e1b02398c73100a52d5e2b5854896ab13f43dfc7c10f7d2d4e2e086a696a300340748b00969f10c417e85369437286c2d34b4d941e11025a5c6e711a92d2603a807308c62cf258cc1650a711c6636b85b289db2c64276470f8e1e202435344ff8f9a1c6440386a689db2c9427f805900aa13ac24d84ec968f28c44034b458cae2d0e40a8b41902e1fa259fc6510b652cf605380d496772abc3554b398d4e2cde55786c0966b13dc3558b3394a61eea598c6130a5a155a586c32d16192cbe050825c85bf0b7c27b4b2d857e1b22595c07900ee1a04357867c89ff2c9427f4b298ada1942593c5bd0a6d2c9634888d4964716444544b2187de13d2526ca4d0fe91d9e4008766963f206c58ec8010fa12c6e2f3865289ff016402a8b1909fe13aa58cc68d11a92c5e19b83ef087a1e9c38c87b909e91fce38c87f30d152c563d4880b0fe928062c388a893ff103c19b8307087a27fc20d44ff89fe01cc500807501a6229a589c2910d5527e64fc8b06940322dc262848700ea01cc02a8867140203540604a01816222ec049840f14012c4623488a6961f103c20d4b0d8c22155a585c6150d812c26252847c960f103c20e4b05893e1ae2581c39308f92c061c9848495ff1b8c35b4a478dc61ad23b9c6ff060e291a38bc7170ee52bf640a87190f8614e257dc6230aad2be630a8af68e23203438887c70a712bde26486c095bb1c643f98adc95eb2b844ecc9d90f8d2bce1f7865695e30fbc32e4aef866e156a576c6230ab12bae182853695d3105437e4ae78dde1ad2572c48b0d4d1e9615f87a495c7149c2e483090a6d2b862e386a895bf1bac35a4add84961a2a56dc52715b316fc29b4701900a1c02391c72300a52b5e550835695ab16ac2d3839b06fd2b4e23188a68e431c8402146ff860e14da37ec6ff0df92b4626b88be959f0cdc21e49db93b61e82566c53713b61f1a565c3070a6e291420d46c7857a1b1a3c6c8030f190ace17b83a906510ac6159804905612b2635c86b7097229d2563c6ab158b201c38c881513c12a2e2008a8a95870ecc1d7854895830ee402784b50c192afe1da8322957b0ed419449f5895627d255dc6831573088c33c4ab7832206ca55ac5bd0a912ace102804e94a30afc361471390ae2944417868d10be1a44389883c95631a9c557ca41100d294642b882f0d22294441e4aad89922a7e15f86c49503132453e8a4f946a10f2517c8010f5527e64ff843c8f93205c3d3471390522ab415f89f9108a11a43478a2f109a20e452f879d0f461c6438988150f922a7c52749f994fa27e440a8719145e2a02556c6a30d1a217c15f89f894a32944346885e94a320a415f89f90d1e28bc426883914be1e7438c881514a127e623184691072211452f89f914f928be4128013014e28bc555c2591553081412d4aa794621f0a54fc5730afe2a7a552c17b0b06152a551c52d14ab0cdc2ab47b382f6160c2f2854a8e6f006c00b8a548e1b014c38687368e0f1ccc38387b309a92a063ce8a8095431f3440b8782953f21345478848953b0a9435d4a9b81d20a3a54cc5f9009d2a5e31686c0952b29043e14a93902a1c643e1853a9523291c5154a8f8036006451f4a8d863e1522545c5f90d0529d62fe8a74951327643d04a878c322a162928556950714942ad4a518d8a294426488449503297c41c4a7f8a4a18642ac4a7d89921b1253dc6c114f329043dc4a778456019a4fcc9f910291f1640587c494eb17fc0274a3394661b0a539c6230abd29c618d842c8e8b200c3a24a6f826e0b62536c6c507961b0a3a3c8050e8d29ae2e88a2894d3187c3604a67854a0a22532c2550a9d297e00d801714bd298e0bd85890a952986190804e94bf103c20f4a5d852e1aaa52dc4df071a121252cc4d708fd295e301804e94ab122c2114a5390162022528c6f1149f1b0c30c8852949b1c3c3e74a4b871e1212524c49b08fd1e9640a86c28e2b1c543d24a47883e29163e487f10f45290e3c2879f90161e7a520c817102928fe292853a8eaf1ffc3ab47698e321da251ec31f06f128ee38a878a94731bfc3a280dc946f17b435b4a358f5628ce400881a9463205c3e64a2f885e10c412c8117145b0ed40274a2b860e14ea514c5250a71284e1d58a12841f083c0e04a2785d60e5c1bf830d0eef1e344018776944b15342a583b70bf6013a511c54d0a960edc1914a2183ae16ea50fc5270b7e169a50ec5270b8e169250dc8070faf205c3eb4a198a4e16aa50bc3ad03fa013a50ac3ad0905284e1d686b49423071c1454a0f816a02cc50647d38fe21f4a506c18b031a277e4ef80029417024c20e4a098512281e09b847e940b03a423f4a038e261f22500c43f083a27fe4fc87a693fb0ee42d949fb8d9a1ada4fcc7190f3927de2a785490b0e05fa4fac4a9009d27ce15489e693e316d42dd8209075a013a397c22b02c51c8e397870380861c0c39149ef8c26156237ec6fd000527b61c785b893d7000c02186fd10061c823b2c8170ec927a639688030f2d279e2fa85f3009d27961c689e389ca11f24f0c2c50d85277e0298701100a1cba4eec72f00a5276e35389d98e2220324ebc2f70b652756050843093a705b412d49d1814e10c24e7c17b0a99) (ReplayFast.packedGroup 6 0x9c5074a0d80522832539c6131545289e2968a72816f009c05b423980de08e20b4c01902d1063e014818e867f00ac19f434180560d02186c01b06190fd600d8a268617006c18543f180e20fc201bc015006d0fce03883f4812f01c41f94017802e025a55fc1f9174d2af603b8be2954f01e4553402380462afa206c0231579102e03c840a86a300cc1a8434980660d221a6c03306990d3e019834e869700cc1a5432780460c9a01fc02d007d102603c840c880b01e4202440780f21022124c079080d02ae00f80aa815b007c05640af803e02ba121c0770485091e03b8246841f01dc124414780ea051a0a5c075029500ee016803a829b01d40a6403d805a00f20f2c1e5041d030601780c0817f00bc05f419d806206720ccc0310331030e01780c28647008c191424580ee09120c2c0210309052603a8148833700c40cd419f8062067a194c02306510c9601183248657008c19541838042060a0c0c021030105fe010817e9753007c5d448178752205a159c02305652f8e0fb824497c3045c2618bdf809a0ada5eec38d08f92f6e1c685b297b319ec1e8868297af0d5432b4bd5871a190c2d947f1871a0f7a3eec7f10fb92f4e16586c297a300e406a4bcf8b5e120a5e6c1790a951f6640587d89797071c1184bc98bde16cc1d48548978f04c41444bc58bd217ac0274bc393ce1ada5e0c1cf050d1cb63968052977f07f40ed42cd859a133c36247078e0e014a394c0430f6a1ca25dec6850a6d2eee2e086a8977319ec1d98680976f0fbc5a28af6976b08cc0db47018e02000a3bdc7ff0ef52ece14882869763186457b4baf8f321de64028778975b16445d5c46b0d452ea60468107015d2e9e0af8182974b05841434b43968619625d1c03908d6034a5d0c03906f12e7e55786a8973b07e41434b9b831614c42ac4b998c461b025cbc3f313d327a40294b9583ae0a1a5c9c3130a912e4629c86590ab205945c7c233171b061c0d64b8b8ba22e1a5a0c6570f9b2d043e64b8990361b025c3c6590d52294c3f54b85863a152254cc28f050e04244f8471b80a61cb438d46078bf62a62302c605009a181a5bec24b058a09da5bcc04b009218225b3c4a50d720b5e23f847d04120424509804e85ab0b5c03082d496cb0b3426986c496bf2d144f04b4d8d0e2c943614a338aba1f4651987d0965712e425b804e964712cc25a804e9637012c02682ae962b0fbc30985c10cad2b4e12d8257022602b2565c2971281288e51180230a992a9e1d98404950f149456547f58fea1a2a53bc16f0a9529360188a76948b220c0334a3d84020aba500c44f085d236644d8066919b1a3434a898090cf149429389b090c704242414825866e1a2c52685568e5b200c396481785ee0e4a40ac557154e14da404c01f022629d23e3c68b162a10f23d5c01f004610ca3d0c41b148a14ea3c3c30706ae290c20d40458d1a0112023c16514510116543868f1196011445f84a5116e2374023849f118613244688619090e2cb4207807500e6206c40087a10f56107421f809301622df2023c68d117e011425288b716be231c3758a87093e230c34788cb090e237458d84c90b1627fc4594045808a2b4c3d3804711a2121c45f8a870d1e011424d88c30f0e15fc4658437101222cc19b88d900f201dc03a807309921f1c33e861115ee206c2a4880108561eac22180b116cd1f1e2de85e5119a188c5588af68f0f236421b88c71196149440488b3066e1e1c3e385569013162c59547c78fa2200440d8af70f4d1eb62e386a68f0f184434688dd00f201dc3c387ad0cf91e1e308868d11ba01e403b87870f5b16f4353878b900e1e2640b881515591e1e34d867e808f1a3c46587c7008d13fe0c3855a80d3121c52e4047950e011445f849b1186121c3c388b3008e1f3440b87b9164213243d340478d1e232c543878711660cdc2438045117e126c46184ff00d2202c404804680d31ea40344787950e1a3c02284ff086e2c8c59540698f76218c03488250aba155c342852f0a4a231c51e88b310ce2c82023c487150e1a3c46588d9008a22fc24d88c309fe1f1c023886300d2209435385d1118e28f45b288b30f161e1c3c483370f8220043f887d50f7a1eb42ab855d16421a142978867898e2d32023c0470d4e174450088c689ff2b4c02240478d4e16f42e88b78808b2364276807900ea011402388b7098613fc5c247c78c321e9e34688dc89ff2a1c34788cb086e01e4039886700b2121c28986e70de2237446887a711662e1c46385250ba213fc353832d101a0dc440082fd0f8e14da5c3c58506f20ddc18983508f4f1a3c46588dd11a21864543840f090e0cdc27f88c70f4e205c3ce880708361a9c17e85bd0d3615223d3c7a70f9a2054220855d04d21b0a5c2cb110a412e062e88b80970720043d04b81860e276e4ed841a8e1f195c38787ea96ff291429b4b7d8196229a388c7110d4d2dde40087c68f4b201c40b87a4964b2ddc40e4a87964a22ea27fc5d109fe2a1a5bdc8010f0d2de62a488c696ef1f4c2ab46ff8a4a174437f4b758c2216d25b9c81b14a12dc615c86c296df10f42ab8b6d8fa61eb2595c07900e6219c02c837706f20c441a84b1b80f201dc02b805916562c6c3414b6b950e2c7c3624b69963e1b025b3c0cd114d28f62c2807900e628f23f7c7f10fdd2d9617e831f1166)) (q (ReplayFast.packedGroup 6 0x8241574cd986be0bd41924cd7893610ba66ac2f907a60d22669c6c1161618644d84cd195b6333e54a8b0a999b09c43614ccb94061caa037c07100dd0b1e1638cc98c421b0a52bc60114ad331e1838ada9983043429144ed998201d403c84ed0a453316257842e99871fac32b4cc180ea01e42904cbf895e1ae265ec02b004e110265dc6150d8532e6296876e996f0fc465ac0430f3532ce22c849b18b932c619b8caf8aae1a1421e4cad89220a6c3554cab853217643544b3396661a9a654c2990d51329e2ea8658994b10b4651c2f719430ea41924c9f98f610ca64ec1c304e91c7e38f87249927324c1ab4c9b8372035c13d4c99865e32522d1c4a5085d05660ac85a2992f0ea42414b258a96153c2c28322952f18b419a8b25152d325620a843c80df01bc32d4beb80e22faa649c7c90f053246207843c991f1dfc19f4c8d87de196a645c5250e65322622f8c5c98fb31f423e4c878bca1522642c8050b71320e0418276990326f429389aa98ff0fac2e1865698fb04c42414c7b820e02340554c0180560094600887498f317b435d4c779852277263ac1b90b6931ce14c86a903d609d2638c08316f931be1d38404915b22b40028009000e1f92636c48b12c5047608880d48107047404180dc98d7125c38587b098d3001c3c94c67800e1fea632c76b04ed0fa624783e898c7188c4da4c6187c613ea2d1c5a30385317e1c4840498bb0c7c2164c5b863210b262cc74b01b9315e3e9872a949f13445278a9698ab094c37e4c53925618644934c518d721adc30189f4989f132461d4c4d8822104c3804c4b82c20762624c40f1309311e14880d704ed311661d88ba988709dc620c0d708fd30fe183853e8a6710442998732987b07342da4c3b881e10fa61bc48d186d30e62078732986f04fc27b4c3580120014018439b8b4e0e6c2d54c338bca218a5b3c5f10a9d218e2b5854a85af1ae416b86b48f57129435c86b504121eac5b388630bda180402781090226120c2198c3187aa205a617cc2b04ed218e25286b90d6a08243d58b6710c6044c0278a13090602344474863841212943d5842f0866117c1db8325009e0bdc4314c2d8c2a2782615c74d104130a624684890e05309e30c89e0984b104420986fc984712241f44c218bc2010c3f14c1f87de185432b4c1d919222343914c1b8c4627821f4c3e909e905fe2a68549040e05fa561cac3080930664dd83ef12ad305e3c68720982b15b42bf8c0907de26ca609c40f16b530465ad895c981f14b4606c33716dd302e2bf854a981315b42c28954980f14b4311876f10321b02602c2c9058e1c8a601c24b17fd30061f7835a948b01c403684fa8efb22fc5224003861a000c3be4bff8ede20625feca1305f60edc1da86b4868300ac1e2834100061e025fdc81910ed2fe6244830908352fde382879097eb14943b74bf38a4a262a39ec9dd0e7a005a5f8c995130e13244ba4bef839216da1ecc3cf07b20dda5f6c1d715312fae1f683e70e452fa61b083670cf92f9e303804f0642153a5f2c229045a058a5f1c1d7178a16d25d3cbc50b652bb603283d50b76202c0ec4abf87b20f5417d4abd826a0302205c3cf0815228e1ec8350913f14b4576488b9116226e4e085c7135d225e4e089c71372224e30985a4911f04c4075488b938221ec4d7488790ce220e2e3853690ff1fdc3d7887b8a4e14da430c8611376171c4d44877858a1b12438c3dd0ca2008603084ea803f008400f825a90db017c02d84ea90d7198433485b290cb04d4061403f80e600fa430c5c10ba2269a42ec0eb090521662188115085920fe27684a3107d21560fb85b490a3029c067484f85ee0c54423483b801620ea425c04b01d5211e2d9880b0c1d20160af8804907f11d4253880b009d20ee050883784b609641028180905b0e3c1c48475064a10b2415c319104f0e3c17d480b8b6607f42dd480583f205fa008c8550021200e41f880a900320ec40247ff90ba200a3fec84710011fee42c87fe8ff321843fe47f790a21fea3fac8370ff11f9641887f68f8320ac3fa47b5909e1f923d7c84b0f811e4e41687b48ee3210c3d7402d904e1e4a00ec01d0059004e00987709047008455f4067843a2af201fc01d007d00ee00e803a807b007401e403780d6009401b40098012019a003c00700cd001600280668023225c008480b90fe0042402c87b0021200e44f80109003221c00847ff913600423fec8a300211fee44980108ff321dc00847f790e200423fac86b00211f9644780108f83222c00847b590da00423d7c88300211e4e432801080bb0174008405b80b60042019c033002100c60188010805b00b400847719046004202fc05f002100be017801080871dc402140038ee2000a3aac7710ea9014e3da80528e131ed4384478f8f6a1e4a393c7e50e4d1c2e3f2870a8e0b1ffc38247438ffe1d0a39fc7ff0e7d1c7e3ff871e8eeb20143c7475b900a1d6a3a8c8050ea11cf6402873c8eb3200c3ac473390021cca0adc80102b51dbe40587f48ed7202c3b540898eea02223a6c7750edd1ce63e087ae8d171ff434547358ff61a2a399c7f70d151cae3fc868a82b71d340ad40898e720222029c73500a51c9e399805280871cac02147258e4a010a385c7270085000e38580028e131c2400147058e0a000a388c5d10e2120562928814941f) (ReplayFast.packedGroup 6 0x311403a804500f2229c2348ad10a3513b65a584ec992b08d464a4dc98bb208dc32c4dc7941a156a5e9c62117a537160ba825c956b206c40c8b8314a62ad420d43c387860f2c32b4b11871e11f2276c8d5162213b26e1c0e9051937062e385389b7f176c3534dbd833e06b26ddc0fb196b32d404b47998f32025a566c5d1159936e624589db8b82276a6dbc0a1086536d63e9881d15ed30362078c0c9b6716440da4db189162d4a6d7c0e9090536b658a848b0fd636ae5298b529b530fbc18386570f0214da6d3c7c9159d369624583071599368e3e287a89b43092c62b4d9f85fa152255ac2fd156a1a9a045c0d301aa022c0614d9d814e10ba6cdc37719d20de26ccc5ef062e16cc1ed82fa9b2f0a941434d958b7e1692650c9d71941364e08a8023001a02b26c8c1d70b71362612d8257022636226c7c2571b1b0a84151804e9b17096c12b854b0a9a044c1db8d898412013a397c5ad040e1cbc54c4d8783aa0a1c11785b499930a3423d85b8842308446644d858d4e1aac2eb829b0e41360e144828f022e07ec0274caf94621f24657444f889e10b26c0c3b9022e013a591cd7d096a2c8c53a8d7f854e1ada6bec6b90d6a0aa453a4d7b93ce0ab435c4d798866151c12e4d778806116428c4aeb8bb62baa07ec3e909ea13dc1f180fd0e4535d600d80190a7d35ce69c824d0e09177e02187e30bbd35c605080a901d93416682847e8f83229c0038009000a1f021f6c3ed0912355a6b7c113015535b630989289ad70d9c0114c95846e1c8a516c2e91929007e00f8a2c99e3007c6784cf3803e33ca67ac01f19e9295e00f8a5699fb007c67e4bc3803e2f0a559c01f1565298600f8a6085af007c16b4c51803e314261ac01f18692f9e00f8be697c7007c5f14bed803e2fb202ec01f00b921b600f886c974f007c5d3483f803e20fa02dc01f00b500be00f802e80bf007c02f4031803e00c2019c01f00652cae00f8b2a8c0f007c3034b23803e2c8a54cc01f15312f1600f8bc495a7007c5694ac9803e2b22560c01f158129d600f8a7493eb007c4fa4a17803e285a512c01f144927de00f89f6809f007c02749f1803e27c24f3c01f13cd27ce00f89f29ad30edc1924d678ff616443c94d6588c203326b1c3a90721358610082449abf04240754ae7895e2b9a6aec1f903b1356e0fc825c9ab3042c07642c389a60b0c3644d57899213d26aac6e50d69354e0a3851e9aa318cc2b44d4f8c8a345a6a6c2630021352e5178c4e9a93188c3614d47830e06ca6a2c13d0e45350e16187229a83122c5874d3f881e110269ec47d1a770f742d94d39849e104c3b74d3781ce11fa418c4870a31007e00f88309a6b206c5564d33859e0a1a698c1e713d534be22884308e3f1c7c01b4d2d8eae063a695c22f05b134a60ea82cf051d126638587b10931349e09380c29a4b0c043824c61898e3182691c6290e59348624986a6878f0f1c68fc2eb06fd347605a843e9a37139c23e439f873a0e7c587433389a20cca68cc2970d51086610c81f30e45345e0ea85b49a2b02c409d80ca9a2730943a781689a2314a429586fc9a1f147c350851a9a1b0354068812702912c5e2078b1694f329e45904b3396662c82685c309060227aa684c5870f25341e3f988069a0b0f542414d0382560522680c149019533fe226842e99fb17c42f7804e99f7029c12c4aa195420d6a67cc58b06f133de19d833d13bd33d615582ad009d28b635b86b505560ab45164ab38d6e1ad42a58117156533ce15382a91656013c1db86b499e31eac25286b90d6a0a9c15483b7009d33be071848299db1ccc40686a899d7100c1bb4ce985ea0d42673c4030a4532de1968337196d339615d894899970a2414781fb056d32de1ba895e977f0a240fd828e905b049428d4213842605540e047e985120a341138bbe8f2f05ec2a547818f8a1faa3bcc6a90d4e0a7c14e839f196d13c666b849b18f611fc416848288731464291812b028d0c2e1cb830a87e3332c29b42dd9186001c00287fc84c71744292861919ca1b0c13185570f9e2c7452987ed0d520b7432c42638c32339436186c10a4a174401587e907920fc43f687eb16ee2c745298a290a6e2a3c53f86a705d213c43bf833f0872098a278c3a102a21de4380830b0826098e131873287e3186467286c107921fa401586c319ce048c29285d100de195c396870d0f2e1e0467485371406203c353839f09e20fc2674c3c905d20e7419f84c907e1339630c85250ba2206c40c881d16ee2c7452987ef145214dc5478a7f0d4e1aa403781f102a20e840818bd78e521d4c0b447e98c3214942e887e90d82206c40e8b770fde2f5c29b47e9866e1fa445c869111a51fa630c85d10fd219646748a8f0f86280c520880f0d860b7435447e98056186429285d10fda1fac3f48b7714a629045148537151e1a9c35486c303e20c140818ce70e063392674c02b0c3214942e886570cb20fac1aa85370f86280c520880f0d861a9c3548ce719ca040c0f6870299cf18642e88217042229fc3e6865899cb0f2409189dc94c310bc218811714c12d662c4803906e927be29689ee917f150c2a283ba90eb0c845ab4843893e22fc421435986b221d2421c8431645070e0a981e703850cce30f833316b1338e3b6881b04ea16843614ce18e9a204a66fc7150e693376207890299b7))) (q (q (ReplayFast.packedGroup 6 0x18ac6914c0f8c46303a749c0a304b13a461528a9d04b2028c53a42df85be29f2747c6730cd2082a746c47f08fa038c1c4804e97830a9c5e04e8b8d6e1ad425b8cf493d707ec0ee429984fa09e4128825305360a644f54b698c462da444f4e8982da095a743c6b90d6a17f62fe8cf49d0b206c40c87d90e6609cc2d34e8383a6001a740c6710a3939fe146812f01d939f635d8e7b85520a9c0274e798d721ad41548a569cef1b8c6be4b238dde2c8a078c461085a0c6c217864b0e5e0c443f280a501ae246407880eb111e0b5c031847d102e279c0e686bb0b6a0a44308892d0dc224c473ac9e11ce72064738c76b16f939be0e582869cdb18dc31c80049cd716cc2dc82291cd318dc634472f81363112022c0450e5d36060228d809b0701146c14d89808a36226c7c0451b1d2c8e0228b229afb01146be4d8b808a362a00fc045003d33c60228cf099e701146794cf5808a33d252bc04514ad33f60228cfc978701145e14ab3808a2aca530c04514c10b5e02282d698a3011462847ab808a1eaa5f3c04517cd2f8e0228be297db01145f64ba7808a2e9a003c045000d00160228004801301140044b2b808a2caa303c0450c0d2a660228a98978b01145e24809808a2022564c04515912b060228ac094eb011453a49f5808a27d250bc045142d28960228a248077011401d403d808a00f2027c045009d27c602289f093cf01144f349f3808a27ca6acc28d050e04bc6ac4a0d8822104c5064e678bce16da732c045094e128c0274e63814e3986088842e9caf029c72b40d98e4a03643984dc18a4e370272fc04519ea393c35b4c67808a002463348d9808a139427388d89cbb01140bd87970a9a0edc6c44e5b857e271a72cc51d0a420ec41244d8d808a363272bccfb04b639561028e53822e0ad2728c2091c9f081c12f4e4d89161eb2725c04513ce16d2634c045001231a25e3c10b1bcd0f8e09b8bc6866b0cd41f1835a9927324c2204e49885e10cc22c8324895b011425684b1009d391e6b987249c8b1b24721cb1f1185390625184829c7f16e42d9822903b1329e11b8ca69c7b1b642d94e3b844e076271cc045095212ac67a8bc29af701146bd86b49c6f045412c4e35808a0c7c62e85490a9a21641dc8207009d2ec63e9881d176138ce2648b5a96db2db422140db808a0e2402784a1012b037c23f40898e061c0404a80db0111379e0968de69c6304340a34e2f8b8224a23d8c1371c4d125e2938ae10b8e1eb4315853915d6040c0f8870b0e061ec44ee84cf092d38b6071828c9c57073c2da4e298c4624a26cac58f1b29389e097847e9c4b062c0b4470982d21c243a94e23847a19fa710c1871185387e4068b83161d38760998090996b16f41f0867881ff122c26489ff081e206c40c881f170628bc52987bf161e2c1c21e86a70d56355c18480ff067a177465a4c6f879a31ba70dc2c5049609aa70cc0b900b52abe3538aaf153d385e131892a9c2b07dc1214e1384c6249a708c9e1155e3462707c1930365205618388149c1b1dbc40c86ca966f2cdc3d64e0b80f61bf2090c4d30d8a04842224e09866e381e31188149c0b01141c7838901c603a4027872f00b9380e48c8e019a3237fe55788769107149c4414dfd866e171c40a4dfb860e37e619b8814950f103c5434df7849624626fac3ab072537ce2078df19a0e1a9a6f7c13305a537b6242847d021603aa6f5c049098537a64a185d11279379e04780ea96c30c1c5b04de59256247449386ff1235378e29285369adb24ac6b6892698db31b44c34de183a20a1a6efc3cd074e101a6eec2b3090a11f408583b50985376e62b8b309bb305240a5810d007203426ebc40f066e0c1c1f78c93159d3756232859106dd374e0228007001200143ff4d99844206d26cac039036923561168887808a2352326c59f110d192e0228107009d12fe32580650c9912ee25d804b097d35ce3438d7299ef00ac67b43818702366260ec84d18392bee2938d9490eb17e443a434185de0d02576c3dd15d90c2e2968afa85d70bac185415983d60562625c22518950d2e1e9834a9abb057c6ae4dcf808a001c00280090f6930d604d8090949b011452648d5800e30d2463c4c7087922a640b847c80ef17343914073900a0a1a02cc3ef0c262d045394057888628d453e40558c3a31da022c8d51152016402b8055115a0114463858700ee01cc6e74dd1814e096a6e7c17b036d36962928da48f4f103c5c0404591aa01143d34dcd82be060238dc71b006d372e049825e9b67075c2da4c4588c210ba468c79f0f8a23425dec461014e2f425a5c5d10d4d2d26183848b15992b4614e86a891bb14ac0a8853889ff2c7427f40ab801a02aa468cbbd0835232e59d86c2918714942ac48bb8b8e149c5708539116f0a440b28256808b011445448b3903628bc61d48a78d3e10b2022c07700e6015c02288d111aa16340da88a70d1e067a453c07700e606dc0ae81b486970be41a5484f8bce1ad2022c2bf008a230c03b8073109e2354348868f1176232c26486c9103628bc58e8cb114fe22cc0c38db2909f1864465868f11a913b65178d34808b011445b805700aa016446a88a7169222b2181c319109d01e614f84950d5501d624983030835011646a84ed11ba0afc03a88a708d201cc27688dd008a01e428d84c501a602c4362881b145e) (ReplayFast.packedGroup 6 0xc9c195800d10953d761b183af06553d661d7867e9e9f012c02682b490bb0d7c17a83268347068c3d880071e9e3d547a0885c9eab15147a6485d9e9e068c42e87b1000e0b3c75f82810d76205c23e84c501c60884113822f05720bf47aa868f1eb23d6e4338f5b0b1a3d744d689cd137e271436285bf1db13d7643089310d8a206c5bb853712493d6e48a89310d8a242c40d8b771dbd3d66347800f0d363d5c74485970636013c0b8820a9eaf162c33f83af06493d567a781a30f62001c7a682cf1d7e0a0435d881708fa059426282b91ea727247a8c9ab139626f43628a951b813d3e0d187b1000e089c5268f4f0a8a058a796c9c91e5a270a7a3c8611e8e26b27a7cf4100c22174007800b1d7e03ac79b804b1e273cbc192485d8346003c42e8f130a8a3cec7a6800701ce04dc24088170712075c19185b50ade16043284f4d84563d160e881629e770b3c16880069e2721740d1800f05720bf415983271b2211f409b8007059e3cec78985910b163d147a5c4c51e93219c48b890b0d8a206c5bb853710c23d1e4df85bf13893c4e09b8007059e3c4c7a2c6bb0502120a789cd911e253cee2bc857d12253cc6433890b0a763cec3e189bf1e6226da79dc53b0f86290448682631a9226ea42ecf3b10ba16242c289129e871b143618ef30c323bd27a0c22f044e16d242ec00f06520acc025885c9e7f219c2628f3f0a761f0c52086c5122d3cfe78289ae9e7b092c1f84f3b801e0c8c02583a910bb217479cc137025e120242ec00b10b93cde08380ea9e6b161c47e4f33924e247c491893112562ec47954f3194823522577c98513722bbc4af4f2f86ce10ba796c9b512b626f44c0899f0f9b29cc3e68b149e57249c48f892914e6246a0d1c1a31e53019403182d29e4f184c2e08b869e4b0344069810d015d3c8e29685589e4325b4207897e9e0f24dc20789349da714dc35385659da6259a0d1c0650346341414285650a8a160c2b58ee68acb068c00785650b160c941d48f069e3b245c78e8f1f90ce2ddc58e853b1e2d3c7640d86c49e372ddc58e8edf1e2f269c4bc89a512a63c5619b830a9dbf193449445658aca341414086bb03460ae417e8edf1e2e0f546c889cb1e2a15dc7874f158aca34141408f1707aa36440d18edf09b20f3c1ee8f149e3326f44d5888313913c5635d8065001e0bf4780804d064a15d478a4f178346159468282811dbe003c23e8383071a0c942ba82fd1e2b1aec789c2b91e23272c787c9bd135626d44e48d49152a1932786cf0b0d853c164338f0518c7318c4de4f0b934e188c4d24edf9a0a038c031800f09ca278c1c183cd064a0d9c1b486951dbe3c2637485189dbf013c0a4842f011631ec0b88d8e8acb068c03280631e120b642c084e50c7e3b7c2b24f0985663c1e4f18eda9e0b1b0c40d8b771e0714ec4d54f0184861bd433f4eff8b0e3b9a777c95d1dde271277ec86710c2381c3c08cd310362ddc58e8537134e25e44d28a7312a51e064d1895f138226e444587811629381e43089c7136626ec4d4897f1dd6381a77ccef31df23bee4e689830992268277cc9171def3bd41318ed59daa25e277ac999099225ea779c9c712fe13244ce4ef1866e25f2777c9cd130626fc4d089b7176229ca776c9c713662da44dd4eeb93660cdc4ac4ee9938a27344c189bf135a26842df8537152a2be2433c867134e14b44d24ee7833a058a772ccd31dc33b844c24ee3825a058a6dccdb913853b864d18d4112e536e64de896f1b72267a76fc54500ca003c23e847f0d2e0e0c142832302c616240ce41a383463b6a76ec9810992267a76dc06500c60b6276cca950a6d3b5e37c86b49dab13244cb4ed38916265a718c9c5139a26fc66889ac83471394718868d03453b46159847c9c6331ac1c18e7c98d7120414086ba834731ac2a28e311a0a0c7c19082850502038c349859b02c6013c0d1820a9c6331ac2a284e500ca1a4c7188589033a058c142847e9c63003c19183a908f915962a2800f06460ea41d7848107be0a141a6856502c531ae63582811a0931ae2728c6b0d2616542c983631c620d9c28c8ddc9c63341418d828501c6013c0b5820b0346058a635c4e508fa1bec2728063001e0e0c1e682b3064a116466b851b1c62029c496436186c20ebc19143eb80be319a0f6c6590cae1aa435383eb020607b46354ecf81c6044c1464ecd81c61a4423f84e31d9700146334d4d9a9a1eba764c04f07122e9a763c5b50bd22f14716cd8d1c5904b611582d8811f04b404780c29403129c5004ec5866e103c1ab8a3b0e692a362c08a8c9d871f643e74ea7800e3a9a6edc52d1bb53b0615585ff0d6d3afe682881709053af62528c510d6a17b452b810902263aee6828483102e10ca75cc67f0cf208740fb8583048532865d38bc51941383e0b68e0e9d6f094c3f94eb58ae205bc5114eb388a23672758c4511a5e029c21783b5165633d438fc17704bd1c7609f871e806f1c7401b4d2f814e34ba757cce104ed3ab6284850308593aae1c785b29d53088433f4ea7800a00243fc42038d0219e410182429d4b0e3c71f4ea3821e051a750c009000a001c4014c4194ba09dc2438c409d3f06d40d981ff04893a76027832108593a6e22e84ad085d3a660ba825a9d2f05f46c4854e81b7137406d4a7b847e19f227cca7b09f13a5620787c69a47)) (q (ReplayFast.packedGroup 6 0x3d4a795cf2b12553ef64df895d130626dc53989c49e3b0b6c2a281a3004616242c08f1d05a93eee0b1805c9e3b0ed478e89f51e7a0b4c11382211f73082c7b7ccf511f93c761da8b251ede3cf47bc8f1d09093dbe1da86951ede12840278f539e7a0b4c11382210416096c1584cc187ba002216dc2db0346330423a8f53026e0b4a660ccc105a938ee4d589b50a4a3ce2660c1a305b6330471d83111f6f10ac73286d9187a38f47a0847905a637bc048805a9f6b033446f4fb394ba24f2660c3b519813aa61178ea89983328c660832485b70b6c16a4fb18896379c24242db8db60b6a7d4cf470d4e20345bb853712150b6e0d182db1eeb003417b8c9685b73cf40d183b5064a0b6c16947b19e8e1ec279ec063025e205c24242db83460b6c1b183691cca08bc11582210da21a4c346867f0b2a24b40bb81ac9e7326ac4e48acd13850b6e0d182b3081a003416d8f7509093c363e587151d9b25bc58789809c770acc2068cc1801a325e16d848498d7219c353880d100e2ddc5208f5f0a6e3c32594c40f1e791ec63e28a530d4e3da216dc10b025e03aa0d1c1a318d60b6c64b85451e822ca418c87b1063e0c8471d8f391f56017c7d0857f0ada092432885b5039e013c34d8ecd0d3e13ac660842e9e7338ec7a08a051d1a11fc02f81cf050216d410586650ac2194271dc6db1d1a073c36c85b4965331ac64b8f4105b6068c71d81371f562ca42c283130ff52ca671d813705b631ac64b8f411e72068c7d18fa907ba00245948fa09c7731ac64b8f410a8a0b6c0d18b11140a11f47138e3a9e731b6c16d82d118d6325c7a0854503462c44502847d1c77017c1c48b2518cd359e6c6825c992f0b6c6b386bb054e0aa41408c97009d359e6b38e3b0f620b6c79c8fb11f5631ac0d18fb306221ebc02f87f90ffe0fac2c585790022098c6e74fb39946120c14285b89acf1ec416d8f391f623eac63581a30dba275c7d48d6719453ec67a08c6a9e7311f465181a318d60b6c5028b111acd38ee16d8c6b03460acc79c8daf08fa38ec7d486dd07ba0024193805f0ff63eb62c585790ca13ea62db8285090538ee11789d700b90b6e3d88c6b1e8238ec16d4fa1800a1fea71dc7b118d6068c36d8f4108fe2f7407580491c7616d436c82da965315fc5944bdd97ba00127c8cfa31f220c8a797c47d08fe328c7bc8f2e9ec326ac4e589c91ec226d27c8c04d1c7d3d4e11785b298d7068c6358f531f220c6475f80e91a121fea7c8c1a318d615147a98fa11f223ea42c385851f463eb416c4faf963e35227d6cdaf13c631a27d4c1a318d615147a98fa11f523e4416c4fa180ca089c11088171b5e120c02e828101c60c5c7d04fab800a0f546d74fa9859e23647d3ca051f1e11f27d2c9c1139a25cc4af89c7137236b44d14f9d92de26f47ce89c8981f103c60740c5818a06b27d1c3a905ee0c8a7a9cf5305a93e86105804e9f3f27044af89c7130a26e419b840f0a5a184c5b74f9d92b6267c4da8dad13853e6e4e589bd12b626044da8f999a920cdc7cbcb1f06153e4e4e085c1138d3d4e36d8f529f23018c40b8f389eb714b45ff8d489ea711fc23e812f1e3b205c03282d29da305dc12b4c6b98d63b440d18ebf01d23e3c23e84c505021aec07182850f620ae417e8f9105b234ac032822100ba0c4418a804f04163e4c7a9868f1e3a165c0bb8f5a9e3b05942c68f1c9f2b05dc4964f53898a05947a94f9389ae1a5c78986910dea19fc2c94f91859e278c4568cfb0f813e3e40b82f700bd1e064e68781138d3e3640d8f8996ee2c7429b8f169ef73dec2404e299c52249a704c9ab137a27244ad8981136a171c7044f87935e27344c2895f113637e44dc4f1993961b1440d8b771e313dfe651847c9da33b4416a4f7b9ef210ba7a4cf49085d3dde28385090cfd3d267bc8ebe86930bd41a44f3f937e188c4db4f1f9e2619fc35086f49da31b6c7684f1386c60ebc2024ed198d63afc0978f7908fa0ea417b8f1298d73ddc1598ed118d61ad436a8f1f1e720b62768cf1f05663ce415c82fd1e7e3dfc7c38ed1098a3dec00484d90d1e3d247b54f7b898a0bf47bd83269f0f3c7c7bf82b31e723d742c5858d064e0cac004804d08fa0f7434d82430cfd3dfe79f82b31e720ae47688f7f1d953cfe1598f3913c60024002832718ce16446344f1f9eee0acc79c81a3057208bc16782270442120c23e80e90502038c02e86bb1eba0bf478f830f009e082c0b28f3f15b215e42c88f4a95b3131456c4f3f8b1615d42c78f3e9e3f13147c38f8915b21a3c7c58f5b0d8a095c40d81651e3d3e2e4e089c71ebe26144dc895f0f8628c45394ad999022b627c4c4c509ae1a5c7b54f878cfe1a6c37a84d70a12143c7c385771e213e1e01f808b11bd3e164d689bf0a4e3ba27c1c9af12e627044af89cd138e268c2938b489f030cdc74a4f7f898a13644e586c51032294c4b789ab137a2724726899e9efb357c35d4ad993961b1440d8b77135626f456c89c29ef715e47a4c5911e913de60468f369eef0acc23e8f758db60b527b9c74d0d153dc64078d189edf0bf46dcc96f139226042078db89edb09744964f6b90ce3d8c362881b10322ddc5298f6910c23b4a7b4c9ad137e2b644e24f6790c21aa27b2c9d91a313d8e4d7897312be27344dc889b1b4a268a7b0c26313853d7e44589cc9097) (q (ReplayFast.packedGroup 6 0x12c447800b03be15d4635858f0346066c34c813109be3f8435a86610da5404e75f85a3202304c47bc483ba00a3d248068c6b19460c94193848300961aec4478b1b011a168c41d8577088e1a62803c2fd152b13144e58945135626f44e485c710ee2a5443d5005a00e31ac17e900505fa328c19283271396012c720888f011a40442bb8f10a023002c026818111fa3d3c12e4883858a220a693c0d51076349c0684f5f935e27044e68f5f13b21eb2807c36706c61462441c93d11062502806c47d1e560aca805c4810a3604947bd5009857a24f2803cc6b05fa4004802c57520073c444e5500199460c941da847c9fff0af44a34feb857a2502788c945058a3c42635cc6b148e3d26252840c98d711241b383631e92163c1b48c6a9fc300140754f4989b61ba428c8f3d89361032635c6931e7a139c272881713920bf47f08c6b1e913f8620683290906012c7bc8d031fc13cf64e482fd1bba3cac635c48705aa20345bb8c6b13553cae23e8f2f00c6205a635c64d13791b4e33982308a0b171c3268a031ee22512224c69319460c94193859900960ebc1da8e4113c6346c23e80eb000a190411f82db8d9e19fa16acfb30d561eb456541a383460ed416a82db0892003417b8cc11e7a1b4c2a28313063215fc2b685870d1a31ac28282d897c32f8430c861513612f864d9862313752d1e7958b471f85141601f84871ffa0a441408d8d054e12145f0869f0d22141406180d311f21aac4068fd1963a3caa635c487057227d402780e3022a12842428d671f4a1314362881914a63f0c48a46d385aa112466082db0346121c15c82fd0da6126c25283111fa23d1c346868f18d61a447774fd185aa0b6c22481a30da6126c6608f3d0d1a0b6434d8fea8da70b542248cc105ee0b6c0d183b505fa0cac2c585910af21a347e8848705723fd43694ff989b20f7a369cf470da53fd6153869b0d6d3f4615c89f5009e038c7a5848488930b6c16a81a3076a19942248fd10a8a15b45928e650d1a3f7a7e8c44903460ed416d866505aa336419483251cca0d8c2c885791fbe0b3c16887f114f30014634444985b63cf434682d905aa0b6c0d183b514f21514592868d0856126c2248fd094f3068c1da82db0cca121c17e8329064a12942c885790d1a29e27e7c867101a203c5bb87dd0a6e269c4d4889313493e566c6825894f33d1c15c86d398d62452332c57f0b160c9216dc2d503460ed416d82f705ea330479e8f950a8a0c4c33289f5093e0a9c6288ffd001229e420486f91fea1b4c1ef4a7985b60b546608f3d1f2a15140d1866513ea0a9c7fe8aff05b1199616d8f9506320c4c2a282d519823cf417b81a3076a121c17e866514f212840278fcf1ff2276a7fec2270442082a4edc96f137a270c4c089db13913fe626b8485050a0a04105822105b13f3e7fa848505023d5612b892c94f3121c15c84c301c612142628ff514f119967ca854505aa0b6c6608f3d05ea0bdc0d183b51eaa12840278fcf090a0a14140820b0cea19927aacf9503460ed416a82db05ee0bd46608f3d06323fe41678f5500120f3c1fd84850216130a7cac2d505b633040d1848705fa3e547fe84a51e71330617b85b91e82275c1428485026e33027fec1a31f2a0b5424382fd1ffa40044fa82a7093e3ffa800c69515b73c344d589bd15b6270a7ffc6f90d6d3ff60d18f95090e0bf479cc9ab137a149c79c4ffb8a6e280c3e2880f0fd619644e287ad13753fd616784e500113e5616d82f705aa068c7fa8e651fee068c7fa84a505aa0b6c17b82f5093639941888f3d1f2a3fe637a8feb05b13e561678f55001219d41e78693090a166414282811f2a082a7fbc1cf0b713fd60d183b51fe70cac7f8c58f12251996747820b1d5219947f7c3df00113d5616782d10012139431f83de88930b540d183b500ca3d5402e80e9012211245a84fed8b06163c1924f3d826e3cf27e8c06500c23d542758b5100b90b6e0d183b505aa3f442158e6505b624b46c68d6703f205c414680e701d2017416c4feb80ca3c4c7544fe381d21fea16dc1a31fa21294215849b05aa0ed424382cf05a23f8c2a2831f1ace0b6c2b8858308121a541a68fe90fe222b27f4c9bd12b626d44e1898113922d4c5a38a7285b70b540d182db1fa20b447f1831f007e126c253814908563f827f1c1a31fa2126c16a84a705a2052416784a508560b6c1da848705fa3364192836906c63f8c7f2857d1fce03543e087f189ca191c3f84fe790ce3ce27f2c6930b293f8e2c78fe181aa237a7efcf41039e16d42dc8fdd871a19427edc05f0ca13f6615386f918a13f5e5298fc29fab1be400f4fd393ea0a9c6284fd1834610347dbc0231e3b16244894d6b88ea16cc1ee865085b710946b542d585b60b5264bcaf7126d0b6e78e81a305b611d436e85b285b7068c78e8c971f6e0b6a6f7c1fb04b90b6e78e82db0346008c6b583690b123d041698def0252034c46f4c97801a0e3c64b4fcf89b2140c2808ea9001129e64e5895b1386267c53c86c49f9b12840274fcb929a25dc4be897b1b5a25fa78ec2d50db63c727e4c971081e260a7e3c4e11f8b136c6dc4f7580ba3b2a78ec1a31eea3c724edc40f13b53efe4b58fbf12e53f0e4958b5312513f064038a410d86272a7dfcd4912d13d4e08a811704b93c7678e81a31cca129421582db0a8a) (ReplayFast.packedGroup 6 0x3b9c0c385890492147c4ad899f136a26044e183ef066e2b5c2ae482d89ce018c45441dd89ce018c68d847f0752205c31a9014818b03c42a281a3201a0c8406284db08fe07744f28d010e33001407086fba056013a0eec4db08fa07747bc88170d26019437d804f01d6002c0f0825b0562082c11989c9128a26f44da89c3052e3c9a37dc1091ed9077626d86e917aa18d436f40c581e2403418f85450346077441686930d2a1c642cd89e50df634040028649205640742da86df189610bc033847b08e203140484d01a06e319a0eec0f1201a0c7c0ee86930d2a3cb20eec0f1201a0c7c2c1803f1d7e3de4217854503ba138427284711e261b3c36b808f0cfe34045f3823d1fc1340608280ca83bb0c7c2c1803f0ad63afc7bc842f0a8a11f440b869500ca023c0ce847103ba3402806d00d09b611f423f8fa31ef20d9c1b483630a3604140a38de701a1411e4b48961159e252a806c0f1201a279478e9046a09b0124070904b80ba0762824c9770916258238cc71908f9411e7d18f910da6001a821c4e51ee94036416900c83bb205c032804901c207740b18f8ea01b0bf434a8db897ab205c81284e50dbd20b607884498b06244a098c24b0edd03c60988f4908922f5463e8ca306ce0d8c35a80f10df21374416847e81e304c47a48bd518fa0acc65183670b46018c40b83890d7633d4273847f01e231ea5eac1311e9240345ea90430d761ad4797850919ae406c1c49044a0872f540988f4906520c9c159804b06ce0da423e84832036379c35a850f1eed2f560988f4908922f542c9836706d2410c35d831b208b33d449650439e920ca4159804b0906406c6f381491eef033447b4bd5a01a04c47a48bd51eee3cbc34b869309d540360988f49201a410c26d84d909ae205c241901b208e411434c5047a026142435a504586520c9c025804d0afa03ac00586bb106e0aba821c1311e9240342248ed70d9e1ad2820c4dd1e55390624589989ab703ac74183dd090104c66ad8f3d02621374800847f06ce0d8c41641318892356c72081311ec1407636983891cd216d40e4901c8da716cc11485b882631b4c6ad904109b2112479e8f77026216741b3831b208600141f5c00707d5410e3228e690b6a072480e842ea083356c79e847d1e5e0aca81fc9e11279390679e84db200211f423f836706c60acc28d81251e5d356e36984491ab604c47208f60a07b40ec30c8877128540ee43b893e9a9b00146e98dcf000e35347535033839240e402e4e418da6356c09884490b260d9c1af8e4106c61fc417e903309ce236471d8649090e39a421787fb014224b281cc19102c540de32490359cd20172819c40d06520acc025804d0906223c0058e3ea06305ac0b1502f928e27844e6502d80c2194480a501788fa0e342178f2f202e01843284e4188921b4c6ad813105fa39042438e3aa0571924801c1c90b693f16072805a9c831b4c23f847d1ab604c4224859306ce377418d842f1e5e405c325808d0c2216c402d816b02c6061c4a289ab139226d44e188c30ba21f4c7b841318afa2f547bb8ca3064a40042d98e41009619140988fe09ab71b4c22485951eee3f142158e650b2a24b42b085b503f6356a7e2c6d3089216742ca83671eee1a5c18d8fc50d2624b421780a1015215844368c3d009d3f1636984490b3a16541b38f77063610bc2b090169eef2f542068329056601342dc8c7d1d0638fa795c4810a3604940754f1f85fa0acc7e2847c8da7112417e8f1f1eee1b4c17e9003152a3caa814c6f30a3e04940a350038da60bf4193857d2005408620783f08da70bf43698f77890e0ed4192857d1fcd1b4e7bb86d306ce3f1e34985929eef0bf420682b31f8e11f278fc44905fa16741b38f7720423c7c808cf2b1d7e4044217502587ae205a810c2fd081a0acc54a847c9fcb137426c80069eef11247f24f1f890e3ce2369cf2b1d7e10bc2738f7888931b4c2248f49148e3c7c7f6858f00960ea4800848318fa1aec26280d7111e0a4473685b70372272c4a28c2b858a21dc61582789e3f1b4c80c84491e92213c35d866120420c6c7b74e699d0616d2224c4490da639a41da840d0856399479e83251fda0d8c2ba8f1f00c23ddc81285b111fa20dc813c1711dcd409680f805b01ca1214811c1350121407e0e685b89eef1bd442a867e9e3f1bd478f86391cda18dc00387929e3f19fc0fb823d0b6e0e3453c4e6988921b4c7348fed0b1e012c02683a9064e4004241901b18fa223c0058e6d0b6e07642178065047e3ddc78f501581be039480a804e9cd3112436990190aea0d7c1b38e6918fa0acc217901f09c61a6280fc47f020e379c22586989cd31b4c80f86391cda39a280fc6d320320d9c810831b085e406c1c6901ea0430acc2d9501f8b6a3a0c80e81c914f1407602781d9013e017280dc47d2022120a80ccca30b3218cc2d944498da611241da8cd9064a0d8c3f88635081a39947f6901909ce11d45f78a78a0331b4c1da8cd9064a0d8c3f881a30c6a10347328c3d1fda10ac36f886b0b6a11e40e48a7900b6024405c88de889311242c7836306ce1b4c31a85b30b6a0e24159842f202e1b3c33f821d1c29405e23f8f2f0c96023480acc3d00b540167bc825c98d7260c4db8acf12b920ee4be899b1fd629f2369d0051e92403441d836720260ca402682b30906))))) (q (q (q (ReplayFast.packedGroup 6 0x41e64e5900d181d41de6d78d910ff541d606281a31dfa1fc482190530d3141ce15f8f9aa08707742c08323075e15140628daf08fa1b5c27286cf208619fc75c800720e3087c0b14f0989b63c226d3c6351d911fc60628a9d0a8a068c77e8daf05fa3d24191804b075e095c14887f11b4e3e74814cd9100be41ba6d3c6f32052146426284d904b6024c6d3906f17c21b0440d8819163a294c7de89c3177626f2837c5b30da619423f8c0c503463bf46d78a9d1e920c8c1d78695069a41bc7ce87f10da6364402d8c66a0df068c77e901789b611f27c7cbbb101a2c744f789b49e93151418e8d8d1ace0a1c144864b1e57072c3fd4efd87520acc6c68545050e0a246b380e90c96073c0e58f8e818b3bf46ad8f4920d6031277ec0c50d1e03147958d5b202e162c3328ca31df900860328020a09b413464b883b153e188c77a5017818a3cac6ad901719460c9477ec3b520dd3bde3c08eef1c0e3bdc77e506f8d3e41b680d842ea0cb017402f805b1a99405e062859111fa3cac80b842b15572aac732506384c624f280bc3671e5610bc80b9068a09b245440d8b77121e193448550179e560c6c0628367085e02a402780a1209a356c83190170d2221b44388c3ca09b0314795845b19ae356c79e904d1946406a826c0c50b2223f40628f2b08b6335c0548d5b1e7a36741b190418d3610e2795cf2b018a356c1938fa98b2223f2798c81b153d3cae0628d5b064e15e42c8858b065210348318f2b05fa0acc7984f6fa09a201a798c04d1e9e41940b2818102be16e44338917122a3cc47d482c520793cae0628d5b064e15e42c8858b06ce3d7483181a3081a0acc194804d00963d3c10790650302057c0ae800b0b72410479584bf09b208c46a64d5b818a161c6ad906d094a1aec1908f6ea0db356c0628585004641ae34d86b4a0cf206c4868bd596f62c744848bd50616240419b89049f3f3e7c4b94d5b818a15148338d5b0856096c79a4a33857e28ca6adcd5b1e6a0312834d01b1d7e205c0318f789ab7419c062856d0afe418c6ad8b3f20d13dee1248063079e3dea834cc7d20d12cfe3698d3d167d356e06290630a8a15fc2b6858520ce0c846ad881700c641a675f8f790d3e10ba6adc38d04921a7c348869b085e367412b80a91ab60ad421c847f03f621c42da5067818a151459285851f46008c2a285871e9e23f4832d01b04b9418e34680c48f43103c3d0482d9266251c49d893f126a250c4168936a0932f9c4b44fb7a092260a720c9c5091626725f3ce41136d03c6496849f1fa9031607880c517ce12947db4be781e2346c078844917cd41864cf895b139626048068a7d146a2b3a6ffcdff14b92f9e5f380c5136a272c4e18619139225142438ac4a08b2514562cac514b92f9e06280f117ce4114215854504b624b25b1c9b7130627144d08b6312b9417e355905d852e246282dca431f7941161da854509863d4c4964be7818a0bf434a849b12de26044e48945090e2b2e70f8a5c94871aac3538acb0b8229744a140c5818a290c0788be70d76416c82289cb137a3e8c22489450522270c241847d01ae13147398b0a948703c45218d1b8ae2244a521c0f1018a2f9c35d905b1486160c68d904586424112521c6b50d76416c2cd8a4310d5416e18e904497cf03c42248be6a0b3266460d893aa0af11746ce4c0f936a26f44ad896f181e26027e0c6c51fd6188c80e4da7937225cc4af89851892107c6d3879c97cf2f9c0628fc0a0ab17045af505389ae11f2828c5c10cb140a637984d70902146422b90289b970a446e5504f98d2272a7e0c9cb128a26f44e489c3058a170430a8fc11a31413652089e111fd38be717892aa0973bd481d503d928e24ec2458934a03b0af449f500d9dba272a7c9c949139a3e4c68c4fa18b823462741caf7127531a64a282c51f3531266248972983340f43604be79f4203c47418d3d018a30642c1854517ce3c4c6344fa181e23a0c69e8321018a30642a28f911e26160c2b58061033a3e4463e85810dea40b430885b11f4211fc26284e320193e86072816300b531a663486f520592f9e69e8c690b6a39a45f3847f209610bc80e8fa0a0971424283902c97cf41345f381c91fc140de070847e98d318e47368c68a05b3ae42da500d9396325c40d8a2f163a256c4da8cb11301325e4f08c9712753e4626e847f202a049433086630a3d3a0e0788c190b023e8c7c885b30b7218dc63e8e82983303c42a28c191ea93eee26e8481024a147a69ec38d1a7934067418d009a770e3469d4f27899224da6add02d1ef1346e7d183231f2216cc2dc86d30096002c6ad80630ca1306607885451e9e0ac460c856f064615842da81fb009e02a412d4c199e9e0314078854518320c8c1588f4f0d323eec68d80a104b5346e6af8d051a35306606286f301e20c7c7938c189f77018c81684e308fd3c9e062900f09ae1a62778c87108f93b9e1c684d908f9346e6808e8303f6412a680c5b511aa3eec3284c19928a27244cf89b5139625bc4e182bd0c32122c7e08b1297ab26c44ab8c191de20d5a56bc47f0906139440b40c5818a1ad436780c50d7611f4521c3a9208907be32d81ef0cad22a606f804e905b0fbc19b8d4114860d5a062c0c509ce03c40ee882d0d260184031854505fa346c23f83a9024a039480a805b0c2216c434a86cd02c6) (ReplayFast.packedGroup 6 0x21748358f8f018a3d5c80b81a3018a008c23d82b319460d9c21781131995405e0d180c510ba008c2c28f571f4611ec14781cf0d3e332c0898a609f1f031401181a3172a1aec7c78a050fc93eb63288fad0ada328a7c7c1a3018a2e540118f8f1ea21f927c7d017034603145ca885d20323e3c6d7868f20c9406680b81a3018a21742b68f8f167d405e0d180c5172a21742bf80c50b16328c6d7802300be017463e88aca01f3d5c23d80c9051e073c0ea804f02261fec8118faa9f9f41bc7c7c47b05113d5e24182830b713d4627380e91a523eaa7a4c6350b693cae23787fa9e33188c4874f01935e270457a89cc9dfb242c48a8af513793b662078c069d3320344038b771482222c735cbe10d8139067e78f66981f13146074e3381c60ada718cf131c61303e26f8c0f13952e7623e847f0752038c0274b7f839611bc1438b0b830e0a445854b4397c22942585c9bd13863e3c4e44ad98aea15dc80c4a1b940a1fea42ec02312591fc65858615168516767a28197000d158615386ba88df072c0b1442992ae26ec719899a86c3170450d8bba864f15b42bc83268343068411842459c8225b2064c1d7051d008e06281a3004603241da842b1cca07766c68b9d1acd03260ee869f03ba1a3c011842f01420d8406281dd01922a740d1824520021a34348886d03ba0bf40628023153a03241b08d9d034610bc1229001098a328c3468d9108520c940268c7d09d601941ee858d0d36090c7ab442990ce1e047a38be10d823b644774245814202a4064868d04890d860ee868f0046077422d8cd7014202a40d1868d20ae03140648a9d048a0c941d79040848b0c6c2c58d8d009e39bc83241dd818a008c0ee836708520d846518325200236bc02683af048a11bc3fd8c7d153a1424349856109d601944e98f010b39091601181dd06ce0314214836120020c941d78ca318fa36bc54e84d910ba136c3f885772032272c41b84db098a09140b289c9057e3d423f8c7f10b39217601180c503ba0d9c2148361194636bc237c59913a61fea1b0c5450642359a0eec023085e02a40d180c5153a077406480a106c240042628ca305fa1fec6c8869313960afc78c41dd804610bc05087fb018a008c0d18d9d085e02a405080c903ba0ea423e831b007a166463e885d08de36444f184df20e6272a42ec0c906c2164a3f8c7fb02da064c7a2446f82da001c0c8823f03590d8618d81dd9b1a013c7958286819315141908d8e804703140d180c9076a10340118d8d0b0a0a240748f488193068c0628efd153a36bc0ee836706c20c9c191804d0a1203242b6856b0ae211b4237820f20e21a4c37987930fe2147c26c8e6a8fe3031c74c40c9818a068c77e81dd06ce1424064869f08d91426223847c819307741b383270a8a03140d18efd1b5e03242348ad28193068c0628efd1b5e07741b3832706461514026836101921fec838847d048b13642848e308193414c237834d1b5e166c12d80c9048a1fec8389017097e3fe400381911e8909166c886d3006209140d641dd818a068c77e8daf153a0bf43f88329064e3d7442e804d03ba162c2c8857915b2403c832869516fd403e6c8900f0522219c7a3890b0a6e280c4078f671229403e143815f04ad2e1e245896a96ff20043da87af00221ffc3fe88030a4a17445bf8d4095b336bc54e868d20e241946c88867097e3fe46a681d1050e0a4448b820f17c2243411881870ab224543e78a531ecd07763f88327018a068c77e8daf153a0bf40ee857515b21fec6c8904295b31fc419381dd0aea0ca402680c5153a068c77e8daf20e22b645c3857d0aea083c379900f09b21e4c735c007032e07442b08230970f414c78f4ad9818a068c77e907683bb1fc40628a9d1eba0c9c0d18efd1b5e0bf47358ad90b1e1fec6c881dd170e11f463e84df000e074483fc28720fb0a4483ac9ab137a272457acaf50c992e1e6d783290ff601346c88a9d170e11f427583dd00ca3c02718c0071e8a2f9410f867e970f018c03086531e0107763f881a3018a3bf417e8a9d1b5e39ac56c87fb1b22219c7ae89e303ba1a5423e8e3102ca2e1a718c9ab0a763c344b789c90916267a5c3c0070c823d1410f82da95b339ac3f880c5153a068c77e8daf05fa16543fd8d911e8e41d425f8db908fa31f426284df1c6235340e8819104620a1c11989cb05222f845c38ad8a0eb1a5478f4e6b8fe2031454e8f5d064e068c77e8daf05fa41c483a858f1e1239ac83dc9cb20f30afc7875075818a068c77e90710fe22a7442e8f5d1b5e0bf42ca901720ca36447a384bf1ff235340e88191050e08c423e82910466272c56c84c517c238c45c3cb871cb541c607384dd09011fc606281a31dfa36bc2a287f10afe15b42c38585164a00fc025825720e211f463e86911a06022c5695071852236bc54e868d20a640a4241828320e2061c0b18792a0e3245c5f08a331eea29427ddcb1d13dd3dd640d8819163a294c7de889f177626ca519c957136225f419b8a328fe3151406281a31dfa2a743f888630ade0c8c1d786931eea3eec17e90438d2e36e27ddc5610b653dd62a288630de603146d785191f7613642b18f751e8b3d1400347f18a8a03140d18efd1b5e2a743f885810b060c8c02683af208641d483b907908fa137c838865317ca0172838c6f51d723c0433f907100b9)) (q (ReplayFast.packedGroup 6 0x9be056883683bf09c413782f705fa077c42585911a35212e030884a8a1b219c7c441df84de0bdc007800d0b0e15b425f8483111e01240ef820f1dc909c617b800d06320c44500831908b64042137c4c505fa37846048f4b1e023e145ea85910af63e0c4338be11cd6381c684882d17be3dac40c826f04e21f6450f850c9e97137c27180089813378417b800d06320c44500c2fd090631f480d888f1abe28046048ed384b223f26f0c4d909ba00221e7c2db0d1a0f3c01182f718fa09940f682db1bc2019434884ea9a3715e468d4de185ee31f426282fd0012137c7698f011bc216446044de1898a0bdc63e800909be3b4c78082fd1bc13c062c38bd49da70bf418c83111e012e1e5c3899a981315ec77b4bd58d1e245c17e8e6b1036206440f8b7714a61efc48a8bd51e8e219c7694bd592120bf41898bd5136630244b48be716413c063478ef6879f008c17b8c7d09b200240f681a305b61a3426b848301c6099426282fd079e3c042c885870af63d1c4338f9f1f1a39aa780c2f718fa1364004868d09ae120c07184c505fa303c6f0c68f1a37245c4868f4b121624541318e5a981f003c189856d062e12fc7cf819b009e2a7c5f081c7103620741188b1d0fde08cc7de89110cb22b7e2e0890e879f0bf418c8311062a013c1e7857b047612fc72082911a110f3e347859684cb0b6c56f802304ca0b6c2c5858d0afe003c1e7832b009a3d3c0c08bcb84ae23f21e7c2db0d3e0f3a5c4d04d1a350f3e16d802305ee07b4132857f2021099616d8adf05b615fc2c583cf0656013401182f718fa1a3413286910b1a13ac032869b1bc10f3e01182f70906038c18a804f05b631f434681ed04ca16340d182fd0d22245c35e85730b1a162c2bf84c509d6148c6c6869b050e07dc1e74523922a3c6c798426585b61bc435a802305b6099417b84dd0b1615fc291884b9096120a291c45b20d914364a9896712f23e044d242658046137426c800905b61bc417b848301c6303c0d1868d0da615cc2bf886709ae16342c584c5001e0bf4291850d17120cac0268bcb050e20dc14880931e02240c482840f083e1e7452087c90fe61b141328c3a97970adc1434b898de20bf418a804f047a19fc308814720ae24547c38f1b1711148e17b848301c6137426c80090de215fc5e58f5d0d3e148a5e5c6f10ae61634007845b062a148c027819b0cea198c5e542db80460bdc16d847c9e3f25144e489bd13563b742e38e009d03357c8024a959d02146a16dc02305ee003416d8a95090631f47be4ccf94821f24774895f130a26e46248ace952b008c17b81ed152a138426d8ccf0d263da42c983111e3d3da617e83191b71333e01182f703da0b6c2248cce8a0b14144de4ccf85fa25144e489bd1356171c7b88a0310f531a666789ca952b0bf401182db05ee07b46348a949a3725244e682971e0131a6189831918d2346c7ce84d7209d31a618c831305ee13142b5858318d2414c4e58945139225bc7acc99f1dff122c6ff4c6998d2245a774cfc10d8139be4b78c0d1301333e4de89ab138616fc66742db85b6217654e892c85b7008c17b81ed0906038c63e885d09ca138426d80091e263bfc16d8f1f06223f1a16dc02305ee120c07181ed10ba138426d8c7d09ca002478986931dfe0b6c774830f139226ac4de89b512b625bc737899e9dd31904774804e85b73bfc3208311062a1664027823b05b53bfe17e8319062e013c6dc8eed8c823ba611e82da90bb008c17b81ed098a0bf442e8ee91e8e272c667c9bd1356270c667887a9dd3151418b8d8f12592c2e004823b1c82071c58582309dcb066c1184e99881e2b3a737c5c71b4939060e381a10415217642e8dfd8aee244a6f0c00904860f3a607c21d181d217601182f7090631f40f682fd10ba41ea1e7c3cf07ba19fa607c1c704523d64027485d81c6151418983190ad60c5c0278c0f0012071c11e820b1b1a24b22cec6c1137a256c4da8981103614b458e8a5483db31f469e86d30011008e42e80c505fa16740f68291004611f423f8fa7173a0dec1d4881705061a3c15382050cca019477f90011e8e164472089148047217483580229a0325e44d489af1e2e2ec44cb4bdf936227044ab897d133626ec5f0887f97622952011c85d0d1a031442e81ed0b3a30c42418023052221fc3478283098a0bf45ef8d011a13219c7808be10d82206c40c8b7714a63d9c7b44d01898a0a442a2856d0b0e16140b18691030e307e776891717c2334c7ba8a3297bf1674062802310ba07b4618848301c62f7c332487f986236bc3f241ed8b3a2174062802303461aec0f68fa71cde2e720f6cc311b5e31f40f684e50fca378400341ed9862120c0718c7d098a0bf468081ed050e072c0e8804f000e137c26c868f10fe3d1c77b886706363ba474c86a70aca091476f87c30f96290438a8ee490ff013c17e85870b0a0c847d2832797c2419c36041ed986236bc17e87f7002600b43ff80110ff218542e08d0920ca21fc2bc832714061f143fa8419101e1fac60f81ec9a1336bc6844d01986231f417e857f0b1616342b98d01050e074400384df122a24344928931123624a448f8e291bf934062c68daf0f25167642e80c51f1e405c502847d08fe3a340738283040a1a341d48665071a03147d6859d1a013eb61d48665071a01747d685b4a02f) (q (ReplayFast.packedGroup 6 0x15fc22445798a8a363a132c5790d1a09921a6c17704b509962bc82db00460d34348849b04ca1294253848705fa1664062800d05ee0c4424280eb00c641bc4338eef1c0e2b3460745998af2008c1a6869109360994252848703460bf43c088671dee3d7c3d8859110323be47354523840208c21a6c5790046126c13284a51cca0b6c1da8487034615142c38585063210240628a11097e2efc074847901ce1a441a68eef0a460f7c02e81c71e8a0a1c0c38291121a245c60f86ab17c23bcc4068fbb1465148e25f834d07be3a9c0038dcf05ba3a845f080110fea1fdc296887e84cb15e401183b50afe1a442c5858d09361294732842b090e068c17e82651712077448b890b120a245478d8523101a13243d6899a84cb15e401183b504c915e601184a5076a121c0d182fd16da15e42c98311018a1e847f345798af2008c5b684a51cca10ac17e8a0106221664604892d02ee41f412e4c098c6a275a5bfc63f0dbe19c41ef4a018af2068c0118425076a2db434a849b0856129c06283251fda360c1b48a0096db15e401184a5076a121c0d1831f06321a540628b6d1fd21e8673287a11fed2db60118319063e126c0d18579084a1a54062842b094e0ed42c18d83007e280604780e702923ed22bcc023094a121c0d182fd0af228042c98311018a1e047f34a018af2008c2528e65084a0b6c24381a30a8a0c7c18c80c514222dfc5df80e914023fa2508c6651fed15e601184a51cca129c21282db076a121c17e8579142233645b682f71f623fdc83c8f5e97ab071c7f74b6d8af20b6c0118425076a28442528e6503460bf40628fed1b0603a423c8a011fee072c14382911df928462bc802309361294732842505b60ed40d185450b060c6406287a1090a03a40738a010396058c0ce86f500ca38c2500c033005e112a3d0c4791b0515e601184a50af2126c732842b090e0bf43d08311140238247af4a0185ee275c4f68ff70c2207ec0fc825f201a28023d0c023094a15e473281a305fa03143c08bbf01d21fec0e5907e8f0339940e787808af3008c252848703460c7c18c80c50af21e044e4828705221aac4068b1d136a272c4c0895b1e2a26f23c0ce650b72199623c8bbe8af30c6473283b503963f8c6c143278afe162c19542db85b61a4416d868d064d1416551833716d9140e4ab899b13622c5c4b543278a060b6c0118477076a121c0d182fd0a0a27d424f84a50cca00840078327065616442bc8d6b177e15b60f0824711fa33d4105816510ce242c48187a112090c9e0118505094a140c16d856d098a161424f80211ad63e7c2c382fd064d141628182db004613141da8505142200843c08329065616442bc8d6b17a91e0616d868f1422008c73286650622141428184c5090e0bf44388c0910ce3bbc3c08bdf17c22cdc607cd0113491996011847703461992604c02308ea275c2db81cf01892846282850305b6008c23a84c5076a121c17e8f3d0936378419586d30af23d7c4338e6b0f622062282c50305b6008c23a84c5076a15b42c385850a0a21c42d98a1117aa0c8a508c02308ee068c18c8e650ccb2efc062450585b616142b68503004611d426283b5090e068c24d84a109b21374191906f00123e7c735881b10322c74529905b0b0e303a281c2db0d1a1a4401182db0afe0ed42c5832b09361294732858d0ae611dc0d182fd0a062efc5c4450380460b6c2bf83b50b160cac132ce650856163433289ed03f607e41324501934237fc49d42db85b6138428242db80463b342818c09090e0bf456d85030046140424f8ecd05b6131424383130a0a1a4c4cf896f130226d44e18b1712b514160118501093e357c281c0231d9a0ed47f98c090a0a068c01184770a0227d416d85031e96167410681e3093e3b342628487062615ac42b889911a6267c4de896f139626d44ad8ee90a5a2a5c40f87bf184630dc6a284f68b3b0a9c50845038a0a008c28089f51d9a302416d8477076a068c28145058046140424f89f505b6139427386e31e2600243208e228a073fcc189856b209e0a9c14445019d9a302401184c5076a0bf428084c3022a045c2828db909c2140c634450580460ed476685010986045c08a8c0908ee068c17e8503065615d44e489ab05121412281c5451ed9140617e8023090e135c76685011812276a280c023076a128402785010a060b6c6f08c09090e0bf411e867f0c22167477284db098a27247af86c11032294c16a4ee580460ed4250804f08ee068c5df459d80460ed4250804f05b6378411e85030a0219fc189863d0c22302426d84d7098a16744e54ecd98120b6c17e831906223b342c984c50d2631a2766cc090046129476682db0936399477284e511b23c4c7764ee58632401a766c0230346342623b8bbf1cc9302616d802308ea0bf44eb8d3b0da618447a58009181234226afcfd51259346e43586b69a13139c262848713961b0440d8b831d99302616d802308ea1b4c69d800909ce12944f68e6503f207ec0e7842b13ae1844262848704be28064e4905f100e290436089ca85b7008c0d180c5076a11dc6c141df83960a3a011c02305ee0b6c83581df08f9223e6af82589097251c4ae89b7130626844b883370992092c74a43cf88c63672138c45b1529077e16d868d03bd099612e88fc83bf0f3c132802305ee07b416d81a303bd) (ReplayFast.packedGroup 6 0x13540024891871e0bec2d983db20dd21fe6c881d702c60e342da822d0ca11e063c089ca90d72ac436147a19cca10ca3c0c9130b1211243d087808f6f1bcc2d247a1898a39ac40d881d163a1fbc4da895b138627244de8a73162a260426b899e8f03244c2c4844900461e042a7816f0f4228143fd87b188fe11f40718385009d1e8673283691f391e06489802302f2153a379c48706f611f2332c0e9140a2efc14484851cca0da408b83ab098515e607181a28adb294c5dd436b8a3e0dac28e45639f9231aa26ac133022a0242239c3691d190f7e31c8d1686d312747e64367871a18dc2d9435f893610b2194c42d0866029c23843278c5e1cb216dc38b00bd0b561c5800884cb01346f541e185120a3411381da83bf1c143ae41a3840a0ada078c17d1b1d03164da830b1379008e00f868f003e1a4c01140af8012039c2424023803e008c05784a5076a0314195857501e1031601180af093e007c2b58d5e815f007c16d8023076a121c05781a3018a003417b8485021603ac092869703be275c56c861103c2126c18889cb192e207c3df895b1386267c8068b2083c33d741958ddd06ce1bcc29041df876a1a5c24381df09363c7c4e541df85fa0cac2ba8ada8347008c0d181e11cca19940f08023015e399424382fd03be37f400f41e1815e008c1da801f05b6121c17e82b3065615d46ee84a1009e077e7fb8f38815f008c0d180af1cca0c640628665004602bc00f8319018a39942a282db090a03a42b18f2a815f007c2b5856f05b6008c1da848705fa3e8c242810b015e1a5c1af40af809e3fdc34b89da803f007c34681df003e0b6c1328023076a02bc19583290d22164419382b3090a12ac4fa800f001a121c17e81e101d6018c030906f0ad90786011801f03be3fd44fa401f84ca02bc1598023076a0ca416d81df090a27d4255800f001a0cac1b4848705fa007c34a81e101d601847f9859515b627b40fb81f91b7907861538ff715fe2b6a00fc265015e0acc01183b506520b6c0ef848509560034195836719b2121c17e82d51f6203ac031801f20de2b6a00fc265015e0acc01183b506520b6c0ef8485001a12ac16a80eb00c2336419583671f6227d4243801f13da07ec68d401f8652003c17e886703c23c34496801f19ea3a3c0b28f0285ab099405782b300460ed419482db03be12144fa8f5d19b2068c1538ff701ce0b542ca84bf07be002411d8e4085ab099405782b300460ed419482db03be121407389f5054e3d7466c81a30d6e19842bc41df83be1a34239826500460ed4057832b03be16441938329001a0acc16d848705fa377424284a101d6018c8378f5f122a2f847b782d488e7099401183b5015e0cac0ef8591064e0ca47ae82b319b20b6c24381a305fa377424284a101ce013c7fb84bf07be00240e384bf1e8e219c7af87b117c224343e787eb0ab2061c11882331ff619644d441df84ca02bc01183b50652003419583671eba0acc16d848705fa377424284a103be11cc07581250a421ba471d44738346008c1da8265015e0ca416d8ddd19b2077c34a84a1009e0acc242848705fa039c7fb8adb16fe1ba400482478c821b7a0efc023076a0994057832905b6377425082b3090a003419583671eba121c17e81df01d6018c0928521048e21ac83742479e223d7a0efc023076a099405782b305b63774250804f1fee0bf483d40af815e1a34011847304ca077c6ad82db015e12ac17b8485076a0c9c2c3800d01d60184123800f00c627d42a2906f03c23ee2239c0af0d1a008c1da82db04ca077c6ad82f7015e0c9c2c3800d090e121408580eb00c641bc48b891514862f847b742118d3e1a6c72c41ab82161212057c473004608444fa81df1ab602bc4eb89ed03f627ea057c47303be356c18981a300460b6c13282110956127c17b84851bce003407581250d2a11242cd846d00c2018c4fa800f0a8a078432786df0d66095c10580af03563dda239c69900460ed42a281df1ab60bdc1898211001a12ac16d848501d604946f380d7093e0bd41328fb108e6102405784d50b061be435b8291136a272c4e189450c3239d22ccc2c519c9135601f80ca881333d412b421183be0994011848704221a5417e835f939225bc4a28acb130108460ef8d5b05ee0b6c011826506260bd4243821113ae1844191c9c9208a272a108c485209e0ed408584c31bce112c22b88f683bf08443468023034613544fa8bc10346008c26a89f5177e11e4108832309aa0d8c1af802313ea0a9c16d83b5034627ec14383df038e077a191c4d5004627d4108849f0b32099416d83b503463e8c191840905ea121407382a713f615e65ea828689ab3c74108859904ca0b6c01183b5090e0bf47d184850216013c7fb869513b508462cc854504ca0b6c01183b50422161c2c28fa3090a042c0278ff71b1e1354153869b18a113563488487168e2452108c599004608444fa849f1fb1077e1898b5103bd084601183b50346084402780e3022e0a22108cf1d0421077e63380e703be016a108c2650046166424382fd1f463fdc4ed81a300460b6c13283b50092130c7d183230b323fdc5df80e705ea15e42778487086e166c4e4821117c2272a108c4bf1f86203c40387ef1482272c54f86c31cb62c2c03786c302460ef41ef83e10cb6195c26a82110b821edc448870c8b33)))) (q (q (ReplayFast.packedGroup 6 0x69e49681a7098a244c2c784d505323994588847d20020e2477c4299922613140d3829909aa17ac7248023201a0c9e69788f68533301477e41a7925a069c4a2896f1392244c2c7895b09aa26ac4da88d31132215c2628299133e286c48984d510ae226446989b51356163c4ad89c912de069c4a28299133e13143a980959d4a025214cc3070a4a3c042458da50bba2a4c193880d100e2ddc5c18b1d0ed20a62549c3070a4a206c40c8b7717062c743b5829994560a6420d409580460da404a4753834e25144b789c9122601240bb8753133e122c12b829103f627c43088ac68ea7078c4a289130b1e256c26a89ab12de0c1c4da852511a6226442b84c500d220344038b7717062c743b48aeb14560a6420d8733092a09445eb42999a2610440a8815311861afc1e58299023e03e2034c1e3128a163c4ad896f060e234c42b8069162239b468c80790ff6176c394814f187a1d4c3088169152627820d3c1a71259286e334866b0bd631645e241a792de2724489858f12b613544d589b5098a30140d385bd1b4a11cc4cf41a79226163c4ad84d5135625bc18389c9136a149426281a7133e3c042458da50bba286c40d881916ee2e0c5298a2b08461aac0b28dca980b17ac78e4327899a133c6568c050e420c9c3614b71839e370c0b587fa812b389c0278095206e1fea50dc4c51e56069c4cf84cd099e286c1c48b7109093df61508ed09aeb0eb423e4ca98bba32a224bca530f8a106426285c70de635d431186291192223424b895498b30da428f810508fd03e634484131a2605440a988c30d7e18bc13e82750e4e03e462c4f779cca2b6423e83890c9610ca04ac0951eeb0d9c7ba80069d4b003c7524f758c7239a2586c38f05f62c345d34e49809a126c5248b111f223de4724416b82d607341054e6d88fe3b9c07280051cda400a7b7c38f10153db604c825a9ed7297449f4f69821e147a7afc3891b213d2e1c48115009d3ce6400848b0ff938763328e1d00093cde71683890b713cae1c7836707be02ba78fce37009d39d607184849c5b38b40274e21987a40c43088e20834f008c0d38e27880239d20d3ce27034e363a78ec2a104823c72713ced71b1a3c74027836901c60a341138e2705b13c760e781770415307e6c68c1e9e2b26d44de862311a6215c60b86c1163e0312789c32d01893aae5f68eab0ff53c46074866514b60a3c27181d500093c361608d429e07025c27a4b719b223f8a50dced716e2234c44c88570c2218bc4ee870301e6013c2618c3d14353c062ed8e3113b22b9277ece651d193be63d0804e87ff17a41c483ff0636128c1dd4ef788fe2c446db8433202a3cda776c3c10aad36ee24389f5083a13dc27a81e31b753b9667a86ba980b32b46024ed79b1a3b36144828701c63a12756c5e9004639d2568c5dd15a13a5e26684cf13ba1c0c248829f0d553a160e7804e9ceb17a41c4849d077539be01580290ab5396e4fa8e8c9cb3127c377884e9c830e241dd4dbf891e36fa1afc45906bd2c9e17e8b27003d37360fc8dcc9a8701e46a14e318612176c29b4e2381c611fa60bc6c110321f64529881b16ee2cdc6e0864d15c228741d081f102060f1460b8d1e91771f1452988ba9c13049408281469aef126c6bb46f38fb2294c3d686f3143937ae226842c8adb2064742856c89ab13544e545099c12388a26ac50918ce112426a8deb0bda153c4da89c3128a1864489858902de05e44ad8e3f13ea0e2463c86b5009e1be4089810913c210cc23f881b12de131426b8a2f1d322602711c17d13ea31e2704c2050bda05d467a83891c7d37f64fa86ba9bd711245f084d50a12319c4da89c3128a244c4de82c50b1214b44f0895b1f3620643ec892d1bd616f452b8b5f0b4a12ac1f7837b20a6267a6f5c17b0a9d357e4f0894294b3137423f44d58a12135452b82a90956038c22485ed1226162462886f914b241ca6adc7dd1039142628489ca9a8b125424987209a370e3c4488b111a2f12140858cfc8a1326d422489c30c3214244a289c918ce278440c8a53122624b40bd854f0b7a34624e8c46113a1150e2a185ef1b113366051825e993f14bc2ab43c387860f243f68b1d06152dd62de8b7498d72b647328c9e8f4302a43d04b758eda206c13a86c303722dd2634c49b20ad319e2a0801e8a1313542a185090bde33f449680e31b1a3d4c60fcbcf0519303e2628e8c8a133c74496844909aa1504604860b075a0ee428489cb20e6414c7ce4509885a142434c4c09809a3a5a5eacbe10d852e260fe828696ff3f4440d4b6d8d862c2e15f89ca95b3399423f4acb92ba28ce4a5848b12a127ee7d58a0493b715e414742db85b6278a45fc95d066e260a26ac02309aa22fc2a7878113b627ec4488a1113ea31e4154804f071236bc8144a11840a3f7c5088c7893f7160c33088050b69276e7e986b4917f272c2248be109aa008c2a789b5137a14b4489858902de05e44ad89f50d6a3b5c35d82a9009e22fc3fd8a051d5a131426b8e6e917f1ec41c2850b117d275e147823101ce001a3c0ca9d02fa27d226ac02308921e044ed84d51a7627ec4eb4a019b1a0a224fdcf41026e3b2a4edcd9103ae21fc1c4838d0b6a05cc027865101c63d0406444d5912213543fd49d79a7641bc1c784750712403c7e744d581d2199450284851fbe3d041c4838d009e) (ReplayFast.packedGroup 6 0x283a5c8c0e900bd2dc625486b48b27029466b437193ce1aea11dc5f500ce08ec72585b907ae1942034c8f709aa01a42c98595007226d44e186190a4a2dc467789bd0b7e31641b882a5128a278440d881d16ee2c743f78b9086e3270c4de85bf00721ae435d86f916f2119c12b89b50a4a05940bb8539009e1f0c1fe83b714623c4c1b84c5980d213542ca8c5916e133be62a86f917a233ba5e7c0e3179e38b269bc9e11e4e4162677c49f13ce008c67786ba97a3119c051814517a133be24f8d7b19ea1ac41fe8e4098b312a44fa8cf51da1315671c8d7a986b05dc0274c2390163bf2610ce650859306e131899c982f36047464bfb83ae058a5b8c06909aa3d82586c9c5184e251a564c10d021e0962468c96d04c625c242ec97f04c6260a41ac18b0df91d4e2308d9c8e9f1c846128eb70df91c9e2f48f5e8d7f06040af8f368bc31ae433486ba80d301a44e54451978a3dd21e4c66b1ed229d2198c22705110a664ad849b135626d4292847d05320dec4c085a51d862a8a16ec093160d085e0e3828681f71294564884f0d6a29d440481091d75031600482dc81032f1431c8bee80d31354489858f00d2020443389b512b626f431180c5094a03ec2628b9910362c7452a8981042e0cc42239012866310b422888f6842f12946be86690046111c21640fb80d203142528081137a26d4489858f09aa11fc23e82d701ae328c33486bb052203ec4a28e73079103ee252847f086610b454e8c7b08a241ca062c081137a26d4489858f12b613544d5889910ae219c034896f060e03ec10b84c517322da440d881916ee2c74515887b018a05442de85cb066221742f08944842f1354489858f0102256c4d5896f060e26f44da889910ae219c10b89450792206c40c8b77163a28ac43d80c5113e05442e583310bc305a4689874f18aa1dba1e4cc1b1289085e26a89130b1e01a404080fb08fe038c53a885c81f725bc4de895b135626d444c8857090e27d40f18b0b060e3524782881b17062c7420d889f02a2344a07cc21315a9020603489130b1e135404089ab12b6085c07c894501f624b42f380231dca35ec3388e4081f7129407d896e81f3179c01185e101f2179c2f08e7c842f244c2c7895b09aa26ac04080690bce085c4b783c9128a03ec23e83891dca24b207dc30711a6215c2cf86a50caa121c4fa849f03c6267c43b881b1032207c5c188d10f7e108c61184f701f630821e4c3c91cb517864fa84751fed14ee6d7880081f30e241dd86710d69020603480811cb23b72040c4d5135626d403484c50bce244c0408b1108fe11f41c4838d109e198480a8f751d961fec0709003009d02062c7895b098a085c4b7830711a6226442b848713ea127c0f1899f099a133c1e4894501020b1429286c3103620645bb8b83163a1dac29d80f90835020626289f5042e25bc2c7895b093e267c26784cd03c612a42438525060e234c44c85e70b3e1a9432a86110d7e18bc61e87270e1a1d2c3a087e30ea61db45bb8b830a6e108c20d85e10102010400b4753925a0f244a28cf51d8205dc74781b90392092c13e827501ae0a5452d848501ba3b2c1c7807b00b50f2612085e71e560a9c5b842178bce008c252847f08fa1aec58886b508660e24330864b202a0a9c7bc4123929a13244a8406989aa048c03489ab1e2a272204ac8351162255c31186c1182e3e5a034c095128a244c09189c9136a13544d5852500d2085c43b881b16ee2c74593892d086636dc054901b161a0e240278bc50ff607347104217928a121c6ff409597f6244c2c789c9136a13544d5852500d2085c40d881916ee2c745298b27079230d404a8497865224b204ac069136a13544d58525042e206c58e8b77164e0f2404a8f110ff61d4c60f40959226135403489c9042e206452989b51356149440d8b1d16ee2c9c1e48c35012a18dc31c8ecb026e34da04ac91309aa01a44e482171032294c4da89ab0a4a206c58e8b77164e0f2461a84970ff636bc1c48095125930d62438e650d5617ac120829116e1085e5fd80690246244c2c784d50d821b1430882b9183e03a43328f11177e008473289fb042e04d461a84710859307e5f68eab0ff617ac5e2838f1cca33ba5fdc9130b1e256c4da84d500d20a644c08337024626ac2928a9711a6215c5b6881b145e2c745418c99141e110a5b6cb0b0d892a4e3428a1b941e156a40ac87712310a6624d905319460a623a9c0c90cbe039c7ba449783ae28845f185b5071a01242de8efd1452138c0b28a4d1e890f261c78b0d01c6129c2414299893637aa035c07100d622e419b835a842f007c6518cef178902566028e651dae38b402782850f42307c00f40698246135448989b5135624b44e4896f042e25145fd896f0a4a25142c7895b060e1f1452985370b7a21dc40d8a2f1d3226047ac84d700d2025210bc9c90b1e256c10b87a910321b04362861105723b5c2f48eab1d323c444c04217980a163c4ad8525152e0c1c3e2879f14a628ac718853702ca07cc10b881b145e3a644c08299133e122c3558dcb08450a6626b8472842f234c44c88570d821b143178d42834f1004756412389aa244c2c789ab12b6069c4de812312de26d431189c9092e20645b64123936a26f431189ab1392171c4698899060e369440a8f0f0c9a37e41e481230f861c1c5188217113d)) (q (ReplayFast.packedGroup 6 0x11fc4f28b11003e165416b8f1313ce1ac407087fb125a041c0b6825c9e2740545a58eca9c63021c00f892d1c621652788c24b1be53c1668c8eaf901a38ee1258732810f26ac00f89c3139217444a2808708fe035c1764df3891637ca176c24b052e346415d8eae810f26ac00f89c31392174424386a71c7620344038769139226ac4da89c316ee29ac4a2859f0a4a0a5c782889910ae092c15d827704ea1ccc0a981c305da021c0ef4f0f98722602782c2350c3a2e2a780c9f50d5e05f42a74ef787ae0e4a532ca650d753aee25286729d57018c006838b01d6121263ccc7908fe3a961028109009d399e157810908fd392624f86e505ad391e1c4847c9c7b249429289269c6331544fa86b31da137a61ed83d705f6017a327c06300c2193a0d5c49b0355345e67e85ad0942345a6ddc5f11b412f6e3238bda9b430da406d847c9a2f037c2404c759622099462fc38f1622345c7524c239eee307e0bc8b66969739a438c805c95bb1a5471348938a5a224a4fec38d10151ede3db86a693a30cf462c42b593e207ec15a4835825204cc06947a18ba234623a7c6a70d560a5c6f44709936626948248b4a82633c8409846dd871227f2224c3b908f9007e224801e8db71b8c07d467185a2199402d46698c6a179462f87a12059198609281051fc119360928f7883cf0e0c02741ab88fe10cc0978f78806f16d46ae854e803f389c01b864d003d06864fa85ff1afd007e71380370356236433082cf09c2136c26289c9136a26ac49681a103ce007c1db860d1b1a085a0d0c99f130225bc24589ff034119861ef8bc501c634a214cc8d90c820b3c60f8d091ea106ae7138037139226d44d581ab0d2a233433282990cd21ba43308023133e3aac4de81e712de122c36d43c78f8a294c3ec83c683cf26f44e480371356079c49683290bc3274447b41ab9c4e00dc4e489ab059e0b44765863f0d2a26042f0896f035626f449686db090e19c236dc5c7136a2a1c0d041ab871a02ec0d589e48bc3389c16782d11d960cd42f04671940a11fc23e82db01c60a041c18423009d17864de8e27059e0b4476589c91356079c502847f08fa0b6c07182810706013c496842382e2095a19ac38d1845079e24384a30f5a20345bb892d1b8205946c740379c4e00dc3718695130203ec4b7840f128a26d44d5852511a6215c32a833503ce131426d899f049617842f386da83cf1b8c07d896f081e36840f343359c4e00dc3718695130203ec4b7840f128a26d44d5852511a6215c32a824b066a131426d88d90dba267c21185e1937a1ccc3f987c70f7a1f0c3ce8337067a2b8c4968dbb0bc1108e1138e6708ea213a19ace270dc60b5c4fa8ec112590a66292833481772f141b34037939225144da89ab0a4a389c01b84db0dd21a544c080bb12de103c14c83358dbe079c31a87cf1c8e26f214cc2970572092c399876d101a310205dce27006e1ba426d89c91356126c5248d77017611f44de8ca30b8e0a6430886df025e19ca01bc99f128a272414b89b513561494713803712de122c35588070d2a2b744c040f78a4a122c355880d16ee38c4403876917060c1c5158da50836108c2ee8689082209dc13a80f702a61d3a0f3c6df0c2229540d0cff112b500de01b89c91356251414b8ae1101a2ddc6e088070ed226d42928e270d2a26044a289c9052e226442b82bb04961ccc13a8415082e079c0df8708806f267c4e48945135626d4469889910ae389c4de863503421a544c080bb098a0aec12583270f0a1ea43e789130b1e256c19b8acf19322a0c22184170316283c380803706690c9e14b8a530ed6346413a85bd18e902ee31a894513920a5c36f8e4905722f142da85b31e82317c0dc838f0176092c13a84870e9a204c35541a19c4e26ac4de81a10f9e19a44cf894513920a5c4da852511a6226442b832713023d240dc82bb0496244c13a858f0eda1d344ad8b770e66204c19b8aeb082a105c68c8cad1506177441a8720864f008c193892c834319a401186710c6a25144e48a5314ba121c0f68e411d7638f427386d511b23dd448986710cd2008c720858f06520ac40d04e3d83da008c31a8e3c9d77138477b892c9c8f1bcc30886de91630cec723406b919201ac4584aff800e00243d7464d9cee27d42ff82a715fd0f1e3d6864d15c2171c6e0801b07420a4408181f1050e1c840dc878d0b4e0f1c2d44a1b8c4a286a75bc4db1d5b127c16b45e1948e17f42f04e8f927e24dc4998f07159d39b64b48961150a252a580cfe100122c0256ec40f15b939262538e489cb30b3c5f6805c9c9311fc06f8da79e5e19ce6d3847e834301740d0804f013e10ca0d0c6731c9207240d04e4983923a3a71ec47f202a369e7bc84328f431e84272840498bf012c0268da68f4318d436f8e3d06ce317a36dc6db0f4107b61c781ec8f4327d452346db809218d472581fb15fd097e02487a0835303540d4825e850b260c7db8a5d126d02ee36d828508fd00be05d802e85a7297449d4285a02a0a141694c45814a311271cc9ed0ff1389e03489ca9c43129435c86b5054a33d41db83ad09ab406c219406989aa26ac034892c9bd7279c25589f30d710f466ef840707a216ca6e5c1cf1b8506b62548e7b0d6d011e2df8e6b16d21fc440d818704662ddc02381ac9a8708940b0819e99df283c53f4c598676) (q (ReplayFast.packedGroup 6 0x250c4bf8f2112b226741628a8080ab021c3488054824307fc100825c80ab021c02a812112e2260c34689ad0222271446b885b09de021c4e6861902d225742c8891482d3103c1838a851bf21f3c2ea85d302d10fce4b9895f060e3e2a090c0870242259c3468979081e04444d48087135e1864485859112a60cdc81f881b145e2c7422082610ab90486043868d010e2dc42c8852500aa13bc0888b630e9e25fc4e38895119e25b479089591dd60c1c527813104961ea43e7881907e23b1454281210bb60fcc31789e88e9f174413189730e9e257a5c7c3891717127423e4b71810e1a34088882c96c72dc44a4482d922e0916131891080ab04440438245135a25c402a8591105901564d08983081e14944e288d7113a216c4ae8307066e0fbc6eb8b630f0e131c26587850f061f145188a2b0a6e2a140f98054905b2454122c111010e2e2c2c88245126a24cc49e83071059091612289531352259c4cb856512f20cdc20783ef1f6620344088b8316f628bc3df841d06b6110427e8093006a02c409d80cb11dd2bfe0028afe848b14945e38b8f081e091460fc5d11e092f1e4bf8977129a25842e88da48e9f3d9437f424592b209141838e1f0e9d2e3e4b2896d12960fbc2e883371a3220344078b7716f62c743f78a6b06b62a0c5788165006a2e3a5bacb75135d2e2e47f890b0222240c48885d11a3220344828525081e38ea5bac525138e25cc4c289a30ba23c425b8d0631285214e5c586bd10ba23441318853119e26747798b708223021c2c6811112192a265878a891ed52b761f8873316e90446043868d0222220e2c6891682230444043858d1229044604381110d2216342bf858b007e23f446f8831814e118c6934111810e15fc2c6890b010e220c34881110b1a162c480858d120614943788307120a103c6fb88e10e663b14234880d07c220c482f4111810e163447f80870b1a0444441858b0d22240448282c50a4a1bc456e861111be11a45e382b50942051428e4bc796ce14944818a91860e096412b809302ca2a42018c15d00612e2e2b28b159daa37fa441c0870b162c5459488830b1a28cc1628909052e2f1c66e8b8a946728cc0918dfe978f0a5c15e8a81171720f445c887d01ee2582540c3371501220e49b8935126624ec81e888296e303fc43b4b6799ba2412594c691010d2c56043857f0b1a242a088c0870b1a2434043858d0222245241dc83b0c46325a088c46d010e163408889169547295437987ce8223021c2c6890f010e162c088857f0b1a242c4338691012a171c3118e11154502560918094954724dc52a87d3103a3a0a441c4c913fd05a63cf8169161d19364b8893512d6259c4b9864f0b8e3842138c3071dbd044623680870b1a15fc2c5869104e22414441811084e3126c524845b04e21934217488390ce2c5448b8f1912023ffc52a87cf0fa61f144418b29081e0c1c551872a96530b1449a416982d2107a58ac867122e3c644808add8fa22952551c24b1279222e4c2862312f91f7e4338a550f9e1f4c3e2881d0d863efc183888a8eab38a4498465b9e1626ba327c96b0c4625ca236c68d010d0c2658e83088223219c49f89b1022226da184ca55120102261258525081e1cac34583f10fa60c2418085570ab22e6c19e818d141e02244ee42e1894a0b5a139c60116e106ae0d586de82d3040424c4111934a25a44bd89550b8e0c1c59440879c4e007c0438111138625144de8169122616244ad8695139217044da86130a5a260455183370f9e2c7452987d90fda16942d38b1506f6267c139849b08f909ce4e4896f081e2eec1398dda83df11f45e3848483530fbc4da86130a5a234c44c885713022a8c19b840f0faa2c745b78a3b0f7e1fb426584c706b6196c63f81ef0e3a08d463b84fc82d3389c00f81111c92267c4e18087122616244ad83ef136a26f43098c6711a6226442b8add13022a8c19b87d5163a28ec3df87ed06b6196c63f81ef0e3a08d463084fd09f6121c26589dd185224b4194896e8223021c63381110bda153c284892c8223021c6338e2702d2191c3248ecb02222c4423f847d01ca037c1c487fb009e05cc5b34111810e319c4e48169035218444da8add122626042438945052e1aac4038769101a2c742c4811112b617bc1c48a55090a16e43438c9a8353308c48941699392251471381691622279423f847d01ae0e2417685bd1e2505a60438c671226308c4e486dd15ba04464b78981090e251414b86ab101a2e0c2c48b07012624b40bd8c1f0a9e0da40278d8108da04440d488f6810f389c00f8087138625144d589bd0b7e0b8432789b50a4a05a423e8da706f625bc44987db0d2a0d861258f0e82d3389c00f8087138625141b089ab137a16fc170861102d226d2043c08705c2389c49686cd18a916565888fc508fd0b8600f89451386165415d89ab137a16fc4da86130eaa11fc23e80d706f6224c3ef87d90e9a1fac32c824b05c209da3aace27003e270c4a2859506c226ac4de85bf136a184c0b4c525090e12944fa896f03c61a54125898115b63c3c20783090fb61fb43f98ddb1126287c32b87c30782347c0df816914510d864d589bd0b7e26d430985251392346414b8b8b101a203c83a8361046e2ddc3f787dd037e29ac32b8893073a0efc68f81698f2a1d540b445959c4e38c423e8389010e) (ReplayFast.packedGroup 6 0x28cc4a44501891625cc15d824b155a0a5c61743cb881e14943958a03060e2a1476285370c2232d2169c08d020e02b207bc487141603dc4d088851182265c4b2893b134614041698525052e0af456283cb101a201c3178769049609dc399811f081e1c1a505c4870d22305207bc69101ed25363448a0b04b103de32a848701ee2c545d8894d146503de32a8af1090e2c545d88a8704ca121c01b8ddd178e23f407b803919f20dd41fc867706a206dc0078182978f0994729803704b2095c08a84c307720eac1d881ef090a3de40318061024a357406985b90ca619f40d2824295e3121c58a8af117612c6e48f8a8f125d2bc62438af0962b308449a4a87890e19545434af1982a28cc07b846b12992a1e3488c1515e22a1c41988af126e24d44a48947127a2ca449d4a87982a2a1c4d08997178e2592543cc15146603dc5d6894c94672c6c4e6494d91f237fc26488e881ef308460a824b01ee26bc624884b92be149454340f7982a308412582c501ee26b4292884a81ef28cc58a8525060e253414b840f107a22e443e80f6984325c44b98a8f12c12bc65788c14976320cc4578bb1126d305649f89b713723bd46ff4af195e226844cb896512762f1e4bb82d30a4a103c7574af195e220cc4578937126a2ec64a48947171b24f4594c0ff15592bc648a8af1163726bc6248a5d0a4a3aba578c905151f13246ff408787720ec43414037810e00dc12487ab094a1a84217847f085a041c01189e720d11e1e19b83ef0f0d2a1e183894c93a3249c48e8925123e2a1c48d4249810e1a341244449895227d467a82070d6d092601b808704920f262c388fd0d360d32184cbe1178e14b4184881b1a6e2a7a1b5cf01069b31441398cf48493021c01b834d08921bb424f8b050d6a0f241048b1b055e1824084810f0902147c1c6836b049111260438691069a021c22485910b1a249c0a8cdf702a20d764d9896d135214944e8403597062dec51787bf083e00d41ae45978c3229ac547891f0b2e246a547c845118225440b4897694d725844b28bb11cd927464bf8ef31dd63a524a6ccdf0835112647e834d806e021c1af8449069a16445948261127e25a44dc89a5133225544bd8ef5058a0c1c1f7840f14fa206c40f8b8316f628bc3df841f06ba23c401acc4f09f6024c01a8d1484c302540f98260869b0d344864449810e00dc04a8943136626a41a685250b222ca4535895886bf1bb424f8b050d6a33d41d6844884c3048c68041f395e2315437681518246254c4d78ed512ce304c4bc41238a4a048c4c2895f189225cc4d18307066e0fbc5b08c930f0628c41308aee82471864091893712660d7c49d41238c3214944f0881b16ee2dec5178b1d00d639bc73685570ab22a3c0a88123129a274461d415196ee0c1c515853703e605441258d130e652bc604a8943135225642928a6b812a092c4e3896d02623c844bf87a9104a3a645f08ef30dda31522fec40f1501165e2648dd688db3904772435f97622a121a6c087006e0254594891111fe044648b890b16ce18644f08525180502563758ec113ea3a1a02ac5fd0d7100de2368055124e0d340438055012a319c6148999182a04444db89b9127e26cc01b89b117c2415201bc34d010e04443488036869b044402a8095010e0d7c4cc834d124d0d7e24d845b18520d7c6518023076e3dec805434d80aa26dc08889b3134a17444dc8095010e165c2c8834d12aa26c45f083ef0de6330a04ac0870d1a02522cbc0551219025602a8087012a161c486409580aa021c04a83638d2225ea04ac05512d226940438111127e26dc486859112aa0c1c4d985d1049626e4464888d109a103c1f883330a5214ac70882ed1c023464310811f101a1cc45c1870500fe107a02ac095010e3cd40438691012a021c7d4805486bf126c1af83631a1e29240928da680ab02544978095124a325c04380550222165c04a891f123217446108d19101a2ddc5358165101e1fbc58e8b7b0ba21494491891b07de2bc419b835b0466156c01a8b8c992f0254088892a98ff035c7384c21893630a46d38ca318f90fce1f989ae9813216c46b89c5135a25744c1816917bf271430c89cc904726a430c89ae8393208c0e480671b792a8e5bb8de51249150e1dc860e86130c244824095812a319c2a180870d3e30246104095810e1a340438c7f0b22150c088834d0c0a008c614869110ce34045ef8eef192e2f8404a8aa310b9325e4e3895f130a31dc551434d810e1644088834d19464004011847d062a183c2158e50869b021c2c886910222097c64b834d20ca05b4744869f085a128c7328d892066407c7ee82b4869b36dc050834d1cc9325e4138eab069d31fe043868d0222245c4858245122931de5f08613138130a624d8adf88b610b22a1c46d0a851f364b5894b12ca1f344b045439652150a550caa10aad150e04380550b0e24542a1808700aa161c2c28111122e240456f88fe9847161434d869f18120da423e8519079a0e9c1244adf97c2244456f8905121e14b453987cf0fa6294c3ec881d177633342d34bc797be25f434284288a87021c348811100aa00de04385870b0a00fc633869f1a3630242a1854f02ea38fc1c68389006e013c030805d15920274070808b16e3030404849e98c32384201bc651006d267658e8a2f12ca25842648cb0919f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c545f089e11c22206c2de824b0f2e2e1a58ac9c11f26092c5e34ac5806e1bc4544cc831cba237a411c8230d1a03dc5448919124e247c6fb8037123a103c495882f10de22ac498861913c2384456288fd103616f42eb85d9090e1254399854b16221c84297853102de382c3f24a0b93c22b1440c848714152a2648c88230d1a24ac4988d6d151224a2586c9b9136226cc5f08a898b823842411c82305092a1e2f285490a963e8c642483b969a2092411c037183519be3788c8286b711fc24283691f4617ec2a4428581ee00dc14289b712e226844c1840f06b61a344e68fff1502257433788f9122a1bdc5d6466f91f224540bd8bad007206dc261c66f15490d6e497828581ee00dc1428969209225ec54482fd124e273c486428589861a3441d8285126a24ec81e8937129224cc4a184c9162d0a1601b828501ee0d6c72e890886b703dc261868d050a20ec1ad882290770a1434684c301ee00dc5bd8a87127624dc4a484c9107628d47474a87806e03dc26182850d1a2c321f4c96512c225cc4a58297057a132441d8a81199e206434488070f721dac58a8cad07d231cc5434b0d96f6208c4348977081e092c5864b7b8bca15242a58fa302fa05d471f486989162dec52e88690bca1e5c4824b7b891629744068869170617946cf8d40850b1a3414284c316f6208c491848b20be201c5208c3912fe309c4c24c3994822ab4498428589861a3407b803705092dee49d903d126e252482f84c9101a28bc7474b0d934620ec4cd8cb910310a16142893b126e3c1c4a4893314870afc540428591fa208c14287378bca19762a4854b1f4605e40b78e3e86b700dc521835b161a24121adc40f09162974406880f10222e0c5bd87ef0f7e1cdc6a082fd0a9a15240bd85bd1202244419b83ef00ea0d6c32e84fd00d608dc38e4a4389163f2c5218c39101a05ec5c1854d05fa350261cc9111212243c6d68900978f14b46834b878e6614b44874b0d82f61e5c51185f118bd2b767d1874f8da635742dc44c381ee00dc346874f0f16130c49d903d12922b2e49b84c91e0e2a3e55a8a9e898700dc07b868d0e9e1e2c547846b0d461bdc72e84c301ae2424245829714ba2034403886917061da42f2854905fa2df477044c3898611fa547c68d006e03dc3a782510f1521a612588688f173974481474f8d1a1e2c47e8a8f0dee2eb43a7478b927640f449b89490f16417a547c68d01ee00dc47e874f08d600e45d68823050a179463a83670a960d440bc83770cce19dc2da8c4b1b290a166fb829710d21aa482f828509162e1c20789a3057614b43998ce290d320344038a41107631244e0852d0e65208e4b289611842121c565474f923a094647688e911f6122c54740f78d2209444b88983081e26dc4d68525128e03dc01b868d139a1d3c6018b0c8e9f260c4d689b70de21b9c4ae824b0797103c29283ca8dcf1bc423286a284a31a4407b88690e9e25e4128846911dd094620789a5127a0a5c12889a9118a212407b8c390dce26bc41190090d863844562881b1032175c2ec84950ed61c2c394874b0ebe20b63b3824b16fa1ccc13a808302b2063470d474f84a21d3c49f868d16c51d3e4348251105a1d3c426888d119226cc4bd89550ba2103c18387a71a321254249880d16ee2e0c61f8537083e1a1c294852b1a32201c3b4829705760bb413a807f1a611d3e292882d10d2094407b8c430dce1d3c5e389c70576256414b824b060e2b747034c4384a203dc01b8c43190711a43514c4391ea098c468c68d11f520b607b803711a220b4232890d0072320c351482d91a203dc2328251006e310c373882d0072320e62b88298a2a20a41bc4c5788fa11fc159808f08ca00e45d1851706f1310e07b8465187300dc35148d191a223c25e3cf2104c63122468c25111a22174346898491a3149407b846510d2094401b86a311a200dc5e3847f090a1454617c2b306de0be41e9835091a3103c6fb8733101a34642e888f490d309444b4896711a21a344b9482986ee0bd479e44558d061a042f5865284a303dc01b82510de21a8c23488e28797315c1e5425181ee00dc37886a308d223bc07b80370de21a8c23488e711e21bc4351846908aa306c3468bc708fe121c519882910d2229412888e898371bc4351846911c1130e24282650756394c71b84c296eb103c48f40f78d1a03da384c967143a25aa07bc70901ee1a445ba894712e226b45ef902f130614941258c3910352dd63488b74970326844cb89991836268a384c0f7136e1c244038a410d2230ba5a4cb490d0a2e02617d04b13712dd607b8b6310a62dd21b1c8d112cd03de34880f684a70c1c57a40f781ee0d8c49d89a3134226644cb8525052e25944bb840f08fe035c1258f7316f90946207852514ba2b146ff880d0c5a18bc2698b830e661cc420d825104a6349260ad0491829282e3b58c4286c7282c4db89b9209240747b58807148229f41b14a0b8d22282a5e3c2d304b2096c7a78ea4976308140274a0b9416251c4b889ad139a260c77d8525171b103c578cc0310ed282e07b8a0b207a3edc565c47f01ae1402543c839116a1c843a289731f6e132443b88190ed6206c51782bd150e11ac4734a879f6e2b2c82383370d12320c2214a0b81ee195458a847f01ae282c5438833115e2e3449b4a87852e29746708b7c9417) (ReplayFast.packedGroup 6 0x1a947db8dff130920b62c6867a882b105419d87c68e971d2c0414779858a20b22b6c5c10ad91c666558d8480db039438c401580da00522cbc6550b2d1bbe3778ec110863a1a07eca4501f901c6038877894d72f3c0274a4f81d23872476c04908e51c665ed871890530cf452745138a2620a246dc0191a251c760048d4c802b005438e48d18b5e3812467c04d1cbd01160eb8044909f137468b41dd809a0772411c42b20d11e160078eb48b2711742c9465d894e3112040c049010116663248e588b2f154c63b448984da1662204c4db1c910f46252842c872f0e5c68f436d8856364a1afc2f71ac50d761048d8083131c0c39089dd03121bf2184c5ed0a950b5e265813d09ed062630e81890ab10a16160862f0d9107ce313818d1e45048e2648b98820b08e417240f78bca0d9a023cdf70e6500d607b80470d2200d2023c6ed1d5900d634680f7008e0db401b8123020a08ec16b81f3127e25a44cc897b203a3bd44aa89a506120fbc2078f43060e206c01a881e83e70db407b80470d1a048c08280370d4a08ec0f9828486130db407b80470246041416b80370476086216bc8cf13650a16495892706be165c4b38ed51826254a11dc5ed0a922b742a54105808e0db434680f7006e041462a81510476208c4fa86b30d5e096412b809903f205c44f685b500ba3f6a11dc03701ee011c082815102460db447a88e3043323c40e4c8e711d218644f0881f0f7e206c4768a2f081e2c7430c84c9189e291421e8713067a1022082c68d01ee011c1b6803711c2041447e41238d1a011c1b680f7006e26144b989b910be228446d89a3138e048c0a889af0a4a07241ae895f091a122419b8dd7060e2d8426384cb0f0a1e0c3e28a31145614dc57782191509072601b80f7008e048c0a88c5506da1a34468882313ea1acc357825904ae02640fc81711c7105462f685090a95048e34680f7008e0db401b88fd11f6041409185ed0cb9048e346836d006e03dc02388fd11f604140a889b8820b04142f685490a960c740bc89f518f104162358039175a208c25484ab13ea1acc357823b02d60f440e48379056616e2023c6910d1a0a1409180f705ae1bb41b68037008e04145f08309127e213444688c912d226644bd89b3203a3bd44d889e1081e092c40d8819103e28bc3b587bf189e10f41f68c37016a02cc23f80d704ee09f414981bd037e1c9460e83390e0910a6433876e86130db401b80f70d1a0b5c3768285008e04145f081230852213c1848e5d11fe278440c87d914d50c26427803701ee1a341b682d70dda0a140238105024629fc0bd830894ff11f47d1854c94d711f472e837b121e224c2de8b851dc9213e01b80f706da1a3416b86ed050a011c0828be10852048c130882388d611f46ef8c2e8853250c4dd8d5f0a5a04c60988818820b271c0828e5d122d04164a4824b137227042968c49130a26bc48b85bf07e209846ed82fd08d600e465b404781ee0b5c376868d1bee24c44118927123e0b5c07b86ed050a1a341b689310b3237dc427891d008e048c2078be113c220643ec876b08fe11f406b808f06f609dc14886bb0b7a295c4498105121e2e8c214484f9e4226ec7798c06850b1a4447188e90d1a03dc16b86ed11f6239c207824b050a23c2411c93f127624dc783882288930eb4304412381ee0b5c376836d0d1a00dc24389f50d661abc09184490d221e1c4278ed111fd213e4278bcd17c2278440d8b1d14d62e0c12c8257012605dc583890494d725a44b38a6b120629fc0bb80391a8d2f365f08943136625b479089bb1de627846038b7590362e0c4a6484f84ae05dc48b444982460b5c07b86af13ea00dc224878782fa152a224c2d701ee0db43468691090e1bb447d88e317c223d447388e913c2207c3df881b163a28bc476840f0992313c6ab8a45087a1c4c1f3840991e223bc62c88c286bf25ec2cb897886bb25cc3c389c6824703dc4fa82d70d5e1bb41b6868d006e0d741af869112622464023cbe111fa219c6fb89e1103620643998131008e00e40918a6a808f2f844f08867103204c45ba896912ca25844b589670992011a1aec2d701ee1abc4fa803706ba0d7e5e688fc86bb03dc16b86ed109d0b5e07b82d7093e0d7c58286b50412399a16bc0f705ae03dc01b84a909560d7452b8ab286bb03dc254836d0d1a112420484871bee219c47e8bad0d220d74535878717c2306c4f0881b0e66048e207897b024625e260dcdf706ba24fc091893c8f0f26bc4c289b9134631243c3895e94d725a44b9864f14d6259a224c0f70952213c204c4490811213e433868d06da1a444274bb58b7e36a2427cdf711c624742cc891f081e1dbc40c8f4311f50db607b8037176a1bac42785e70d6e27d404a849f1836080410288fd0d061a8c1b681b6983712a425589f514ea1adc1008bc78d062f642024bb581ee1a3401b80950dd62f1c5da88fc978f1bac16b4bb5895627d453a82410d6e19ec5ec82050ca608b40d74b7b84e617dc55940f78d2203da58bcbb505c92ba620b8ae8958b05d46c5499d8c322672142c8ed050a23ca411c941050b132460340f781ee00dc1428823150f397448a4823850a24ba39bc737150d0a1607b8823006e0a14505ce5d11fd0a1601b80f7050a208c3468ac51cba245c486824b058a282c30c891094170a5c5054b15961a)) (q (ReplayFast.packedGroup 6 0x273460f89ae811301a401a84db098a2e3437888fb1106320a034c03509b613144b0897312ce0af403480950dda25b45b583371206020e4a58bad11cd01a601a84dd09b20f6426d8973098a25c432683631c021bc431c85bd105a240a023c03509b6136426e84c5105e22ac493891d115a24c410682bd008e1a1c292852d0a6238f44948abb0e6e24bc4958c53052e37fc70086c70bb2124c24a88190e421dac3ac8c9c808f00d426d8931123e13145c6891c8007011c4a28003125a26044e58069201a26d44b7840f057a418443b881912de103c4da824b122623dc01c808317ea26aa041c17b158a0442001c047125a26d44c080830a4a14b44d589bd000617b4284815118ce153a001c9b50a4a26ac4cf894512de2724245800314ba131440682491706350417e89cf1225020e023892d12de020c4e480550112267c4e1812b006e319c489858912b6102c1b581a9137a17b4236412b82a226f448988f702f62b1408880390352256a088c1b70366087c0cf4089808e24b44b78083139201544d589c3133e260408884c50492132c262840f128a26d444c88d310ae092c15d87350d161cac38a87170fba244c47b8089137a04ac04980a3083a107c4f3848709e60c1c35d895b0522095401c8b168257315412c86b30255022630985bf143e06ec0444111808e24b44b789450106272402a89ab1386267c4da889911a6215c0888980825709647238cf48223103c12587350e5610543e387150e721efc50187d3067a2fe461d8c37016a02cc50781891186175430e8a2902ce33da02ac6e31d8227d402a8a468107011c4b78945133e122c52e8361101901f649f8c032075011e01a84c5008e1a14041888d133225a442688c912f624fc4938111136601f44dc8c1510ee206c40c881f145e1dac3df8c4f087a0fb461b82f1016604ac4d28853121904ae2958d110e0a1c843a4829318e101f649384c509ca139c6e7820d07d22664464888d17ce26dc7b5880d10222e0c51787bf160e30ec61b82d709ea01f41f3873c822302543468c148107011c3428035098a14942968083126e246449a893d128204444a1868d129218645ad86c1126616140a88947207a2ad2041c0470a5a14943438685006a1314128868d0256020c0e483c902a22704774881b10a62e1a0e4c979135226bc80489971502254c0e4890a810700d443884c50106140429282610dee14b434384890986268c4cd89a110ee0c9c40c44c380062b742c28bab11f104ae01a891d098623f471e8929079208ec09588e087d31b8462a834d10cd000e298852f0a4a1a1414b848b0d5620344088b83145e1efc6a08a5f160e3a6465e8c3b09ea01f41cf800284a300d4262868d04a202541f480828a0329144c143e98a4a09842bf852d07d21e5c484857f10d224521f4c5bd0bca26fc70089c084c326b44d78eff132d094648e84c314fe38f2023c035098a011c4b4897b127e103c3468af11371011e0238919126e24d449d88af10663c1c01a84c50222250c34689490c320afc364881b145e2c74627843d067a0cec10cca0f0ab1044649b8935127622bc4198035098a195404a8947207a1a344a48a9f01fe24f42bf8aca819f352c40d404787d2011c346803504a2033c48f898512fe2414429821902560982067c8151212205401a83e90d1a140420782510912131408883c9122e2a7c540881b145e240462780b111be11ac56280cf0132028c4ce886c819f096406782ad1a05267652b8b928223205401a83e9008e1a3426281110261205601a83e9008e1a342808251102a214e01a8021079205ec562819f035e358412b4815806a0fa4023868d0a020944262813104c2072609581c911f504c64e38131153d140620784c5126237dc5ff881484a3011c3468035098a1bdc1288501025611ac48b86a30b0a214c48a478b8f521f3c61d8a0f13dd1cee3cf8a530ede2c4c4a645fd8e76005a023c035098a1a342fe80951262247c40a840f008d17f626282510a02162c0958915091217f41258a45081e1ccc3f9880d10361e7468c86c51dc216f46cf89ae8bfb2914207853515e2268c2458a328a0312242808983134227342fe895c8a0329141258b6084a3094447c44c39262248c497848b16350fa601a891d0d1a020c04a83e912ce0f243c543e992e625b4262853510ee206c4ce894b043204ac481408392e600d426288771036020c4b68363133a252c2c2878a810700d404189670afe0fa42f2879712050fa62bf89710042239c5628903033e04ac0bd81af07d2130c351408392e20a5c4b98035098a258443b88190ed6294c40d883912ca22d456886a9184232b41d287290e421d7c3a282970ece25cc15e887910722594280824b0ef2020c13a8ae902aa386a571cafb15c60dfa55dc49f0dda17b435a473795761cda5edc9af0bda27020acc7290ebe056239bcbdb182615fc39b8feb12fa30444ab4c13a01225e44a98c118d8a28d474c4bdb935e27042bf8736979f038408c4abb8bca2aea023c04710352f36286881a96c3103c39a876f0e72206474c8b6096f711946734abb8de2162c2018aba96c321dc4af482d847e20b256ec685139a30444e24aa78d022a9c33d43d9800a002456e412b88d600e42c883d909d604d40958ba295df001400480070fe92b76003880094ff1bac2bf8b7a948b) (ReplayFast.packedGroup 6 0xa841c4850920ca03a429d84851a7641ba2aac0030aaa06046e68207040a3f7c1434555800605dc284906501d214ec79b827f1a7613ac83783e30712363229dc60f0a86285213fc0e91d1a1994242827f07123c7a284c38f0a12183c2a183b7162231f4298cabf09d514261c78b3f11221b4c6b58ddc8a030a9428082568a07016c16c45018a0206041038fdf178114060bb84f393ea2a742f98a6a898717e45c242f18d1a0bc2236c04b08d912264e2895d00b226fa236c0490c150fd6024817d14490f266c6804f01c60782178c46d03420bc41e4857f00060a4c56284f30bf2152424483f5098513ce6c68d8f04b205f416981e087eb17e41fa446d83420f242bf800307d22b142fc846d098615440bd890289870ea418b83b50a7511b61e4800303420fa42fc857f158a11b4244855102f6245a244c3a9062e0ed46d787f888db0f2400181a107d217e42bf8ac505260fd220acaad08171cec40c43f5881e15241d48317076a36bc3ff87fd1e722ad455643c985e2000c0d08293079201ec46f43c98dee0f247778fa507ea25a43e6896c87eb2f8420783f51332266c4a8852d057e0cdc41d43f5881e2f8457b83f5091620644d989bb0a5a1cea1facaf70992122c40c8dab0a050bc600181a105260fd42bf80f705e217941ef854b02ea05f42058ed71b1a013c66082d907c6016c04e8a4e88170c741c48317076a36bc40087fd0ff21fd43da840f14850fd60d0800307da0fa46c68ed71b1e09640be82d31c5a013c0ea8115013a0b64098848287db17bc1c486d320de2cfc6b58381090a03a481443e99b1a363c12c817d0146013a1e4c58517550d362f78e2c85270d34152829306d60f24357878104ad0f261528a9d14ae180430180e31c5a299c3f481d1140e0b621b5c5ed0f020b0e2a780230a95068648f892712461a3448e81a105860dac498848b081e1324629857f151d0dae00181a1058624bc3088a7f05260f244e38be10bda0daa1e4c29314fe184429a86130c32165c5ed836b86d616cc2da8fa3039e075c4fb436b8bda0a4c2c283090a920c745088e7b1bf90b0e161892286c72efc0ed42c38d1a0b0c40d8af712610d864e68efb16590b0e48e81a105861a34498865511fa103c517892309922b3c48d8585087a0cb462780b111c200e42358ba316b20ddc6ec831d00c6101a193c33b193d0b0e16188fc85e315fc64342c3945e2e0c48e840f03421a34491892b126229fc264892f159e350448d82fd11c2161c2358bad00721bdc1bc866d0a9105760ae819e83bf077c0e042938dc209ce62881c984e639ea0d0c1a10d1a22ac437882f124e247c48e8923124a38f44958931081e314c2648b6f05261ef461b81c885270cec19e882f115628bc58e8cef189d0a1611a8658835b06b435a4261924e2494497892b04c61a34498425185a2094210fc21f01d234a2128c0e701920184273867104930e3c057421f8c9207542cc838f0b750726292840f16de0cf43de87ed10360fb414282c30e5a329c39041a987ea224a0d0c00303521bac0d08d7c8353195434688ab105e249c48f891d124624944978b29126106263088bec82cf0e3473a80ba82b325844b489670c9e252c15f87de82a3374c0028dcf07b2002400380c51d421ebc009802d165104c61c781d700b5022642e8978808f0d8c4b94035806a136c26e8047127e246449a8949011204c4262893712861864360881b145e3a64499858508ca238c641850f011600e447f4131811215fc5054089806a136c4a48935127e24dc262893d0112025424f86ed0d6a250c35c85bd0c3233d415f8dfb076e0ecc5b588ff12660cb46ea4089927e24f42928949115e20cc49b8873128e2d8c03489331d3227fc3d48a2f09262a5c529881b15a23c3436240698b161b9a023c03509b61364262804700d2054404489b9136e37fc70084870b7a04c458681ed20de0e24592817b12190546376834c8113059c0988035098a022426d887710321dac529868709b213742448151031222e441e89831d42297468c829700f231cc106849302b209d20c4c4c509b621dc40d8a2f0a5a1a1426c8e99031207245438489098a21dc40c881b145e1d9c0d441c98b0a161c48041a98ed6294c3438685098a297468c8297064e121c2de82770ca207b4837854b01ae0e240be8175009e017404e8091016211142aa8e1a8313255c4df85851629059e01a84c5011205445c689831c0216f448285870f2d054603d890282631bc42bf8a88811300d426d807d922e01ee2c38e5c80d3011c01a84db098a01a44b4897b1372103c03d89b7093e1bb46bd886715e101ee4b489a5006a136c4dc897b081e137426c8dcf1192213444684c51bfe38042438493092a16f42e885c70bba1c844d989b11eea07b402e807b1a2201f2034c047006a136c26280690112025424f86ed0d6a35ec2de886702622f8424481510d9621f44bc897f12fa206c1258b77163a301c3f88a29173608dc46d4151881e122460186ca82631bb47cf891702572eb447d4089806a136c26c84dd098a02244c2898312f23a84700885d0b7a171c378897d0c7220b44824089806a136c03484c5081e02243438525135a26bc4628849052e37fc70082bd10ee124c24a881b1032294c3b58c730e421d143ac8778811301a4207803509b61314044813115e2))) (q (q (ReplayFast.packedGroup 6 0x14438482d91e8217c4239470987da01443328ecd1dae1b9c3f280c901c633f40d18b248dcf0e3c588836906ba3fda36ed065071e2c4424e832b108e209c6f4834e8d930afc5f08b7f0d851b1e3fb87f50f6a200c3fc836b866e0daa35fc0c91dae2efc14785af13ed19c602881ad09de018c073847f090a121c24e83691b063e8c09482110c9e011c2ec866d1e8e0fcc32686a68cdb3f7c0e7835d0519193e2a682070a9119364038a41168517a60738a588bb330244db43b38492039c33280c900b509260308063049106b6376849f160a06b41548e7b0766284c28f851920e211a40a341c591aa07122aac927126224bc70b89248a8708b42dd433186620a32298c6830cf2088c12141838d862c7c44f411183060442284c6a70a0724a42e389248a033524494448f86ee0dd41d78406882b221c74f40518d220142205c4851bea11fa1b5c2bf06010bc65f082bf05e10c067d7830a85e326944d387d106150a4e59d8a9e838b088c0da41a184120ada0c0cdeb0359025659f80950905056e18b854882a337341434105899239aa057c8b3173102560718cfc80a31a34057897712f625844c2805112fa222c04a8983020a25e43d28e4c820b02bc04a89831f6e2614028897d12f6068415f8d491032294c3558291120a02de0bd8256812b02bc4bd805112fa14b44c2800303420254152829312fe25e42df82bf04ae35240b28afc80a302bc4c281a1000605447db898303020afc4bd89790a4a25842cf897710fa22e441e826d00a22b94557880d100e133c266876714821b0c31787310e86014c15f86890826283405b826a80a72e0c399841b049e0934692405184c614942ed85dd00a6206c40c8b8314a634e4355807905221c94390825904ae1d64049816500a2108439983011ae501463a18767057e1a242088705031609ac0ad81c500a202da029c2bf0d8629b41668a9f0c5e3a5c4ee805310261c0c3b18717027e0a7c0824181815e068403d890482a302541b5850106d602542aa40af82a2240c346815105e206840c08095015e245420589a5137210544d8440b881624220a8c2f10342060404a80af10ce1a340a88969107222d44b2896712e6193c4b5897109922bdc2e38b3710362064247849116ee2c7452987d9150a1aa4568870905221c9412b877b02ca0bac29e415185e206840c08095015e05444d289b9136226dc20ad0491dea171c55741518342060404a80af081e0bc432a88670006102c42288851182265c4d1899b13420afc31185c70d863d6c40c824f049a294c3ec86a70d5201e456885a5090e124c148872506f636bc744870505ce0542205c86708161054281848b0d4e20345bb8b83160e024c58c825a8a07103c42d89cd1df622744df8aad1e7e20a4603881b10322e0c51787d917f210f42d2833b06fe12266b98790882b102c20788670912226c24584148913103c42d89cd1df6235c44e89bf155a301c2e585c91036206440f8a2f0f7e10f461b88b08817103c4338997135e26b432d848b08162bda0c0c68d03010d9e1278704830302bc17881a10912060400181a1054a3a242818367122d140e21189f486cf0bc40c081a100060a947448909015e242c4338a9d0b7a095c0b2815f1b2e0ae457e8366830302bc17881a1030212267a38b81008e122448a848b0d4e201c5208aad122d12260238b810dee219c2448503155a04ac7b14503881e1bdc40c873b11f22eb47774489808e2e0437b8f4717ce122c2448bad11f10d9e26485028303000c0d082a5015e06040748dc303c20d860fc82568303000c0d082a5015e0bc41b0890306ce039c12b81651b9a06046cb820705720b6454e805d090e11e448488370126142426489168a132c1c2ac879d0f460cb45208a0305f60bf428189b9147e26ba281cbe10d910d9e0f0828d009a37346c7436180060a9412b817713ea0f240f08a9d076e0eb4073847d0a6221b2057c0030342142413f868d015d09fe0eb85991d8e18dc00380e7051a1c9c6c640af8342142404a82f1000609fc05785030b320d9c03180e90172150c04e80931b1e095c026838905223b246d78611090e0d844814559881e27e213fc003034214242cc8095180a02bc074836700c602e413f854304ae363c0498113052217a41c48ec91eae1844243836112ca25cc4b88b3b15590d86583879d17062904406836086cf03a416c800513f60a241ae836684ff03a403180b90a8609546e183e304fd150e0748091157a293a05cc09901720242057c003034214242cc809505e219540a8838f0a8615640318c7d081e3124057848712ca25c41f18aad05222cea2ccc63903aa3b1a2acc38f0342142404a80030a86018c63e80af090e13141f182911b1a1b741da8611104e0cb421e87a9145e294c40d83618d560d822a1c00905b202ec0258ed682a31fe402e805f00b60542284c68d0a11140e6e68181040a370a279c2a509e6372c5e0805d0a0514261788003034214240eb854310fe000c12b82a105460d744f888711d19011e02389688a87000c0d082f10a1215545c081d702ca05b40b886bf1c5a16f42a183ad14421844438848101ce34ac5ca8291122a1aa4406880716ee290457b89b9145226ba2aac1d7054a365c744828d01c6279c12b8fdf0d7d142600181a10a02155428482568a771b7402745099b1a) (ReplayFast.packedGroup 6 0x6440a08455036209bc20083fb0cde0b640028009000e3a845778dcf1d4e3b5c15f8f990fed19be6c680e7051a19366e6825684df1bc4337826f05b2193429e867f093a0da4363c2071b1d09be37880630d8e04a46878521093a12841b4846916a2363c0b8826e8d8f039c3268289177e0a3c33f82a306d2285c838466f84fe069c2b18d8d1dae19fc79582d90486372c02d414180a201140c8845503621bc40a0866f0cc60b64094869f0a4119be0a08051008a064422a86f105b204a4337852108d2237a337c19103ba01140288b2308aa06c448a893102820b6415c866b0bd20da471585019202056448583071e36249c40d8500828301440228b2303ba064422a81b10de2050433183d90a7a121c48a893114f218dc480815912160c1c13887cb0e2a2c3c4824141808a07740c881410c9a014433783fb115919be02884550de219fc2de866f0a7b14f423485188cdf121c4e8456391da2f120a0c191008a014459184550cca06c4073814100a2039c2348143152a144624e8d8288ab136426e8a788407081c12b41b1832201140288b230de219bc35181b105b2018c073847f090a0da4288820308aa194c2d88201051906c632681b107b229e41fd8bd90ac614f235fc98312e226dc4d68dfb12b919be022866f00a1193632682428ac70da41ae8b8887b3018c1d986528363080c5dc83fb0bb2039c53c4191808a0144378858d190600f40c884c509b213740d8823f0d4606d4283822d0d0106c67508aef07b2373c75382bf1821064602880450de21634641803d1646158c030823f036206d40db812d032205dc332805d0af30da43d841b1808a158c11f806100a21bc42c68c83007a077459185791a5604b44168bb90362081c1b48e8d0c1915e6022856300a21bc42c68c83007a2c8c11f858d0af220b45dc85d901c6013c0d082168bb3360c23f457980c2019411488d5051e0a1c2bc81b08ac7014402286f10b1a320c59181dd0ac61a8c35f82d90cca2b4c0bb816d06d21ec43d7880310021fd43da85d90a4a103c54846bf80c6039c23f83690a22090422a456380a20114378858d19062c8c2b182d90f820fec29e84a106d209045ec81fd03420a1a2b1c04500a2018c2b1865301ce163459186f10bd212841b482410cf607f40d0828c8ac7014402280e700c61bc42c6847f1b42090422a83f38a221a8a108c665028302fc09c81411995077602880450de215fc10884d909ba0fcc2b187c10d7e07746958221044e2a2c33d85fb1c59077636380e305a6181c0ee804f08022ae454546c785120a3c6c6821d15151afe26e857f0de21a8c28386bf1a560884340456380a2158c02246bf96461afc0718a25034601ca35fcccb051e12840e884831f4605fa1f9c04500a2084426e84d90de215fc641803d0f8208fc1f9812d03690fce022805104221bc42bf8c83007a137426c87c1047e2a2c1f980e3051e19c611281b486b717941ef4211808a15fc02886f104220d6c03283fb05b2158c29e84a106d2181c5ec864d83ee0804143453d8a3e382423f435b80a20114108853d0ac60d6c3e0864d093a03c41b4464d8de228142ec825702ea05f4326466d940a07440e3864d8f6201722eccd8d054610046a9435b8ac615fc59186f10f821a8c1ad80e30c0e28942a481a3100a3e8c143847d0a223aa22b1c57f0cdd14f6028857f0de2320c01e87c1047e2a2c1f984a11c450fce11f857f0c0e013c416817911aa06c2108c57f00a2039c1ad404580a2011401a4095945e1932022c051008a137426c84c509de02542438477093e084438e80470bb219c41498291066108460288095093e0da402284a108ea0844178c1cf19fa16e204ac051008a13641a784dd098a09b404a866d1f3e219c5f086bf0e3a011c7a387270112083473583f30ac62ce4207881b10320a44249876f16ee28bc3ec8331049a1934074847b0b4a169c14e8257038205943af878f05e241940b688bb12150bc643382e705f60dfc17e83c50a7a0bc235fc045098a19b47cf80510dda1ae415283f28cdb0254028804509ba136426284ef0c9e1c7402381d50bb219c433686bf1b1a38b46c7820719911afe02683891e6e16ec2de8d2b1766158a338c9b9130a31244af89c7135e2b3c6d186fe8cdb2a7c551881a8c9f1bb40c04095808a131404a8f9f153e1b2440d807b145e241448689031d322402326c96b13623a644ab409580a2072402284dd098a0fb404a8fa308f61afc16c8f41066216f41488d8d1262158e54f881b103228bc52986a90ac50fce5bf8e6a83931bb40e486b88717193c2a483ad009d06b676185a4811302244bd414791e223d413188ee808b01440d684ef0ce2051c02385d9008a3d1c43383f317c20afc5ea864d10321a9c3ec848708fa0dec2d289b11376098c4d34045808a12741b481cf071634ac16c8fdf0cda2344423438b9d9a360c1ae84790b710116502847d1dce3a3436e8007008a361c102887e828f19c402881ad0e12051c00680e90cca281424282d9093a01941c9414780a206b43388709042211f47d1814707161b24498438b801e05d46118a22828f01440d686710e12084406181470d8d08463938051090e12741b480f1168d051e23f847d1f4e1ec4071838b0c9e161c1088c230d3e00fc0a38ba901a11c9e4c189b7139a25741b589be8e13)) (q (ReplayFast.packedGroup 6 0x201c3d88a4120ca06243614141871236bc7af81ed20c90256023806b00a2011423285850322025425f814702a20ff418e83790076050448b41519b1a2e2430541478a9615240ba817d063a0f220a0c58500a211941f4804b009a12741fe831d158a083c1c5854906de066c23e85bd114613146f0823103722f8436088190fb2243448780c98a5a169a04ac3ed1dad011e0358051008a11942c886a300f61bb4023809500e723e40a388fa80e33d047ef82d906d21374746404780d60144022846500f6164435186ed008e0d4c27780c900e63d1c0a089b9130a217c4e389af1382165c45d87cf0fd62cc432b832d067a0f84038836f101a0bf45bb887a8283164423286a30dda01ec3028f47057e2f5440c8a531ece1a9c148848704ae0a24744817701d241941e4830f07fa0e141dd407380a2119403d85910d461bb402380c91dae01cc026849d07fa0e247468ee720de120c262871d028216f41db82d30a020dbc12c8611065a0a4409489b9130a31244d7852516dd04a615f85088193119403d85910d461bb44c189b710b6273444e89ad138a103c5ef8525057e03244df8bd50602206c40c833b067a2ddc39987d909122b8a064c59108ca1a8c3768ed700e61274773814111f101ae022805100d6032404a88fc8193032403582b900a201142328585032205644978931025205445ea8487103217a452982d900ca089c71786a90522370c0bf800f1e9a0d44198817301c6013c1fe831d06dd04a615c81291e8216f42f88cfd06d2038c1988291181e14220acc051008a01ac04a88e082a32f547eb881882530b6426e8dbb1fbe0da42f4409588ca00e441a82d900ca0502035c06b012a03260288045025224c40a3892e812b0254030806500d6011402880c90282245c48a89111c2624920a0c4650b2200e46418d9b0a2e022a064c051008a1bb45d688fc812b01440228151025201ac23280c9097e025438e84d907ee19940a0906502b20a241438e0903960da428d415985223a8c28d848712622f8449782bf119505061fb834305aa3fe204ac12901290326028804502a204a403580730e3a13641c6866502b241945ca80c9028236420acc05109b22c44373849d1d990546035804511fa01442c880391906144c74f8c571fca067a094c4650dda127c35c82a91cf60ff421c406b80d6238204ac4dd01ce0842039c4dd076501ae0288191008a161404a812900e601940ac8151001a03a41988bbf051e0adc0258369072601aa0a8c17f03a20a1c147815101c606842a5415980ca0754280822d02b22a6c0bf415982b22e520bfc17f062601720acc1511e8901ce2c281910252067445684d90cca05640394191893e07220accabb07da22b476684d9071a3b9c373835d0cca40a2039c191034601cc189831d0a8e056402f407380e615320d1c0730a9506460c8854d0a9211b40d1419186260c7402f81510a960566237860a82a320144ed412981ce14442f440958b0a0144232803919061bb404a80610116143c33280c31e49025674f819f02de2e946b081b6808b0144022803480eb06e4118406b8506120a022c04500a22c8c37881dd032204a40a8806b0c7208a41178867050e0a446c68401093a14f4262809480d7014402286f103ba06440a88129041a2c8c0d382b90442089c0d8859904a610043358d8d1c5a078c7fe8165122a245c433890b1202056451587c30f96280c52087c90e2a28ec40786c5120a29b420784d300f232f452f806b00ea1c8a129c04500a22c8c094815103ba064437881a70b323aa42de825304de131448b890b1202056418382718a1a3cc2137c26f0662095c10383690a32147c2348e0884df3634140835d075a1202129c9cd1e7e1afa0d8cbb90cf61b1c71641a780a206141488d8d080209bc26281b110ce02560d3809512e6257c4d7825313810256485890102b20c1c4828a9f15ea025440d41a7930625c44db89cd12ba3cfc60641858c9a0a1a0a8c129032201140288b2303ba05443088639122a24c4480815908aa2dca0a8c129032201140288b2303ba054426283d9057208841158227122a24c428386c5103620645bb8a53030a24742da8455120106164988065069e16f43548291124a370c0c2890104e205620c2c1a706560612283c0510de21a0428386a28ac70a44284cb9f0d8914060ea8a9887b305442628129032201140288b2303ba06c448a89311202056454f8455103506c60ea85b5178a038c147415182520644022805116460774378815103620ae4113891512620f6433585b50a010f6649882b907b23aa20d8c151025201941a78191008a014459181dd0cca09bc33a84011eba06c448a89311202056422a880d0ac6121c284456380ca19b4118819b001e2c0a22acb77163a09c478b426f8de214f41b481c7047a19fc118835d04dd05460948191008a014459181dd0de2245449881510572088433d83d98ac614020c2c06100ca209c2f5805d030a3d120a8c05102a2100459186f107e619b423f80e3009e08f433d8231034209be5d2819a83632fb4413805c82a31bc4340823d06d214f20a0c0e3034104a60c881dd008a014459186f108aa06c40a0826f0cc604a416c853d093a36340a88d8e8253197c011866300c60f641a78653025209fc0d388271a1e363402d8dcb06d109be028804503ba) (q (ReplayFast.packedGroup 6 0x2794346826f1392292406b8b11128a3b2c324846d169506b634680f5031209bc4e48a4901ae270c1b189451356068e2e882ec81eb1a341b18693031200dc00a81a301ea046c2538e6519fa152c0be892c82372c4423e847f0712037c072804f19fa05cc3fd40f58346046c346895b1386267c1f78693136a0d8c4a288d31132215c00a859f135614940d684871cca12940f189c90ba22b3419586a70e1e0c1440388110c3618743b487bf13ba1d6c38184fd0496070c14d80f504f506b63468189002a2c4434a9001092d068e00a81a313ca191c4fe8e64834700540d1868d0d263b2c34a834f105606b42538e6519fa40aa0d6c69303120d8c01b80150d1a3b2c3248bc908fe19cc16a892c83471a4c34689b5135614944ad89c3133e0fbc1b18945031200dc4698857002a1a544c08337035a08d44e484870ba22b340d18b330d4e092c17f861b099620346f88b1d082e371a1b1c189002a1a3477e821f042208c41abc2511d950ca60a08efc85ab2d2c67e854701c23a0214cc063048e129c73284a3178a30f4202867d03ee08040ff89ed165e016a0cfcc3d00ca0e340cf805f0b6e0284140cd5d1bdd091e588847d08fe0e2406f8bc5202908d658890010ce508c625285f50ac106b62528ebb162240041908c7906110626346801509ca136c0c486350d26007c46c89b50532251436d89c904621384496832905fa08d40f681ad0d9e19a20d6cca3064a16dc1d781ac846b16f42f28f711356280c6f14231894e39942518475178a1014110c5b703ee19f20d6c21d0cf9062634684e109b61a4c262801510ae234c4ad88d9133e26d44c089c30c920cdc1f7818906ae0bf4496883f0651062619b878314621f246578acf1932110c30d8a92802b1a540c48015093611f41bd8a4904de1a4c346895b137a26d44e48981035a270c374822104620fec40b81ab0c82198428e845d11ed06b629686130b8206b453942319492039c24d847d0dd2088420083fb07260b54167824684431ba4524849b1e12147c22e8e08802b1a54349868d002a3cb400f822105c208c473281e307ea121c4e4895b136a26044de899f11a6226411a89aa84630624346847d08fe0ca414083a91946205c8128063079a08c2170c68d125908863468693002a3cb400f8981139226d44cf89bd12b6234c44c8221090e39940f1892d046a0fd44d54235866e1eb4406881116ee2c743df8dc1150a2a0c16b86270c4a38943a889dc84431a3434980151e5a007c0c4847d08fe038c1108496802b0624349868d05c21b8c34a895b136a270c4de8613133e0fbc29688d3113226041b1833714e617142e18aa10faa2c743df87ed191a08d400a84fb18c2132c38d4267848205dc0db423187ea3974027824301c219f42a38e808443328c7d38b9d0c0e05ce0b9854a834f08f4133418989b613940d384a3080a399424383ed0db61a3434984e109ce007c765895b130226f44e489b50c8208f40c483370a5a2a9c33e8945052e1b542de81fd0d5a08c427f880c8313136c2728641059e06220d3c1a707da1b6c26d84e709ca1384349868d003e3b2c4e48945052e11542228ebf0642035c202822108db16f41764455925a0ca417e9074844319043678678834f0fb436d84db09ce139427084c50d261a3476582cf04421a341f68693003e069a222c433085a11c405286070a9108864e489bd1356094c496895b136a260419b852d11a6215c19483c705fa1ea43e78df91932286c22141a78dae1b3c1f684db09ca2b0c33c85f90c0e038c0d384e501c6044c241833104420e4a0e8c00703a23cec14343ed89b61384349868d1e5a0fb43678ebc88732de466d43ed8d261a3426d84e1137a270c4d585bf06c50f6667986b886c7256c4c089bd133e270c02c89b4866b272417689448657270c4d5871113910a2e2a08022850311f40328061102e19ca137c6e505c1099e202867c84a726f44d585c71391062673284a308ee071c11e840503120a2a122c1ef0726102c0258de6845b359c15081f905190436086808a844313942738008842313943238334841f0014004801c821b05240868e60838b071420a41dd813610c20eacca30b75072667883d08363129471086b919e235bc21941a795ae10ca0d1cb4114a9068632285ba833f121423e810b1d55066e56481488323149c5da418986ba19f20c2cd5b0b5505fe5098dae82b32cec360415186c60a3a0a3c6f3103229420a0c1cf0bd616d209cc68f008d04a61988a4e81e318542df8527017f16946ad86c2812b045c23f4071817e053409c40478d1a011a035c6f10b1a320a023c691006901164eb8287051e0804719403580a200d4028804508ca011c378858b0d45011e028806b008e01c404a8915122e242c122890c812b1bb424f82a50d7101c6035809500e201140288191028204a4078860a82530144022806b008e02540388141122e161415c8465093a0ff418e83ad06de0cb423e84c5025105062c2814682532f5440d8819145e2c74486890516ce243c2228a2704ce32e2038c0510c9e04a403881410d8e183a0a0c49d071241c469582d9044e16ea094c3ed00e217c41b48e2d03aa16bc83882d8812b011c0358051012a061414882a51b1a0a8448a81291ece201c5208b43122d04a624e8915071236bc0a085bd122e0afc09486a9098a) (ReplayFast.packedGroup 6 0xb6a0e1c1c31d9506ae19e81aa83df08dc2e2865880df01bc52f86590cae0e7c64a41c381ce0b442ec84a908fd06b601580271a7e21f20d5c4c7192106264b7814b92b60c1c4d5406d8d1a01b446640eb852e3102036c20d00aa005421b80eb0d26267c4da800312de087c167806d003e067c0c4854b02961524132892d076a068e0ba83c8833f27244de852d081e122c469889910ae26ac1298e4d1be62034127824d145e014c090873119ee231a036c9c9137a25bc4cf88d3113210dc4e1806d1b7236c42e084c70996203c38687dd0f2a0e5c44941898c0e17e407185d88297019423f847d01c6205c1c54125944a05e4027412189963472075c4370d2600540018055125a0a940e881e313e9015634688d9002a138402a821f01031a4c001406d937a27244b78981133e270c6d88a530101015634684e1002a1a4c001805506a6138434980eb003e005432a820d098a01b444c88d3137a267c4c089b512de2724245840f125a04844d58e4d101a20445c18a2f0f7e2fe464884f505ae0cf45cb412189ce139426183f503120f2202ac0eb125a015434984e1041a131409088571132267c4c089b512b627242458e990f5228bc52987bd0d560b5c14e80fc824300544b7406d859e01b473b40eb802a04e434984e1002a000c4b789b51302267c4e189bd125a13140408a5301d61b3c1398db1139103ae26289b5002a13844c0896f138626f429680030102294c3e2899f135616fc726853913920594072c2a504ad0206309840f0a5a2dbc19d833d11a6215c3c540758cb2169c119807480e31ae421c86b480db27d423b859c802b0054036807109b61ba46bb40718102399403680710c6a129c5e28c3d1ede039436d82e101d6049402d82b50b6a357459740eb85c2005403680710c6a1a3407580811cca129c5e28121187a3dbc07283ff0db6094417f8f95041e00cc215842706e90496038868d002a01b407580e5010218d473284a7178a3b2c090c3f9071a0882040c071010201b431a824701ca279400a81210ea61f02090c07113ca0394040806d0c6a091c45640e5802a01b403883ff01ca129c09240e5810201c4588806d00c2048400a40818d1a2364038806d01ca399423a8080824b2f1437d40e581ca139c038801500da0c44090c2990e5e1974228805c81cb1a34036807105aa399423a808111b101c634688f700e20b840e184a3035a10ac7ca806d084a039481286410c7e12140f7866110a1039617081c31cca00540d6842b0d1a01b407580e507f20c14090867c81cb01c417081c31cca128c00a81ad062210ac7ca868d00da03ac205814b00c21a4c072812500b62ef40b8902713d609720a5c311048a10ac2518e65094e05245808d65060a08f41b2867c817308d424240718d1a23dc05c82e100da1b6c00a84e509ce00143a980711cad03ae2ba801e81731a3446c8015035a0c6c18882e109ce1394270806d0d1a190402e8189104602e42538e65047a0c14011867d1a0621941b28d6511ed02e627284e7002a0c6c188805d0312208c4478ebe80e30b3c684406d80da136c00a8a4908b201c40468cd680e306ac03684db093611f41c4868d002a32cc1378a4901ae2c444f2845900e20944092851d0d9a40542de833480e30fac030864905d603aa036c1ab002a1a340d6831f06360b841d0807102960d8c0d1806d033e039405c88f6833f00145ee8647033e3992036c015035a0c7c18d82e100e206ac1d0814b00da068e1e9860e8297002c2528595029501c63468015035a0c7c1d082e106360c440d58211075e105c1f6825100b60cac02481710d2a1b646e8807111ea035c4a289ab034627221f6c1ad05c20e841f6868d035608447654417835a0b841d083ed03560054188831b04221a34765805b065601240e6817113e2095a1f6c1ab002a0c4418d83af04220c7c030821f0c920174734860f0412081c740825d085611fa1d7c4a51dca33d44f380a904b10e861708015035a0c6c0d584e109ca139c1d080a1000a19241d7872f157a024423d80e1009e2fbc1e9c209040e2cba1d7ce6508ea0c145f7414b814200542528ee519ea1cbc0a58bcf13cd0e8634688d9035600540d6831106360b841d084e709ca0c7c324805d1cd2183c1038d8887431b3c62a406d80da40ac56c4363843e0bfa108c21105f50cae4548ad8860b0d7472742ff8422094400242fb80c60e346f640eb80c2087c07542f986a20dba175c04b0092211c307838f20690b5600a842d08c20a6634688f684f726fc4e28893136d08d61e982f90815085e0ba854e83c70b3c10b41d18cda34ca0d5c68d002a06ac18f85e105c106ae34689bd138626ac29381ad05fa06ac0e1c01505c21a343a988f6835b0b8434685e1002906ae24384a5159a27220d3c2eb0eee0e5a0c4cd8d03a1046e1d0839d09e903d61a282fa802b046c00a80f50c6a0d8c0c4868d093629245c786e913ca2c4412381ab1d9640042f28b4a8237005407a86350d2606241b180370236179407b8ac30b6a152c33e821d1ab9046e3468015031203d431a83630d2600dc08d82991259046e3468015031203d431a83630d2600dc08d84a71cca128c5e281a7033e24b20d3c1a71d95046e00a818906c608d207ac0f509361a4c0c48363006e005434681c3023606b20e1c0f5002a06241b18b8f0936))))) (q (q (q (ReplayFast.packedGroup 6 0x100c2c78376802315dc6a840099d9600163478009000e001400880c500661ffc37688ad05f6043400e80130f26105417581e3005900ce3528a7905f604340048007000a007420a85870af64192016c011018a001c0028009021a0bac3b881b1059e4192009c011018a116c175401185f6001c0028009021a0044753868f1b9e18643478dcf0d223a8475384c9066a2bbc27785530d82206c5bb802d163a004a016c6911d4204340038009000a00cc00e8685081e20043b8845f091e16143d7871d164e0f42009c6911d420c9c2648335000e0014004802d00261b04414881b145e10fc10c8aef09de04340038009000a00cc00e852515fe1614182848e866b1a447508007000a002408680110d1e373c17d82d11d4d0c1623587c085ff162c347815c821b00240038005003a0bfc34887c108c61e4c035810c85ff001c004800502721dc2174c46505d10bee001877c85d7011c3be42e98b1633aa170c049039e392a16dc5f11c5505762318039175a043403180611b3619dc6ca815d036d0b5e0548d7885ab0ed412e8f53085612f2168c619053213243428b5a859f0a2c61442999b6a2952139c3b5098109be22d8cd684a31a444c24247899229f4122ca35192108d61468287025e34aa110c2bf19c9087e44d89cc842326244c985c7131907ce054842e8347068c4b141e780ca090a0eec46303b90796174833e83c733ec6ce835d1d15077e67d80a70d6633d418d843483b3312c2a141d1826a06a20e1c04f14ae2e120d5c99313162624131898e835313a400184ea8347103c4ba419998da264a044c089130903e62c2845f1c69035605484631cc60352075c6ed0d6e1ad42598cf480eb09646c780a9040e013a01bc139132900c663e8006802b15c472e40038d1a000c26d8031002a019432380f900d9005600184db03461a4c34a801500ea066449689450496272401b896f1302103c4da82bb122639744d585250d161ccc3a6880d01d5068e00a896f0006136c37486e5138627240cc8945052e1a4c46689b5006e244c207892d049639744d585250ba233b20ccc031043e0d5a0b0c5eb10aa19ea0a8c3f7174103e61c686470006136c5108473090a3dbc5c840818ae21e5a018c00309b600c40d18081138618fc36f8f291226068c04089c3006218fc00183fb02c2090433f820704123d52040c695002a25bc4c0840f0d2626f40a889c90b8226d4309852d01f22514125808081f3215c00a896f137a05444e48693130226d407c824d049e09b444c81ab002a05444de896f13921a4c1368981136a234c44c88570331068e34a891310ae00544b789bd0062000c37489c30dca27244c08693136a03e4496824b128a093412786130b820ef444c81a3101a203c5bb8b1d0fba224c0d489ab02f6095c150816083571704309880f0fba03243f7880d163a0c9c0f98dc903bd06a66f1832717ee0e5a0d1c85711a600544b789bd00061ba44e186e51392260434989b501f2092c126824f113206665dd818100f20a7439087590dfa0cec30985c116621f3c58e87d90fda03240f2905081f3184c296840f0b82020639987db101a0662018c69500623b2c04080f9128a092c03a801512de260420789bd0d2626d42968733101a1db44e4800309b60aec07540818d2a26f400186e513921ba44e185c1002a25bc4c0840f0102251468c880d0d2626d42968e3a810300c476582d101ce000c26d808082c3000c26d8160833f17342e787248333000c26d87b68303175c690416186d211f40f3847e81f3000c26d82d101ce176424e847e808b1d743c880f88063000c26d80310d261a5400a8161008a25bc4de8981136a2514207852d04961fcc39988070eda3e844e186410dbe0ae4075404582c2000c26d80310d260b3c36f864104520a1c14889bd138626d42e08bbb101e1f74022889282c327240a8c409000501d675b800280631a54349801500061b94374896f137a26044da89c91386103c29685c100623c144a240318d9a00c2022c92d06f62e2c6c64031859e1a4c4da89bd00061ba44e186130dca27242e0852d11a600c44d583c702c21f3c3f5880f1e461f740c3807480630b3c00184db0dca19943748045044a0a1c01882c306ba08246ba860a8063000c26d8031030215e2022c2cf0006136c372866500ca05440c0857906d2017433681750089060610281e282c3000c26d8b531776121c14881d082a30b3c00184db00c201947a2805d0af2078c0e38522810308440a840038d1a1a5400140778bf619f2001c01500060202036c38d13fa16ec17d800b03b101566558d450e31007e0b081988007000c0368055002a007c1ab8647071a278c242826501c614ea00fc1811cb61b445e04003802a1a4c4b781c3133e260411087a9136a06ac4de80030f9e1eec4e4848b11a6226442b892d033e14d403b880d101e2e0c3ee8b0f05fa06a44e1801f07ea15242a685f9034506a66d685c1035101de245807903e601da0cfc9bd0a5a2724207848b1132215c4d5819f1c9a189c406880f1706014c3ee8b0f0f220e5c50e4221939226f400a896f09161e7c5298b0f0d4e36c417e85bd04a6270c349801f0a91079e07181e68423003c20540778d561a9c16b829d00ed083e0fc81da83871a4c00a800300da01540e1892d11ee244c15282590132095c0bb816d13ea) (ReplayFast.packedGroup 6 0xebc14c8bb7136501664e08059138d0416019868f027204143518463021d04160018033020a1bda087c00300e50416082813904de30a424d88231d7e02340878ed11d120f2418a805a820b00cc3028139020a30a4011826f0936208c75f80e7011a043c63482551efa36345ce831b062a136401e805b156e0022087c03300061a3c2aa4105821e00cc001868f17020a447a38867027210643488089020a26a44d789a505a2254c22f85910dee1a8a082c6a9101a203c4038b77163a1fbc3ee8a41020a27044e389b9112e29cc6f183c7034d043e01980030d1e2e047a38867027226b40198003139a106408786911df5043e4e289b71e7e26fc6698cd11036206440e8b1d0fb21fbc1e3827b0cae0fbc0d340fb867e15a2065c00311f500ce09c80330f56032c34e83d080b3257c02c89b881df044c1028255055d032e01987ab10461a742d1403381961a742d18033094a10b475f8c7b0006032c37680e901ce038c0a4868f00ea23f43488f3301862e8a065c0ed0272072435c84631cf605fc0d840879cf22cac3018d7e810708ac0ce407580ea163448380750ae61bac07d804680eb032c03a8a750dd6020c35c810f10123a1c6be85e70b7a03bc346868f0d22088408880fb085e117c22d843308c623ec17e8bcd010d04466fb868f10ce1a341108691006a247c0d187331036243448b808716f6240448583cb1239032e03a85e70dd6020c6be868d1d0e37dc07785ff0d722024065868f10ce1a4401a81a30e66206c1108111082a021c4ca41118dd6020c74388e081971a3c217845f0866118c01e8d69001e0442063c09100b5020e346807514ea04542ff8b2b13ea03bc2f38ac106ba1a4406383a10442068c24380ef0d1e09644338df70e66206c0438082818f01d453a811506ba3b4a043c68d0d222fc434786cb131a188c4c540758d221a3c34686eb0d6a1adc08b848701de0fcc0268a13010e12cc25484b70762068c33c8223084600b429886a3010601d40cd814d00c6031c329874f04b5020e4a4812b135e25cc4dc824b109501d634686eb0d6a1a44254868f131600b437586b5095212cc5f882210c221b2c40d84b7034603bc03a8327191625e203aca2f170600b435a84b70952068c2598bf114261adc08b8487087e2b3c21e80b1065a2ff403a8093160e020a03ac22304b61d3c0b681a50ca6016c06580748847045c1d082ae87e71bac35a86b7022e013c100868307e61bac5e38423097a117c35144238d1e1bac07d805081df17dc2bf86eb01dd105e48785c7121503166bd80c506ba03aa067c0cf15f110563768c82823b028c08e43f7862e013a0e1c58507ee070c1568e9287ff1bb407583ff055a295a204c2b914cd101e20482ab055a295c20344098dca0ffa203c8431aa90b5616a86ba87ff1adc35c860310850fee04e805a87ef180c3c343ed8bca302a0e1c58503850fae31b863900110f4e06d8c7c878f186c7768656831f1494295818e877b16d41eb85b88773029408b842e81a3118c05380d0825724c409586910dda1bac01b89730d1e117c4dc80050d6629c467a4037883200da1a8c46b007216447928ba3001a37640318351091d0ebe4ac895d12a6098c4aa43a1827212ec16cc02d124104be1468287025e0b621cfc4a7008d0e1e22d8361085e316c1b2c09f00b50d8e023898a86b72c44502805a8263075c14640f781ee17941ad81410b6616d40048ec90262281472d8115149d071674f806103890c9619289d500b50d862568e9c86af152c2a4817d0642013a1a1c0a9096210ba02fc6430c8a002202ec6151385016e02d805f00ba002219fc63d0c76002219ec003131d0cd60018990864f092c49b401388ce00e40094305814e117466242eb9cca1d4a10dc5891cb9086673284d483e71b0410d86c481df1ad42a483b51565031635c84b517850016002855304b202a4077804d19f6101c12b8ed1040e00ec35b869b1b35001612c80a901de02840628423000903be595804f060a1aea062ccfb06220d0c2168b2b04ae3b44103803b0d6e1a6c1ba40ad968a294203ac06301de2dc2016c033005a23aa019c075001a002c01986e1027203b45028daf1b6e13cc6184075805a01d409c88ea80eb02b454e82a5018a180403a40c5818a02b454e821905d600cc54e86eb03e61824182c3b7085907ce0f989e685f702a44f342eb80661bac033802d054a1a8422f825700ea00f40af8dcd0be619c40ed4219806602b454e86e10dda0a946cb828d025e096403a8d71075a0edc23e844f00420b62086c42d085e0edc32540c5815a2a74152804d00e902b601682a501da35640568361165502b671b80ad04b100ce15286b9018a00cc076c4a50271031615286b70d720ee40058e371786013c3f4808d119d00ce15286b70d720ee46ac81fd1e3d00b61528cfb04ae096409c80a3013200b40fc804f00661adc1dc86b880670a9412c809904ae33ec09c80a3005a057c00281f9009e1bb437080c50d222fc4076806103b6279c1c385b30c222cb440d8b83054a09640518cfb02720264016825702be07e437080ed00c2076c4f38a9d090e1a44049803281db03b419882d90511001602f805d00b60012016c2a50059031637082a519f600da019c963160e25d2016ce7f1b2d007615286b70d7228dc52b860302163d4c0ba81e08027)) (q (ReplayFast.packedGroup 6 0xdc02c8149132901c625786ed15be0f64038407d895e1bb456f8cbf01d60edc67a405980fa24c201bc917006e09ec4e689a312e6016407c810480b3270434789c70b820164128421f80ca0d22102c68f040904160828994840b081414c82550006262c102829904aa000c10f4205840a0a663478be084f700cc4ca42558b2e26e210fc61313190846183887a83bf18cc2da41dd83ba0cc423f848307aa00220eec0e71411074e30a8afa834f074c59582ab034d074e0e98a5701520ab46bc41d383ba074c53241dd8866074e1908ee4834f2cac0be825d165605f425c8a570856153a043c087034e2cac25286af02fa0b542a741a7953a0b5c52b41a5808e241a0d0c263131503f643389a50cb6254c4d781a7132d036e3528253034a068407e81d310c21a4406d8416834b1a9412a81a504a503f635280fd04a5008e0118c2881fb03f434881d881fb0d4c0ef82550d4a0844001821f057e077440d8b1d029a068454280fc83bb1a94001821f04aa011c55686c503ba1314614849b1efd077e0ef82558d4a1a3c1294245867e29342b4422b89c6137c00441e98cf62f6432941df934a171c4d840fd8d4a069443080fd00d6242a07ec69103b22184347868d0cb61a9410f89a5134e173c424888903ba3b5457b881b103e2c743df841701b60afc0e9833700ae289c05a818d03be03f40ac41df8342121c2b284631b3a140a0eec9970b8e266a0ecc97d0b8e25e20e9c9570b8e254a0d3c29912f106960238210834323cc2e388ee82071a44347804703461a3452987d90d521a9c4c682910206188c29680c91972092c2d281b903d2055c08c8399108222f4394875f0382083409741978d1e0d8a0a2cd570f121ee2094c54b06ae05f40ba809c82331a3c08c412789a229a208cc93911c6042c48c40ef88c6003401981a7094a0f442d1906d13ce03bc157802304020c240db80391945042e088804681ff044c4f34097861a2ebc04b40e986aa106a070c26301fd015e264805681b701ac17f40d580062cfa050c633174d00d6001803480b7028402d409b8136016a04cc09900b50306074805a811b023402d40ad801623d2028c05111f9027e0288007124101463468050813b12c41c3409582ea058a028c5ef00a20fa400388ea80a317b400385e50b7a01ec02884870442245c4c7891510d618644c54051800e33f42f685e50b7a2b2403d86910442245c48a8095098a2fc404e83e100a2263a04ec51f0d3a146a04acc190a1220641488a531d263464471405193161864056400799fa001c04e8095013e014412f80a90a8e096a04fc68f012b16f42f28cfd012a001c04e810b013e000c4da89c3139625144cf861913c2206440e8a530fde2b944b7825f063e2bcc4ad409f8216000c00380950b7a1a5c4e589451dba380204ec09d0d1e24b204ec5e512560274023892c813b001c04a85f10b7a39944968691124e000c4988c89000602744a4893312760b4449b409d8c3232244f0881d0fde248c579891a81230da41e9400781a217944e180d10006001c2f680950b7a27244e5894513d226d2036c0e100b500c60b79038800f03440488031071a16bc0368007032e058c0ba892c80db00c42f880da806302442f88369012a027404f803109b201b204fc0910c86213c003409d83a60682048c5f106d2025467e809d0b26030402d80e1013e292467f8abd012103061c783190431027606885f106d2025404e805b16220e3c6f084c509ae076432280c1104e0a2c2b440c1812a000c19689cb128a25bc4c0824510ed02762f88cfd01a217b404a85bd01c20da423f84dd0006135c262892d013a024406081450232088414889c90a12272a068ccfd01aa03443478047015209ba06ac5f10bde192c137813881a317c41b4847f098a025400185ed0b7a24c4701892e812b17c467e80e301aa025409c8e6501a2164c1378387013e35bc09840958006272c04a812919fa038c2f88369090603542f684c5024e24ba094c095098a16f408580d1133e25bc57288071482000c5b689ca824f16f42d7828f051a0ae42b140d1812a33f407185f101a1042e2f689c881a339942418d050b5e0a3c1468ecf026e298422381a8812b33f407180d1012a04c2068ccfd01c6292c2f885ed06b6034402d835d022a04a206accfd01c617c408585af090a33f407185ef1b1a0cc41f180d50011042e1a68f3681ab000c69d85ef1db63b5a068c35b071a121408580e9009e0e0402d400b8d1e0694005892a801b0294253842e8017118c053843103be030c00580a708c6374467d89d302ee016c18a83b9009d002e231800b001a07747b68d9d02f60ed419240c3814e00fc06a80c30d2220c41908cfb1762096a061c0d108c62cf409381dd1a5e030a111cca3060635a42d941df931e24445d681df0d4a1a3c00180470dee31a44954205867a271a0efc9c5125611ac347820503be0692102cbad122106c60d882a713e62cac35a41b18d7212e45e141a788c600cc25285a3014a0dc20d2c047131d066e732842d085e3afc18d864a82ff029c686414d8aa6011c0a6811102fe188c479417f8aa6011c08880ca829b000c2a98754829304142c681390257116c37886a28223118c0538aab1b39041634781390066181408285910046000c0198c291702043c3488088821f3d1c433805917c2) (q (ReplayFast.packedGroup 6 0x3b4414886ad100e290454f8a51029a3bd201ec0db15622424556890480671a44347803508be066c026842d085e3afc1888823011a36340e5817101a5003e348868f006a001c007858b0066057447e40338d221a3c01a800701f2008406d800f0b16219c22f868d019600cc406880716ee290454f84c51daa2d3c0cd8049015631ec23f8485081602e421583cd06dd00ce35386a9090e0a4482e810f085d008600380330d1e24bc08288f8801f1a343478691006600d400380f90aaa1a343478691006600d407c810500e5001e0078007007a00842fd8209040e095c34686910d1e3cca010c03d0042003a01ec007001e1a4434780351cca00fc03282c3007a3afc1908319009e01b40b788fc80cb003c003803f0d221a3c01a8e65014a3afc032810c814b003c003803f0d221a3c01a8e65085a019623188e0807f1a4434780351cca00fc03284831d7e0eb477c40658d221a3c01a8e65021a1a7c562806504be10cc1c5808d03422afc23e40658642151c6c4403f8d221a3c01a82c302ea00f41458ebf063201b41ab403d914e1522003c00f0d221a3c01a8007058600f473281ed1a7a06841c4804f007e02a40ba827300da074456c403f8d221a3c01a800f000e00f47328d3d03420e240f682c300ca23f201ec00f000e00860cb82c2801f1a443478035015a00840078637069e02942f5803d03423fdc2dc901f0e9e350c0fd81f701fa00fc47e883104ba0db4413805a81fb16340d7403d815a008400783eb0c22069434680cb0d221a3c2d8803d01ce0a3c14682b9026e0a4423f8487119626dc4c18efb135a2574360809b963e2a1201ec021001e16c4651838f015a18dc052804d080a17ac31c8611034a1a4434780350d1a032c08c89e11032294c07e842d0862121c01e88fd0136417c47c403d8d221a3c01a805b02e2058c01e819c81fb1a7434f8683048207fc1008bca814b02b4010800f07d61844348868f006a1a340658e6518fa0e2465185b10206013c195825f014a3b3c262811910ee247c48d89270352206a007c021015a1a44347803501fa051c732816b034211f42d98219001e2bb20b5c021015a051c76486910d1e00d4732868d019603f408c82c5034a31bc651810310b2097c052869d0d3e31ac33c84c50b7a23e414b8508828f17ac40585b518de07dc33f869b0cf903f6348868f006a0ca40a0883f1d92038c24181dd0226040a010c68f0d1a032c01080fd133225441b5899a80430694348868f0d1a032c4bd897d12f2260c4458021098a051a010c68f0d2225ec4bc81a513060764346888b12fa219c0658b991032290452987d90de605ac57080c900420a4482e81b9025d03f60d2868d01961a4434784c901fa26dc4ae8f3f137e22fc2828b6904d20c020d4cb1d150a23ba07ec0db0d1a032c264868f10ce1a4401a80fd153e206c40c8a410a1a294c0b582fd0d4e1aa42438291086610b4231905d021f31ec0ee40ad834a1a34348868f01122e0408781a50d1e1a345c086910112032c1d78035015a06a42318072815b1a3406584c9090e2a7c40f87bf164202b20d4c1a50d221a3c01a868d085a088c6518ef0834b1a44347803500ea00cc25281a50d3a0f4465180d5090617d40864005800a117c1558cf5165629c2002c45f000903b615480ed035104d6118804e820710cc217845f1945003e0078d6880cb01940bc816f03a211ec0278365018d0246348868f020616d402383eb039205cc048402b80560faa069c68d025e3d34143402b807e00aa023c49b006900ae0a186f108d2320c0698663026a1482014c24b1289009e4e58945136a26ac2928af0804b2264012868f1119009644c80250d2221f2012c8811132000c45081ad0aa600a4012802b008e009c22d8c2909360bf414c88950c3215743ea8a3b00b22274131888918ba0d6202cc04708b61bb402c42998256011a013c0031142221427680031142221426480270056110a0d6c5530052009c0158899053222242928a830f9e1f543e28739035a21e44408003164e228461488850992110a14cc899005200ac2bf8585112a0a644428c010f0628c43e4855b0d0a32f214cc8990afe22542c3802900561a3448b86190aba1f5439c81ad10f20b3c44041ad886e06b213dc24d06cd09ce03680c684ab188c18082ef017d0186030812e84a3263c03a8990838b159c0e2410b914a094446988bd021622aa128c68f11a5090e0538dd102ee3a6a0efc5e503bd08762da867b02c2087412141c99f8a29620d8c1cf051906a607181dc813b15242a5832102de05e404e804e82d71f0c4038539116e1aa2065c0cb132904460538cfb1b3a044421883b904e5026e03a8111001a026c1588bc5009e09040b541a583621eaa09cc89910ae277a065c0030272032c088893081570c440558430807b1634088803d04cd019603282c2834331f40d4847c832f05e40be88fc80cb05bc0bc804f00da2b62028c68f008e263c01b8917008e26240d08992806f237c0cb8585006e23f43478051008e152c2a4831d06260fa4081874f1aba01941af419791fa070c46f4105808e0bac0538aa919f5040e2da85b907ae0e42075cbe50ca101660e48046806f00dc20c80590d1e069202cc68f00f6011c4904037806e03e44b84037806e03e4005820512d6170415f86c31032040c0cb4037922e) (ReplayFast.packedGroup 6 0x50c14e811b00960e541c48021014226d4414803f103620640558b8314a603bc6a0403f859a07cc01f414389160a4a08dc0050916215c496829d1dae0ae436282471036207c5c187bf1a82046c27a83550782050a0cfc29f027e2cd20cec17f1d65066e2c7803908ce366a0ccc00511ed065e1fe8372807b00f43f341379ede14ea099c137026612147a580c682cf08ac0b3417f9a5e0ed467d8dd11d62363472a4087854a021a0b9c4a501b105be62a80d882d7057c10741698006032a0b1c4a701b1000e00180d882bb030406c4117822e0ada08cc1191289032e06589ca829b361c09741498482082a0a3c6170509050e0118798821f043c1bf41399736022206dc0db1a3104d633d850b0cf904ae2ed802280ab0b1c01f8054820711840818752825315bc71a845f02520c7c5ae892c825315bc71a845f12250476319867c822b05ec52b8cf519b103be35386ab00f207d41d180ee822309fc1ad410f80ca1e42086c5b51c2a19fa085c0b90041041e0398c8e803f089400f410585ee1522081c039023a05fa07fc34707f20dda07cc1b303fe06d206cc0051321033630f8046818b390c36140c3822a0ab412c40b182863864066409f8f1a008204ec4c51612264203ec0a702f6096a03dc531178e079c202406b864201aa03ac52d0c320f0c360881b10322c743ec8557078a224a028c20500a101ae2fc855080d33634198405d81b61a9a028c05d137900de01487f2805b173c2e68020801f0cd4806400b801229341138094800f04fc09e8a390041001600380051326002c0038987001e01f404e8463000a002c088400f8d1a032c0358aad1032294c40d8b830016001400381990d560a44490896305ba0962002c007000a092c16c8118800b01d43468691000e002c5f880cb0d1e2a7c40d800503461ccc00788e101962fc454f881b145e068c4ba843f01621ccc016898b159e253a016c351006e2fcc485400f8d22001c4ba80070d1e262c016800f0d1a032c005800704421a440d18525131201ec0e1890915022402007c0070d1e23c446f8525013d00163468691000e002c5f880cb0d1e2a7c03e800f11e2206c51780750d22003c47a8b1d0d1a002c0038bf10196001430c88e5196223a2007c463079e33ec35981e2800b01d400586910009002e00389210d1a032c003800b04a2040c30c86ed0d22003c0d1868f07fe00b4062811914a2092c214881880171a3406580070206002c0078993124201a44c7805104c6027e03d89888017002c04ec00711d501ae348800712e9002e348800712ea001c0078963000e253c04e810300d6002c34680cb0c32001c277868f013e06ac352884101b2262204fc00700f62482038c03f0041003e038800f013b001c483407d800e2482038c09d020a027422d8cc50dda01f425786b50d7203fc038409d81f21a3406586910d1e030c2c3807b013a027c1028b7f14a1030e47e80f90186237a082c68d000e1a3c0d580ca82071a3c003898a804b009413d40fd821604e2077c10b0bbd03b6012810b1a1503ae0858bd680df0094037405582160152070c10b033d014e012805281b3042c0b440d582161262069c02511b5034608580250e0d02ee08580251d2d02e6012810b1a4502b6085802501b102ae08580e0814b042c5064091804a3132044c0251849020e0128bea80e700943804065804a1c1202cc0250df9011e012810b13b9010e012810b0e6100fe08580250e5900f6012810b0e1900ee085870a806b042c39440338216010a015c10b0e49008e08587028043042c390400d8216283a003c6910d1e00d43468007008e09bc614845b001a3afc41180e7004216f40868209040e07f4143802318b63b8c046402398520bf40658149010611bc0608fa70622131413840218d221a3c01a80071852011c0068ebf05fa116c13780590d1a032c011802b029200840348ca308fa131454f89151036036c286402b820e316c1b081730119008600682050d221a3c01a800718520bf402380590d1a032c04481491e8e2454485890d0aaa098c6fc803312b10036003800d0d1e1a440238ee7006a116c614826f0d1a00841a1802b03da035402d8389009e05c40758c3c80570edc0278209040500860108007001a1a3c02c82608043001c3478691006a0344167809d025223f2006c6910d1e00d422d8c29008e003406882cf18b60c841f6809d02522014048400d8d221a3c01a800d001f1634095400d8d221a3c01a845b1852003c006806900563282007c6910d1e00d461480471dce33a422d803b05d213c4651834318fa0fac5d340078d1e001c01e810511be1a443478035000e117c0078021007a00fc34685910d461bdc032839f1cca02ec5e28f7d1da205dc15a81fb04b6199c4f6842b05f10196348868f006a001c22f8591007a1a8c346800f004200fc37b80cb020a03e4216842f062202a402d804f178a073413f8e89187a40c408c8221052218440c3824b13c2206c40c8767163a1dac135827701ae11fc26288e911de23c4292855f08762bc201fc4a51dca0bec2d1403d8d221a3c01a800708be008400788fd007e00f407788e0807f1a3c348868d006a001c07c88fd0b2215540ae88e0807b1a44347803501da04d2010c4a314e1003e003868f001e1a4401a80f90042036c22f819b0d1a032c0198487007a)))) (q (q (ReplayFast.packedGroup 6 0x7d414a86bb0d6e030410781ff026605ec0278655029202740dc839a800f0b145be8275008206f40f581bf0b86019400380ad099a0f9c27c4041882609d413b81bd03d606fc04480650ec21f843a482390bc60b94020813d01b903a635285bd090e0e9424686b50d7604cc148865504ea07ac04e40b781ee122c0d44097812e39e2043c0ef001e3b6203dc07d018101ce000804b0332030403e8140803b066400e80bb0002012c08d85bd0052093412780c100fa029c04380f7044e173c2e68a8d01e6000c065811100f634bc039407b8642359c2a2817d00f501ce09b871301de003c556819f103600ac5178c9900c900763438001026e046c38985bd003a000c065807301ee02dc24383a5091a1aec35a8697026601fc0028655013a06840f582911a9220643b587d90b560dec06c80d704f2046415280c0816f01cc07b80030196007408d81a1016e1e745208d4901871a5c03f40b7818225341528028812f1adc0ff8e7a80e7000c00e8001026e122c065804b01821a5c00281a11196050414880b6803b05a403980c1000203bc09b8d350d7a03dc00780ef0d12012c09b85bd00522a7400e848702890076517843d07822e0c54e801d090e04cc20d80e90caa28b404b409d80661f8c2f14073801e03bc09b811b0e2617042e785cd033e00cc01d802b0f361d04245819f0e26093c0128017160e15643cf832f06721eec781404586f6072a000c0c10002046429a81a50b7a2a7424382a50006027402281a10832095c12c80c3013e0b4c03980a583fe013a04fc28d066205aa039c24f049a096412b80cb026e1c4c0fc8171025e026410682e700e62dd41668a6d008d011600181a1013a042c00180cb013e001403f80010236172c09b8045099a1b2c40d8819163a1f6472280cb0822104c002807f02361c4c0c580650eba084c50c83c50615011620884130a4e172c09b8713014a133c36588190fb204fc0c58065008904fe09b84cf1c89029638980a51f5e227a085c0030196027c03f80010236172c2938733103635240658137023601fc0028c07099a133c293876f0f9e1ccc3ed82c1008e1d6c08581c102aa227a085c0470eea149c50c8ad505de0c2a04fc09d0236000c06585cb0b92149c09b87130d2e03bc007840f0e661ef440d8b65186e042c3604001813a046c00185cb0b9200040658137099a133c09f811b0a4e1c4c15e822d00fe00146a4881b10321ccc299876b0fb2104c04f81bd037e03f204fc27515aa0a5404f422d8d2e003a000c11b0a6a0694001809d027e032c2e585c90a4e16f411681bf00020b1409b871310ee206440f876b0f7e09d413e82910d76121c00384f6845b0b1411686290c5616845788713082610440448065004202b414a8c2a845b04dc3898e0d0d96022440f80210f7e30da09fc26d0051027629a81a50176000c11585bd027e14d404e819902e7029c060409d819605cc35d8291086610bc1168119057a0272116cc310752328c81282231dca2fa40848a3c813b05cc06c809d01ae39cc362413f82e62a74060409b823601fc002809b024501c609f813d00e108ae08d81170b7e012a113c11b0b82045a0cfc491033d089612181028093012417840d989060362111c47f01b108867e280d880db01b406c421989460362107c4ab01b1082623c80d881bf037c06c420588ee0362071c0e301b1039e07380d884030e1406c41ff895203620fec4dd01b107ee26c80d883e7135c06c41ed894203620f3c49f01b1078e24e80d883bb126c06c41d9871a03620ebc38301b104961c780d881db0e2406c40eb8b06049204bc39d012d006e00d80ec80330064075415188ce05420e8c04d045903fe2ba80fe839711f406c41c9890203620e1c22b01b106ce24280d8835f2f8408b807f0236012c5cc8d5b143d06b62458b48800b0014631400f800a003a04ec005013900de00280368053001401440fd800a03f2013c005004d06ae0028c80835300141914189800a06220a5c0050295069600282528347001478741a1800a2c2a0b3c00515b5053e0028f60828300144894137800a267a099c0050df1046e00289bc822f00144e14111800a1bd207bc005139103ce002895a81df00144c040bb800a25ba055c0050d310246002859a80ff00144da404b800a26aa01fc005133e27244b7848b0006012c26280d9007e18441f5832301ce121423f83890b620994716892c807f0014001899f139225bc01f804b0196036426784cd098a122c42b80ab101a201c5c187690176251419182bd052e030407b80d7090a11fc077838904ca053c02780f300fe011c10a802904e901fe3a3809101ba01fc20e40f7800a2514014827681df1214525847f0712099402783fb04e600bc0cc40c1800a24b205dc0ef01ee0d6c06080bb04ca045c14440f79b662f8c0eb814101c6305c14640bb86b603041328117017503be088827f04ca030424283891dae363405d40c181c604dc06040bb94b60cc45258133001102ae002899f0006032c06c84c5007e27244b7848b10ae2974355892d02320a74088827f01ee09944d58dbf017608340b380090766039c12481328097000c065804b153d028676680d8809700144b7848b1032207c52987bf0d560b8c27b403f800a267c4e4896f0916000c06588570b3e19544c0800f081e067c6ff811901b2) (ReplayFast.packedGroup 6 0x1d5c0c78e1a813b059466c81988123079c05a809d03fa07ec170808100120aa4071833080df079c0378090813b1914321809d03fa002205ac1e7013a0b84038409d8c8a190c00480e7039203b42d68e7c8103279c05a407183ce01c407681251cf6013c03280e3026101be0768ee4809317b402481e700fa02740768e7a807b00f431840318236032c0378031022e185408c89e11032001c04080c2820305ec06040818fb202b4449406f806201bc08b814101e603bc30a811913c2206c58e8a73010201fa06ac4c500e102062b880c1139e02040cc83b7022901be0478117000e032c05d806f0296012c028887b0f861f5c0568afa8063023c06a80310196023c05d81170236001c06a814b009621ec3e187d703a602b61bd809183e601c2018c1f303ce02b435d81cb044639ec15482831f46039c0eb82010d2e0024032803101220e2a06ac0d5018102b60568a5681ab035404780cb01de03cc08d813d00fe0cdc0808409060104f615280770202180c0f087850281040609e807681ab023c037c04b000e046c07980cb035603bc08b80bb0312331c02880d5081e33440b387cb0f8a1dcc26981010e2a1fac03740f5824a03d207dc0fb01ce0faa09fc577032615a209ec0e314ad04e62198ca301b1044e0f98ca50395023e04780c08213044c0848433024f03646188222818f031c54e410b84ba05c412e8177106d031e35c8a750265023e0cc81a7014e0504758822502162cac2198ca30006032c063808f01b1042e155871e818f06640858141060a3ac4053800f153e20643b5811919f60a4467a8b7d096e035c219831504b605b4063410b854a33ea00fc3e3003d03d618880f4820b07640e540fd81da16e207dc0e301d62f8c0ae40eb824a16ca062c2cb0c5e063406240e99b7e276457540e198fe036204ec6d3001207f40e5404983b2012404e40cd8c420332044c643011102d605a85b281bb145411140b581da013a039c07316f9006629b853f0a5607c400c40b3816a02cc07e40d587ca187c5a28126816f013c056c0e304450276016809583b207ec0e5409381da072a044c1d90b6501f60f386ba80e3079c0e5406582ba088a020c10101a900b60f181ed009d00960fe801f83f60022005c0e703fa088a003c0c100ca00042de8077034a001c0f181ed1b1a013c0be8256800f16f4000806500ee000c07b81a10236032c00380bb0e26002c20780ef0d2e01fc0028d491036206458e8a5300f204e4016400b8b7a0004032807701ee089c0d2801f0016024c12e8dc502fa01f404f401f823616f4000806500ee03dc2e78227034a000c0d080cb04da001c05d871305223634200802500822d5c10b83bb003e01fc00282011eb6232c0ae824d092a0a3c111802d14de01663ac820d0381010600181a10196046c1d4831701b205740ba809510c6061c03f8005030500966c684010006032c0dc8283003e0ea406c401f82362d5c1dd807f000a0dec29681851a91002e2de800100ca01dc07b8227034a000c0d0811b0196001c05d871300b21254070800b0372007c5ab807f000a14b47ad8d49004a206417387d900e216ac1bd80d8803f046c001800b0342007c038833105123b6c537804080e305740ba8256803f000c065871305ce0bdc17a8025154a03647ad801f01ce01fc2b580fa8017000c0d080cb0e260a1c030828d1db6002c0ae82e7004a3d6c03f856b16ae0bd412240598b7a0004032807701ee089c0d2800300e201641438061051a3b6c005807d81c60574027820108020c5c1dd405980e216f4000806500ee03dc11381a5037201644318b5702be027c07183f702b9016600180f70342046c065800701761c4c02c40718b7a0004032807701ee089c00181a50342046c065800701761c4c038817d0416218c0dc805980fe00142968f5b1a92232c126824f1036206414f8b830fb200b421085ab0f1a01641be839680ef079c54e407183ee08f409740658182000403281a50dde08aa032c1190052001c05d80010b7a019403888630dde000c07b8297023601fc29682bb019600146a48ac71036206424381a30ed607cc13b807381ae088a038c119057600a400380bb0002046c2de8227022e03dc20380cb1976206c40c876b0282020403f852d0346079c0f986bb188e088a032c17b0281001e0608007028201f40cc4041902e0722003c0010b7a0694573822a800305a40a080070002012c2de801d81020302003c07301761af400e8001009604dc08d87130b7a01fc0028141000e021c02080f70222089c2e785cd0916160c03b820d047e1a0c03283e10522056435584cd102201c45aa4077826e02ec35e8005023601fc043804b008203dc04e8583091604440f4824103b602241488076813b012c2c18a7681131af409740778342232a032c58303d219ec1178229050d010629686bd012e04cc2c18a77008213140e18b99047e20643ec806500ee083c0ff86b3009e05e40e3814880ef1aec06c8e7b06f60e9c2d5867d037208bc1474065840a057435d815b1cf501062c18a770082038c0ae81050a9203ac1da81ca8083160c11181b3041e07fc08283931dee013c1e6824100ed001e000801d00e60504002807f0176046c08c82c50a5a1af402581370e2616f405b89e10d4a206c40c88210a661ccc3b587d91a721c5c07480070522)) (q (ReplayFast.packedGroup 6 0x5406041078e3e0302082cdc50181040e08180c081ff090c060405b80b6030204cc099018103f61ab80c081f7280406040f783a20302075cbd1018103966b380c081c7383c06040e19b1a030206fccfb018103766c780c0815302a406040d584ae0302069c2a10181033e15180c0819b05b406040b5812e01bc1ef80b5029a070c2d881b280d300b403440b18182077482b4069818201bc03440a78182029c23087530862058c10c8311009e359c0b8815d03a101a606c800b01da01a2056c1f3039501560568054813f03042bb8bd101622f14047408d898a1422044c19d018100ee01d874a80db15ac063863303be30cc6438c4b1aba1a5c10f85688023030407585b301da16d4008804f013e0734046825c802303ac06f8e6900d900263198577011216cc2da80eb19aa04fc00881951896002412081610442037408e40c9818218cc0648bc50bd602a40b184331ad2075417a8c4b0021032606086970c6616cc2da80eb19aa04fc008805b032a0a0462540c787ea0302061c06d024d023e060840308ce086c01c826706f20edc04740b18182100c2ba84670072004c70780ff068a030c04c80b081870cfc53d8008816f298c06040b58b6a16cc10e8eb90b0231ba057c48b026d0276001809c812707cc0168093016d008e01180cc8017002c04a8008815b134c16486c4808b294c3ec86a70b4a121c02240a58806066a03bc0770175020e319821c8083058c10c804e807f18cc6a785b3010631bc0204001800200fa051c0010351027e00082b4813b00040a7409780020442048c00101ed023e000860c810f000430740858bba04aa041c67918de16ca040c23f026901f609285ba80ef0004065813701ee003c0a1406f81c62f1407d401f83e6114c201801f0a3501860e5812500c9013602580bb03124082024c1c30037041411180e70011003602188dd1a59000600180c10342032c00d80010bce003408c8141009207fc07686bb0522013436280e110310136262804c8093179c67a8ee5041e3b44027400d8bce03ec1528a9d051a083c0ff8e8480030304000801b0bee2a940a0400181960184002807f0096046c00680010092023c05d80cb0036019c0a0881b10322ddc3ec80c9033203040378119037606fc0698a288093030400680cb0002046c0d5806100fe0014065801b011e019c40d881902821ccc3ec802901920a9403781b9051a038c16980490216029203ac1370e2603bc0078087015e048c4148085103620645c18a2f0fb22fe464880c90b4a0cec0ab810e80c3023c05d8061081e01c634b80ee80c30034000811b035601c434b80c101de032c025808f01762a7c40d881916ee28bc39987d919220cb4065800d026e023c05d8c4f010a154c389801b00520934152821101e60d042ba85a90b4a06e43088d9700c204b42b44071801a08b2037c2a504b23a4412b80a303fe30d2026c1ff0125006e060801b001a04cc0b7401b80ee01fc0038117001a032c02881330236006c037881d0fde206440d8b1d011e02ec02684370a5a04dc38981a11a7214b45798075166209545cd810680df2784038404d8236021c02680288037046c03b807f001a032c0288007011e02ec08b81370096064403a801b086e01bc40d881916ee2c743ec887b1662224c0f2877f0eea0e5a00dc04b023601fc2968007022e04dc077800f02462da40d787f119a2206440f8155046e1efc00d40778d2e01bc40f87bf103a1fbc40d8a2f001a032c08d8051000e023c05d8117026e03bc007840f186e1c4c0f781470cae04840414071809a046200dc0bb026e03bc007840f019e30dc3b78085003501be065805100cf0684361404d9cf2025c1078a568093003415280c6801b003437780c0808315dc0864031818239740a0401f9c12088a006c01f001a030410d8140803f007c018800d018201244f3806e803f032c018800d011e007c05d80ef0232103c02089e11036012c0478029018206640a087330092119c01c852513ce01fc2be804d0b6a16e41598375077a0712026c067036a06dc0bb8c4a808300c4308800d03ce0304020804983322f440a0404193ce02040268ee4803f030401882a503ce01dc1b885f501c601c4198801e806300c4020811b0196045c0258119057a02b40784041819600c404780bb00a206ac0778119081e278440d80290e6500c60608031000e032c025807f00ee010422480e502ca28a43e18a4101aa39aa020c2a5040500c603b800d054a05040cc857d04b200e412b8e0f013e081c04c864b068a0c3c0cb400d818201f40658041011e00c400680ef0bda01ba006c11700fe186407980bb0e26103c19b804902320ccc15e89e1169a206c4128a2f163a14bc220800d0ab901f60188041011e012411d8571028101060d080c1009601f403f811701961864020808f0176052c01886c310362ddc6f185bd00dd01f634b80418342023c05d80f301de103c025814b022e032c38984ef0d4a01f403f8619150a37ec3e785d50ba61e7c5878041083d01f601880cb0182079c04881191af601f414886b119ea0ab4155808901da03f404086d30372184400489e103fa20640e4876b01ae09e203ec1e7011e03cc08b80bb0296012c077809100fa0dc42de840f066600a41f880b50f86027461f40b58a5214ac08c8a410eca2d945e980430166) (q (ReplayFast.packedGroup 6 0xb1440c856d10d603c452982f307323d9c654829b00661e541bf83bf16bd0036005811a800f001c005c1410006002400a80910096032c00b800b01e6003400780bb03120684009886b00221b0a009c0090122001402581ad026e0364308801301de07cc04980fb00c1004e00480050122036402580170f4e00842438493092a2ddc03080190119003e0048091001a032c00b81a1001e184402f864510d6039c243801a801f002c006819902e6037c08780cf050627c2006c0050122002c079804b0196005c08c8029001e02ec0c481ad0026188430f800d1c020bb408f80d080270244162804b002e21ac4f080118926125440d881916ee294c00c86a8801b0014008861f0c4202ec0258017081e013400e85290a562ddc3b38a2f016610fc70d84d30019003e0488119002e380417684c501ae088c0ee8199021a003a005c0910012032c00b81a1003e036400980bb004621ac243848b00c204dc0fe805f0015008e06581a1003e1844005c1990012005c06c801301761a5c2be80cb0072002c403881114821efc54f802f098a119c03081e3005a028407c88350259002e0488009007215f400b8ae50d4e04dc243800b0a0206546cc402181221c4c002880d103601e4568818116ca008a009c00901ea016c0ae801301ee010200fc0050122002400086970afa012c00b811900521e8414b8e111c02201c308800f0ed209d40cc81b9007203ac2dd807d13e216d407180ed0132041c043401d800a0244389880d1036015200bc005012200242de85d1003a012a008c5530013008400180050122005c0a0800300020244008801f001216f411381010a9e3e8c2d9906f07ba007c0088fa3001204040e5800500fe032c30c8487076a0374051401f803e00860018001000a024403f811b0c2614b411380110176032c0d0805700ce21ac05f81191036121c245837b026e02b401386890345007e0a08009016e16f400180050122005e0048011017601fc06581a10c3221ac708848b023204dc06080aa80230504004807b03310026000809c800b045c000c001000a15ac0184001833200040018011003e03bc01f81890342005c0048140802f02440d080bb081e032c025811b000e06ac01d8493092a005c568880d100e2e0c3998a41083e093c01b85fc802f1c4c05d840f0056008439f8037103620645c18d39002e107a004c091000603bc06580050aa619542cf8069023200a414b80090b7a0bb468c8e011c22047c40384d1007a1da410a8274801301a400286330aee00240408024807f0004002809f028100ee04887130356046c05d840f009601744358aaf101a18ac31484d300a6010a01bc0cb0172019a000c091026e004400180010176122c02e8807148220443df801f005f024405d81370916032c077800f05be01da00fc697000900460018005002221d42b580c7009e02a40b184330632007c06181090209007e00280110252020c03640138342032c009815d01a5004e048829101c2142426280b500c900460cc8003028202c404880cb000a040c04b801101be02240d08291001e14242de803f000d00460488103000a0464008881914a6032406d40118196046415e8137000a29f403840058006032c03f801101de004c00f80bb081e00dc08d8007000a009e04887130a5a02ec13680cb0342019c4358f5b1032124c24a824d14a61f6435485a705220a740dc802100b204ba008c0910022032c03f80130092046c00380050a5a007c05d81a110d6009c057401f8022004c03581408027046402b801102160502008c141033201fc008802f006e001c00f80ef009602ec06580051bf603cc2c7811b0076100c05280130072119c0a8808f0342019c03181fb07b60bd4206867d1042022c03282330e2e04ec06682e50522035201dc0ef0176103c2928074806f01a4000402f8196004400f80ef0332012c0588173014e04dc08780f300de026a00fc199003e004403f804b0a4a032c0d08027812201fc0f980690236001c0028d49008a206200fc141012204dc06581a1011202ec000848b000e00144354011828206640488713003e02ec0658119057a0a5c03f804b0a4a0044077840f005200dc01381a3100e134c268876d1036346403c827514a2021410a80468023024400f803b09de046402b829700fe012c065843708ae07cc07280c500e6004424380a314ba18b440380d10ed2047c5be4011812207cc22b8119012a02b4111834b024a035c225802f05da02f406685bd07d60042039c09102320a5c54f8dff1032121c3b5807281cb100c2c7801300720de417a82b3081a072a00fc03b01fe02ac0ee844d003d00ee08c805700fe000401d814080af02440658007000a384201dc19901221c4c08c80cb026e0af414b804b0a4a040c07980e9011203bc0078a7d066e2a04700819f1032015c34485dd0076319205ccb650171034e198828914de088a054c0a90c0e03f2041c56b0216179403480970105030604980d3039e08d416d40a181c2028205ac2190402072a024c5e507be042c0378069016a01240e181b307560382035c1010b06030403586070152039207dc0d3039e202c104828c80d301a4069806f036201a206cc0cd03262fea00dc01b01b229bc07680fa803f007c089410f81ee010409c40c1954a0302086c17f0181042e3d980c0802b) (ReplayFast.packedGroup 2 0x60024000801502810006005800101221c4c0068007000a032c028804b0356003c08c81a100ce21ac07888190732294c3ec8ad11ece287c148829f037200d4097875f041a07040a98afc801f002c0488713000e001400680010356012c0658051185a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h64 h91 h105 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),Z2051,Z2796⟩,⟨⟨(R u1 Z377 1),(R Z3961 u45 45),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1457,(R Z2326 u125 125),Z2910⟩,⟨⟨(R u6 Z651 6),(R Z4036 u20 20),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1701,Z2463,Z3319⟩,⟨⟨Z894,(R Z4129 u60 60),Z894,Z894⟩,Z1879,Z2685,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),(R Z2142 u58 58),Z2815⟩,⟨⟨Z457,Z3977,Z457,Z457⟩,Z1512,Z2359,Z3095⟩,⟨⟨(R u7 Z703 7),(R (R Z4054 u26 26) u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1736,Z2486,Z3372⟩,⟨⟨Z981,Z4145,Z981,Z981⟩,(R u6 Z1923 6),Z2704,Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3921 u45 45),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,(R (R Z2194 u44 44) u59 59),Z2841⟩,⟨⟨(R Z525 u91 91),Z3999,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1543 32),Z2379,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z769,Z4085,Z769,Z769⟩,Z1769,Z2579,Z3417⟩,⟨⟨(R Z1025 u5 5),Z4161,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u7 Z1965 7),Z2755,Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 (R u27 Z1330 27) 28),Z2264,Z2890⟩,⟨⟨Z613,(R (R Z4016 u12 12) u26 26),Z613,Z613⟩,(R u32 (R u28 Z1598 28) 32),Z2420,Z3291⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1836,(R u123 Z2625 123),Z3545⟩,⟨(R Z1056 u69 69),Z2011,Z2777,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1103 70),Z2061,Z2802⟩,⟨⟨Z391,Z3965,Z391,Z391⟩,(R (R Z1477 u89 89) u125 125),Z2340,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z667 70),(R Z4040 u20 20),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1710,Z2467,Z3325⟩,⟨⟨Z911,(R Z4133 u45 45),Z911,Z911⟩,Z1886,Z2689,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),Z2158,Z2820⟩,⟨⟨Z466,(R Z3982 u20 20),Z466,Z466⟩,Z1517,Z2363,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z4058 u26 26),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1744,(R u57 Z2496 57),Z3378⟩,⟨⟨Z993,Z4149,Z993,Z993⟩,(R u70 Z1938 70),(R Z2725 u61 61),Z3718⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1215 u96 96),(R u123 Z2215 123),Z2847⟩,⟨⟨Z568,Z4003,Z568,Z568⟩,Z1550,Z2388,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z789 u96 96),Z4089,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1794,(R (R Z2588 u113 113) u122 122),Z3445⟩,⟨⟨Z1034,(R Z4165 u60 60),Z1034,Z1034⟩,(R u7 Z1976 7),Z2759,Z3780⟩⟩,⟨⟨⟨Z315,(R Z3943 u12 12),Z315,Z315⟩,(R u27 Z1339 27),Z2268,Z2896⟩,⟨⟨Z625,(R Z4022 u12 12),Z625,Z625⟩,(R u1 Z1644 1),Z2430,Z3298⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z4117,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1841,(R Z2643 u113 113),Z3589⟩,⟨(R u6 Z1065 6),Z2022,Z2782,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),(R u57 Z2072 57),Z2806⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3969,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1481,Z2345,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z674 70),(R Z4044 u20 20),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1721,Z2472,Z3333⟩,⟨⟨Z925,(R (R Z4137 u45 45) u60 60),Z925,Z925⟩,(R Z1900 u69 69),Z2693,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3908 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,(R (R Z2167 u105 105) u122 122),Z2829⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,(R Z1529 u96 96),Z2368,Z3199⟩,⟨⟨(R u71 Z727 71),(R Z4062 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1749,(R u57 Z2503 57),Z3385⟩,⟨⟨Z1000,Z4153,Z1000,Z1000⟩,(R u70 Z1946 70),Z2742,Z3746⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3930,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),Z2253,Z2857⟩,⟨⟨(R Z577 u92 92),Z4008,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1576,Z2399,(R u123 Z3244 123)⟩,⟨⟨(R u1 Z795 1),Z4105,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1798,(R Z2593 u122 122),Z3489⟩,⟨Z1041,(R u71 Z1994 71),Z2764,Z3787⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3948 u26 26),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1430,Z2274,Z2902⟩,⟨⟨(R Z631 u69 69),(R Z4026 u12 12),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u1 Z1656 1),Z2437,Z3307⟩,⟨⟨Z876,Z4121,Z876,Z876⟩,Z1847,Z2677,Z3613⟩,⟨(R u6 Z1074 6),Z2033,Z2786,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),Z2117,Z2811⟩,⟨⟨Z450,(R Z3973 u60 60),Z450,Z450⟩,Z1490,(R Z2353 u45 45),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z682,(R Z4049 u26 26),Z682,Z682⟩,Z1727,Z2482,Z3341⟩,⟨⟨(R Z945 u91 91),Z4141,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u6 Z1914 6),Z2697,Z3690⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,(R Z1186 u20 20),Z2181,Z2836⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,Z1534,Z2374,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z735,(R Z4081 u45 45),Z735,Z735⟩,Z1757,(R (R Z2563 u52 52) u58 58),Z3410⟩,⟨⟨Z1004,Z4157,Z1004,Z1004⟩,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125),Z3758⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3934 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2260,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z583,Z4012,Z583,Z583⟩,(R (R Z1585 u91 91) u96 96),Z2410,(R u123 Z3255 123)⟩,⟨⟨(R u1 Z811 1),Z4109,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2616 u52 52) u59 59),Z3517⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),Z2768,Z3803⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1452 u61 61),Z2311,Z2906⟩,⟨⟨(R u6 Z641 6),(R Z4030 u12 12),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u65 Z1679 65),(R Z2459 u64 64),(R Z3315 u96 96)⟩,⟨⟨Z884,Z4125,Z884,Z884⟩,Z1851,Z2681,Z3633⟩,⟨(R u70 Z1089 70),Z2043,Z2791,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1099 70),Z2054,Z2797⟩,⟨⟨(R u1 Z379 1),(R Z3962 u45 45),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1462,(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨⟨(R u6 Z653 6),(R Z4037 u20 20),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1704,Z2464,Z3320⟩,⟨⟨Z896,Z4130,Z896,Z896⟩,Z1880,Z2686,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,Z1513,Z2360,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z706 7),(R Z4055 u26 26),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1741,Z2487,Z3373⟩,⟨⟨Z984,Z4146,Z984,Z984⟩,(R u6 Z1924 6),Z2707,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3922 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1210 u96 96),(R (R Z2195 u44 44) u59 59),Z2844⟩,⟨⟨(R Z526 u91 91),Z4000,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1544 32),Z2381,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,Z1773,Z2580,Z3425⟩,⟨⟨(R Z1027 u5 5),(R Z4162 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u7 Z1967 7),Z2756,Z3775⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 Z1333 27),Z2265,Z2891⟩,⟨⟨Z616,(R Z4018 u12 12),Z616,Z616⟩,(R u32 (R u28 Z1599 28) 32),Z2421,Z3292⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4114 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1837,(R u123 Z2629 123),Z3550⟩,⟨Z1057,Z2016,Z2779,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z2062,Z2803⟩,⟨⟨(R u65 Z396 65),Z3966,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1478 u125 125),Z2341,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z668 70),(R Z4041 u20 20),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1715,Z2469,Z3327⟩,⟨⟨(R u27 Z913 27),(R Z4134 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1889,Z2690,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3904 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),Z2161,Z2821⟩,⟨⟨Z468,(R Z3983 u26 26),Z468,Z468⟩,Z1525,Z2365,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z4059 u26 26),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1745,(R u57 Z2497 57),Z3380⟩,⟨⟨Z996,(R Z4150 u60 60),Z996,Z996⟩,(R u70 Z1940 70),(R Z2726 u61 61),Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2218 u105 105),Z2853⟩,⟨⟨(R Z574 u92 92),Z4004,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u27 Z1552 27),Z2389,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z790 u96 96),Z4102,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1795,(R (R Z2589 u113 113) u122 122),Z3446⟩,⟨⟨Z1035,(R Z4166 u60 60),Z1035,Z1035⟩,(R u7 Z1978 7),Z2760,Z3782⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3944 u12 12),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u27 Z1348 27) u59 59),Z2269,Z2897⟩,⟨⟨(R Z627 u69 69),(R (R Z4023 u12 12) u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u1 Z1647 1),Z2433,Z3301⟩,⟨⟨Z872,Z4118,Z872,Z872⟩,Z1842,Z2674,Z3591⟩,⟨(R u6 Z1067 6),Z2023,Z2783,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R u7 Z1122 7),(R u57 Z2074 57),Z2807⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R u32 Z1483 32),Z2346,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u70 Z676 70),(R (R Z4045 u20 20) u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1722,Z2473,Z3335⟩,⟨⟨Z928,(R Z4138 u45 45),Z928,Z928⟩,(R Z1901 u69 69),Z2694,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨⟨(R u27 Z490 27),Z3992,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1530 u96 96),Z2369,Z3200⟩,⟨⟨(R u71 Z729 71),Z4078,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1751,(R u57 Z2505 57),Z3386⟩,⟨⟨(R Z1001 u92 92),Z4154,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125),Z3754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3931,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1235 57),Z2254,Z2858⟩,⟨⟨(R Z578 u92 92),(R Z4009 u60 60),(R Z578 u92 92),(R Z578 u92 92)⟩,(R (R Z1581 u91 91) u96 96),Z2401,Z3246⟩,⟨⟨(R u1 Z798 1),Z4106,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1799,Z2594,Z3495⟩,⟨Z1043,(R u71 Z1997 71),Z2765,Z3789⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1433,Z2275,Z2903⟩,⟨⟨Z633,(R Z4027 u12 12),Z633,Z633⟩,(R u1 Z1658 1),Z2439,(R Z3312 u96 96)⟩,⟨⟨Z878,Z4122,Z878,Z878⟩,Z1848,Z2678,Z3619⟩,⟨(R u6 Z1076 6),Z2034,Z2787,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R (R Z2138 u44 44) u58 58),Z2812⟩,⟨⟨Z451,(R Z3974 u60 60),Z451,Z451⟩,Z1491,Z2356,(R u123 Z3083 123)⟩,⟨⟨Z686,(R Z4051 u26 26),Z686,Z686⟩,Z1730,Z2483,Z3351⟩,⟨⟨(R Z948 u91 91),Z4142,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u6 Z1915 6),Z2698,Z3696⟩⟩,⟨⟨⟨Z188,Z3918,Z188,Z188⟩,Z1190,Z2185,Z2838⟩,⟨⟨Z504,Z3996,Z504,Z504⟩,(R u32 (R u27 Z1535 27) 32),Z2376,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1760,(R (R Z2565 u52 52) u58 58),Z3412⟩,⟨⟨Z1013,Z4158,Z1013,Z1013⟩,Z1952,(R (R Z2752 u113 113) u125 125),Z3759⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2261,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z586,Z4013,Z586,Z586⟩,(R Z1586 u91 91),Z2411,(R u123 Z3256 123)⟩,⟨⟨Z814,(R Z4110 u60 60),Z814,Z814⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2618 u52 52) u59 59),Z3519⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),Z2770,Z3805⟩⟩,⟨⟨⟨Z368,Z3958,Z368,Z368⟩,(R Z1453 u61 61),Z2317,Z2907⟩,⟨⟨(R u6 Z644 6),(R Z4031 u12 12),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2460 u44 44) u64 64),(R Z3316 u96 96)⟩,⟨⟨Z886,Z4126,Z886,Z886⟩,Z1852,Z2682,Z3635⟩,⟨(R u70 Z1091 70),Z2045,Z2792,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),Z2059,Z2800⟩,⟨⟨(R u1 Z382 1),Z3963,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1468,(R (R Z2328 u105 105) u125 125),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z661 70),(R Z4038 u20 20),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1705,Z2465,Z3321⟩,⟨⟨Z897,Z4131,Z897,Z897⟩,Z1883,Z2687,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z2154,Z2818⟩,⟨⟨Z460,(R Z3979 u12 12),Z460,Z460⟩,Z1514,Z2361,Z3158⟩,⟨⟨(R u71 Z714 71),(R Z4056 u26 26),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1742,(R u57 Z2490 57),Z3375⟩,⟨⟨Z989,Z4147,Z989,Z989⟩,(R u6 Z1925 6),(R Z2721 u61 61),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3923,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1213 u96 96),(R Z2196 u59 59),Z2845⟩,⟨⟨Z562,Z4001,Z562,Z562⟩,(R u27 Z1547 27),Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z778,(R Z4087 u60 60),Z778,Z778⟩,Z1775,Z2583,Z3441⟩,⟨⟨(R Z1028 u5 5),Z4163,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u7 Z1971 7),Z2757,Z3776⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3941,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1334 27),Z2266,Z2892⟩,⟨⟨Z619,(R Z4020 u12 12),Z619,Z619⟩,(R (R u32 Z1611 32) u64 64),Z2422,Z3293⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,Z1838,Z2630,Z3572⟩,⟨(R u6 Z1060 6),Z2017,Z2780,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,Z2063,Z2804⟩,⟨⟨(R u65 Z399 65),Z3967,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1479 u89 89) u125 125),Z2342,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z670 70),(R Z4042 u20 20),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1716,Z2470,Z3328⟩,⟨⟨(R u27 Z916 27),(R Z4135 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1892,Z2691,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3906 u20 20),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨Z469,(R Z3984 u26 26),Z469,Z469⟩,Z1526,Z2366,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),(R (R Z4060 u26 26) u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1746,(R u57 Z2499 57),Z3382⟩,⟨⟨(R Z998 u92 92),Z4151,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u70 Z1941 70),Z2729,Z3721⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1231 27) 57),Z2250,Z2854⟩,⟨⟨Z575,Z4006,Z575,Z575⟩,(R u27 Z1553 27),Z2390,(R u123 Z3242 123)⟩,⟨⟨(R Z791 u96 96),Z4103,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1796,(R (R Z2591 u113 113) u122 122),Z3481⟩,⟨⟨Z1037,Z4167,Z1037,Z1037⟩,(R u71 Z1988 71),Z2761,Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3946 u20 20),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1428,Z2270,Z2899⟩,⟨⟨(R Z628 u69 69),(R Z4024 u12 12),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u1 Z1649 1),Z2434,Z3302⟩,⟨⟨Z873,Z4119,Z873,Z873⟩,Z1843,Z2675,Z3593⟩,⟨(R u6 Z1071 6),Z2025,Z2784,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3880,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u57 Z2078 57),Z2808⟩,⟨⟨Z428,Z3971,Z428,Z428⟩,(R u32 Z1484 32),Z2348,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u70 Z677 70),(R Z4046 u20 20),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1724,Z2475,Z3337⟩,⟨⟨Z931,(R Z4139 u45 45),Z931,Z931⟩,Z1905,Z2695,Z3670⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,(R u32 Z1172 32),(R Z2169 u122 122),Z2834⟩,⟨⟨(R u27 Z493 27),Z3993,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1531 u96 96),Z2371,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1752,Z2541,Z3388⟩,⟨⟨(R Z1002 u92 92),(R Z4155 u60 60),(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125),Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1312,Z2255,Z2859⟩,⟨⟨(R Z579 u92 92),(R Z4010 u60 60),(R Z579 u92 92),(R Z579 u92 92)⟩,(R (R Z1582 u91 91) u96 96),(R Z2404 u45 45),Z3247⟩,⟨⟨(R u1 Z804 1),Z4107,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1800,Z2610,Z3496⟩,⟨Z1045,(R u71 Z1999 71),Z2766,Z3791⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1450 u61 61),Z2304,Z2904⟩,⟨⟨(R u6 Z635 6),(R Z4028 u12 12),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u65 Z1670 65),(R (R Z2456 u44 44) u64 64),(R Z3313 u96 96)⟩,⟨⟨Z880,(R Z4123 u45 45),Z880,Z880⟩,Z1849,Z2679,Z3620⟩,⟨(R u6 Z1077 6),Z2035,Z2788,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3884,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R (R Z2140 u44 44) u58 58),Z2813⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R u32 Z1496 32),Z2357,(R u123 Z3084 123)⟩,⟨⟨(R u7 Z697 7),(R Z4052 u26 26),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1731,Z2484,Z3352⟩,⟨⟨(R Z949 u91 91),Z4143,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u6 Z1918 6),Z2699,Z3707⟩⟩,⟨⟨⟨Z189,Z3919,Z189,Z189⟩,Z1193,(R (R Z2191 u44 44) u59 59),Z2839⟩,⟨⟨Z507,(R Z3997 u45 45),Z507,Z507⟩,(R u32 Z1538 32),Z2377,Z3211⟩,⟨⟨(R u32 Z749 32),Z4083,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1763,(R Z2566 u58 58),Z3413⟩,⟨⟨Z1019,(R Z4159 u60 60),Z1019,Z1019⟩,Z1958,Z2753,Z3760⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1320 u89 89) u122 122),Z2262,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4014,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u32 Z1589 32),Z2412,Z3257⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2619 u52 52) u59 59),Z3521⟩,⟨(R Z1054 u69 69),(R u71 Z2004 71),Z2771,Z3806⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1454 u61 61),(R (R Z2323 u105 105) u125 125),Z2908⟩,⟨⟨(R u6 Z647 6),(R (R Z4032 u20 20) u26 26),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1693,(R (R Z2461 u44 44) u64 64),Z3317⟩,⟨⟨Z889,Z4127,Z889,Z889⟩,Z1864,Z2683,Z3641⟩,⟨(R u70 Z1093 70),Z2048,Z2793,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1102 70),Z2060,Z2801⟩,⟨⟨(R u1 Z386 1),Z3964,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1476 u89 89) u125 125),Z2329,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z664 70),(R (R Z4039 u20 20) u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1707,Z2466,Z3324⟩,⟨⟨Z898,(R Z4132 u45 45),Z898,Z898⟩,Z1884,Z2688,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),Z2156,Z2819⟩,⟨⟨Z463,(R Z3980 u12 12),Z463,Z463⟩,Z1516,Z2362,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4057 u26 26),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1743,(R u57 Z2493 57),Z3376⟩,⟨⟨Z990,Z4148,Z990,Z990⟩,(R u70 Z1935 70),(R Z2722 u61 61),Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3924,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1214 u96 96),(R u123 Z2202 123),Z2846⟩,⟨⟨Z566,Z4002,Z566,Z566⟩,Z1549,Z2387,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4088,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1778,Z2586,Z3443⟩,⟨⟨Z1032,Z4164,Z1032,Z1032⟩,(R u7 Z1974 7),Z2758,Z3778⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3942,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u27 Z1336 27),Z2267,Z2893⟩,⟨⟨Z622,(R Z4021 u12 12),Z622,Z622⟩,Z1640,Z2424,Z3296⟩,⟨⟨Z852,Z4116,Z852,Z852⟩,Z1839,Z2639,Z3575⟩,⟨(R u6 Z1063 6),Z2019,Z2781,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R u57 Z2067 57),Z2805⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1480 u89 89) u125 125),Z2343,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z673 70),(R Z4043 u20 20),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1720,Z2471,Z3331⟩,⟨⟨(R Z921 u20 20),(R Z4136 u45 45),(R Z921 u20 20),(R Z921 u20 20)⟩,Z1895,Z2692,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3907 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,(R Z1528 u96 96),Z2367,Z3198⟩,⟨⟨(R u71 Z726 71),(R Z4061 u26 26),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1748,(R u57 Z2502 57),Z3384⟩,⟨⟨(R Z999 u92 92),Z4152,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u70 Z1944 70),Z2736,Z3722⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3928,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 (R u27 Z1232 27) 57),Z2252,Z2855⟩,⟨⟨(R Z576 u92 92),Z4007,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1575,Z2392,(R u123 Z3243 123)⟩,⟨⟨Z792,(R Z4104 u45 45),Z792,Z792⟩,Z1797,(R (R Z2592 u113 113) u122 122),Z3488⟩,⟨Z1039,(R u71 Z1993 71),Z2762,Z3786⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3947 u26 26),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1429,Z2273,Z2900⟩,⟨⟨(R Z630 u69 69),(R Z4025 u12 12),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u1 Z1653 1),Z2435,Z3304⟩,⟨⟨Z875,(R Z4120 u60 60),Z875,Z875⟩,Z1846,Z2676,Z3596⟩,⟨(R u6 Z1073 6),Z2028,Z2785,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R u57 Z2080 57),Z2810⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3972,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,(R u32 Z1485 32),(R Z2351 u45 45),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u70 Z679 70),(R Z4047 u20 20),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1725,Z2481,Z3339⟩,⟨⟨Z937,Z4140,Z937,Z937⟩,(R u6 Z1912 6),Z2696,Z3689⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3916,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u32 Z1178 32),Z2170,Z2835⟩,⟨⟨(R Z496 u12 12),Z3994,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1533 u96 96),Z2372,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1754,(R (R Z2562 u52 52) u58 58),Z3390⟩,⟨⟨(R Z1003 u92 92),Z4156,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u70 Z1950 70),(R Z2750 u125 125),Z3757⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3933 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2256,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z580,Z4011,Z580,Z580⟩,(R (R Z1583 u91 91) u96 96),Z2409,(R u123 Z3254 123)⟩,⟨⟨(R u1 Z809 1),Z4108,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2615 u52 52) u59 59),Z3501⟩,⟨Z1048,(R u71 Z2000 71),Z2767,Z3801⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1451 u61 61),Z2306,Z2905⟩,⟨⟨(R u6 Z638 6),(R (R Z4029 u12 12) u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1673 65),(R (R Z2458 u44 44) u64 64),(R Z3314 u96 96)⟩,⟨⟨Z882,Z4124,Z882,Z882⟩,Z1850,Z2680,Z3632⟩,⟨(R u70 Z1086 70),Z2042,Z2790,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R u32 Z1497 32),Z2358,(R u123 Z3086 123)⟩,⟨⟨(R u7 Z701 7),(R Z4053 u26 26),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1733,Z2485,Z3353⟩,⟨⟨(R Z950 u91 91),(R Z4144 u60 60),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u6 Z1920 6),Z2700,Z3708⟩⟩,⟨⟨⟨Z190,Z3920,Z190,Z190⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z2840⟩,⟨⟨(R Z524 u91 91),(R Z3998 u45 45),(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 (R u27 Z1541 27) 32),Z2378,Z3231⟩,⟨⟨(R u32 Z755 32),Z4084,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1768,(R (R Z2567 u52 52) u58 58),Z3415⟩,⟨⟨Z1022,Z4160,Z1022,Z1022⟩,(R u7 Z1962 7),Z2754,Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1321 u92 92) u122 122),Z2263,Z2886⟩,⟨⟨Z610,(R (R Z4015 u12 12) u20 20),Z610,Z610⟩,(R u32 Z1590 32),Z2419,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4112,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1828,(R Z2620 u59 59),Z3524⟩,⟨(R Z1055 u69 69),Z2005,Z2776,Z3809⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1456,(R (R Z2325 u105 105) u125 125),Z2909⟩,⟨⟨(R u6 Z650 6),(R Z4034 u20 20),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1696,Z2462,Z3318⟩,⟨⟨Z892,Z4128,Z892,Z892⟩,(R (R Z1874 u5 5) u45 45),Z2684,Z3644⟩,⟨(R u70 Z1095 70),Z2049,Z2794,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
