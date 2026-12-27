import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 105564391079976) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 954862087250813074) (lf 3326211) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 123710025212121)) (node (node (lf 6241394717) (lf 3391797) (lf 6241394717) (lf 6241394717)) (lf 846777897163571348) (lf 6376005711) (lf 61029808365639)) (node (node (lf 6644080675) (lf 3490145) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 6376022039) (lf 1135037413527748780))) (node (node (node (lf 1417373) (lf 1153060608667254972) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 123709890928797)) (node (node (lf 1253401) (lf 3293453) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 15637979273) (lf 9445746397716005191840)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 16040714439) (lf 131407143297191)) (node (node (lf 29139809902627) (lf 3457387) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 15101272217) (lf 811059))) (node (node (node (lf 3422740499) (lf 140204578824415) (lf 3422740499) (lf 3422740499)) (node (lf 95669055742114) (lf 119859653066816) (lf 95669055742114) (lf 95669055742114)) (lf 13624713411) (lf 6510338127)) (node (node (lf 6789122479188201341064) (lf 3424537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 434227) (lf 113813212455107) (lf 15369789603)) (node (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (lf 94902964506261946789871642) (lf 679955) (lf 16712016103)) (node (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 4362592303) (lf 122610379350227) (lf 17114783975))) (node (node (node (lf 29139004497941) (lf 141304358772929) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 123159932829786) (lf 11879686315) (lf 11879686315)) (lf 14295802051) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 3309861) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834789) (lf 7315497029) (lf 128108474425541)) (node (node (lf 123705863954589) (lf 3408215) (lf 123705863954589) (lf 123705863954589)) (lf 9224218816401005428890) (lf 1531270608053633044) (lf 1630362445313294378)) (node (node (lf 6912598055) (lf 3539327) (lf 6912598055) (lf 6912598055)) (lf 140200686117023) (lf 9224362949183415074970) (lf 1153058410315186392)))) (node (node (node (node (lf 1335443) (lf 141304224768237) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389105) (lf 105181121531399715726917660)) (node (node (lf 1677910035) (lf 3482023) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 14027382981) (lf 123710025179345)) (node (node (lf 10805813403) (lf 3522869) (lf 10805813403) (lf 10805813403)) (lf 4228276247) (lf 7449731147) (lf 13208364209916567371814)) (node (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 1540282755110715414) (lf 7449927727))) (node (node (node (lf 647199) (lf 210015244632126) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 1261025489527685128) (lf 3244303) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35737416605737) (lf 1044949476048404616) (lf 1859683)) (node (node (lf 2080595991) (lf 3440961) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 184723389923404) (lf 8781695141208057757862)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 1794139) (lf 2023651))) (node (node (node (lf 12013707411) (lf 140203773386943) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 1572928) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 69825498701855)) (node (node (lf 7969822190145161576584) (lf 3195163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 483379) (lf 113263389532354) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 14295916739) (lf 136904835899561)) (node (node (lf 1026915284316102818) (lf 3391869) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823350956063) (lf 121510733439179) (lf 25233924200))) (node (node (node (lf 10182981046451145187346) (lf 141303956119745) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686309) (lf 136354072559706) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 1144037465621479630)) (node (node (lf 120409073868947) (lf 3408169) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136125460) (lf 14832738507) (lf 130307766132901)) (node (node (lf 106113677893785) (lf 3359067) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 121510330785989) (lf 7315693645)) (node (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689390) (lf 53332555817037) (lf 1153058409375531192)))) (node (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 204823) (lf 3178761) (lf 204823) (lf 204823)) (node (lf 12819243183) (lf 2080894) (lf 12819243183) (lf 12819243183)) (lf 14564335815) (lf 141302345490593)) (node (node (lf 10805813397) (lf 3473719) (lf 10805813397) (lf 10805813397)) (lf 170427658059798) (lf 14027448523) (lf 128108608643239)) (node (node (lf 15235063971) (lf 3359079) (lf 15235063971) (lf 15235063971)) (lf 139101174472891) (lf 1540282755110715414) (lf 69826438291503))) (node (node (node (lf 1695903) (lf 141304358985967) (lf 1695903) (lf 1695903)) (node (lf 3020251171) (lf 123157785346106) (lf 3020251171) (lf 3020251171)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 119307817394327) (lf 3490067) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 1663051) (lf 6778806307)) (node (node (lf 6375596055) (lf 3178821) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 123159329751244) (lf 1908841)) (node (node (lf 10773348923201055662114) (lf 3539315) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401632412) (lf 51133398278219) (lf 2056403))) (node (node (node (lf 14161207443) (lf 9445881521099197104318) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 8338874188302428700867) (lf 69825364451407)) (node (node (lf 50031738740763) (lf 3211553) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 5436448843) (lf 55531981545509)) (node (node (lf 53330676293663) (lf 3342673) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648923) (lf 981901281160872082) (lf 7449976931)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 122610245066907) (lf 141303956300009))) (node (node (node (lf 117108525670547) (lf 1157564758855778496) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 981886983818403986) (lf 3195179) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973740181) (lf 15906513101) (lf 1062977070778040484)) (node (node (lf 864779649745649816) (lf 3277149) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 119311307415701) (lf 68726792429645)) (node (node (lf 126455515512999) (lf 125354526933016) (lf 126455515512999) (lf 126455515512999)) (lf 1581121) (lf 68725718605909) (lf 17114816731)))) (node (node (node (node (lf 11275534473) (lf 1153060609606910140) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3178765) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 14564335813) (lf 141302345474209)) (node (node (lf 14832345237) (lf 3391803) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 13893198023) (lf 135805324288167)) (node (node (lf 12013887651) (lf 3506535) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 16711885013) (lf 139654017630382))) (node (node (node (lf 1543675923) (lf 141304358953151) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 6510338139)) (node (node (lf 119307817394325) (lf 3227925) (lf 119307817394325) (lf 119307817394325)) (lf 105564995961004) (lf 5302214723) (lf 811075)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 5704933443) (lf 66527500738601)) (node (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (lf 4362592315) (lf 12765570287955625000986) (lf 1728691))) (node (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 1736788) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 105785658228184424664121374)) (node (node (lf 10404369013426501156891) (lf 3457315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550824099) (lf 5436448837) (lf 13134550210374361710628)) (node (node (lf 53330676293657) (lf 3473749) (lf 53330676293657) (lf 53330676293657)) (lf 7010609527555859234970) (lf 46734814781461) (lf 7449894955)) (node (node (lf 3154452519) (lf 3408255) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 9224371956933029675210) (lf 141303956185305))) (node (node (node (lf 117110136316053) (lf 3195139) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 139653010145376) (lf 3288719403) (lf 3288719403)) (lf 6912794691) (lf 1585320401457348640)) (node (node (lf 4093878299) (lf 3178801) (lf 4093878299) (lf 4093878299)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 990910679573217428) (lf 138554371768524)) (node (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (lf 1441187619047702576) (lf 53332555767885) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 10920940888539839889416) (lf 116559507521576) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691421873) (lf 68725718556749)) (node (node (lf 954862087519248530) (lf 3350935) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 15503843527) (lf 123710025212113)) (node (node (lf 4093878293) (lf 3424565) (lf 4093878293) (lf 4093878293)) (lf 828761849185206420) (lf 7449747535) (lf 61029808365607)) (node (node (lf 2886000675) (lf 3514795) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 5570617367) (lf 1957999))) (node (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 1474612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 18143619768341) (lf 3326221) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 15638143185) (lf 9445746397716005126304)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 16040845519) (lf 135805189808295)) (node (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 136904298930329) (lf 679987))) (node (node (node (lf 82814444134824463330082835) (lf 140204578824383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102266259734699) (lf 123158187999296) (lf 102266259734699) (lf 102266259734699)) (lf 14161584323) (lf 8523620447)) (node (node (lf 7969714099905612644488) (lf 3490073) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 120410416455883) (lf 15504007363)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 6107586627) (lf 136904835915945)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 122610379350219) (lf 139654621749478))) (node (node (node (lf 46732801155093) (lf 141304224751841) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (lf 15369543875) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3162407) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834773) (lf 7315628109) (lf 130307497681061)) (node (node (lf 106113677910169) (lf 3424599) (lf 106113677910169) (lf 106113677910169)) (lf 9224227823600260169882) (lf 12544200348022960848916) (lf 1630363544824922154)) (node (node (lf 10847144907794660253730) (lf 92369177608216) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551866543) (lf 9224371956382669815962) (lf 1153058410315186360)))) (node (node (node (node (lf 1597587) (lf 139105067180253) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389089) (lf 123709890978005)) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (node (lf 91277957943850287122169894) (lf 139653412798566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14564253893) (lf 123710025179297)) (node (node (lf 10537361557) (lf 3359031) (lf 10537361557) (lf 10537361557)) (lf 3422871575) (lf 6375989319) (lf 13208337187768711561254)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 188022797254678) (lf 8523735119))) (node (node (node (lf 647215) (lf 210015244501054) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 105565599039546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 1261025489527668744) (lf 3260687) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1369121227842879528) (lf 1044953874094915720) (lf 6913040483)) (node (node (lf 4228112411) (lf 3522881) (lf 4228112411) (lf 4228112411)) (lf 864792845361676440) (lf 14027448525) (lf 9076843046387410583718)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 52233044189267) (lf 2023635))) (node (node (node (lf 14161191059) (lf 9445881521099734106334) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 136352327729216) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 6376087631)) (node (node (lf 7969822190145161560200) (lf 3244315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 417827) (lf 119860593524939) (lf 57731139264549)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (lf 11584834533905444192282) (lf 14295916691) (lf 15638241449)) (node (node (lf 1026919682362613922) (lf 3416479) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 4228341807) (lf 121510733439131) (lf 3080313))) (node (node (node (lf 99516071190675) (lf 1157564759124410592) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 138553095848026) (lf 12685025453) (lf 12685025453)) (lf 14295867589) (lf 1008928926708908190)) (node (node (lf 837756402579759250) (lf 3457321) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387137825643986964) (lf 15906480331) (lf 128108474179749)) (node (node (lf 123705863938201) (lf 3391835) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 121510330785941) (lf 7315693613)) (node (node (lf 127005338427555) (lf 116558433779736) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287689374) (lf 68725987057755) (lf 17114833147)))) (node (node (node (node (lf 17716936713) (lf 141304224522429) (lf 17716936713) (lf 17716936713)) (node (lf 101716168335497) (lf 139649252048936) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 121510733455565)) (node (node (lf 2080563219) (lf 3211529) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 14027382921) (lf 141302345474265)) (node (node (lf 12684894365) (lf 3506487) (lf 12684894365) (lf 12684894365)) (lf 170428463366166) (lf 14027448519) (lf 135805726957799)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 15101272277) (lf 140203773452495))) (node (node (node (lf 1695919) (lf 141304358985919) (lf 1695919) (lf 1695919)) (node (lf 3959791659) (lf 125356808634426) (lf 3959791659) (lf 3959791659)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 101715094462601) (lf 3522835) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783081) (lf 50033081294923) (lf 843875)) (node (node (lf 6375858207) (lf 3195205) (lf 6375858207) (lf 6375858207)) (lf 1116998273120665752) (lf 1728595) (lf 66527500755045)) (node (node (lf 95119098552483) (lf 3252619) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 51133398278171) (lf 2056371))) (node (node (node (lf 12013756563) (lf 9445881518900173848766) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 69825364451359)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (lf 12550840499) (lf 5167996997) (lf 57731139018789)) (node (node (lf 35736342732825) (lf 3375445) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 1744981) (lf 7449976875)) (node (node (lf 25841275035683) (lf 3539325) (lf 25841275035683) (lf 25841275035683)) (lf 69823216705567) (lf 138003676356811) (lf 141303956299993))) (node (node (node (lf 117110136283283) (lf 1157563659344150720) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 1835104) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 1843297)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (lf 103915996995733) (lf 14832738501) (lf 1044961022799544484)) (node (node (lf 1008894837821505688) (lf 3342685) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860077) (lf 121510330671253) (lf 68726792429613)) (node (node (lf 126455515504802) (lf 126454038577176) (lf 126455515504802) (lf 126455515504802)) (lf 35738356260913) (lf 51133398294557) (lf 17114816699)))) (node (node (node (node (lf 630813) (lf 1153060609606779068) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 119858847760436) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728433) (lf 139103053766813)) (node (node (lf 10201784466) (lf 3195149) (lf 10201784466) (lf 10201784466)) (lf 12819226791) (lf 15638077637) (lf 141302345375905)) (node (node (lf 14832607389) (lf 3440955) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 14966972619) (lf 128108608413863)) (node (node (lf 15235113123) (lf 3359083) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 14564368537) (lf 131407076245678))) (node (node (node (lf 1812111379) (lf 141304358887647) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (lf 105564995961000) (lf 6107553867) (lf 811043)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 5704933395) (lf 136904835916005)) (node (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 12765570287955624935450) (lf 1126035161941164210))) (node (node (node (lf 29138736029715) (lf 141304359002305) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 136353669906516) (lf 7315234853) (lf 7315234853)) (lf 1459212463857246274) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3522851) (lf 120407194837147) (lf 120407194837147)) (lf 12550824083) (lf 6241787981) (lf 13134568224772871192612)) (node (node (lf 10625612834976808796184) (lf 3490133) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9224227824150620029098) (lf 51132995510293) (lf 1630363545496207434)) (node (node (lf 56628003282983) (lf 3441023) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 8191345281055680184474) (lf 141303956185273))) (node (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 6912860231) (lf 12986944728738600452128)) (node (node (lf 6241361947) (lf 3260721) (lf 6241361947) (lf 6241361947)) (lf 101716973625493) (lf 1695823) (lf 61029942616135)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 972894631594852500) (lf 138554371768492)) (node (node (lf 57727112241161) (lf 139648178307096) (lf 57727112241161) (lf 57727112241161)) (lf 1441187619047702560) (lf 68725987057749) (lf 68726792364093))))) (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 10920940892388331929608) (lf 119858042454056) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115691421857) (lf 68725718556701)) (node (node (lf 954862087519273109) (lf 3416479) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 1884262) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 6241361941) (lf 3473717) (lf 6241361941) (lf 6241361941)) (lf 846776247694688404) (lf 5302214727) (lf 56631493189671)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 6375923735) (lf 8523735143))) (node (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 1261025489527685140) (lf 3162383) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 26941189365801) (lf 1044953874766020804) (lf 9445746397715736690848)) (node (node (lf 4228128799) (lf 3375425) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 8781650092566125297862) (lf 9076870068535266394310)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 16711884953) (lf 203416228479026))) (node (node (node (lf 10134659219) (lf 140204310388959) (lf 10134659219) (lf 10134659219)) (node (lf 102266125508770) (lf 125357211287616) (lf 102266125508770) (lf 102266125508770)) (lf 15235326147) (lf 6510338079)) (node (node (lf 7969822190145161576596) (lf 3522841) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187619) (lf 120410282221763) (lf 15504007331)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 6107586579) (lf 15638257833)) (node (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 8523358271) (lf 138003676373211) (lf 2039929))) (node (node (node (lf 46732801187861) (lf 141304224751809) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 126458467762266) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3211559) (lf 120407194820755) (lf 120407194820755)) (lf 29140480991253) (lf 14027432139) (lf 125909316706469)) (node (node (lf 123705863954585) (lf 3490135) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 1531274456545656852) (lf 1941613)) (node (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 1810525) (lf 1153058410315055288)))) (node (node (node (node (lf 1597603) (lf 139105067180221) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 1376296) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 2031736) (lf 11879702699) (lf 11879702699)) (lf 15637995717) (lf 141302345490641)) (node (node (lf 12684861595) (lf 3408183) (lf 12684861595) (lf 12684861595)) (lf 170428463464486) (lf 7449731143) (lf 13208364209916567142438)) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 188021991850006) (lf 8523735087))) (node (node (node (lf 148439304618014) (lf 1720444884026638398) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (lf 1369129474381430828) (lf 1044953874766020744) (lf 827491)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764072) (lf 15101206735) (lf 9076870068535266164902)) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 52233044189259) (lf 2023603))) (node (node (node (lf 10403111059) (lf 9445881521099734106302) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 138551351017536) (lf 3020251173) (lf 3020251173)) (lf 14161633475) (lf 8523604059)) (node (node (lf 1269787) (lf 3277083) (lf 1269787) (lf 1269787)) (lf 417811) (lf 119860593516738) (lf 59930162520133)) (node (node (lf 35736342749209) (lf 3244369) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559979) (lf 14698569923) (lf 16712016041)) (node (node (lf 1026919682631049378) (lf 3441021) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 4228341791) (lf 121510733373595) (lf 25233924200))) (node (node (node (lf 117108257235091) (lf 1157564759124410560) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 139652607492186) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 1144037465621479582)) (node (node (lf 981871590655615122) (lf 3522857) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464594523139899412) (lf 14027432133) (lf 130307497435301)) (node (node (lf 123708011454621) (lf 3440987) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 121510599237829) (lf 8389501005)) (node (node (lf 95668787273890) (lf 119856968712216) (lf 95668787273890) (lf 95668787273890)) (lf 1144019871287591070) (lf 53332555816989) (lf 16980599003)))) (node (node (node (node (lf 17717067785) (lf 139104127525053) (lf 17717067785) (lf 17717067785)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 188435) (lf 3227913) (lf 188435) (lf 188435)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 15638143175) (lf 123709890961569)) (node (node (lf 14832378013) (lf 3522871) (lf 14832378013) (lf 14832378013)) (lf 1396149972701069334) (lf 14966989007) (lf 131407277777095)) (node (node (lf 12013854883) (lf 3424615) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 136904298930389) (lf 140203773452463))) (node (node (node (lf 13825851550) (lf 141304358953199) (lf 13825851550) (lf 13825851550)) (node (lf 3154468899) (lf 126456320278586) (lf 3154468899) (lf 3154468899)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 88520954912905) (lf 3178773) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766697) (lf 50032947060803) (lf 6913024067)) (node (node (lf 10805829787) (lf 3227973) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 696403) (lf 57731273498665)) (node (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 52232909905947) (lf 1859795))) (node (node (node (lf 14161240211) (lf 9408965512754617893054) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 10404224882845128286226) (lf 3326241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148170915) (lf 6241755211) (lf 13134568226422340206660)) (node (node (lf 53328528777241) (lf 3391829) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 51132995625029) (lf 7315677227)) (node (node (lf 2751782947) (lf 3359103) (lf 2751782947) (lf 2751782947)) (lf 8523341871) (lf 122610245001371) (lf 141303956299961))) (node (node (node (lf 99516339658901) (lf 3162371) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3457325) (lf 2214830107) (lf 2214830107)) (lf 99517816152213) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 1008911880453079196) (lf 3162463) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860061) (lf 990910679573217476) (lf 139104127590605)) (node (node (lf 1384489) (lf 1245208) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 68725718605901) (lf 16846119099)))) (node (node (node (node (lf 630829) (lf 9445872513899808129212) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 123709890928845)) (node (node (lf 10604445847) (lf 3244301) (lf 10604445847) (lf 10604445847)) (lf 16040452263) (lf 15638143173) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 3522875) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 16040714443) (lf 131407143526599)) (node (node (lf 8338730055520019054755) (lf 3391851) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 136903762026649) (lf 139654017433774))) (node (node (node (lf 3422724115) (lf 141304358887615) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 97322144410151951708749891) (lf 69825498701915)) (node (node (lf 119309428007061) (lf 3326229) (lf 119309428007061) (lf 119309428007061)) (lf 105564995944616) (lf 6107521091) (lf 15504023779)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 745555) (lf 15638257893)) (node (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 12765561280206010400794) (lf 17114800375))) (node (node (node (lf 46730922074131) (lf 141304358969569) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 1459221259950268482) (lf 140202833862875)) (node (node (lf 102814874558611) (lf 3178789) (lf 102814874558611) (lf 102814874558611)) (lf 837768498751226002) (lf 7315529805) (lf 13134568226422339960868)) (node (node (lf 10625756950164884652056) (lf 3539285) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9224227824150620029082) (lf 1531274456545771588) (lf 1630363545496207402)) (node (node (lf 6912548903) (lf 3473791) (lf 6912548903) (lf 6912548903)) (lf 140200686117051) (lf 9224371956933029675162) (lf 141303956054201))) (node (node (node (lf 810733705035423890) (lf 3227907) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 1867876) (lf 4228259887) (lf 4228259887)) (lf 1468229558850871362) (lf 1585320401457250336)) (node (node (lf 2214830101) (lf 3309873) (lf 2214830101) (lf 2214830101)) (lf 103915996881045) (lf 5436465227) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 990909030104334484) (lf 130307430383788)) (node (node (lf 57727649128485) (lf 98967321215016) (lf 57727649128485) (lf 57727649128485)) (lf 1441187619047604256) (lf 53332555767837) (lf 208915598770268))))) (node (node (node (node (node (lf 141841429446674) (lf 1711436585126035516) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920940892388331913224) (lf 123156577386536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 141300197744829) (lf 105180088500219139439820828)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (lf 126457663250626) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3506485) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 6375989323) (lf 13208364209916567371846)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (lf 95509714830349899919622172) (lf 188022797254726) (lf 7449927759))) (node (node (node (lf 13691617436) (lf 210015244632158) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 1261021641035644936) (lf 3211535) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35737416622121) (lf 972891882010476680) (lf 9445746396616225063072)) (node (node (lf 6375612447) (lf 3408193) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 1712209) (lf 9076870068535266394278)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 1117015867454554264) (lf 2056439))) (node (node (node (lf 10403094675) (lf 140204310257855) (lf 10403094675) (lf 10403094675)) (node (lf 102266259726498) (lf 126456722931776) (lf 102266259726498) (lf 102266259726498)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 7969822186296669536392) (lf 3162395) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187603) (lf 120410416439491) (lf 1035953273856082082)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (lf 11584834534455803985946) (lf 14698586323) (lf 16712016101)) (node (node (lf 810742502202319010) (lf 3375485) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823350956079) (lf 122610379350171) (lf 25233924200))) (node (node (node (lf 10182836931263069331474) (lf 141304224555201) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218155) (lf 1785946) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136125476) (lf 13758980293) (lf 130307766132933)) (node (node (lf 123708011454623) (lf 3539287) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 119311307530389) (lf 8389501029)) (node (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299262110) (lf 53332555817045) (lf 1121531562716496056)))) (node (node (node (node (lf 13020446866) (lf 141304224653533) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 13356277897) (lf 123710025113761)) (node (node (lf 14832345243) (lf 3424567) (lf 14832345243) (lf 14832345243)) (lf 170428463464470) (lf 7449862223) (lf 13208364209366475784230)) (node (node (lf 12013838499) (lf 3539301) (lf 12013838499) (lf 12013838499)) (lf 106115557187741) (lf 188022797156374) (lf 69826438291535))) (node (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (lf 97318524526761) (lf 1044953874766004360) (lf 6778806339)) (node (node (lf 4228112407) (lf 3457347) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764056) (lf 15101206733) (lf 9076870067985174806694)) (node (node (lf 10773132750418941878306) (lf 3506547) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401697948) (lf 52233044189211) (lf 2056419))) (node (node (node (lf 12013723795) (lf 9445881521099733975230) (lf 12013723795) (lf 12013723795)) (node (lf 4094009387) (lf 139650862661696) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 6376087583)) (node (node (lf 50031738724379) (lf 3178785) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 1679437) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 3260753) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 14698569875) (lf 1117020816129425576)) (node (node (lf 1026919682631073957) (lf 3473789) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8523341883) (lf 122610245066955) (lf 25233924200))) (node (node (node (lf 99516339626131) (lf 1157564759124213952) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 15369674949) (lf 1144037465621381278)) (node (node (lf 981886983952629915) (lf 3162411) (lf 981886983952629915) (lf 981886983952629915)) (lf 1387141674136010772) (lf 14832771277) (lf 1062977070778040516)) (node (node (lf 123708011454617) (lf 3490139) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 121510599237781) (lf 8389500973)) (node (node (lf 126455112851618) (lf 123155503644696) (lf 126455112851618) (lf 126455112851618)) (lf 1144019321196232862) (lf 51133398294605) (lf 16980598971)))) (node (node (node (node (lf 11342651529) (lf 1153060609606910172) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 105565196386356) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728441) (lf 121510733455517)) (node (node (lf 253975) (lf 3293449) (lf 253975) (lf 253975)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 15637995657) (lf 141302345474257)) (node (node (lf 12684861589) (lf 3359035) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 16040730831) (lf 131407277777063)) (node (node (lf 15235080355) (lf 3457383) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 123709622493337) (lf 139654017630414))) (node (node (node (lf 1204243) (lf 141304358953183) (lf 1204243) (lf 1204243)) (node (lf 3959775267) (lf 1523770) (lf 3959775267) (lf 3959775267)) (lf 5033746499) (lf 1826911)) (node (node (lf 101715631349909) (lf 3195157) (lf 101715631349909) (lf 101715631349909)) (lf 97318457409704) (lf 6107537483) (lf 6913024035)) (node (node (lf 10805829783) (lf 3293509) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 6107603027) (lf 66527500754985)) (node (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 12765570287955625001034) (lf 1859763))) (node (node (node (lf 7748434236364146507923) (lf 141304359002361) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 126458065109076) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 8523603999)) (node (node (lf 10404368998033204142098) (lf 3391779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170899) (lf 7315497035) (lf 13134568226422340206628)) (node (node (lf 53330676293661) (lf 3424597) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 51132995624981) (lf 7449894987)) (node (node (lf 56627600613411) (lf 3383707) (lf 56627600613411) (lf 56627600613411)) (lf 8523341855) (lf 120410684874907) (lf 136905775456441))) (node (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (lf 5302181955) (lf 1585320401457348688)) (node (node (lf 1946378261) (lf 3440943) (lf 1946378261) (lf 1946378261)) (lf 103916265447589) (lf 15906611405) (lf 1062977070777794724)) (node (node (lf 1008911880453062808) (lf 3318163) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738221977645) (lf 8117540287063797563540) (lf 139104127590573)) (node (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 35738221944865) (lf 68725718605853) (lf 1144052860663316666)))) (node (node (node (node (lf 147339658756124) (lf 1139548160517701820) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 141300197695649) (lf 139103322218709)) (node (node (lf 10604437650) (lf 3260685) (lf 10604437650) (lf 10604437650)) (lf 16040583343) (lf 14564237449) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 14966972615) (lf 135805726941351)) (node (node (lf 1351717) (lf 3441003) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 16711950553) (lf 811091))) (node (node (node (lf 1812127763) (lf 141304358756543) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 116561118134336) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 101715631349897) (lf 3375385) (lf 101715631349897) (lf 101715631349897)) (lf 1466419) (lf 12175256455500821782594) (lf 15369789635)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (lf 32439015923739) (lf 680003) (lf 128108608659625)) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 12765570287405265141786) (lf 16712130791))) (node (node (node (lf 46732801122323) (lf 141304358969537) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 139652204838996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3227941) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 6241755205) (lf 130307766132963)) (node (node (lf 10625756967207516225564) (lf 3359063) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9224227824150619963546) (lf 1531274456545771540) (lf 1630363545496010794)) (node (node (lf 6912532515) (lf 3506559) (lf 6912532515) (lf 6912532515)) (lf 140200686117039) (lf 9224371956933029609626) (lf 136904835801273))) (node (node (node (lf 954848893111279762) (lf 3260675) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 1585320401323032608)) (node (node (lf 4093911069) (lf 3375413) (lf 4093911069) (lf 4093911069)) (lf 846777897163571364) (lf 5436465223) (lf 57731273252903)) (node (node (lf 3422855203) (lf 3440993) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 990910679573102740) (lf 138554371571884)) (node (node (lf 10920688686960707141640) (lf 102265856147496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187618913386528) (lf 68725987057741) (lf 208915598770236))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x329e59e86d692571b1c3dd488d911a24aa652c7850e0d328e29a85fb0abe2f4c4024ca18772327e1648ade993b1fcc4264c9b954a320a64cc2c118dd325e3218826954b2a944c44c958e661f1a649c7850e11324639c87c6991f0c340fb83f8991b14fc43a4c8b8ece2012644c3651905321e2fd87fc990b1ab43b484590da922fe48589d7117d320e3b387fe99030b243d24c7f90ae205a63ec475095131ee1e28c79861a2edc4874879938a21e263bc15907fd2b16562802c98eb11d42c64c7381221632638c25904a60ffa637c091062131b61e1809718d70b041874b9580c62e52634c1dd0e11319e161836705cd31963c28c129133226400f4c638c6e1a8a630c37b1002317e5c287ca98bb2a9c4dc4c5b8a6a21de031855e90eb21dc43a4c598ece1ff262bc7c700c626fc5ac855e98ab0dec4004c5380c60ba2119c233046e16e42db80cf01a6314625e84b71581250e4e18942875f11042738472875b0ebc01083ac989f151c2ee4c4d911e27545594b5d874a2d72625c4f109da1bba624c1eb0e55311e62386230eea205a623cb8d102e20643128b5c988b212c42783e116151e0627b80270c4a1e02621c4f308e530fe61d87750eee30fa620c6bd0de530fe5668027187b0e9440d4c3b902e20641d18acd8c362b3261cc32302de032261bc3a1060130d6241872497db1ed42bd490997da24225a4c3c516912216442897d0cf130ce4db87c89863276c617cbaf0f8d30b63b286ee9857005c0644c298d52309e0e8872e984b18e433c4c2388ea1cba610c61f183f11bc2bf4c1d83a20c3260dc3cf179130665a789b6982f256c3e4888b137d3056137802698270f144144c118d5207443934c0f86421f92606c3210fc5302e447895f0b0d30265a089c6980f1d1c3f34c05911e27545e44c038c8630061e2882a97ff2f245fecb270b0d2fee4dd896297f316943f44bf795b6161a5fac9d712bd2fce137830297e30b045b24bef86d60d12281c5010a052fb63e7888d138125d64e18974915f0b4c1c582fe910700b444188ae97d70dc41a24be98a7a18e42dc4be781d2178a5f2c955139625f25f1c0e906c52f861d0881a91db22344764b4996921f225efc78f104d2f765a0898497b71d343f34bd997aa20025ebc46f0ddd2f56552890297a72a944ab4bd18d561c1a5e7c6ab0e152f3635987089797229c3c6802c9793190c4154bc78f26212a5e2cb4112f52f0e14d8034910f221c4bf4acf959e27525e0c901124d2efe323867d0a07140c4134bbd923e0e1a5ddc31b0fc924064e58900930f272c4c34bb99306230a5dbcb2510512ed63c2870e976711ac2ba4bb1921624964eb8924975f221c4dc48c79386231a5d6c9b9137624a25d5c14707d92ea63c58828974f00b406b88a7119327144644ba58b321f9a5cecb9d11fd2e8e3218ba18f0a209a5cfc5870a1a209a5cec88f13aa20aa5cdc39706b92e6617e86f4972f11c40134b958a6a1582475c36b1001222644488ea97271e9447f89d7134d2e463a387e0971f11942ba4b8d8eee009a5c5c74317130c943f14b878f9e20045c2c9b71707272c4e44b818bd622144e4880096ff21a43f04b7d86361f8a5bdcab911fd2de63f983dd15692dde3f685dc96eb22144c94b738e9a2d325b8c74d0fc12dbe31e882a96db1e0c3934b698a8e2da25b5c74d0fc52da630585dc96cf22344844b6196c225525b2c2eb16c724045b0c88516bf26dc3e54b5d8746009a5adc7cd136e272c48082ea96b3222c4ad4b5790ca1f924c5c98b134a25625aac2eb16a7256c5a8c983120d2d3e4e58954969b0c7c3f34b4b95c224125a4c9b5111e27545904b478fd620625a2c7cf10522d0e4da8b4193ae275259fc6d9167b2bd43e64b3b8bd6200259cc9d5166f223c59ac9b50f952cce1a18917911e245a598c85b102d2cbe39d87e0965b26f43e64b2b8b321f82594c47b0b0e143c3834b2792c62c964dd89da964722a449fc9b3127d2c863c28828963f14f4325847b0b0d2bce5798900963b1fac42d83a110312c6e3c3870696330b0c1b882e69323275c4c84b1789e6009a58ac6ab0dad2c4e3de885d0b461f92588c39d004d2bf62748afc961f0b044ea89db111e221c47f8925121e0ba41fd80a3061d2c3613c8238961714845804b098f2a148401a4b0783ce1d0c3954b058f7e1eea581c6ad0ece1d6a4cdc9d713352c0614f803495ff08fc1b14afd89d6205a57dc7b906a2177257cc23b06bd2bde36087ba95eb261c579c9cb136d2bc604b809515d52bbe4f7806314392bb64888997934a265a575c1df03c22aae555800695d301642af4ae786ba051c2ee4ae581d21772571c3db06b92b86444898a95bf02441874add83ba0c3256dcacf12bd2b6640c88350f752b5e1ae87ad10992b563338ad38cca00d2568c88512020ba2567c88f12a52afe00381ad157d2b3630c802695970b64564c2db001d2b1e3de8857109d2b16453887b803e21ec44d4ac390ee017c43ac875000d2b060038abf803e21d44e18898957b0c3455dc9b51573275c4854ab792be223c4da87c6956b0b4c1c5835c95670f3c4144ab186f61ffa557c47f155b131c2284aab805a21e44e288a69553229c0164aa78ffa2a9644389cc9547269c4eb89b4954306d41814a9f80f215ea54ec1c30de52a6e237857495332a3453e87331509) (q (ReplayFast.packedGroup 6 0x227644e801e9103227c00f40079102001a43fc87f000d21f643e80069c5b1cc439b8a0d038611bc37987b50d7e1b0400780730afa1edc182811b0dee09cc27b80269c571f2c53a4ad98fd62b62682c0531a09230e2a788c2976b1acc5da4ad78fe62b5a6edc7ef103537661948dd89b3f1cf46cf4b898e922e226e6c3291b992e6e1698b9a9a071cd46814c498d8a3122583c6c5160d2bee3d98afa9bab098c6ea4db590ca376a6c3c31b115d31d618b8db4961b092c586495f89ce361a485c0910f9626d44eb890b12be0c4c18781d10f4631d43964e29836a06fc1204e278c7214f465f85a513d538960ac83fa9c47046c31a8e21804a0ed265bc391196d387e59c88289bb71fbc6ed4e1d997e27aa70dc3b7168926864d289a09c330f544144e17802e032a70ac4750e552e2e3df8b8a920726ec48149b98f9626e44dd89db192d384e3268a509c230704378499d93962672707c109084d38363218de89c171f0464e4dfb8f7e2daa453c7bd1939226e6fe878b005a229c4e2889b1bf61dbc3b6801e9c1311b437b4e078f9638164e489b69c0705041ae4e01820a2002452c8a5005937fe13382409bfb18041c188009bf71ffc3fe8383070217fc00f4df985120a1c1864df787ae19244154df580c20e0c1744df3820a0ba2450c01f12ee22826f8c64d1bdf14f42c34ded8f720d726f5c5eb14a137a61608091062233a42c74de7970625826f2c6ab14a921e643c8006926f25dc49b4de394ae1e1452f4935936624d26f0c02f0481377e02c82e89bbb1e8c65f4933938a24ca6edc391103137663a68bf89baf011c08580829bab06340e64dd3802e03026e8c2630481373e0ca819306b5373600b85a50191372e2f587fc9b9302444f54dc7964e32fa6e2cc090ffd27264e589c90ffd370e09b809e9b83098c1ad4dbf83be1adc3844dbd8a5e1a7a6ddc4eb0efd36e631e8d5c9b6f18dc6ae4db5838622ba6d9c365084936c609a810902e536be0b380e7029136b62298527094d36ae3a487e29b5314f4528477b88da1bba3bcc779004a1dea682c0551a0924ee4e1893a9b4f0b241e783449b4b008c010877c9b47151c30a881b189e36862ec8273021a2bf40134d9f8d7a0fae241872a87d30fac01783e8924b056465f83fb124a257a6cec9cd12fe180440080ff0cf1366e1eb8bb78cae20aa4cacbb71329366614c82409b2f2bcc1734d958c52189c0134d938c4618940134d918c8219f427f85869b1f008c01283aa9b1b0c0c17f811700fd362e3f887f51479362616483b9061926a64d487a4990306dc3784b4b83562d2c681444d8bba177c22684c892ab32044aa8cbe914b270c4524b4b96960b9a6c3c441099136162cc8a689b071e944aa85869b03215442583dd10e535fe4dd89b90f9535f60d38377058a0b9a6bdc2c305cd262e2ae898b0db135e6576830c9aef215c3de8d48954f0b0456f4989954e26226bac2fb0de5255e4dd89569ae72a9436b4d71937626226b7c9651306277c4134d6d904e11d45fe48c1937623026b5c85f0fc9340635587351a0135a6359878518d1359e4e6890f061d35960398300922b24b448a4d638386088a6b0c05301d5357e1db88289abb1f1c5a188269ab730c44154d5985ba1eea592c7a5104e2c944d54d5799ea209a6aac7410fcd258e3fe89cd1376258c2c34d5383ce1c9a6a8c3c518d5353e39d87269a9b23ac6a5cc2f139935263f5884a9a8f1f1c60c855c96a31af40e1873f0de5256e4ad8b5105d135161df88289a87024465f83c51a8333a41874d3f801200342a84d3d8d5a1b5a62ec30f15e20c32454c8a90059214e62e87c690a321443d388529a771f7c2154d398f9626d44eb895f1a6f14f431c8cbe9a6b2f1433c488782b2221c33c498193062602699c4610af534c6120835e9a5f120422848c3801603a4657488b9116230c696c091014934ae29e8cbe9a5316643f24d2786e22002692cc5f0ff9348e5fa897a9a431cc43e44d1f900206ac4e98b6705cd3476169835c9a370b641204d199812200268bc7fd1a2b30244134d138cf22004688cb8312f9221e44387c69a1f0b041734d0780b2341a686c3b70f062132685c07306090fd61fa86789a130cb403c83329a0f114c2bd4d0599c61eea681c1ab162934060d586d899ff1d9436a4b23964600b267ec06305d533ee3558c6896eb07743d2870916ea26a267cc3c518020c3467bc9db121f26ec4874cf593b633ce4dd899499e31d043f04cef93be2d642ae4ced96c2157a675c367068933a64b289831225339e3a387e299cb320418689a9139624324d3c9b50582223e44789a70f49338e004800b0d8d25564b089cb13512216442895499c3112c22284a899bf114c2534cdd82b21f2c33c8887910e26e266dc36510012fde5fb8cac99b302440ac858b19af257c447897b0cf1335629a8cca99a7056433c4b37966e257a668cbf51369333e65f896501220ee4164888b12260c3a666c535197d332e0318cad1993254c048888f12be162a662ccc505d1331e29a855c998b2fd447f4cc38a9e03aa660c783109532fe048858a997b0c7c3f1414f829e19f265dc73315471e9455187cc99731fb465bc60f103532d639884a899671f2c4da89d5911e27546004cb18efa207a657c4c90bc52dbe1df8b6e995b14d42af4cab8fd6205a654cb6305dd) (ReplayFast.packedGroup 6 0x39d267dce6319f628c45168a3d1466285451785e70a6e3a645a7891d0aba32b42dc85b708ae019402f8e9d11b22fd44ef897b1056209c33c81250a120a2474fce6b01a93a762c3858b1d2a04a449680d5058a3a6e43e88ca9d3328b45188a2f0a6e179c4b0897d13b2161c2c586770cf220ac41384ff02460a24441889f12a2233473785b912da255c2ae84590a5139be091803f01ea035212fc76b04bd33ee7318e6f145228644fe8a1d143e286c2f3853719f62d3c48e855d0b7216dc22c845701a2033c0698e970b0e23644ef882b104e0f4419e8509155224b435888789d2f261c74a892d059e21f473f889d0e6a1dac4b54e958d561ac473f4e6f8586398c7378a5f14aa294429e8e779d0233ea737c2c31cc639dc5378a8314c6179c29e8cfb169e2474496855d195a16e42db843500c6017c06884d31cde161c749c5051d1b1174498893b10ea1adc23e4e6f91b22fd44ef897b10560f441df8e6e9cef0b0c7318e770a6e3a345038a130bce33ec5a7892d0aba1b445ce4e919c6a3a3e49689d89d1b14dc7318e7514f23a2e7418cfa9d0b2bf422884f509e6205a73ec2c305d635ec032805f06ca0db443e881b113a17944d94e758a6e179c742896112fa161c2c586770cf2048c27f81ab0a6e3a2c35786b11cfa254c4ae88f716ce16e42db8d7b019e034c2688e749cfb1ac435786ab195a017c73e4e8b835614dc16188b311ae1e944b68b5916ce16e42db8cad134a35ec06784d100c60db4744c15b1d0f22044694e858a6e3a0e1618e818d5a24b273fc5051cfb11f400389409cf31d043f14e779cc629b45308a050a6a06ac5ce8cfb93b238d25cec2c3169e240449682eb1af61abc358806500be0db443a889916eb17e44d9c4590ab913f627e88510f0626cc52d8a0f14fe29a451c8a93144a14dc3f582c3109e1f0454386ab0e6a2dd24d9c4fd10a21e0c4d989ff146628ec39c87eb0f96213c4de87c1132e33ec51a49b3936629545288a1914ba14f416187eb0f96213c4db87c1125a1aac52b49b3973a27f450f8a270e721fac3e3884f136e26f44da87c1132e2ae451082c913652e761618b9d0a6e39dc53b8a6f0fd6213c3e587c1136e39e45384e778a6e0b0c2f38e7715021fac42787cb0f8226dc53d8e7b8d6624b273bc2c31cee28443f5884f0f821f2c50589b71cf31aac4964e7785861ce40d587cb1a8e26dc22c8457169e24044968cad05ce1ac4032805f1ce92e765318a05173a1ce46194e73943a395631c8a1a9c97294c31c8a50973b298c53587eb0a6a213c49687c10d56299227ece631caa13f452d8a75141e29fc5348a39144a179c29b82c3173a392c4ed89d913be255c459891d130239cc65644fd9caa398c73b8a31145a27fc5198a15145e1ce42f385370f8e36e44db89b5137e2d3c48e8bf51682260465685b90b6e162c415867700ca017c27e4e779caa398c7334e559cc62a545418a79142628f472a8a5f14da28a40d5853d0f8e179c16189b71a8e2d3c480891d125a116422b855f05ce16e4358803b01ee39d61b68ac09ce71abc35885b90cf200ec07b806310ea0344738c8cf02b539be29b85e70cee19e4281889f11a6056c07a80fd0b72157c4ab896c9cdb23fc356888e973b0efc5ce89a489fb04a406a84fd051239ae4648aa89cd314f42c54bbf8cf22efc2fc8ac49ccf2ce471a49a586ce2692731ce631ccb190c3268a609cc729e431c8a6c9cc30b241864e5f94ea17ac5344e5d8a2a147c2564e5b80f60e7c1804e598122163a72bca790bd629b272aca830e72284a729c13b02e5394623886f49c9f0a6414e819c9c9b07ac3974e4b947238d454a4e498a3e146c2284e47828a0272722c51f090d324e3598c929c7738d471d4e3f9c7e390e3b38a829c8305040754e3f9c722a0a71ec6ad0ece1b5271dcc01145538e635686d49c6f1d9c53e4e35879e20aa719c02f0cdd19b616a87ba8cd319b401886689c6311ac2534e2f88c2129a623c6c30e492e6e16a87bb03220bfa5a5ca6f0bd6298a4e5c09113d925be4b789cb0ff92c1e2bd81190ae9275e16b854b0f75272e3ff8371143a17ac50d49c580f203124d6c00905ae26b24e1c727092a1cba4ddcbd50ffd26ce35581dd136324b438585838b060c424bbc18d12ed26be0d58b18935b01cc4d5c303060209bc0e4496f92de1ff24d4c5991aa9269616181ab05cd268e1dc83f893071664603497784c6071a4b7ca310bd628ba4b5c1a9162925a639a8b4a92cb219c62348c38fea230a4a7c7ef1735248e3df8b06803f248c00f40079246001a46ac92311a922f649188bc805b25dc016489792ee225a44fc9a3113d22064d1888090ff268c43f49459346253a47dc9a311f521f64d9887c91bf26cc46f48b9936622e244ac9b3112924be4e2894491e3271447848b7938a22da477c9c311dd238e4e188e2916726ec459492d939626a2456c9cb115924764e5896a9233272c48c48f793ae25a2455c92d1155010e496804291eb24b448e48c5925a2312451c9831145236e4c1896e91b3260c4b2443d934a10f212fc9a504bd06264d281888f4b26c43d248d7935e1e92459c9ab0f4922c64d687a4887b24bc21e428b91ee0a2a12fc8f504bd062646c8188915b235c0c448ab91b60622021c8b30085228e4588042805b22b4016489f915600b200fc8a3003d))) (q (q (ReplayFast.packedGroup 6 0x1acc5424ebd88de1fa4255832700313aee29e82c31b0624b423a89d9104e1e0c75b8eb98f0a2a1275bc6bd0e761efc3924eb59522398c751ce3513b62ebc19e4e938a9211a42284e919cce29a2745c9b50eaf2d0471a433d8f962a3212fc6bd17ad06267318669066a097c0c48a09143e2a0c53182c30a7a0cf453f8e3513b62784481890f17f622cc4468757148a323e1df836711b7323c6bd47578d6629ec3df8ea5197e27c219ec53d058629bc50487cb136e26d4480891d125a2fd45a085870b1620ac413850d087204bc1e888a91d26068443e87571d150626334833504be062473188db145227f450e8a2514361ce429e86ad0f8e36e44db89b5123a24b45fa8b41059e0b442c3858b1056143409783d1067a22a42df843710f9236e73182c30d5a236c5368a0514d206ac39c87cb136e26d44c3890116821b5c173882b104e1e2c3b4876b06de33c61e983d11589236e161853d111e26d446d87cb1529236e161853d1d210626731818889fb028c33c41898aa606245368a05143606ac16186ad1c6a276c481890f116614fc2a083cf061a0c3c6bd82eb03aa02441b7806910fe22ea145ce771c69074e3df8cf0831314f427e828b076e06245138a9705863a8a0c4c3b70a7a06245148bc90d5a39da0c4c3b70a7a0b0c356888f11ae24b44588d83130a25ec47f88d911b627642c5882b142606ac75a85e51b2a16dc33c85b90466092425d8437096e048c06780d310f6227443e8aa903a6062275aceb50f4e1efc40b8a8b0eca340a75ac9a5149e3a94759ccbf13f50a2e29e828b14521ab4758c3cf179239de4ed82c911650ce60698ac0851714f4161828b1cee284a145c3391d620a2a751cea317910a2e161853d0d5a223c46b892d1166360c4bd88ff11b2236c48689d9123619dc33c89a50b1616e42db882b09fe13440a58123149e033c069843704660d0c1b2836d0852226415188a510ea37e40e9828a9d630b0c29e85530d5a223c46b88ff11b23ac42c54ea58b3a3a9219cc2c30a7a154c356888f11ae23fc46c88db0b163ac40d5853d06713ac60d582c30a7a17b42f48cbf012a35ec175806906da3aa645c889c9d2704bc1e888270a1a22947498339867216e2749c5ed0bd222641b68d7a86730ce46bd4e8b807e16fa67dc3b9149d2516591847c89fb29e47458a1c84bf13f41db8cfb04be28cc4a28a149d0724742dc8e9d0b6d25163568a2d145e14dc4a28e27858224b24a2c6ad145e28c431c8a2d0a6e179c4b0897d0b0e162c33b8679058213fc5168a2f0a6e28c42f3888f11ae254c46d855d0b72116473788cd128a14a212fc25f1c96389c5378e738c72298a713ce7305860edc29a8e830c7228147138a6a9d070b0c1db8a77140e389e74187eb03562434356888f130a254c47f8e930aba115c754425f84be389c52a8a7f14de287c5318ead858614d42f387cb136e26d44df8b4f125a2fd474bc9810b0e39d619f86769c4f389c5288a1914b614f47554e278a6a3ab471389fd144a286c39c87c7136e26d44df8b4f17ea26042c38e970b15389e29a8e27140a29a40d587cb173a26da713c2c30a6a39d47138a0e9d5f223c59a4ead94ea2874755c2c31c4f1f2c74089b684bf097c52a8a0914de287c53185e7058614d47138b4f123a24b42af855d0b6e10ec02f84d31cf93a363598a7a9cfb1aec003c45d000e24e2713c5350586179c4b0897d0b0e162c33b867909fe048c713888f1162254c2af855d00be10c426c845d1262229443a81d9034208d40c44e278bce19dc19f895311ee16e42db80d30d6610e435d8e7e867f10e427f855f0aba017c26c8e8c84bf1ef412f8a0314a6294450c853d05861ab444788d711fe23644d28a3f197e27ac1938e270fc9097e1db853504be281450d8a6b03560b0c3f586ad111e1e944c2895311fe3a4c2ae84571cfa075448a830c84bf14d43de83b71d563ab44fe8a271aee1e0c356825f054b0b24496425f8bce14d44b0897d1326161c2c586770cf213fc0918eaf12a625645ac88f70b7216dc06780d3086e134446b82cf06760cfc43c887d1552227415281a904bd3abe2af855d0072028c07e845713ca019c2d288b50fc224ec43a87311b7e11f2756c5e70a6a1ef41618e750d5a24b446b8d83121a25f45ac867709fe14d42af855d00c6115c4f185a50fc21d0462e8a0a9d5714d41db8a77140e28743f581ab05863a0c48689610b0e1ab446b88b10f4a2d6446d8ae116ce3a4c2db84371d530c340ea8e7c9d27179440b881b0eca0d9436d855b05d933ee67d8e929d2f24742f3855f0b6e157433c80fd007210dc2698e969d4f1f2c53f4e979d2e3a544fe8e99858624b2749ce63146228b451e8a33142a28bc2f3882b1d3214dc4ed8b4f123a2fec6638cad0b7216dc22b806500be3a7267dce631d26297c52a8a51143220ac29e8cfa9d27398c7494ea5864e1f92749c5351d2629b45318a1b19f620aa751c9db1d431ab44594e938a6a3a845378a1f1506179c161882b13b627644ab8bfb116624742ae8cad0b0e10e42db84d300be3a4a750c5351d4228a44fe8a1d1056179c4ed89d913be255c5fd891d1302157465685870b1616dc33c845908ae03f401c8e969d433a844158a791cea284a750c53519f73a0c4ec44fd89fa33ec3de884f0fd6297451d8a6b14ee289c5088a810c72) (ReplayFast.packedGroup 6 0x6841618f45034e3bec5e54f459e7e3d1429c855d086a24b27a2c87f10fa233445480d71e893d1e3f68c3f14fd15663cf85590db61d9461d4f4585060d2a7a1c8a51552226477d84590ac93d063e589b712023c344da8b41169e209c41486490c8e0f44798c8a511522aa444c8efb08aa3cfc43e4ef9991e190c7984b9d9202261c16181ab0e723be45ce4f3f8a76017c67644558a7211542ae4f318b523cc479c4f3d86ca206a79dc8cf11a2229477d8f358a0619da798c9db175e3cc43e58a4a9e63276c4818f0d0586278444689d912320efc1b38f1b068a0d0c6bd82e902fa017c06b8f119e56232a61dc7ed1875323e5068c8f1e6a190c7888a0d1e7638d43b282c313b635c44818f309e771fb440c83651af61d5e3ab88fe9e6b190c5068c8f1e6a276c79cc82b1e6f0efc5244f35920635ec1b38a489e672d0471d4c8f983606ac78889e1111a276c6478a489e630bac0318f271a793cbe3f6861b18793cb6094830e9e573c8c43e4f29864e2fe2793c73513ea2a14792c5a503a53c463f68f109dc30fe47708d7a9e4714e4790c6b911652f060318e2517820ba278fc519088e1322015c3bf005620aa78ec5350b153c6e1b388fb82a20fea13cc09113c500ae4ed89031e1a278444689d912320b0c1df836704f20fe41a282e9005600ec06b88cd11f60aaa78bc53511653c36161836f1cd70194174427993c222344ec891913b6240c16183bf06ce0d141a182e907f200ec06b82791cd53c2e0c48f0d1e163c5c54b4f19827610a278bc6431e2d3bde17480f706891d8e3b186b91ded1d8e3ae84d70ec53c5e7338a929e2b11bc2be4f0b9e162962789c7391a793c2e50687ed0c2a206c1b283351e162a344848f11987e29f2484c1ab0e7224246bd4f0b8fda185440d881704e6151c1d58f0b1b413c3e0d586dc9e0f0e945ae8afd09ea1784783857c9e1b06242d48f0d152e190c5088e3514ba0b0c4ed890f1d9629341e78ec1061e2a243df8ea5012227e2765c9e1111a276448c89db12060b0c1df83671d953c367868a589b431fb440d88171b421772786c3351b453c2e08681170bc215f4784c51b12bd3c0678083449b471fb430a881b102e09cc2a38da31e0a045c0138afd0bc23c1e0238e409e0b151c30a8f038b3215e277bc6bb10f23bdc5544f0191ea278277fc95708a6158277ec1ab17393bee2fe85f910f53a5e1618e969df30bac3cf85590db13bde1e88ef58f1a20a2779cb7b13492d560318b5510ed3bc60c686f49ddf14e429d88749ddb1b642ac82ea9dd7278444689db191f243c48182c3191d08ce29b85e704653ba603189e29dcf3b6c4968ee58a8a21f2771c3bf1ab53b860fb8e60915b07544564edf8356341e4c389010db2341c1754edd989a26d276dc6b91db3150c4964ed783b6075c5554ed59af6067c37841fd98ce07f41fc4eb58de61bbc13881c69d5b1f245434e9786da069c1734e91927624c2745c5450a8603445554d859286226245eceb9104d06260c48d85117939d671a8e2b8a6a276c4ef895717f63a5c45948bd8d92398c45e8e2b152a29e452f8a6d1d5a28a2715c8bd1cc638ac7338a249c57398c45e8e911cea3a2c7154e7585861b2471a853d13b6277c4ab8bfb175e22cc4c085870f9639d452d4c0b981626d273ac5e71ce922f673188bd14f2297c5368a290bce14d416187471d6a1acc6c1892d111e11d44b0897d12a6162c33b86790abe157429380a308a612942d289fa9d6b0b0c52f853514f2179c54587bf0fc63ad44fd8063195a254c5fa88f7111e161c2c585b70d721aec0458e7e9d6b0b0c1938a4f07720d9c76989571206157475a8d7a9da7246c4b688db84660d0a45ec6c91cc61d1c46d8a19143a286c29a85e71c6a276c4ec89df12ae2fec48e89810abe15742c3858b0b6e16e433c8039086212dc06780a308ba019c45e8938927b14f459248db8586398c46d853d127a2c9453886bd0f7e38d44ed890f17f6161c23a872b03a20f3c73048db858629445028535164a29943df87e311b627b40318e3513b6255c481856105d63ad6229819f1881236e1618335064e290471d83cf06ce276c4f08903121e223446d493d8586398c29e8b251cc624f446c89df1c6924f63648eb50f7e1af429e82c30b0e162c23a8eb70e561e0c14e882713b622cc21c81ed053a05e404a8879127a1e7427d847c9d6b14f471a8bfd0586295c2f38e3513b6277c4ab88b3130239d26c2c1891b0a3ad2768cec115113b365e48e251d8722344f04ec19c6a0f3c0ee8ed09b0b398c6c28a6d14520b0c29e87471d82293c1b38ec315161acc44788ff05d2166423780590fc21eac2bd4ec18a7a3b0454586b312aa27ec2ce8eba9b0b398c6c289fd143a3b3450d4ed199ee3982766c53d1d9a285c1df8bc913b6243c3a38b2b0f7e2884767c1dd1cc13b3671a82c913b62c945fd8a21197e1efc75289e49b0b398c1618d8514c214f45928ec314e13aee19387e89b0b398c16185531d76361452083bf06ce2f244ed89d913c2240c48c888d1d970ba41a28e2507f603d401d812101ae01a445c88ca9b0b38d44ed890f19e6361453287bf1d4a272c764c3cf061d361650287471b0a3af60ee8bb49b0b1f1423a8d851d793b1e6e38e34964b1acc3c28b249d8b22d40344ebb9d763b0e39d8ec18f7e2caa75dcebb1d7f)) (q (ReplayFast.packedGroup 6 0x25bc693876509c617dc44e8e63105614f44ed89d91166246435483450de2034c39d887d0d6a29c27b1ca6114ea3d8c7b2c9c71682398c4154f6386e20b0c69387cb136e26d448c8b41068a16bc4154f6188de31027afc189079e30147688f2c9ce3229407e8e709def04540654ed18bd618f46938ba7981220aa5b1c129007e035a482ced1174e297c2a38a13058606241b88b63152a24144e6890305d226bc541805914be16647a44d018b3a3d22482ca5f1426151c5b18a9506e2349c77b890515c2297c2cc85e50aea114c54d81d3150634045454f458d561cd436c4ef78bca0b0c17480591e052d8e62f8d270bca2d8c1b88a5f12122a0c1618f44974f3b442d481891dee281c1e782c306e22ccc4e689c71206245c5a082e9068a20a44158ba901ee00ec3c6812d174d2cce16183711a4e1ffc2718b331eba03ec082834505d2240c48d4f5d8c0e22044b84f5b96c60ba27aac4e30c0e25cc3b7801e9def06241e78f5505860dc477b86431056276c4ec8903170624646bd8d27068609340be85ff1eb3227446f8c8303613d562d48c051e5b3cb477bc2c306e23bda796c2c306e2349c2ff8f551056276c4ec8903121e24641a28f2d1e4d3d5e294867c9def37f44e689c71206245c77b4df59bfa2f546fa4f558c8e192416183711a4e1ffc2ff8b3310f62aa43c6882913b6276448189191e4e0d12599c2c316653d4e75480689ea300e42a0858a9d1321ec7448aa89e9f1e2c4524e898c8e2f2c28185ff1d1219f27a6c091014d3d2e23786f69e9311bc2bd4f4585d2016478a4907920e2ee40534f419af63a5c79ec1a115813cee2a0803f0b153cd623485749e4f0b0c74b82e9110200ec46680d69e0f2d8c74b4ed183123b4453c8a131dd717ec69389cd175e240c4ab82c306e21f2c6bd89af152a067c5418535198e22cc22986a90e8e1bca768c189079e3b4477582c306e2195c41589db13b2240c5fd8b8312320ba469383450aae04a42c54eeb940e16a477582c306e21e3478388289dd7281c2d48eea9e171d541a14eeb85860dc47758ba91e0f276c4ec8903170624647868e971a4e0d143018e6d1dfb231c44c4eeb85860dc444f88a5119a3bac69387ff0c06181444c8b339d2e094459988fe9dd70b0c4e689c71206245c73683448ea70d0c3a988289da317ec6938c05980a271a736c2c31e1a0ba402f80d69b8f14ec02f855e973f19545cf4cfb8a1a161a647c65517fa2f7a63bc2c306e226dc4da8b831202349c3ff8e971af63c3417484e30342017c2ab889d10fa1ae44474bcb8c8e3cd222ac8a508aa2aa20c4c18914452f063f68615102e206c2a38f071b4125163df872e8ec7179479e45398fda206c40c87771599115644c845510f10eee35886af10f10cde3218f1c8313062453941ff86ce0efc16188ff120e240448b8b4116b2249c1a28343105220ac1fd83f9025a0a0c28780f50552229455488cf113223240ae80d700c6150465684df0ac106260c48f0b066e2a5c0ff83bb13f10f4677d8877077b14e429d887887770f3c32185351b8e2f22143c8a5155222a443e88991df611520ffca1103fe29341df8eeb179107fe2d48a1103fe2a4c193828703562a0432187470fc61efc768428787760a1c6bd43bb91fe2d045fa82c30c8614d45e48587104e223c1e983d1087214343808944850f28441b6836f0586190c29a83cf1056276c4ec890f17f622cc77e858b0b0e38ac21c85f911320c340ea809510e907fe3e589b7120207fc52683bf1796319a0ffc3f101420a1c1e781fe850f1f2c4db89011d2e3c344df8981136a2d040d08bcb1e820f4c1e88825050d0cde7858189066e284c16183bb077a27ec0318763149e2efe1b38bc08ec714d473643bd8776284c3b18a95058616a41de8a4f06ce14d463b8f0d1d2e35ec17481a100be2efc64789a51505323e5c886b30f7e2a2a5c8c5a517212efe1b382c31166223c48d892912a60d1478d8bbe98ef0d9c16188ff120e240455c891716b2249c187830d068a3c6c1fd83f9012a075407a82a9177f2efc06b43bd814214d464743bb94260b0c29a8cfb13f6018c7368a4f06ce0eec1de815905d223fc483890117ea2d644c08927195a364463b85fd0bf2229415488989cdb1fb461f8a83035639b41754cfb94261d8c54a8535058602846478cfa9df3256c6564c8f94261fb461f8c3b15061d940d58f270d5a2e7644789850dad1d8e3f682c30b521f2c4db89c1169e240448c8b9d111a3c3474b8a83187e293c1b38c6705d2068402f8bbf0ec63c6c06b8344977f232c466887d110217e422a47638f9626dc3f68b9d150630fc67d45598f0a2a1a19bcc8f058616a477c83f1141a3d142ac87cb136e26d44df8901133a2d044c08f0d1d2e35ec175805f00c607fc1e983d1066e0a1c3238825114a1d8c44c42879e76056c5df41ff85861f2c4db890105d6018c02f8e971e1a26d45a089bd11122464414882b0c92191c1438f31114a2aa444888f91192035c1a5818300260ab40ff428784fe0a0c14381ff0696035c4658895002515661e78f450ab22f227a3c27f050e08022accf470586276c4ec8d7112063bf42ac82ea9e8b16a40d581a1034e3d1c3e589b712023c347a08bcb07a60f443c58f318f9626dc5a78f3097971f2c4da8b411056191c3248829136e24047868919169e) (ReplayFast.packedGroup 6 0x21b4610c2c30ce62a3452483bf06ce30847ce87c9136e26d44e0890112322d0444682e9068a0d0c5d4882907f603f409682831be53e765468a49077e3e72610ca8d14920d9c4848a7d05863e7c3e489b712020ba4629805914b2164c6104f9f951a3e763e589b7138224040fec88d03f93e6e2c9860b0a8e2a6a7cccf991056276c4f08903175e22345478867151a1f240fec1fd14913e661df8a491f2f219c54743758c020dd44004f95861e02444f24f9384b61ffa0ebc6b703ae1c227c2cf8514453e4643d8151054e2aa25f6c5990e8e11bc5f686f29f1f225444e4f8d8a6a297a7c5c5370ab93e2635c887c9f0f055c08286789f0b00ac5484f83812a21f27c0c0590af93dfe13e82049ed3151c30a85789e5b0f345544df39be60572015c02b14e53c9e48182e89beb1694603402b80562832044cb83121900ae0158089079e190c41589d9170637d278dc7470de12f565ea8d269e232f541744df59a4e377e2fd8a588973151c73142338a7e161a044c643005602247688a6681133da401583710a8e022471a89db13b2240c5c18d270bca0b0c4fa859d1bbe15e2044c5a900560dc41618df51c6a276c4ec8903170624641748d271e5a1ffc02d85ff07a63c9c1a48755125a14fc7a0402b9ed2022425c8a111e22280c321886514020d9c1df82c31056276448c891d068600ac1198a04805728042d482c306ce0efc41589d912320d0c4f0888d13b6240c6bd8f1b049a00aa788c6430aa612e40448f691422219450083bf1056276c4ec89e1120622347b58f11140a0b0c1b383bf12320d1406980cf068633e417481831efd3dde29e892c9e2327844468f6b13c616741618367077e276448c8345019a151c3f6861511b717842ee8f090ae912e67b480890972236c5474ee1877e0d9c41589db13c2240c487888d1dc139b61938d558f7e35525b7c5350b0d236e4328e6d058629645338a4916de18f429b85e7077e0d9c4ec8919123a236a736c5a91eee276c4ec89e1123222347364d558b4a355221cc43908f939b648182c314b229241df83671e360ba46bd8345007606847888e6c9eef2924765c3bf179112e676584b9151d25ee47b897a8973154c7b4808910ca3ddc25c89db13b22784481888d12320b0c5338a49077e0d9c1fd82e91af60d140ab803b03423dfe03488b51efb3b6c43a44b9811212e47b44b6f94ce2dbc5244f7b877e20aa7bbc0891ed2219425c89e1111a3dac5244f378a2614c225ccf37097220aa79bc8651e6d3b2e7b48553058616a41e78f771792276c765890f149a3dec4fc8327061a077454489a98f7e26a27bdc2c315bd3dde1e78f769ef33c242f04f7781123da443285a90aa62f247658a489eeb39042f04f738b322a6a775ceeb0bb13dc62fd87cb170a349a7b7c53516493da67b48a8c9ecb17b47b24f6d8d5a29fa7b5c3bf1c4b0d9c7124f69967213720fec36703f93d9e35c892c9ecb033c2dc4c2383a2308a7b1c78515113bae0a085e09d0f056c6f9c89f11a530164af85e097df19f426d8678977f042c023807c95771cdc0ee87c915763982482c10b008e03ac27ec44109ce00c426444b5858612d226ecc1b14e512e631e8a66896b0dbc6f9425f89c621ea0c4c2c3177d02260c484b5145227f450e84fd1432022450d85eb04be24144ed89d913be243c4c084dc84bf13f450c89fd066a289448289db13b22ebc5c1825f12dd022625a8189145213f450c8a1d13fa16a47758c0513b627644ef890f19e62e0c48c899d130213742ff860105920f3c128887b1132231c5f7830f1cc202340448b6303aa07641a2887515521fec35c878b09721d6a5f7c2c9079e09444f2859d17dd09461b987ff04a20d0a5f7c9e5079e18042ff8899118e2fbc3f287e90f7e1cc46b48a2097df0b24193830f142e2d8c5f744dd970620043fe88eb06e60dd432184dd193f0f3c64f44dd942e279475287bf05920f3c51081dd062a025c33c867702b613747434f5f8ee625aa764c2c91d913bae25a8a251672301212fc76504be1f22602c4b5180a28a21a3c343068e0b4406b4e578b362a6a680c76f0ffd301660d8a1c84bf1cc439c8737143e097c5104abd8e6e077455e87c8920b286c50e863d1c6913f650e83cf180a13f22d7c36b1c4913f650e89fd079e17ec40087fd06e60dd42d784fd1056276c4ef8957121e260433c867709ba2264164830f1cc2028c0ea8eef0abd13f650e89fd0b5e17ec400837506e61ff41e786490c8e0b2427e882913b6255c487830f1cc202240ea81d908a913f650e86470c9213f22d7c5fb10020dd41b988eb0ffa0f3c32185351792276c4ef895717f62604663858b0cf2138444088d30246056a27ec78d15521db443d44b5831224142d78a1306e2395c69389c7122e0b0c6808a6d068a033c0698eeb13a2260447b89cd121e240c53c8d7b1d2e0ba40d08e63096a13f418744b580d222d445d8875110214f425a85b69a03284c7758a5f1cae349c4e68baf17f6240c53682c306e20ba44d7805915061f2c54a8e631a0234ac4fd4d019a021eac1dc8ea5149d3bae7758a789bd717ec6f545af920a06242d78a07140a3b461e78ed08b5f2414161818906e23d7c53083cf1ec623fc5b389171682274c1a2882b0b5e349a7b1c3cf1ec60dc46bd8e97135e067c0d08a6f1eca29841618371066a)))) (q (q (q (ReplayFast.packedGroup 6 0x10e02f8042a11f17ec693508d8bf63152845c50b0e0d422614f83eca10f0dec1e282c113b62784481890f111a0b9c18681f721092e9e2f8864d174e3152842c37b07f13cf60d38f3c9cd70de47354bad8f962eb41fd50838fde207a803c7cb136e0b0480350818e861f9a83fc45710f941f635988d6a0f30dec03185fb20f141ee14c8362a0f30ba448189cd18a9332629b8c5b0c9a332283bc96117f62e0c48e89db10020d9482c4fc983ba3f2283ac86920e7167c3f4507183da1cba837c7c9137a265c6b4413187ae0c3c098882aa0db1dc4787906b89be1ff2834c03b01a9419e1eb808d061d41963e5906399a21632830c5290cfd417e46b87a5125a2d645b389b70ac20bac36987cca0bb185482dc5470af9416631e882b0b720edc066835ca0af0e1c490c881124141563558d82a0a724b44868adea0a302440318fc6a09f0c0c826c4010609412e2849049886612fa823c7bd1099411649f847ca08714f473d504188161a8281fc327162540f63d587b1109540ee04b858aa0732ae41884385910224841c250378b36030a7f7c02f1fdd40d644789b4a0670f741c8835aa0630e2c1ad502f85260ada816c85b188940ae42c8d4889b7136426d8cc6a053409c1fd810101fa32b2813c107020632b2812c6390ced408e15982a0a04305bc2d086a0a03f1ecc3d683dd10c2407632e884ea037219c40d501986e2381a80bc05f05d1405631c858aa02706b41bb82e6a0230f546fc8828a01f14f4740500d878a0c32805cb8320161ff2804c7392011402e5a7892d0d9a1572804c1ab0d5a329a803c5351259401639c81ab194d370e6e180c69a8302446a0500390d22eea800c6af0d6221d27ffc229045a0a3c15c4ee786521f92053cee7014d3ff635187d90d3d26ee4dd82e89ff721a47fcc59f0fc1241e48382ea998b14d40318cc5197d3fde3268c00826f032c063813702e93cde2558f37095d3fd60ac888518b53fce3a087269fe30a7c1f38fef80621e6a7f6c3dd10be213a7f5c45908ae2b027f4c88f138d3f9e28d85e09fcb04ec0ba4d3d835a34f27f1c1dd0d6a3e0c1884fe186423f7e03c83009fbb112428984869fb711e423d8aaa9fb30e9c1d48026962f206440b83a707522c5a60ac819102e1bc408d8c149faf0e641cd8d95004e13d440b4fd59b46185440d881707320e6c27a80269fa714dc7e8c5e710ed256e29a806312b615827e7c43f090d3f363208e589f9724b44864fc993261c227e3c30f15a32b444864fc5949e0ee451e4fc38f4e1eb41ae836304ca0ed27e0c35d04ca0d8a7dfcd1d06c20a5c6ff4fbd83861bc27aac6a90f6a3d5436a4d67878a0b046b38ab09f771e841734ea38c3e205c40d82731d46009c278869d0d4e10547dcc13b02e13a8e08981171d453ede269845a9843308436a4abf834a2afa7dac3810ee61ffa7d9c6b1058a24b27d6c87b1f592d4e1748b530abd3ec618c88ae9f5f1e4c42a4fad8a1604cc5544fab861e0a141884fa98af215ec08d8b969f4f1d2c00b84aa9f4b1ba437584f89eab114c2ba4f418ca2209a795c5370b713c8e0fc8a0c9e43018c7ad4af395e60ba22dac47d0b1907f60c081b083f307f47c285b503f13c1e07d8f5c98ef21a434e4b3390d23a922dacc77079e16d42ca8b3314b116d62da8b3386e20b0c59989cd138e240c48b8b4116320ba41a1834510522ea40d0805f025a0a0c79588a896670dc469387ff0c061814161875312063c8c174805f1e811d4e48d89db0ea516d652c8371058619cc59989cd138e240c48b8b4116320ba41a1834510522ea40d08059007604b414188a910fa3e6453385b51e412cce3268b329dcf23144b34c7786e20b0c33983cf1056276c4ec8b831232349c3ff825106860d1407d84e3113a240c1b882c316320ba40d0803b0eaa21f47738f231eb907e60fe8f8503f20dc41618673151a1f2c78389b7136a2e0c48c8b410ffe1d4c4db8b831a4e0dc43ff84e3120212d4678865118ee3d520fcc1f903f9302e29a8c0a8eaf23d44e941f9951a1d5c58c83cf1c6a276c4878baf1cc207e43e441fd83fa28327d1cb5911ad3bb60b786a09d47218c30f857f0af21a9c3d5849b0fc107fe29a8a0283fb07f47c28ea31dda2a3c161867314920d9c7d185a30b2a27d452c8c530c9a07fa7d1c8630c6e0cd4770860f0fda1a8440b881b02263e7613983aa9ddb3bb45474f979f2e2aa27ccc5470c1615e27cbc3bb111d2cbe3df8b2e9ddb167c43482c3066a0f3c7768a7d03561ab47cb87bf150a1e147cc8e8f10513e5e43482c3066a1f9419389f51f2e23fc7cc888e9f2f0b0c1758d7b00b2018c1b28f9d14b13bb64348ac31dc319345334ea39d463b845244ea383fa3a8c7c24ee39dda24b2760c6bb10f930f6434859f0e8e1f843d3896592ca189461e4ea390d2167c0e98ec1150907f60fe8a0c98432b844584b8d8356080a40ec775171907f67c2881d151e30845468a49077e3b8c41589db13c2240c0fe481d9f2e3e1440e8ea29f3b187c7ce4fa1914a2246448801295871fb461f481d951a2a3c16183350c9a3e64533860f0fda2f0461f8a5914fa06ac39c89090f960d944db881d130e240449687650d5e1ac4787845915853e7e00f895095870b0c74b8f0d05d62b0c44c4f9d90361ec42bc4f998a6a14f452c8bc114cd3e5e7c28f991f2e) (ReplayFast.packedGroup 6 0x1ff2613c2c9184d0cfe3cf833e83f307d40fc4cc590463c8a015c2df00551e661608cc48f2f1dac69e472d8216009a394c72d0e5118be3cb80330f3118ae31580230c5d3a7679d8e9c9d0714f4741510d8f4244320fcc82303f13c8e16f8f228057208c0154e7f886e39fa74ac43b1d2932963598ca49ebf1cd47af50338fe640ca726c6c51c9942f63f7913e9f6f1ef485e443388663eda90ac7bd15213a4e35f8e92a42712ac28984aea423147c3a08724986b30d401a520f94ba0cdc54b520d8722376a6bdc9011af5482e3208586a4130b2418852078e6e35a2902c009037a3632901c37b1a1d480616c87baa3ff2d3c66351fd801201f2598c7eb166147ee02c8caca3f31c0464b51f79a7e1eea8fac5fb1a4947ce1b889baa3e3191c5ef51ef80f247b618e8302a3d70dc43ff51e9862e0bfa8f3c7c10fe61eea8f2c7c10f75478e12c82550401478639e8726a3bf06540f651dd8b0632fa5b6c1d116d9476e39d87bf0fcd47663de885f1d49475e1948bdaa3ab2b844e78c58a3a7169460751d1831a0722490c397103d0e264908388a39f166c2bc51cd80f20c12702ce050f91472e001845aa3930d946cb51c7863a166c03c8e16a38b0fec1ff827d0555470e1ee884ca3831d342574b6b863e2daa8dfc90f15bd46f63f5885b17c146ee1608310a3731ac40bd86d6a36f24b44b051b58f0a2aca8d9c50d1cb146c63c88829050a46828d7c19f194d46b647f82e6a3573a945dd807ca353002c03e51a78e8242ca8d2cd191051258e32185350bf6258a177c90105dd468e12a82aaa3431aac384519f839e06728cec7670d5a320c36b919b86ca067c17f5199878a1aac39a81dd132a1c2289ec7f52279465e31e8c00a32b17ec475509597f642528c9c64315be33a472c519182020fea8c7c2c105d14636415918b825e162a8c4c5351a8d461e1bf91858c0a20028c1c5a10d3d460639d87e2a017402c22e517f8a9a1eea568c06306f60b04568916c99f7023c32b858a8a1f143c67d4b9f97ea2d045cf517d8a9e03a43fa85dca2f706f41825179878e1e44414517788a61bba8bac9db13b2255c5c1855d185b1ff42298c2ca2b345644db517386d61ffa8b8c07f060945be1be83f8a2db0f1456f444388861eea8b5c44b090d45a612b83f8a2cf216440d5165932e2cb28b1c0e906c145863b386d6a2bf02f40424e0192022e0c1c18e0105dd45761bd82e8a2b703f47cfcf9f0a5145665c191578be21ff2856d0ad07f545562228472a2a703a42f051518a7a3a3c85c514f9b9e07b28a6c05919d9452e2a387ba8e5b1ea439651498192032c022809e96c32d842ae514780f215e28a2c5e518b1450e2568fcf095d45061e2882ca27f0e5c89ec2d306b5160e3d18582a27735a451e513386060bfc08b9132a2730b4c17f913787260e54013513585aa1b0418182ff0de21bcc08b84f5226709cc01351318c86209c2c3850d08f944be3a18b4ca25b1e9c3d6835d06c6046c1328026a2570c7c1908018a2530e3c070811ca24f00642545125853e0fbc018879ca2471b0437a4ee589ee046c01345438a863b92890c2d31fbd447e08480ec8a1317642ed87f5026a042407543bb923a16dc795882b0a1204ac01d80f70512227c4548aa9119a21f41dd80d5059e24b288ec39910313a7e2df85b7025603ec74f511b903620843d887b3223315f43768304a22f1204395511587c2213a889c85b0fd61e541ef884c975b217c5c5467598be200433a8baca22320a45d4812504fe2aa2887c481001d443685482cb10f9309e1e78ab3061a1e0c613510b80e601ec0764fe78a8e3f9c6274be580ca441c5f28caca0ab0b0482a510985820c32883c1570bfa19e27eec4af1fba12aa882c11700f9432e186830f03ba02444f94233886208ca1e8c06302b2434c86580ab07a2224c00a51038236043c1af51018c9a209a87fc6ad154543f62cd807ca1f709ac15c50f982b22eb287bc10d01d543d635988b2a1e711c42be50eb8fd643aa878c3a108160454088881b21df1ecc18050ed822210a2875c7ef07dd43a608a8172a1cf043c0764d978582365c3e44d63862e358a872c301060a0c7c0e450e38c8619da655c859195543861bd8806957f116422b8abea1bf14bc27c50dd8d5643644b590db21b9435e2c6850b0b1525ae58a896b21ad437676b8aa90402095c43d50db83b63d1c3844127811e162c09380a498c7162c63180a4a1b306a486bc1a31581435629a85610356434c22b82eb05de1e8416390270dae21f412e889ca1a7069416282eaa1a3167c0e94c19983215825eacbd51631433e3b990cd86fa1ffa865c377035a0bba864c53d0c72161a863c3b7109d43161b382c312d1430629e90c0a18711d429384a8a18319342c550bf82b20292688c6791a22315285ec59510ba1f9285dc3c9158942e6326882aa02b14f480a50b78a42214285ac5fb198d42ce43287e2a16317ec4004125824a049c41550af8a3a1322856cb83124d09ee142827a830b06140bd82e684f709ec1fc50ab99d21632854c2cd0a7624b2280c67f0a0214a201cc0391581429e0e8831298c7052c63150a593b602444878312a1470e5c18250a181220c4a84fce7b136d42762f88800a1371fac3dd50998a6e17c42af5097921e42564ed8c02a1270f8c1ad509186ee0b9c129c25307f1)) (q (ReplayFast.packedGroup 6 0x70c18b8306a6ab076c3c48708a1470b4c85151dd92c224348ee53538a8e3f9c6024f5b8afa01647ad535188be12a42728450a69f009c3818b10a4b706d492d534d802e1684065534b8b264cda9a4d30f0f754d1e02c80caa68b1edc18153438d7a1c94397873f03d94d060df8306a67f214442a87eb10e50ce635e873f0e4d033e0678338a67b273494a533b853607b299cc3af09514b9e35e92e6a66f1af439e9280a66b0dc48f587578eae0d12463c8c701a94cce59883a590360e9440e533188c215d2583c57b160e01f2815c66120554cbe3a28224a65b0acc11152bf8f264afa995c37b07f54ca672984289603148c0a38b00840f094c1548206a64f237c44e5325822605c2991c39f02e52e061b585af1702249a990c11900fd4c7e115822904d20ae298ec02708e215d298dcb831b954c6613482b6a62f165c9458578a62b06f41815313970a23aa988c303060226ac7d28702a61f0b5c831c2d5001d346e29a8d82901713dc40588651a3610a42128115064e009c133835f06b636c409a82db0c1e03b268dc4f7101609b4013810f22060d741468d1a9e9f0c942128427056a04540134f038f1a3d3a753c53520c61f1a588c07506010fd632185fb18be20043e589b5137e2d044c083f51791238e019802705761de413a4703873e2c4212fc2c106f624a448182e900b2249c5c18baf111a31542f287a50a66155c7538f0314a907de1bd827b07f20b9c84881f703c6238c0d84039878a1c0c35a803884af0dec49489cd13b642141fd8ab118aa095c888810104bd4c3648788b30d6a3172985c54d0a9e003a8b3c61f0fd6459a7dcc6a71f721a72082c819102e189c7ec403986f60b0441489db13b22784481890f17062234186830f18aa2ac484882e9030a04142718038a6131fbc3dd530787421eb43d382ff10322f8413884f70ef9469e3df91a6a60b06dc3794d578f0a355c6495303836a0bfa980c9a50d562e4a97fc1bd0de94bf600c84a6a5f7187c65552f98592223a97bc7b903720e9c18252f58f2a2132728d2f5074e0ea472852f58f721ec418292ef0ad6207440f52f386c204fc07652f18bd64162977c7b900f60c12976c8550e7a1e6a975c35b06c20f9407652e9871e0e3401352e78e7a30d22b4c7b10f6a1bd4238856925cb207c971c39b25c30e6401352df9036205c96ec39b10394b6e25b8ac49ca31ed4013881d1ca14b6617f8d09060946b644791aca5af1ec43d587b50f26215428f872e9f5f1ec43d586611f5d4b565108a571416471c4f9516984ba45a2129c25904a54b4e16581d520194b460768027027e0e64967c23d06b54b3603691cea5974b2c504873714f54b2e399873914154b26540873914214b1e53a85e714d14b1612e8384a1cf0d841ad813f21cd4b0e29a8eae835b1ccc0d68b152583097417352bf89061ca295ec6ab0e661b5295dc6170c26009a95cc7b90a92152c18181b5001d45863569160a56f09bc0e652b58d8a4ace361800ea5631afc360800ea55f3f6440c92ad84e20c12955c667006935f643c8d7d10f54aa66ca877ea54f1ed427a84f70af944ce0e18fbd0de613d489952a595224a8e1e28a48a5430774538529f8f521eac940529d967242e294dc11b07614a661398271060d4a5e3e389bf130226d45a089b71706190c29a85fb192e37f433c8c57179620ac09282891d0d3e1e33b8f871f3d4a562fd8c58a5271d04948c4a9094a169400c4e038a9a009c56684c50bb12ef6087923891db1fcc1f1835b053221521f9c1471c0509560ee87350d5606ac36c8985131e264455c88ed16ce4684385830d0622436c10082e705d61434097825507e6040c4528bbca51f1eb43db872b188e4a3614e81eca51718743108026a51320b467a91a0a50f184c2f0528587723172941c11906014a062378a9b0dde1bcc58384f724ff09c401350818f7e42026b5c7bd1ad549f60068240a4f71efc3a18726a4f306dc727527785b2003a93ac79510a948e609e9238a4e704440b8527181c20d82937c14724a52ffe29a8bfe91c7238c46e526d812e4192834c16f0d4916f600b85a6825b16f42db812d20d1485e1f09216a06b0b2481a526b92ae331a934c5fb0c8614d44ed89d913be255c5fd8b831302331c65685870ffa20048718459020611ec3b98f9e843f087c00c52678652385a932c9d91565498e1e782c90629498604c800ea4bf1ff46048c00a4bb08bc3ae525b83ce08a292cc92d13b220ba92bcd1518b1408e0c59023039d49561648ea11399494e32d8034a4a345cc927cc091ef549363c29198a49710fc62152498592490a923c2c91429491629a92439fd21ff2920ca33035627fa91fc5e30bb2043c075523d888e121a91dc0210c6948e602680eaa46f285c4f28a15246b0ee42d752338d561c1c39a8a0c9bd737ac52985f114c1124e247849309f148c627484c8a45f08fc1ad522da452178c2ec810f245713bc31a52298a2213942985227875e178c2ec810f09e618d2912c159110a21da85fc063217d488e29a8d830f4a11ec23c891518b9488614f879aa43f0b04048806302b22b7c45f80a498c70b0429a809100c62b7c4868913169e2ee446c855f0bca318a90ecb931349486e2439219895612b42768472a42f0f7c01a4b5583562d5289fc01704593cee00b822a9e470a7401a4d3d9bd6) (ReplayFast.packedGroup 6 0x151c108803100121fc47f393c981d6042c9e3c49d0af12fae1618beaa77738dc8f589ff1e1e28ca9d8c7c10e5e06543dd53af842200cc01884530e624ebc36086eb2762147428d8f1b093a128439e874b27760fba9e2c69d08261a7a60ccc190f8d4f0e06380c90222020a9e0ca71146a291c5108e2513e5062651b8a49144629cc0c489f4a7771fc400483e7013e07c49dd87b90f5a0b542ee884b1bae103406393b8a77f14d452c53bd8d66295a9ddc3e70fe200240ce82430042099407585dd207a1034209914905fe4ee654693b78f8e26dc5a793b4a5434a8450353b594b2288c5ca89f4a7630844018803327620fba9c8d3911f0a4ece29a8a2ca7634ebc37586c1042200cc01880090fe219949d585d901d61ee4010873d0e96090c9b453af842200cc018800d001211cc1d7802301d64eac1f753ad8daa1ff49bcd37914a94eae3f886650bbd4ea653f8e3d15254e9e18c8fdea74b00cc01883eca74729fc5438a9316422f7471e53a1952a2a5c3e3939f95ea38fa721d38f105115667468e43271e2cfc2ac538f8f0a29ea94bca95152e297c9c78a789c8720a44ed8d71175e1b64471c7c714fd0fd61fa8a88869b0d3454b43f594e22a1c52b8a2107ea4a5a1a6ca9514262a0c72190051451084616c87f50066238c1a68fe70a8e0d5c9b882110d821bac204c74926d108463fa82d911c60d342a3937104220edc39884090c6e4a263a69288a73b07746ab539b863e4c0a810c31f05fd10263fa82d911c60d342a393711fce0d3c0708357042200cc0188009076e1cc42ec84c3004e1274250874d0af210240c881b90f7601f43e883ed20424e4c944539995022a245088a2704ab0b0412a528995222a145068a7d0f0a07749445397952e190c53b53958c8629c29c9ca91271b190c5394409806600c413a82bb0812103c6c3914900f94dc63628b04869b238c3a3834c96032a446ab8a84869b238c10882d90fea00341db84530e6211cc1d7802509da12343a0874d270218dc32d8b010f6a4dc45478921103e073c1a6819d03a22a445428a7d0f0a4a229b8ce8d0c6e4e52746c6ad1d192c0632d86370fea0edc2f08357069e4dc40cf81cf12422a3c71b8b01272620ac4ed8d7119e61b749c653718c6e00cc9b886a9103e2a3c9cace37076e2c049c9882b13b635c467986d5271b29ec6b48a08a6e30b649b4c1f10339238e471846f11c61b0410882d90fea114c39893690cb64e1439e93910a664dea9b4c8e30d820844229873126e21274246849b0e7a4e049c6853326d24e469c88a8ea72729e485a8a5ea72329645468a73271f17ec6a3538d85b21fd49bd53818c5e1492596c19d0e9607c2471c2110fea238c7f393810baa144424e8b2d26d31a7434f841326d12cb610888e30fea3f9c1a7881f076e114c3988a8f1c6e2a44539864316594e269c48a8ea717190c53a53899c6e4e1a38cc7190f754e1e5068a7d151a402451153818fea238c7f3834f103e151c10884530bb22a3c1db86370e6238dc596ca9114fa1ab44158bdd0da9238e10887f508a60ebc4718533165a18dc32d9381270b207c40b839110e14e06547938114b14e0e83c89f0a7030edc3988b010aba4dfe2fd8a72965b114c10883af001a238c3da82d90fea1cc42ef8b2d06ae18bc9bac717033a067c9ba537d8c8629ba471c7f50bb2178432d834f103e238c547537b8f861eea9bcc5fb14dd238e4718a58a6ef0bfc182831d00fd4dd653e8a8d23eb1ab459f4b0192a625645a08ae1105638fa471ce37151a47d453942118cca4dc410887470cca4dc410887bd07ba0b643fa8b011fce151c1ab834f01c217643dd84c303221d344714b01801a19949b8821105b21fd401984530e6211cc1d784ed0bb2177c596849d0e821d343da853306ae2c040f8819d033e4dce5478a8514fa296453986ab0bf6262a9b8c7f504be130c972425f8fea177c1a7881e8423084423782110dd61b0433282d90fea00cc12f8bc70e9607c40ce83570bbe177428e903c84bf1bac360866507ba0b6401983b70e6221cc24e849b0e7a1d2c236869f03e2052c0ce834d047a009c088816b060a288c12f8a931512284438dc2c11579097e54687c9137e27045dc888d265628fc4f480631a59085638d819c842319943fa8211069e177c7f383ae842319941ee87f500620edc398825f178e1d3c250849b0422127434e821526e1084633282d90fea3f9c2a3846b06ae03842ec80270a3a06cc42582750f5208440ce5371801a0024239802302ea020c04f80c326db288c9b78a8f1c6e4db29b7c90d136e1f1c55389f6a6db2e0c9b5cab10ffa28fc2fd8a42842b06d416c87f5075e489c2ef87b506ae0bfc10a819c978f1f045e3425f8cca1fd40068731107a097c596c5d90a8e11cc276848d0a49097e41c83dd10e6199416c87f500620edc2618511075e3f9c2a385931f320d5c3dd869f24e61cb403c8191029609d41518a8d14462a3c71b86a9165a2b847aa8a4504be0ff29b4c4c305b200343fa93670bba0d5c1a780e1103e21b43e887470e9a1eec0c888e2a6cf1fd42a384730e8e4b944364b0196021a7441e862ea6cb49cc34f536383ba31ba9b0c25d158949c689b9270a6bf0a6c1f6535d827a013404f535b8d5a30829acc023004a0eca8b2c73322ca4682572c54f15c93cb61e58f2ca6af))) (q (q (ReplayFast.packedGroup 6 0x1d0c3df9070a77718dc229873127755036a0183b708a61cc4a0586372751502e3fa83af15ca1764a04c54d001d500e3fa9402a7fb0d343fa83af04220edc1f1930b0bc217641a7881f27f9501e4ed882aa80b243c63553fd88a61cc49eb874127f94f5e31b93d8a7534f5c2ac882b13b62ebc3e493a898ef1f443dd434d84220d3463b9404a8070ebc9e99402a80b0ebc9e983ef075e500e01a93ff8cca362e98585d898ef0d3463b87f1027e0fba63bc7f1069a0ebc2ed814707dd0d3663b834d1b164fac61d53f9880a1a9a9f5c407103d362e63b83af04224c2c2ec834d1b160fa29ecd3eb1521362e41f8816869b0ebc63b8211261617842ec8637076e114c3988d8b28060d349ddc74127f10d3601784a1093a18dc148829b0066126c1db84530e6219bc9e5834d0e9e4f640cf8222869b00bc3a28453151e38dc826829b053e12341db8731069a1cbc3d689ab152220ac4ed89d91ae22ebc5c187c9277628929e5c40d27fd413602393ca869b126c1d783b708a61cc435487b70d8645540078025008e07241a6904d26210d361a6882b11c7276c6b88baf0daa238aa01c3af261617842ec83e91b1718dc985829b053e0edc39883df0cba211c6c58741151e3a342298e371a0a5004222800ea8031eec15f8a49280229ec9118a54a8031b546108ae12766273c8b94d8b88a61cc46c5936d9d1a3dc654687c7136e261c5c18a8f1c6e4eb26c5d35d005e128424e848d0e621cbc3a287b70d8645540078023004a087402381750392030c182936c98ef0a6c14f848d076e1ebc3d387f10fda1cbc6c58c771ee14ffe20586a698ef114c3988c7727fb18dc9fcc74d27e131de24d84530e6212743a693f118ee4e4a9cfce370ffd362e3f687af091a0a6c14f87a70e5e1fc4148849b076e114c398874f093a12847b893a3273e067c1118317081a102c3e486a7136a362c5a093c0a73f0edc9ec4f718fe20fa26c5c7ed0fe2362c52f8a9714523dc453c45599c7e2a5a1d8c5090d3d08760118025076108461088f75006a156410e86c10dd64fba10ec559042208747ba803507c61fd49a9834f103e151c4af85d90c6e038416c83d905220a5c1db8453273e4dc49fc8e8d0e622a3c71b8a911056276c4ec8d7117061b543ff8a4506f6287a9fdc2c106f625a29fcc46b004e4fde0dc827497371f6c3e88b9aa73f15643fa821d26a60d3c40f85470422257c2ec86371eea00d41f183b708a61cc49cf8559042208747ba803507c61fd49a9834f103e151c4af85d90c6e0edc39886c527de067c5488a8f105630c453f8a9510562f748b04559842208747ba803508de15627bac147027e4fd22accf75052e0a6c017821d04220024229873112be4fe424e93fb27ee067c2ac874d152218dc74683b71056276c6b886d927c9156610e802f05360a5c24e93f7001208444af93fb27f23dd42298731033e18dc74683b70ab20edc54193d70db14fde2a3800927ee4f463d793d0a7f7151c2ed93cb0af14fe614f802f043a151c004849d091a39343d393f78af24f2c9a953c98ffe28cc1b88a1e9eeb1fc4017821d0a8e00249e49352843b08447ba821d0d821bac9f7803501ce051c9fac95f0bb54fbe16c829b27c308fc0ce53db87c6467e1f28034843b3dd416c87f5042200341db84530e6211cc1d78023004a1274250848d27b6051c01a8bc3047e0f8c9f0821d0e9a4fcc49093ef233d4fce31b93f19d1a2a449f2882b13b635c436a93ed9c6e2a3a10ec147006a0f8c1ec823f178618dc16c87f500120edc39893ed1242020c9f7819d033e073c10e809f018e29645118a9127e21f2452589f70a6a350e1608d42a7e33a344db89b5130e2d0436c938f10594fbe3fa87b5103e0d3c2f053ed8c6e0edc398939fa746356c5485289952e2a0c9cf9288a7c308fc31b82d90e621d04362819d033e4f849f5c82b27d3276c5d793e78f8e2a329f0ca8323ea2a529edc2d90fea0edc398825f0bb6176407383570f6a1eac01a8bc3053e0f8c0ce8e4d033e4f6c3a68a911d1a4f849f2ca0914f62c849f1ccf51ad14f8636c898516824dce5908a84a51332445094f75801a002494487af0f6a1b8423983af00463dd42ec52898422128424e84530e624a24375873d0e961d1c4af9372a7834e4c41553b985821f3c17489c1111a4f049dc8063157a280a9dccabd13c54ebe51c8a2d1e42279a9b9c3b7275e4dcc31b8147006a2f0c14b819d0f720afc3d982d50bc204249dc93dd1056276c5d787c9141e28e49efc1f914494f765098a8b157a2a529dcc14707be0cb48a493b8a6e7176c06d803517860a5c0ce87b90f661762944c211091a1274006845308e60ebc9e98023275e0094004803501d60a7c2ed9373251217843d58e4d0cde4f743a681cf20060fa29eed3dd103e205c433874f036a363a9eec19f076e4f6a944c637006a0a7c1db87310f4e1fb47269289006a39340cf93db8e624f6674693a3167e4f629d1d3a315294f662ac8a82a7af26145708b41137a20ac3e48a94a6e7002407585db006a0a7c3f8883f108e19742f08e4d0a66205c0cf873126e54f561648c20a75f4ebc9e9c147027e176e2ed87b10bbd4ebe01a8bc3275e0a5c9e8c7b303394ebe0048035178603ac14b85e10f720672108c211275e4f3e018803307dd4f367c28a36a797042c07553afa75e) (ReplayFast.packedGroup 6 0x5176229945d28c72a342998c62a8c31fc442d8c3ea8bb50fc1db817507ce00cc14b829112be09d42f183651fb2033491c8a2301860b049d78ecf868a24649b74c639a8e29622b1cf1b0bca114ca30861118c60164a2e85330a9e01fc8348ecf151e158c51c836b149541a643090688ac71f244db8b4f0ac551763f8943f209a178c4af851d00660f9c43086a5109605bc20584050f5a0bfc0424ecf9d9e29746a38a929d9f20044e689570ac7158c52c4c6389e6518430880270bca0edc2298a8f18c61ee454687c91d9e26dc1b28b4f060a5172631c7f1287e0edc2298a8f28c60f9c43086a5081605bc202830728ca296c5128c6313ed51963e48ecf136e2d3ca2e5463876e0a5c148827506ca3b3e4008ecf139951863f884f30bca114c31a8a8d0232043c08d8a8f0f8e26dc5a78b831002517418287b905aa0b5ca2fd4110bc55176663945b94460dc4516545985ae413aa2ac37106d6285a55dca3b15122a4c55d8a10a8a728cc4758a449d9f243c5d787c91472283c7678a86a66b1c0c1805071a66a084483892bb0c2a15cc30584f30bca0edc229873128a611843a6874128aa0fa418d8703135a515ea288306a8ab3e145198a3b0ece390aa29c21120e2511e30a9446a8a306e40075335842241c430a85e5266a051c42488470cca12345e1944108a61cc4547944fa7da1ff4a26c9cd289735c4a24c6d514f95106354872f1d194cd683885470fe250fc10886150c2e4cd4a2094470f7a1d041f3885f109614742f18d0501d5511e2f28731288b2a34a21cc3328734fb4a1c5441806a50fe018813f287b257c2f15335842241c43f892bb0c2a185c3058547006600bc14f829705220f7c4af85e3019a03ac99a884b1a0a1d044395335876e1f043de874f266a06fc13a8365151a4fb47038a8ea0e3084427983af18864554005854d285641c43f685e3287a051c1f7860f028e506aa1ec7ed0a9a0034005883f108e2064a1dcfd91ab1504e52a918914fd4f564c68ae116b226f43e38cc714b541c610884f322aa310c24683af08a64f5483885e50e6250ec31b83b7282541c6229821109e60ebc2468c4322aa4f542f28731287a41c4a1dc741287541c62a6800b2856178c9ea85e50e6250043d3800d076e1cc49f687fd1c8627344e387451ae22d042ac88290f0641c2a1ec21118861534279848d075e002ca1585e30f4e114c8aa93d50bca1cc414f829b0e5e50ee54793ed076e390e7468e42a80329748c48a929c871ff44e689c71ae22d042ac86d51c854f56005942b0a9a0edc39887f10bc618dc0a38849108e19945e180350e5e0f7c74693ed280228ec5408a5d0a6a4f52a1ccb830ffa2a3aa15c10f027e03aa9fed13706094fe65068a49210e288a7bac54727fa17721a6c86927f1097e40f8399073611b401342118422097c375834d28563dd4a1b941f284d50de3fa8ae5281250d63fa8ae528221762a15c7f500660a5c148930b12be454c2f0800f069e0384233942aa83f00d428d91538fea153c8a953eb830a07da1a6d41f069a1fb49f58816869b097c237834ca8671c0c685c2d71a150d3612f874706994f2e5448d691421377e6ef88009073288c6628a36869b20e47ba83ef0066257c108930b283e097c37583b70e620d343d687a70bb2178431b904d209e3a3c9c8873f0f854e463e493c49d1f26d45a0882b15210d3641c941f04be08441db8731069a18dc9c8873d0e964f7c6ad8e8ea723084412f941f10720d347ba83ef0066257c98586eb093a126c23687030cde4f2c17f83070f6641342f0434d9eea0fbc019895f26161bac370834d0bb61ecc826904f272144ee51a913b13fd4f7e51e82c927b94f1651c8a9527be283a9c8c74b08a61cc49c8849d09364f12820c40d208150be9f389b71232288c5f58a3683f328ec54b8a1103f2289a41cd41f04be084423783df0fe23dd437586e1076e114c398930b285e1eb43de8847107217642ee895f09ce1444066904d093a1a745468a8f0f8e26dc5a78919286229cc85a8a2d17d62862a18c703060950be3f88f7515a60d32a16cfa3198d507ea0f83e8a85709d4013541fa83e211c12f86e10cca257c3f8821126161eec2f08053284d50a69d98cbf13cd33ae1618ceaa84f118c0074e8f94b628e45438a25058614d43598e8f1641509652f8a3d151628a454a82c328471acc96154219642291aa0fc2110fe24c2c2ee85d9027e257ca0ec03307cd0d363dd85dd0bb2014ca08425f84be0d343fa821126a65056074940aa8231104007434d84be3dd41a687ed26a64134a01c49d1ed10d3612f8f750a8e0edc1a6941107de500ca0e94150b2a21a42bc904d26a61e9c3f2849b2795505631b9414a83b3dd41f7941b806619ba920d241142930c69d193a118624f02a0bc547282e176aa0cca27151227e43c28aa719ee20baa0bd04d0af1505622994138e624ea2a08c34d07d1503651b91f31445502e230800e9eeb00c47ba540384be151c019802f12be4ff42ed50199c6e406451153fda09a4f1a99aca23058228dc5478e3726694eee18e8300869b097c3f89353027e41342a393c684bf0ebc9e9834d27fa4eec12f9403107e502c43283eca8170d341d793bb0fea4ff4a058391103d502e12f9403107e4f4c9298870a8071fd440b53bba7fa0d3410883b7280650349dd940aa81f)) (q (ReplayFast.packedGroup 6 0x529e2fd8a70a92b38d451b549385d2288a9d4ca5d144e2e544fc4f718366067220fd037018e0c8c0ba43b188a61cc49f683b10f62151c2a78c4308e6126c1d7848d004612749d487451d1a3dc4a2586370cba107aa25c5df0d3e04d407553a98a9e151c3d887ab0e621d3c9d486372792197432f865b006a4c2c7268a910f06209c4ed8baf0f8e52529e4d3ed184d4ea69f685df01d604d434f8c26a7474fb43e389b7130e2e0c54786d527914e8642a94b10bb130c69f68453075e176432e8c27951a51b43e389b7130e2a3c71c937887631cc461394ab07624ea49f684530e6230c43a28e8d274618dc9d08eb9104e512c4ed53a38e8a3a3424d849d27da114c398941709622a4475c93a3133f30bc4cf875aa85f06fc17f51d590da1a8c09a817098634ea4229874518612f765ee91d491c70acc21243b1a75211cc1d780230e8a0ec42ec85e11c821f0c68243b1a7521d1474693ed08a61cc461883b10c6e107e5488eb911c6209a1d8c7b30e8a3a3424e83af09364fb4229873129221a7c2ed83b110da107c20e80cd008e0c045489247274650bc5408a5d0a6a3082a17ca910f8e524ca174c318e6230c49d09453879e28da9d4c73129564ea424e94a8a7531fc49f684530e62310c1d787450bb23a3432e8a8d288a1f1c4db8987151e1b549bc4c2788a61274a5394ad184e4f44a3d873127514f46a299353293215e2613d4ad0936123424e874f08a61cc43d787a7184e4f44a3d8f99295e1cbca589497282d52be2298731292e126c24e941729221a7c4af886d02da00cc0b7807d001207b29e8d3cd184f52b4235849b093a1d3c613947b1f3201ec0398027295e1c5ca5894170cb61e7414c800f03724f42a58c51d12bd52be3d9849b091a127400794af0372174ca48869f10da107c20e82fe984f12343a784530e62309c9d053a9951a4e849c993a8984f114c3988c2727165252a56c4530e62310c1d794ad0bb2525e31b9497152152be3d3800f1c9a0ec4929c65f24a552b6246874f08a61cc49d08c271519529e24e82110e62529ca5494ab8bca511280cca3720322a3aa54c7f128a64d4c2bc86672099529e3a787c1091a1fc46218473075e008c01285d90bc2527c775865d15aa358454687951c9a1eec426824503921c4443982a1146e106c5478305203152961e28a2aa7ef01ec0398703004e4fdc00754a386e20d22a50ca4f192e290aa4fc5d929321782a4ed04d0609491e1609246a9371fb49a98f6929330504826548d8fda5232a4bd3a9292b28e453f8a930ece38d45ee8e38a92726dc4c391d49937326c71e548f8a6a30629d4c7c7136e4ea44c391d5079e28ea8eac3cf291d370e06589ad1b8515665418a9723aa1562a48c49d09361a728daca3b236a2a22a47ce3d1465309e3d387af0f8e26dc4da898716822ae4a478e3d184e28eaa47c7a70f5e309c519548d8bb2514c1d7548b88e60ebc01285db0a12149409a8009006a07bc12282a0a82f176c34f8135282d521e51983bf14894e8e51c83cf274552160d58a26a9071854621547b8c16310a55dca3b149a0ee455d54538bb213f47ba54478772291291bcc5928a5390e91b8a1c8423520c23182108ac70c6c18042118ac61fd4a41854d287e11142209447042213cc229874d0e821cc42a6947b290a1fd42f283b7290e390aa44c65b0a49390e54893ed1c8650e44c993caa90f36d41cc83ed10325204a398c76a90b1fd41db8acd004e03849f985e2a8f715343fa947b0f7a178c1aa87ba97cf2f9c0075483a88e1d1c10884f3288e158c3fa83350bca114c39884730a8e15cc30a92bb0e9a1d049f6948327321ff4a26ce8d2899520e169913727fa0c040dc87d7125551ce1699472a9030a5c1488274a8ff114c398946ca8fb1b5457089cf18b22a3aa3dc3e315a54f7651482c127b951e61f6943f828e50faa39c2d90395511ea39846f288d51de5138aa713f1511e108944728e54ff616993fca8eb050c01a5473842251be398946ea8e308f4007546f88a61794a36ca8d18c74efc631546b9472349c512507185fe0c1c16b807e8ac741c42318562987f219461f54679452314c4fd54659f0a28f29c8ca7914be28a4527922513f54dbe30880268ac741c423785629d1f519c51b45638ac6084483886eb0dc21cc424e8f1b09421cf43a5936f0c6e0edc39894651d1e4e42a32c5c50b824c3c9bd53b98a6a29729b7c1470b8a17042f283b708a6197441f88470f7651ac30d94610a722c5c7f283652772013c024832d144603049b753b9876e027c1968a2327864dbe9b7890127725192a35ca8d287a1f1c4db8b4f17064c3ca339469998e29722b1d07108c6158aa33cd271445413e827870300fe0c6417f546594b628e45438a250a6a331c35982c31f45518e08c811b0609158e838846f0ac5517604889e6a84b1c0c9ab53df853e212a2b1d0710dd61b8410884f30bca0edc2298731093a3c6c250849b0e7a1d2c2b193df0fda2b343079425187e2d74208840d04ea517417f829705aa091aa2ed3c51f0a50f651693b31a8d50964388b17284a4fa49e053df89e60edc1f4943d023218d420593df0e060bfc02490628817102c20686a4a87b0fa41db943d27bf20e49ef543da09e5164831456389e63c6c2f284530fe2158c566860f0c365184a2e9463287e0f9c82680332879) (ReplayFast.packedGroup 6 0x4c443fe94db26f21b546268984a7e70f3c9f25311939a271c67994e09bd30ec4a5387410e9a12742398023091a0ebc24d8c431b1a08443988de90e9a127418d8869200652443d587ad0f4e527c2f09311001239026f4c45318860ebc2398a91004a008c10e82bd1bd21ec43178cf5289618dc9f98bdd2929512e621948b0d3d37a66f481c9031a062c00494ab289618bc32d9365854200d29acccf7221149ae3d687d7060524162a3949f120a4d4a8eec0312099174e4af85d3006214449b24de99d9e4074182854f293d36361d88de90e8236326f4c7f10762215c6d188171032310c566826f0dc23c6a6c6c21107621ef43f887311b1a151ca53849d0e9a4d646b5885f23b20c6c42792470c6e49ac2f291dd15022a245088a271bd227e28eed4f5146d37a635581ab03ba37a468391dca9eb29f450694f3944606ac5ea5359876236349ac8a8ea9d7151c9e853598e9a28dc9ac85e5150a283452494e9011223aaa54c19113554d6624e926b8a8e52a26c6c2110762318c3de87f108a61cc4a538c4308e60ebc0118025093a1d346c6885f1776213c42693590cce40bc2128429064e05ca6c6d4f31b1a29649358a811512284451386ab289f06ac4c5c535131549aea73926b13993636a79821d0fe2008c767802529d61ef43f887bb0a66153c6c6819f1d1a513c540898b14b953ce63194f1a6fe2962a75c7b5293e0c140c890e4a94f1d1c1d85189a312295a9bfd37f151d4626a538a889b1b009401187bd203a087442f831b177621341818d8d017240bc215501d860a0bfc190807e9d9f1ee42f08eeb1ac1318e3de87f110ba40721d8c73107621bac7678c630e964624546860f279a183c30a87ed09e617942298b1729d621c28c4c3b11d9e318c30a874b0e7a179437584530e6251848c48a39150e283c52d8a4b287b53a48ff890ca313518456686150bca51aca1e87cf29e2491c8c48a57140652d455e54f1874e53b402c89b7136a2d3c55c856514ae53bea748a02a9db4c3c182524fa49e23aaa75d4eb00b21f1c4db8b4f0aca2962a75d30f286151ae8c48a3e98c73b3c1d88c6308de51aaa74c1dd1b11539e4009455142a315451554e5a8aa532450a546b89e6179437584530e6218d4a728a9314b6331c4ab89cd29ce51aaa72c5e5287a1f1ca7289b7169e2e0c69394cb29cf4c3ca314c639d9e1cc46318a8ca07340e44a94c638c1617942298c62a9cb462452e51b5946e23ac5244cf5a79633d48da54e38b2e451a767cecf29c60ec28f4c70323d1538e546873d0e962a4475c87310f8e26f44da899729c32d04559913aa4e749cc35054df9d723572a6eccc51445536e51d8a310bf628b2a6cca35077e291aa6bc14529ad4e2e9c58a94a9af04f42ed54d38cbe534c2ed52978a662a343e3929729ab26d475c8b41192e29caa50d4a11a8a325c51854d3826a1a8aa67c2b104e9530e3218a30a5db28fc52690b514853b3e1d886e104221fc4a619461102e207c65594cf25da4ebc0868d610f7620dc2ec84e71fb23b3aa62c53f29893b3e398849d094211bc76753af8fe217742f0866512bd3b3e1b28a23248e0334086904d26ba05d4767412b8256035a767c0c3275e1c4476754cf8fe20ec4a61881f28c2151c2a794cf08a61cc424e84a10e9611b47ec8a8d0f9e26dc5a7809f065a4f0c9da54d18fe22154a5885dea99f0ec410892eca99b294c50e8b9513dd530e1d8821125da530aa65ca19216a2872976c667005e00c43f8895f0bb21eac97654c3876211bca6154c986f628aa707c10d1c1d53161a2834907960f3411b8aaaa9871fc41d886eb0dc20844a61865d298a1eac2a78855280653242ef851d006953260758109298f127424d869ea98b530c32e87f107621bac22987310bb21774273904d093a128424d874b29221a7c430810902e2009c07592391ac202840638249006e2a3c19682df060a0d9454687c714b226dc5c188010c0618149df8c191d52019aa61c4530e62530654694bf8f8e26dc5a78a8f14e642d452c54bd8592360aa59c09113dd500e3dc8e4f261543b608b90eca7b3243c48d5375a64e06ba388c3b914910ec61d887ed29061c442a7854709360ebc2398023093a52cca55800f0f721eac3da9375102e207c299873110e20e84a0187451d1a491c54893d915464e2a9bac02f004a090c01887ed0422114c398866710aa4dd43cd54b387621fb43888547075e520c2a78473004603ac2ef86370e6252cc1d887ed0e22151c1d794830a9e11cc01180eb0bbe18dc39893d907621fb43888547075e520c2a78473004603ac2ef86370942127440f8817091a1eac2998665166220ec0ba8d8f29762a34a5e807f05f24522a5ec7310f8e26dc4da8bf50b16021c06194291d1a0a92a5dc0351c9a003a388c3b129061fb4388803112be3baaa5cc1e1296f02547ed4af395e61f22022c045001d52d61dc8a3e8e230ec4a418731291a18dc38894b38cba4f62a56c33313551c461d89483291a18dc3f687310e221274a4d8473075e008c2f094ad27b32a44a2993d8a95b03ac3f694aca95f1e644fb54ad902e20dc68247118e220ec4a4187ed0e8a500e40b881f10e20e849e647118762520ca4687ed042219944af85e1293e500c24687c108e600d401180250e8a444c3ca8d61057a393412282a10e221eeaa55c65f2895))))) (q (q (q (ReplayFast.packedGroup 6 0x4db69b68026a713039c1b1536d8732207a38cc1ab1b2d1c5e10a83b10fea084438b935301d21c640074d578a3e148c39747198d8a0b643fa935301c211ac013823d06b609bc38c8c7e8e2f1cf410a83b10fea174c229873108e60ebc24680250e8a454c77585d9039e1c5c0078d57184f0b646134d578fea196c9c293c8984f1b149f081eb00691c5e3e086650e2e1edc6134717801e1b149f08717297531fe11e819c984f49dc8f34215a6da151c23985d3042a1d34250849d00460ebc3a0854f07621fd419a84530e62309c63f87f91b6a205c3ed88632712535c9e18d56a713020c0ba80cb1aaf2a1412a8eb9150a3a346ab92a10c864d9e41389db12ae4ed26abcd570e12190c4c98b4f299909565418a1304aa28a263fc4530a8e08549b68c2718fe2a3c2a78741001e4fb42e98473004a1d340e7848d075e126c3dc83b10fea08449b380e706ba176c1b2863715221ffc68aceb91a294d9e74685470a664d9c1b287ff139a255c45982c1299531fe613854f26da151c10a8741001e18bc23980250ba61d340e78023091a0ebc24d87b907621fd4108945729124d9c01a83b5047e21a41b185d12921309e10a854726da1d34250849d08e6009401187410f560ec43fa85d30422114c6138c7f18c63a340e785470a9e020c3dc87ab0f6a1cc49f6800f23da1f6c42f8a7d02ea1b54065898d16b24ed29b6c74704294d9e3dc87b50fea0d746e785d127024f828f6c7f5109e229c3328e4f0f353706a428a10842b08546e085d30e623a342998a8d134f1f244d38a22842b151c6e08473004a12341d7849b07621fd42e98745039e4d9c40f91ed270a515c2a787b5001e505c32d8214a6cf37042e992d78e8a4e22804ca811422402451351ed8ba6151c23980250e8a073c1d7854f076208448f6800e9b8312746e05297878a291a6e0c73d1b81085694b87b90f6a1fd42ef852506a6085294bc7b90f6a1fd438b8523033a0d4c2ef51ed8f721eac3da87f5184e47b46e792d727c147b63dc87ab0f6a1fd4a258363033a174438b88549d9f1ee43da91ec9b83151c1d887f508da4b941d882110e6211b46e0854f001e114c94b87b90f561fd476785cf0ba20d74a2583629d9f1ee43d587f5109e360443994b10bbe0384013838d259d37062a7800f08da1ee437586e107621fd410887311b823b3c32d865f0ba22bfc01a4ecf89361ee41d887f504221a7c34e9367083a05b49b64dc18f721eac3fa865d10aa1e0ca5885df01c2009c11e819d03a22a343e489bd132e2f3454245d387621fd410882d30ba63b3c2798573257644dc6e093fca7cb29141e293e49d9f1274767548b85a60e2c9d3547188e24ff29b6d2cf004d3b3e10883b11d9e174a89dc2d30d8a06d40f393e09d9f151c2bc807300f60b4c3fa846b226e009ca38835a8ba70ec416987f50422174c2798c43226e1bac1ad8d1d060a03a476745d3893a174a756c9bd132e3292389c305017a0bfa2e9c3b10422174c8a987f51242114c398913b08e6008c3898741001e3ab41b28faf9d1a4fb453e86d515c2273c6418a8e9d5b0b4c1ad818d2039309e073866729a11c4e89d83b10fea2484229871327da1cc46134713a2763ab4239802500460ec43fa89210422174c8a9873128ae3ebc389800f05a61fd41c5835b22a606348b847138e8a0af443694910cb6003c16987f50d8a00d40f5823f05420d8c38985d10f753ebe3fa8faf18613ab6756913b07621fd449084530e624db29ebc5d106c5493652b8a03249a28fa944d28915293ab61d882110ba6515c89d84a108e6009401187f5091a126c8a982d308a61cc43a78ead001e06d4317948923da1ed48b885d9254a4f5aa2bc0e70cbe176a8f6d3e103ca00d2756c7f512420b4c32e85d90bbe1a7c34e87ab01ce218442a81711d5a06d49854ead9d1a4fb418e87830f6a500c8f682b900b2088c0e894570daa26145708991137a4684756545794fe523c52a544b86a608fca6893ab25554f869f08034a82f1eaca5d940300693ebe3e087f50cba3ebc2ef927527ef039c01a517185a60e2c7d89170a2770ec410885d322a61bac16987f508da44dc9fe835b1a3a3b3ea38872c8ba70b4c3fa84e7075e44dc375835b1a3a4ff4074872d047a50421d8c3b1294e174c3f69483102e207c3ec88651d9e363ca7584729d9f174c3f694a729060ec440f83a91fb2139c767881710c61f6c6c6874d227631dca4f94a9268944ee3a0874d15221cc42998e8d272652544ed8cf311660b2489d53f3a90e4f922e9c3b10e82174a719c0331c65464e1649192989b1ecc76745d38ba636341d8874d279a4fcc626846b07621d34a53831b0e0626b49fb857328ae4aea9fbd3f3189a11ac38183b1063612742a3857900f6241401387b305fe098c13493f6a4d71eb43eb926b04de0c029f9cd8d0ba60ec43a68a91294e114c3988eb9294233d44ed8d7119e644ec71e93f28ba70ec43a083b11b1a1d342e98de8a6232b7c683890c8ba7313423583b10b2a3e64108807b004e174c18d870310d2400c21287ad04d20bfa2e9c3b1189a16547cc8547294e51ec8a3874d09363634229873115224fb474689051d72174ca0b8637104e276c6b88cf322761b549f94c4d989a0ec43a68d8d1bd320e45484c4d8762529c3a0874d1b1a1cc46f4845315224fb47468cf51d72) (q (ReplayFast.packedGroup 6 0xd8a041c0cb001600342a68441088a30bc1a880830bb2176ca1a87b30fe211847fe84630e9a1d0431793cd272636cc01793ac9ffb142424d8ffc9b6703ac82690f7004243925eec59d228d0d463f6881f102e17847758c7706a243da041c0cb088230bc2a6800d00160844229873101062f743f88c63275e199ca4f8e4121ee00840848463093a1284230874d0e82072481793ed26ba030c9768305057e36ca976ce8d27da29f436a898d16b2288c92392ed275140be3de885f085240bc4264cf5a9e246d25eec0830c6e032c61784530e62118c3a6874115224fc467a8bdd11793f960df91e89937148c3ce40839936032c220854d0fea17840708eeb0c6e30bc108941b1fca4f24332803508c2020a7d7c2d30f75020e231800b08a61cc424e84a108be1d040138faf04760d941ad82d326ba020c0618196a5db4dac4e68d7112ae38e497694cd27062952a0dc0cb088215343fa85e101c23bac61782112792199442f80351c7e1d34a4e800d039652fa9e4cc9b019611042a687f51dd630bc9e4941b297552fe22f9496a97718dc01a85230e9a4eb6222843f001a503c54884530e6222f44ed89d91ae233cc5c193cb08c64fb474693aca7931184065535b94b21e644fa4e3f85a60e2c18d94ae9b674efc9ad8a7c9937032c2a684410fea3bac32d8035042230bc63185e101c2326c63184530e62118c31b8db3245e2a426d9d3ed13b635c471c8a7c993718dc229873110d2527471f8743064a0acc6d98c9a9c7f4f2471f54af86b60a342124e3fa93a00340058e3f05a60e2c8b8835b04c6072271fd49d0c6e00340e58741293a114c3988c9b08be0d9471f549d8dd6119ca4bd2e91c7f38fc01353c990d2002c2ca84650af24f2411d80269c1f383c72051aba1da46aa4b4c2c112d14f2697491ab0f5a0d6a617c0cb088215342298731185e17643f6949708c611849e45497801611042a68509298d30c687b949c985f032c220854d001630bc61887ed0bc23bac87b881e986330bc06584530e6230c43f88463292d4b861b2939e9863032c2a6873118624b8297ac7c125e952a665f89eea88f31bc4f5536da88e28ca970c0cb185e118c2298731292d30be065845f185d4a2650c81ab140530be06587f5088215342f080e126da30ba8f6c81f08ca4b82204c7c9136a2d046ae8409105530be06587f50a9a1cc46178c3188c611846184c2f819611043fa854d0bc203847758c2f08c2117c398845308c652a401a87f50422009c11d8745251247b4169948fa26e0d6aa26c45f004d512e71f947306b547b600681cb151a18dc3e489b5168248bc8f69367871a38fa917d2a5105547b601a865b297d38fe11d94ce985f18dc3988a8d15f730bc4ed88bd1521229e1e28a4a8fa3300452244098f0a4a5a10ac7bd109d065e5118a5929e233544fa40cb819608541d887f5066a174c22987311c7e0d940cb85d90bba50d46eb8afb12be0d4c3a0839904de00cc20493ed0e9a51349cc44098dc210220cbce3f019608541d887f50ba618dc78491530bc23bac0708351032e205c42b87d10fb21f6c96787410732009c3fc833508a6027c235808309421d340638a8504aa3ae49b34197876238fc3fa82151e1217841a9835101c23bac06585d30422512c3a0922f0f7a199401a92cf23da065c74693ed06ca0cd42298731295e11cc012874d076a217ca4788a6a95f3a349f6836508a61cc43a6846b004e09ac150948fa7321e0c9cf89cd1ae233cc36a87178e2e52166348a08a3db1fd43de92cf0e8231dc8f6826f0e9a073a967c6e10f7548be0658e3f06ca1d0431b84530e621d1c64dcc9b1d72209c4ec8b83273e2a3a71fc0cb042a0ec43fa8211103e38fca1a8dd705b24b3a71fc7f51e12454c7758e3f0cca003c16c922f006938fe3fa8f090bc20384775863708a61cc4a2582d91b9e0d6c11e823f0336009c01a851f0a46196c4a2874727da11ac5478e3f276f53c43fe503383ca0a8264dca8319362a5a38bca891c7a29ea065c717019640cc1d89485042a1fd41088731291e3c242f08eeb01c252bc40f83b10fea085410885d30e2e032ca429033291e3c242f080e10e623baca578399004e11ac1c8835306ca128424e862f0e9e114c9c28009010618dc398865b006a07949ae82a104424f0c0b893b6a95f18dc16c87f508a62a3c71f939f06ca0d6c11e823f004e00d423594a98cb64f2271fc9cd138e35c45a088bd1c7d523e16c87f50e62375c11e835b06ca0e64a548a8ca0670ec410a93af01c2039ca4282d90012032c38b87f50ba608442298731093a1284a4786370cca197401a823f06b60d94a5d83992066009c0ba846b01064ede9ae8a2301864edca578a5aa9770b643fa93af01ce523c3328035047e0d6c1b2845329522a4c64d8a7ea9534fb47028a8ea91f0b643fa84531bae08f41ad836507323ebaa26d44d273d032e1d887f5042a1b84a4282d90f761c5c06587c29baf1fd42ec85dd09ce038401340cb87621fd410a86e1290a0b643dd86eb0e2e174c10884530e624ebc07380e1291e1764332865d106e4f8401a88171b9e07941b2849d094211bc2368dd7151a2a3c01387c7071a26dc0ba832d169e2e0c0658ddf2999523e9d780e10dc20b6437584e712be009c019823d165952161d88215286a512e7849417a2a6003a9dac0e9001d) (ReplayFast.packedGroup 6 0x2b3413781bb0a72458c12a4a0f941e4d94512860f102e219c5768a4a9abf1d2c1fa80830dea4d9475c862f0e6225dca3481bb03162b3440b9385103e219c1cd82bd004e1f2429789b509f22d042618d5f27ed51a637a936512ee18bc0e3826f103e14e48b1860f04ab21c40078977038e09bc8b1854d155e0954a22c3db07b200d2576c1dd1ad20b04576900ca7ef0b641b182a127ed458e16d9162a6cb24840e28acc84ab071c134897704aa039c9b243f595220fd4a229469151a0b4c75c87310f6a1f244da8b4110520edca0d92b0a88b5114a34c637117a276c5d78d21151951161fa80830dea2a3475c87311c365112a2fd2bb0af92b6616980e915b22b92a22c1bd261606f4169941b038a51142ee85d901c2009ca27c4c5001d5116398936f27071f1c4da8b4127050fd63a583f4a87b15342ee85d901c2131401353e98bca12c42ec43f58e624e041fa87b50f6e4ac4a0d863727d222f2a0dc0e915ca3f041ae85e325764dbc08d84e90c690fd639883f5282718dc2e043f58e624e0404183f501ce1bd44bb825505b20d8a9c0ceb91c362a321fad3810e62020ca0981c705b200244bb835b06c604341d8802728762a341b281c7031625dc31783f5006a0a8420d8419283550ee2a392bb0afa43f42ba541ba8362a3aa10d36f0945506e39887c9136e2e0c4008ddf0bca128c53943f581061cc429584c307ea4aec7d2541392ee3ae4317826904de06eca008a8ca6cb07bc9b254019c360d6c3dc82db27e707bc15093f1806a2abe557800ea703020c37a4ead871a373c63f43f58a56130c27c938126de11d41fa8ead0f8d128e35184a30d4109564bb8255038d4d3e18c934ea7ab1ee41b15103a20618d29b7c60d26dd4f263058574a7330b4c2a3800901d22b940398ad90c264bb60e293fca5af3f0495d42ad914a23e41565277898e003a91dc4c700694556074835c962f009491d471b8f9226d45d78b410e352b662f184e9226e2b1e68e8361052e090238dd42114462c8412b8a888dc32a245088a930e36289a246ca87141e292c512908716410ec613783b484ab09bc1af4083848e1d0404142118a9a00d407385e28107020c108861528dd084612380830bca08443fa83b10e7a11843704211810608441d885e508c251fa108c48d048e020c279825504224aec2b992cf25ad262e9be87d0891b095456c808286a34fb442942558e7a091e12a821124ee1fb49768ac724ee4bb461d825506a2020c279848d08e615343a683af0fda178c307861b159a003400591550bca114c398939901d600bc15d8247279a2c5c7ec8c7704ea0afc0cf93c91d1a1b644c2888f13163e329e4d3f315054e661a8808309e61234239854d25da49dc3f68acd22aa1794229839910323a3463b82bf205e2962976c35128de020a93bc083091a1794229873127da3a34a3e8a7c95b31794370c4530e6250049ea8e3d282512362468463294d174e1e78fc4891b1d1c10880830ba62b342e487f504aa36342e6848c8b931fd43dc85cb1f8112362e484630ba61fd412a85e301d249dc24d848d01062b341cc87f50dc20954279821115b20d6c292823b25d9174e2e4835104aa020c279821108a61cc424e849b08c61d2c2e985e52732530497487f50c22009c80f886120d20d6c198826108494e66a008a8d28d61f244db8b831a97315451145c98e8e1722375d13705a640722e4c7f50dd6095404184f30422352c566861b0c1e0e6429c8871292e123424d862f0b924bb623187f511864bb26a5c7f504aa020c27982111a96009c070811b06ba1ee416c82db28bd352e3fa825501060844246849b0c5e352c2e4c5250b9217346c64d4b8422020c23185d300420d443fa86eb04aa13cc2f284530e62230ca008d4b292e4bb601a80e70196003a6a5ca8d1a963ff64008db394461c5e1bd8a488ab3077450143518ab23ff46d98255010613cc97685590fe208443de88550f06085430a92bb0ae6151c2f284530e620cd496784610e9a0d4407493ed24ee31dc363823d06b60d947469399100e27346b88cf31c7a1c5a9d6c9032405156604192ed0c1618542f284530e621564a1c89d927074e4c45e536b84d60a82976c7471b654b3e9fe82d304c6523a6d9c0830c2a1794398846f288936362f180cb1f820b6ca0845c1941a2a140ee8b0088834ba41af42559b66020c2e285c109e609543de8441159a215c40c83991b1a002c0068445287540be66385351f4530be5068a5914fa513c511444184aa08446d98c630106171c2e284f30bca114c3988c2f0c6a008408a811b08821d343a0902f14fa3a349f686d5131a2b845ac89cf259e46d4a3452cf94fa4fb474686d515c2273c19a835d05a631649cc4ffd88c236327b7c461159509566d980830b8e171427985e50422114c39892cf159a183c30a8ffd1c660034220874d0e8209541238c3b05764f347ec8275033e2a144c58a5f149e284ca1e8a3c93173a349f9898b14b130ee4328c3a84ab1fe431b83351f82253c15f8a8504aa3dbc52c4ffd8106171c2e282111ff94b3e2208db3010618dc2f284530e621d042ac88bd287227627fec351076136ce0418c2f28dd2be61cc8af88883118c2204c2f88c211060418211076213cc2e3912d0b8a1704220847315964b3a220c5c70b8a4aec1a8c0cb15923f02065c2d9047a))) (q (q (ReplayFast.packedGroup 6 0x412c3b052d78b8e4b5aa8bca4514de542c4f85515949a29dca8589f8aa27002c006844f1ab1544691d84c8aa1f29148b98a32a5f314d497c550da46e536c9bc876722e628fc94a8a42aa1705646965509949a28ec513836705863d6aa83c65d0c2205b43515505864610aa9e3d4550ffd49de0109276a7074f1c01351d58f5a0c02838c3e10cce2142777ca4311d628c2055c0ab1521324e03b91ae98cb017c55f4c5798da22925a4d20d1781095630a85470fda206c40b83971fb213d4275949f20b502ae12a80ab14f925ce6328a4481572a3454280ab270515962bc8893291d02ae398825512e641c48ea874f0156288c35587ed1692159443385931f3233fc906890491272efc9a940ab83ea1854746889314421f2c4db89bf169e24045dc80aa8acb3ae42b248939d72288c2b2ca590f9626f46ae8997192502ae4f985e50c2a2b343078a57049229c40318c5721a615941de8eef08b2224c44c801502aa02aa8ead1d515195406566880f056a10928eac2550e9e25cc8ea950127071cc49c155018646005c307886702de1684251865f22914756a808a8ca39f166c2ba51af8a8e473a8a0c643228141c654689730fda09543a787312a020e8418b8e8d1d725414838881f0eca36948d787c7115e0bfc4db91d51899541674683a12a060c5c3f680172a0a207c6d291af1f620bfc18382d7189a0b5403c800f24520ebc27584470efa129c15a94a7017207cc14d8422a35f1d948d75505862e0e8456681bf056a529c17f82d503e60a6c14a8425101e09d2838c31707421854566861b037e41c2a81c867197154063988b48a9ff130c2628486a9fb0edc85e54fb8a62129a5a4ca85169229224b9c9731521537e94c92baa65b2e0c3ff9187125a0df444e817f11be06ba4b9c25514fa25cc5424b2183ca4cb24b9cb21151d182600f89730c112c86546873129be2a3439887c90e622c82a7cc11102260c02a7bc9e713d223ac4fc54f58c1a14bc34e54eb8b36451a830c89910f622944a5c94b02a2418263fc2d918fd3c660a38f18a9c30b0435581ab1ad23b8c4c954d1852e0d72a67c2c3111d330e2ec8cc30bbd532e11d835aa98f1a2c0b792fc85df0bbc4db54bfa5d20f642144ee3930e240477154bb801201faa53c317037e088aa4ecce305b61eeaa47c5470ae951fe0668ceaa8fb28c41618a1ca38b04048e2546f942a3dec50b546b8bfe1dc43fe5469872606fc16982fea8bf28c46938a1ca8430c8c0b7842ca83728d44758a46a4e30b4c9388026a8273f6440d467b8cee21ec27f894b0cf5433e16d941aa1770f1c85d414f803e21ec4a88aa90a52053a33dcaa90a52054433d4aa59ebe2a9486753c7a576151c93b807b278d456e2f28acd0abe19e433b824922b550067ec881e99e32f7c678882aa7ff22949fbc67d1e8f252429442859e8e20a413e82850401076e0ed879123414fce27186d4a323009c0b69420a2df270444689b717060dfc8c88800a0d72e0c4c3877120d64af2154c2a922dd4f2627087fca30b0e0c8c24cff8a8e164c9e442478e62114c67f824691f721ec1c488fb1551474613191d0a177461c85d53f18fea4fda8cec605204e20027d6c4590ee21b52283c507209132968ce87b90f663b72590c9b7137a26d44c38b83132e2d048b08e3d18b2320c65291b11642096426f81071f5946764c38b8323394fa609a810902e1324e652850b19261f244db89b5130e24045a08797190a2c8409982851f5a2aa403290d3077a389a9eed05b0b362efa76ec99d170631649f48b0284ab2a4454682550e621fd476e425584aa2a429c0c07320b509565468255270137b65598a36891b00c432f844c84ab123412a881d0736186c07087311bda2a324eec9a113b937b63e489b516823ae46ae93730c6e0edc6f68b76891b2a442468a8ca797166c54f448d891a4e063988edca6f71ad43834edd946e3b743e44a9f8a8e2a7a76eceb91db949de2a3807b28bd413e1b882c306853dfe0ed8f7e9687151c30594e28dc3133c01346df8dce091a25fd3971179123624682550dd21b9c36f87310e9612fc3708a8c897f0b4c5a1877f004613ac27b9153097e45c25a1c38b05a6009401082671b0a458c82783db07b2151c0f88c7f27e11b865a1877f004613ac27b84f115223ae46db8a911d721b825a1c2d30726099c1ad83b715221f245a19372897f151c9bd448d84aa1b9c36f8731091a1d2c25f4d85871a1c6e133835a897f18bc3b28a91270249dc3bf84cf09d613dc25f94130bb112fe54785a90f722a3475c87c91aba26dc38d8b83133a1ffc1b281070caa0d6c1178a2307021d7c3ae843b1b0a12fa93bc025071a09b4133916306b611043dc82d901ce4fca8eac4b1114f26743ad448d84aa1b9c36f874b0e622a4475c848d0efe008c27584f709e22a346ae86370dc3176c37093931ab91b86436869d0b424752246c26d04ce09cc3178a91091a4e0475c86e106be0d6c07382d928011c6e4db89bd1706265c3fe93ca8dc3229c54a448da7ba1b8438d848ca2ab13248a94e1b81c20ed26afd27727fd2b964879108941f0d5426385e287eb0e64566425595222a3412a83f50e62283c9c28acd07323ae470d87b722aa4ac2507c60f102e219c50786370811283e57292b084ab1d2c6af8a8707ea020c37a93650c5e1cc44bb8a0f270a) (ReplayFast.packedGroup 6 0x310c2a684c6aaf71f9421695798b4a05caabbc00b0a9e42bc2f153118fda215c10a88171b4a4c42abac7ed0c322b347ec82711031177e0868113089a177c28886a2aae71fb429c95591fb155c665c860f0fda3cbc5ae8afd09e2534c661556f94b24a940c4556d998a2a0aaabc2472aae2a12ab3c7ed10c6183c65c88171fb213ac27894d32a49555e3a69556a6234f4c66150c58fda30ec432831b1e5e0e845f09307159a474c7e4c27125323f2417f46958d2a2a127e4c04900fd1a5612387470d29330650a94dd14511a565478a7d0d2a091c3a68cc12ace4f342cc86ab0fe2151c3988a37141a288c0d582c31f92217c8ec821513ea0edc9884fc98356151c52490c51f922f52ab3ccff243b1de40414fc98bca1d94041857499831a54ab38a7d048e1d343f887310d561ef451b921d1f92217c660556b9706201290ec6ab146e4efc5068a2314920b0c90e54f3946e2834a7894f2aacf091c3a686951bd1548e14d81f29737548c4fc4695848e1d1c34a466d8d8219b234ac2470e9a1a52401c7bd2ad51a5634a8547048e1664aab87bd0fe21de404192772a0e4f2c2ba857b0032179430980732aba200c1b29567001e2e6cab5c2151fe2212aab3c7f1098e14c4253916b088e1eec2f1942b1ac23fbc42a4803a7da2a3c40189cd121e553451b555d863635aaaabc73115224bf675c92fcaa0f151c30593e38b2a15d234ac2470e8e1a5297eca0d27c637b2935c2d5240932be04e80568d2b555c3bc8083195e091c3de87f118c621744258fef24422c2caae85170a3a49ac18f87e5283a1c0ca83802719860ad434a842ca4d7474c2cf92fc995f091c3a68a371d1a555c12395690b3e21a418d900329ea1eac3d687a723221c0c010926b05fe09a4212842d279e05bc0b3807f209a002c6575557951e28dc123874d27da3a34aab8a552aaa29baaabc2472ace2a44398956b2a1a2734aab8a58994729646518a72aad71fc43de93ed1d1a217c18d884b0f0655aa7e4ca0d189e3f22ab5d56b2aaa29caab5ca03194a3f22aabc6ab2aad55a65068c4f14922434a745567946e49a653e882314b229cc9c992689b8701e4190859d1b85559667b8312aac7062c0075269a4d238d2a50c785294155861e78a2caabf4e3c541555d8062008c30684c31985305e60b8cacaab7151c30a8da0aab31dd430c8816a0e33fbc8384bbd8bb22ef42f1555785923c5a123c247151931960328c649f8f025402f8fc6aaab0b24922c5fb24891d5e164836b22e60ee43ab55518eee06ec37a5549837a4c2a7bacacd101e071437a4247848e02ac9428f752a925542aa9d05b24ee20745cc881eaaa3518439887cf136a2ae4aa7ca37150a553652494e91419552e01184c8aa9302ac12392850e963dd2aa1c06b001d54ce30a9518a50b1fc442c860f207a3fbc94287ab0a9e32e442790f72a664882942c60f10b236827bac731250a3dd2a99c51d0bb54a1629987c7136e3a341528a369eeb4a147f780ab0fe21cc4a998f752a7d547e0848174a50b1d3c746824701561fc4398951f2a8654cc3e389b7136a26fc4ce8ab917724a14a9d548d85924b0a942c5d9291a3a347ba905b29d600c402c9545250a207c1b28a7314921c44aa3d0f913e94a16258876509d61d6c264842f25094b56523950b25a94a165428a490f0e4a12aa2ca311456542c4f3554390b60c5c983884aaa5f28b49d9855eaa3f3a3412380ab0e6254cca468da116ee216c06693dd248e547c51b952f06ce4b0c51f551f946e1f244db8919248e547aa9bcda5103d5076018941caa67091c30a9542aa5f4b0c50c44c78062002c26380eb0bc554a6137810d004d40f63078859207a3682a8fd51f06894f769ee948ea7e7137c9f95527943e1aac510551faa4e52d41dc936d2a3e291aa93ca33146a28b4a8fc6ab25855246290851d08a2003a88ac861222934865c194f11d1d091e12384a38e621d2c51b84a30f91267e0de800e89472a14a8f8a0c86a31f1c97c89b4848f02ac3f8899f048e550c3058b692922128c09a9526848f2a3c398953701561fc4a9982470f360d44017952e848f02ac4cf87f110a229f469089b7130e3a341a882472a5154ce3f880312a663dd21a8c73106a14a161649284933f267caa1c7312a7f54fc3e455418d364522a9fca8514fa26dc355953aaa7b04e40a180c8aa77313c51b5539946e0dac5245537a7da1f244db8b83276d54d618b81b5060d4cd618b9334989f4efc152499f8ef2020c67f8a8f27da3a342a380ab0fe21cc462787832a661764258899eaa674fb43989532989f21cc3bc808327da151c3a780ab0fe21cc4a9a83e110aa1eb43e489b717064e7c3fe83650bca313c82d8575026a166c5df83170846086417f5535a7da02ac3f887311eea54ce2f28852aa630ad4211552f8bca3dd67ba9518aa5b0f8401a552b970628dc8b98a48aa531794a8d55278a8e182c5b48593209a15daa92c02309ee330aa91ca5d18b6289aa90c7f107ca003c867c54f219d547e35989b0aa3b13a42f1544794ae1564a23551b989e416c09f904caa33313c826905aa6530e2ca459328a097261c5c1899d20954be651d92f914b926c64da8ab9137a265c4db81dd059226c2996c4df04b2041c1c28f5d0aaa4cb2825cc591c7a320c3b3916109be0d94083825906b6226411789430eba)) (q (ReplayFast.packedGroup 6 0x1fb410a8d77100648847f78ac318760c941938c450802145c28e95250032206c25487df2856520c2a685e2a1eb28c45158a15243e279a83accf71d9136ee3778dbb08a13e1e83981c3045a08a415981f2843b53a45034089848e0874044831b20ea3e1a7fac4eb0ddd3e1e123821d01120c6c3ec8a591f0e28dc7fa8a84991b15046465073837a44d218ac70506293fd629a939305922c927c3c247043a022418d87d915213dae0e191331e671bcc78bc463261d3b0e27986ee8fb31ef442f87e2811308743ec80888c134ea426f86088fb328dc3ec8a91048e21a4a6e8ad1864a41ca3ecc24710d23b0a044ca8f15a21b2404487d89ceb169493347d9a48e1f6478b8a348fb339d452c853515223ae43ec4089843a2b4412387bd0fe2217c10a884b0fc62e2462283df064e0064923879b1446145c25484530112256e1b88a3681130c9c044895b13e9022652994470112377a73aca57231229c45108a8b0c8639d278bca31276628f4780c6431649369e2d18da6843b28dc524821d1e2e4efc5428a911d7235144ed82c921e91f663ec8ab29d871ef47fc4da786521fa2489ce7b1219004629a8159012232844868913169e2ee446c8cc701521634229801118f90876547821d15091f6673d89d88d2b564462a421d95a2091c10e87d91d861a5451894db147a190c51593b31c76276c4ec89df12ae2fec5c189812a5e331c2c3880121c6136423d837d1f0d1a561238ad1043a1f6476186950b4a0c843f387a90f561eb43d391331ed603347808a4314f2281c1b58da727b253a2780cf330bf63c044754f6ba5061772799c5fb149e14d48ba8c1a8d2b091c568821d0fb23b0c34a8f33148629e429a86b329c13cce2fd86951e0223ac29a8a4f0d66190c4aa4f0185923c02761ca2d14a628fc52f83bf1792276c4878ec30b4a0c843f387a90f5a44cca774ec38b5e28b23ecc21d0fb228c4a6d8a3d29ce190c79989c68fb308741238f851d86169419487e70f561e9c3ec924728aa3c043ff94e70bf614d45218a7907721acc45987529e0327344e38b4129423e3487a47d994a61f642f28f009d873b0c34a8f6b28fa51545218a1d24d229e27b5c5fb0d663fd234ac9ef13d227ec2fd86949d87294c51f8a5f143227ac1df8f6b1d862f22690c3211be9087610e8a3691eb42d4a66421d8fe21ef4568824714b20874603958d253644ac47a83291a422434aa6558d8fe248b43da8c4b0a62145c902529b895a12bc7e78521240b507442a421d95a21ef452c958d0b4a1f7447a821d0f72153c2a69205001d08763f8866d048e564c94d821d0f6e0b5c6b080230042043c3bf95950bb14a6e2ee85e3162e13a431a929b0efe046418087b705ae5656a0886eeab271fc40188fef10aa04fca1f85dd0bc62c5c274877f099233d635f86ee91eb23d4299924719ea564687a89cc91eb51543f888f51236491c67a8d21139a249c4818c531c85246e1dc89e891eb23d49239455068a0334ac848f5923623d448789d329ce17ec5218ca113dd564692385dd0bca539c4e6853521e9563e1948df48b5f52d42d7558d8fe2200a2d7ca53147e27ac2d7958b97623282568cad1151d3c5e1238cc18f7a21747fc4ad194fa28dc78b8ad11982562a75dc8690b463aeaac5c869048e167cac587e915160c6c192883899831aac78b8ad110d2091c2cf87e906360c94923958b277e33043d28b67135e2832ac5c8690b3e1fa43de87f118c644541ef9587881614b401a4ad194fa28dc5688a84a4ab49548b94ad195a23c5c2cf82472b0e562c00b843f065256243f3443f8d2e10fc25755898f4e1eac2ec85dd075e4d74ac4558b8d5655a2ac4c59f002e373434d84aeab0f2b4478b859f048e1fa419483211de52b465688a84ab0b0dac3ff89cd121e3282ac1c7bd10ba1f82568c6ab1e2e167c52c82472b06561442e87d515a22d34ab455858d5629641239585063e55a2ac2cad10f7a1f82ac1cf170b3e296412387e910ba2b443f382470f561eb43d3821d0bba178c34b9581875e12942238519090d2b465488a4913ea2b44511557d88ea149c252547b9d02243221fc4ad087e51ea934c3bf2a513c1e1288f0706893c5e5478f1724d20c6c1938a5929e255f451b5269a4d23c5c3de885f048e1f8a78bca8f150a29f45398f17146d4a0e2f18b1709d24a6c94186349e2f0b2452c85fb236a27343558f169f970b247e594e8aaff28ac5229455191549a69348a84a3e70b0c8f9557da48e288c4fa8e8f06e2018c7885269951e28dc9348a90aaaf22cc12b552980c63c9e7938256a9c30b24496890d22d93a6674c89d8843b4c441808303043a54a273bce771ef53c062ee80cd0bf6297c51f94b50592300c1b58f00a623011c085807e95d30afc3d18ae906013fd67fa8a97149e27ec51482c320f13fd698882c31fe94c465138695142d3fd69889397149a3fd44fc5311a9ce3c5c4e647d994ba297c51f86958c86493a263ca6f14a629e450e8a070e6a5382123c2470d2a1fb426385471b4618543ec8579120a15d2263c2470e8e1a54aab9285048e1d3434a82472aae1fb442b84c710053bce5068a37150a29f45118a491de655323efcd052aed06260c48a58898f555c34a87ed048e215c10a8d770f7a30ec6228f2f07c2488428e851726222b3440a826d2af61f7c1938019094e) (ReplayFast.packedGroup 6 0x388c58b836124fa1322986cc0318123152934c59f0e8e1fa28cac097296d431651b8a850d66022431b9195218a29628cac0890cba2a428c2c59f180d431629a828a985b17ec5a78b83185a42d2758c1c320e62b0e1168229051e07ca45fc159194222fc696418983122a32167c15902ae019a0c4ca85059e06243598a23146e2b0c5398a9114b214d47584ac381121fc43328667158539de61f90c49587217caae87bd063600d41ef884d052610ac21285a526450b3e54286b3059d0d3698689da859f022431b8189069a295c51a8a470a6a0b3c73b8a8a859f295c5388a47146a022431b87bd0a6a288466782cf13e62a2442b91d2869b28dc0c4808914b20d3431b8a91158648ba1a6c7bd069a215c5118b6b2ad1336e66789f0869b02243de863706990b465a78b83125a336c57442cf8bf614d447589cd13a2255c5fd88b3130242d4656823305a20b3c883867910ea056445a80669e0305447ed434d951e55a429a834d16e6169429a82c912aa223c4f789e9138e46521a6ca1d0bf649a20c4ca8d285606241a68f010d6628d2780c65d1e021acc54588690b3e331479cc3250e9a1fa2780c7a10cba18dc780886319720d943598a5715163ce466289db1206314c783cdd913e53c0632e86370d662a2c5238a8929b2494441589d91232383e3aa904e807300e4806434d950a0d3451b4b9393b62b4616088b2869b50ac0c4863715a21fb43078863102e206c1398b93187e2d7489a84f509e2196c2cf86a7069a10543f487e50e9a1eaca5785e1090e002c7074b9390c61fb43078817103609cc1b282df0756044c08b8a590a6a2e4a74cd2150fc12e4e16187a5122a2e4caa64cf186561fa25c9ce7526b52b46a158189151e197431b8e9914b221a46788ad1172637643a3956c97271d345c94ad190d23aec5688b9386e20b0c16f8cc51f1a2e4ca334cf185864efc447892d138e276469391851f6a180c6788a909d7f00648a14e998ce616a475f85351d322a4275fc2c3147e297c52e8367249e0efc9288f7b09c627645c189191e0d062675f81888d2b33a45534189950a50ac0c486951e02296434a94a905be488c7c254a9858614d4496896124cd1a5634a8a3697a7316c5e987fc8d2b2964ab3885f0cce199431b82df0d2a3cbc7298035187630fc42f87f10f7a0f7c4268293085610a41928b5d07463b940e784eb2806178468290f68d2b14d434a895513f11a5629a82c3125a258434a94a8aacf0c9c2d28d6a9fd3316c4fd46958a6a3fa20c4ca3728560b7c34a8f850312488e2d280170e9a397433781450276373274cce991e71062616f818915211a5634a92232ace1ef4547957190ae2e42ab3ca8f10ae0b7c6ec8ef2a44750ac34a87f114b218dc54788572ae20b0cab3891b244555c64f487638f321d8c66a556786ce1e62780ca3d05be491c78046958ff21a5452c85351fd229caaacc00b001a0b72aa9c4f10a611a569d98a2b29b60b0434a55518a7e11e46c1552f8fda259280bc899202e21d2925c4ad249612baa94c0650bfa157aa80c0650abd0eee29b83baa9df0deca94496b8e6a25aa44dc78d11354da616c93689fc71adc7f153d18a8e4f4220fc017083d526e41193c0a5a300249684ea39d460732647c863191d414616090509eeb3dd4a4d53b18c2a4ec2405c80b1b6950f63fa943ca98f1fd48674043858e010a4b2c86712c9437639a90dca6d34dc49b454c58f4653126ddc6bf1b754f469e8857493631cdc4d854ab904648ba20fc59b083d4e16a2b94aa9b1b1fd46c652d1a5a203c2811c7ef27093a8e6ea90229b031fcc6c04c8f8b2a3a8a349c47b191d10fe349843ea95f1a3ca6353dd8c2a4f72a53cee52a01526e3f69552a3db1fbc8f653e187b252ba563c2d3158d3ab616c8eaca763526ca4752eb8d8a4ec240ac7f325d5202e40a880aa55f009495752d78e6646c25f2c5fd17c93efe1698fbe9eeb3dd4ab945c58b8a4b5a71fc3d91c7d2abe9858aae83b71cd40ed42118fea0842967c025259d24162b98904a6ab0b649f0528f8d664d52812c00d251d14ee2f39024808714ec0214fd58fda3f52649c617192544563319114a9470ad4a5352718fea49c26afc7f11abd2be63f78af8a83f0b0ca51539ba83e45f2966c2d527354aa62a592cca3c31af48f0528789ee4aa293cc6c124f149d62a392869c071fb470150f18f8249d2209c41321e140b63f5902c9faf1fbc7eb45d3866a174aa6ec6c12aa140f632e903ca91f1854a4754a18fda5562283c4d30a0d458e3fa9162987f1fb461f54038f6a500a98ac2d5262924863f78920a093134c82451138f82444a88fc135223d3b961398ee49fd30b0c2fd8fe91a4d51f6191913ea88f01942fe8cac82a319140a88678a857022454653d99132229497ec78903c22f3294dcfe929cd49a6a7389cd248e22ca044ca8501122a4475c9268a50716943f387ab0bb248a4ac05269946e37b43598ac29c1320447048fd8a4cf4efc4fa9393197d47ee51f8ca113d5249653993bf149227d49c989249e0328d451893b31e01462689a881f021a0eaa89ac4eb0ef938968fd91d4988b1464256418994920efc0c44ac3989e27622efc7ed0c1e559c65c881704e655c46c785df0755200e487830c8fbf2a4497e8a84898f131c53844019c4a2ec455340898112091c3de88570fc6)))) (q (q (q (ReplayFast.packedGroup 6 0x529c21683db1bb205ca5aaca5904fa1f140c48865241a30ec566826d0bca339c29a8d3514522a0c1608f45064a0c9c5098b5513f53d16432920d18762b34136839104ce458c1388f2f0fea109421683db07b2027c874957b006a16946ec87a90f561fa49e1936909422aba69ac865241a34d440583b7064e559c8524d3590ca48342f28391084a10b41db814b0c8634d48524ce784fa3d1418d92910f7a217c673529194b209f461f87c503123d1418d82d307160c04547805914e617ec656895324e32d045488643117941fe2fd864310562b3c6564f4584fa30fc7a287bd10be1f140c483dd0fea213c31b8f01032d3d165428a5904fa30fc5398a910d923ae4321882713b627644ab8b831e8a17ec6ef8a23195a0b8c7154f458c8614d451382c116493c061938df49afb070c810499192ae22cc4acc55d059a0b2c83f48c58fea35f21e8c76724bd09f652c827d13221f140c483d1118a25649f68e8d14fa2a145248a73151e53c45068c590e6a07744e689d1248a33cc4c082cd05964a3c780870a9947328c547427d87a229647a2827d25993d161e8831f0f8a062416987f504fa408418081bf2ada2b1c01180e726ba4c440ba8dcc84fb29cc3e2818907a2264474688c50f7a25649f6836526fe14d45428a49151e201c5b985a5139a27444e9924513ea2fec4c0888d059a0b2c048815902a216341ff83fb04fa3f6a6d5c2cd10f9256616987f5072e215c40c881b1b4a2b34aba826722c64072462c99112b223143e2818907a20b4c1cb8f451b562a427a2c0090c362b340dc901c9b57264446283d10f8a06241cb92cd14e629f400680091d1a0b4c49087651b4a40740cf81b9031a49c489a90bd09ea13c41db93d307da429401989db090e35c436b8731252123164c888c512b34fb45398a59151e17ec3fe89c716822a44321922e918b26443e2818907a20b4c3fa8397118a338c363844b12b236ac07380e1203a47440e490bd004a09c41db89211032179452c83ed14e600cc2988f4513560164656895316822a44852c6431c913d1689587dd0fb612b24acc991118a1b1c3e2818907a20e5c16987f5063e408418081bf159a2b1ca1e9223262123163e2818907a20e5c16987f5118a153c074916326122b1c7df826310321f5417f48c58f8a06241e8839713220b4c3fa88c514b236ac070901d033e47440e490bd04e20edc4908819001e17942e685cb05a64c243ea89ab00b24e4c6568bf712a6256423a8b4115c211442298e4915162a0c7a28a129c933ae44164dab85a62b1c1b080250042474437548c58f8a06241cb82d30fea0c7c8108301037e2b34ab68ac7124213d427580e7262213c446285d91b56003a462c5d111892fde29a8bf69b5739243374ad98cce54824c8d0a52b2656543a386c10d7e1ed43e2818907a226449588dab15b20c84ac08025162e454c8be851b09912b6636086bf0f6a1f140c482d30fea4d1417f913900d60e4c56c846d1c8a1bdc27891269b5703a43de82d30fea408418f8dab07262b643328667107e00d41b1828d052a0892acad5930d821ed41e890a5256207143de87c503120b4c3fa80e915b22b1c33382fd00ae348404e55938f8a06241e890a513221ef416987f50f76153c98581bd0e8e5642ac6c0232b19564637886f309ea1bacac6c0210efd560616987f515b203a47238ac705f2015aab6d1370fea009c0708ac6aad30c040e29311158d4a8616889d8a14b1f140c483d113222a44169886f254255b4ab48a43078a4292ab6c31f29b21ea46735569a542190ca55956793b64d965fd9266a54321bc9b250a594f24a844f790a52935555e190937aa9b31d2418f9132a6f70b4c89b91390602071403a802697f31d1c5fc53658e8e0c845fc499185a61fd4ab9839713224dec40786190c362b349b2901d2272153c07491630fb6253c11d9479a8f21bda9bdc3970fea248440e87750eee0384938894f1f7e08fc1f681470062113299ec6f501061bc21e8c3d11509423611990c6980f3d8c54b43d194920f445394ba39f8209021e8ca230f8a06241e88ba31322301c52c89cd211a2a3a941c32b0fc52e8e60389db17462a42925cc4b0a61487e23c937aa18f0b1400350bf81c20d8a01cc2c1007252da603ca59180e288a6bec66707ca213a617c2c118a5301e29a86b315a1264642b898f8a722636a5092e292bb0ca460343d194460f44524494b8bfa05560aa8678918b1d343e281890fea005c19485a524964a0a460c3c529350f461e88a5914e64e4c5428a9129b214d44878bfb0b0e11ec23c82c1078a31721e8ca7d14464cf43e2818910ae0fd43b287f5149229cc52c83d112fe3a3442b8a851182179440d8365118a25a450648c58f7a37644fa935b243e18dc86348c18a6a23045068d03130a26344c7899117ea2d645b395291b8e1cd45068535185e116422b8b29251e35f44a58aa89183559c6ec895d13ea231404890be87a3215c4ab8903118235c45428d03141a0f44aab556798b6555e6ec89f487eb1fd440b83f510314cf65118a8f14fa4cf452c54b98b4a475a99eca7314924efc9bf933d06f6255c48190b50abe31946874c6d921e2fec6369109061e52e42c354d993b62e8aa5bc2c1078a555aa54cad11399519e5a08ba0a857302464153238582490a93ec7f5005e039c2ee85e309d2) (ReplayFast.packedGroup 6 0xc7c3f4886305a62dcc3d494d90ef24fb43fa92a526e627645c1939f0ffa0d942f290211a3a4b340df80e9001e55b422f82978a5e131427c41658b3e1d3418f87e910c62a3a0b0cbfb197d021613e8161076e021414b83530c12059454846098fea218c307881b102e42fc1cc92e3069e13ac0e785e10f6a4fbc9854377a96e288a14bc161076e09f433985a91b1a0ddc6d98968810b05841db827d131a021454793c31521021613e898d0e8e05841db859f0ce616a41a98377173618242f286a307da027414b843f28320b6c0749163010a015a351c65f02721a8a5cdca5f149e28a44fd837b20a118269b989d917063ff221fc02f00664c2c0db8ece86ef2a5c5268a2713f243ec553837906ee24345a7860917350d4e2cf8017065254f41f68033087d05969f68eb9151e20a44ec8b831b661ffa0b0c16506a629640b08277152214d474689f5254a02449b989db13b22fec45990a919f6435c2c682cb150a2aa423c887892d329644fa92a520a2288a1a9c161005e00cc13e83532b1210fe2cf874d002e369c194954122850d4e0b0803302ca1fd413e859f10c6183c1fa881b102e376431b836507324b8c3b2862f226a0af429784f506a60a840f7800d090e1294398927115162a0c51489691425058613e843f1b1a05843a6958882c309f421f8d8d02ca1fd42cf862f02c200d432d852d298e1a6400782d9234a0d741ad93e9047a4dbc34f51a5a7da3a341b293250d3e17948d28f8d152e4c8c51451a59d7243ec95291a4a1f729341e295b28d3314b423f923b291105866c687f50b3e00c432f80e7298e026c0a481611f861f8434c869b0bb612344af90fa887f059413e90bf087e56265478a91254a4f0e9fc9372887f09f42cf874d002e369c194843f0fce494cac450bfa4a60fd26c6c7f50b3e218c307881b07364b8c2978fb882cb09f42cf8747131a0594ad8801919e242fc01991430d2e1a348be8d8ca17f56c40b2827d131a1d1c0f893c3217d56c60b2827d131a1d1c3fa95c1005e0274a0c854f05b603a402b808529a15066958802f0066506400781e5036e4d52a0cc6730b52118c37795a70eca4dbca1e877f0c6e133ca0c8a4f152e28a41bd95b0a83348bca0c89db13b22fec5c187ff0ffa041cae28a3f06fa3d72ae2d5c3156233344f255c3999a27a2ae0c27d02ca26343a387f5278600d432d94c7256256fc64081b72b1a3d143798dcf08da31fc0134c81990256fa7a2d58d1e8956fea138aaea78726343a387f50b3e197c07394c7013605240b08fc30fc21a6434d848d28ae11b487dd4ff0949059613e898d0e8e1fd487d81650066363400582db01d253447e08363076a008c9b784c906a536363fa92b127860b6411f835b06c636340708f450de12f8e16d8be2a787509c75a41658b3e1d1c4c6816503e242fa4c6c60f131942fe01a865b298e1fd495893c32b7e56f4231846d0dda42fc00755bd8de63ad44bb95bcab7f1bbc378846312ee2b2c1ad53c3a7861bcc377958d07614f0e231846d1596003c6c686f1217f31fc3bf4d8d8fea25dc85f83b082cb197c0738165298e1a8c958936f0b923634ad350fb8e8e1fd413e859f002e369c194886321f600bc8a48691298e027c9e150fba63e07cc0db8dcf21f608b21a9c7f5047e0d4c98585e0ab7b0b641ad55bb85a61fd468e835b01c203a48e8901c9b8b371441555b9a6de50f2adbc09113d14f563fa95af27aa1772896c7ab0fea44b42ee55b5805e00cc3fa82991e460d8c1ad822701c20ec2ad9ca5d144e41444fc55b194be28a43cc89faa83329341e29418ab5f45f411f823b2b5b50f400755ab856252fa471c32511c526363fa8863131a206aad4d5a70dde13ac01346eb838a1baaad3c6f304e21bba609ceb918251a8e07387f50d46515aad2c2c11e211a8e34f84e509190fd63fa88630c1e32e41fa920d07364b8c2788afd0d461a74a2b85a302e102ce3f380b3095d568e1ee884ea4fb00c493e4d159a2a1ff28afc7f505b603a401a805729a2045c8af55a189ee1dfaacfc01728fa08ac6ea818b256e0d6aacec1f30455202e432880aab3733dc71d421d94620874521559981c25342900c6c124015346a688360ab2f20043ff876726f141e64f89079143d53be16094eea0f30b0483c5595895a12ac2768530ab2728ac4ff9199146555ee1878ec92949314e5188a53148627bc50e836718a548c62f192310bb955e62558445243149c69388a7d1d72529e542939da33228329b4c67d178a2e82948c2c113c9021608b80849c9339245d09296a4e3291c9ce8a009c23186c566881d1c21429613781ce9f4734649174f4584e60ed2788cf11100139de7d1887699cf47441ad44c79c52474213ec27d0f8a06243fa84c71b0e0e2c18d8ce710be0f743ec8e3f084a086498c4ce799ce09f42638a5914e60c6c3e2818905a60e2c180805905be0fc419a8e770bf632b44ab89cd14fa1ff43b89393139a17ec40087fd1b3a4b1273bc27d098e39dc54744c784fa1f140c487f5098e1ef442f83dd109e41c464e86650f360a4c797885f0f7a0f7442786371e8a0c9c0cb4f4590be0f746b5842508560e3cabc4f2f87ba217c405c80b2419131e67384c727da29cc52c8a8f0bf634d63fe8b55a4e2271a263cce704fa1f140c4886518760e449068f2f159a09b45aa84c7064a)) (q (ReplayFast.packedGroup 6 0x11cc38d94c7131600344918c432525262e9859227155d1c6e23985e5010208443df803300621d0461a878307d607443ae848309ce1fd430d8acd0e3605d42e489230f76178c9ae82bf05b60b4c6e68aaf08a6262c52f89fb198e024481c498b93161ab463d902f147d262e52a8a6f26fa287c715898a88e7084404087bf006600c43a08c350a2e0fac0e8875d0906139c3fa917d1b66176400785331b9e248c1b2929308e613d46ea892110de30345488a49078a24926eaca911b4e1ab46ea8e1b8582288a6eac92d149224348064da79b4e29149be8cf89b6700cc018854d247617626d3c2c1143d08460408211298e4ad46d34daf8d8a003a6d3c211298e1fd404087bf1b4e1d046c684811596003c3dd8bfd0b9641ec3ce4da78422531c43787f501021efc3a087e31b1a1204565800f0f762ff43ce940327aa56bc070835b05ee0ec26c6c72b0e4a0a743ce4d738f7e1d0c0f4872a842302041088be38d861b145f18b1381021b143618bb4842308443fa80810f7e2c4c56685c90f762b2c3a08cfb8902409265bc79d281d2c4e10884e70fea02043df917d0e822c4c3dc854d001e2ff43ce95af28060d6c1cc90bd039d2ff63fa872703d6064c9c480348423020410886c30d8a2ed45f1c6191186003a5dad17d001d084604087430fea1efc5f18acd0b921eec5658481176a1cac0f4821097c702043a187f50f7e45f458987b90a9a003c0f387270f3a00bcad7829322760d6c0f78bd386ca4e4c9ad8a229737190c5cd4b138fea1eec2ec8b7716262b2a5dacacd088e17343928af90f392e6e5fe91409627111c07389698e563c8c39244e781021cec35e87bf09ce21bca6387e312d20fac2418b912b7e248c0c59591065525a6040873b0f7e139c43787e3298e1af43fa8b9112d20cac1698b050a9a263639d86bd133e56424b4c4e70102531c39d86bd12d22c5cad086f10dde06dca134969a98e020439d86bd0fea1efc04480e7006a10fc0f492010bb21cac223800e89cf020439d86bd0fea1efc273803100660fac3ae848325ce145c4b4871b252645f423695bf25c6373a4b4c6bd1c22079c6c5475d8a3a1464392471b8fea1864971914e8dd756f496e86ee89cf020439d86bd0f7e097c56695a70b92118c565930884bf1fd404480e1103a097c37740898bb611342738ff48103020413e865d0112318c1f287f10f7a21744258b0b1fda0fd42cf87e10fca1d1c9ed852d0d3a1a943bc8611010605c405f84a68d474fb474688071ae629f234cc321162518be2f180e906aa4ac43dd42d18a3a48042f180e92562524214bc3e3006907be3a683291e75059628c84a4810b0b643fa93f106b60d8c1358e1a810309f4862827d010a21a42cf8f390fea02041698d8707160c6c71f931924d210b418091d102de4c441b0408184fa021443482970b3e02041ed83d902ca00d432d852d0d3a1a942f2816f27da07bc51142978fea32da0b2c3d910d2167c934926f07b20f6cac3408184fa0214434859f1e721fd440581650ef20b4432d865f006a02043d682970c5e020c3eb93e125d2183427c86a729fe52ba317c8690b3e3ce475d8ebe852f1fd4297868f25d256acacc80268103059413e82d10cbe0214434859f1e72202c32d80350ef24fb451187e10fca020c19381ef0032179431782d905b651cc040800f052e525c0b691288c5f196c3fa862f1c8a45ac8bf462fa95e129c29792e9297e0a341ad42d1810a09f4434859f101605943bc862f0fea531ca7a92e905a21ea43d6912d06b6039c0708dd5004e3ab49b3800f0d3200d2168c08504fa167c43494f525d23ce440594c702ca1de49f68a230fea1f843f29191064e07bc04d85e51b5e1a7429680352b5e512a0ffc7f517c507be52c8a8f17a627d20b2c27d010a21a42cf8f390fea1d1c75d87e100321eb40b2865b0cbe450c297868f25d210a41ad828d006905962cf88690e8e1f843d687a91e721fd4a7a92e9225a0d6c0708977004e361478d408582ca02145488a7d1d72529c5244085810a07bc13e898d0e3656340ff91370efe1bac133916283ff09f4042816503de1c6c3b2898d15222a3c3a383b70fea167c267860d0a5e11b427586a3094a454c1f6847505a200cc3d584870bb210bc31b81fe8e371d1c16987f512d21ea43da86c1256234848c280e92b020e4c0e294d128f107fe9b989db13b2243c5fd8cf3170637143fe81070eba3af40ff8591176a0c2c73d41ef82ca02140f795bb06ca0e5c547939f138e2d041a9ca91182629220f7c165010a1fd413e859f0e8e26343178a8f06a61ea44b4871b0a5e11b4257801903de2a4238dc2d3226e1c6c3bf49698de21bbc0de81c508da55b20f7c3530f561ea43a387f504fa167caab832100460094267860d0a5e11b483982bd2b521bbc25281ef0bb21d9423a8e450c6e10bc92982a1045e3ae441389d917061ffc3fe8107133a276c5fd890f0c121d7652b8a47141614d41be92d30b223e0c44e46098d661d721a9c74705a61fd413e8d21230a0b44004854f01d23f04ac042d184fa263416987f525621eec98581bd2b21059604282d30fea09f42cf874d16e60c7c3d487e929b2218c52c8165076e0d4c5478a911d1a1eac4fa93730a6a276c4ec8bfb17060b4465f939f0bca18dc1b285dd262247520b2c08504fa0594548874d0b3e) (ReplayFast.packedGroup 6 0x36cc2e5808109121b1436187b7039e1fd43df866f1c66003c28f852301d24e6c3948ba303da0c945c590b3080e2c5c1fa4db381021d0424481cf0cb6172c43480810d8a1b0c3da87bf1d761f8c3f08b7d013a457c00745cb81021d042e5468595fa454a2e5c1cf0b961a1428f866e8d0b020424486c50d861edc0e787f50d0a00cc00780e907da2e8a342c6851786277439446858d0a00d4394800f1a370a540ff468599360a640ff800e8b9702043df81cf09121a142e5865b0d8a1b0c3db87f50b3e1f843f38863001e00d4074915329a23c2426484af2256119a68cc79913dd31ee0178c7a8d1b34644134489839e1a340a38081091200bc018879d0f7e0b6468d468d81021d043464da78baa1314220468d839e1fd404087bf1ae600d45f186810d1a1ee49eb468d81021fd410880810f7e073c3468d738a3e148c3924d1b8e822ff265bd3bf0b0d2c4e3a08be2891302043a08b130912073c04087bf1b1a38cc04087f50912073c01a80e7028e120463dcacb17472e8c1b14b1381021efc24481cf0cbe1a365f18969006a1a040ff910e8d130a4c14787268d0b1a2434687e08d030a5414c87268b971a0434287e0891302043df81cf0a4648421fac24122c5073e0e7808109121af436286c30f6a0fd44348b8b0b960204007917d188631ea1fac08109121b1436187b507ea172e390800e87eb073c1fa808109121b1436187f5006200cc00783ed219d122604081cf09121d042e5498d954e27c2492ca29154e27ea2e5c869124a0202244c0810e8232dc58982d9001a002404081cf091200cc01883f50fea1efc1f581e70316064c1f683631b9e172c68d898d1e8a1bc268dc7bf0b3e120c29687e724321a7c05fc0bf003132de04087f504222c4a63dc52d18192c4e5898bd38e820202589c1cf01021fd4244930b00661efc1f5875d0bc603a400784850e4a145c0f687bf15cb167c25682130fcd0b966b886db05ca22ca556cfe914bd12260e780810912283e43490d0924b1efc7fc448981021d0449282d90fea02043df8489141e309c01780e70f3a0d840c98726941f0b640c5818d0e4e27741ad448981021efc0e789251b1a167c3f3800907ea1fd42448a0f226e0e5417b912b0c1a14bc613938512be12ba507d3ed06ca1efc16c8a0f214a309c017879d17fa1c9c1db81d1151e1ffc5118ae51399283e16c81e724f61e741498e4f13ba086cada4489839e167c006800907ea02044c68f450de21bbc0dd83b109124dbc089869e924b02043a080810f7e4c2c6c6910f0e431fd4074872122f91c6e711844d08cf008c71041cf8fea020438d803308ce1ed436186c5001e03a48be85e309d2073c47acb170c6a090408d9162839f1c6c3fa84670f6a020436286c3001e03a42f1917d09d200cc01881cf25c6458c6ff8db507d9119e38d81cf076e02042338a0f124a2ab43a080810a6600cc01887bf07d6079c0c58d87090630d43c185172526114c7368a911052276c4ab8bfb2752533447a86431c392ab623382d90fea4dc40404a0f88ce0b6404087bf2612249423985cb05b21fd430c8acd25c6230e11e836088cf1c6c01980810f7e119c28e875d0a32503a233c1cf0e364c2c04087bf11861fd42ec85e3162e03840748027001e2ab4233898b890a1142492c1cf274a1c6a461d30b0fea2f4c9848a0f001d1c6e3fa871b0f6a262c58980e90e435474461471b81021d040e7871b05b21c841db87f501021efc5f183db01ce21bc3f089dd0e4e064c2d2836106ca249238dc1cf288a02043a08721039e02043df8be31b1a4c2c07387f501021c6c93e85e3088e2b2a5f1c96917862c2c393472181022f8c0408741039e02044ee87bf0e4e2f0c1ed80e70e41277614f879c8e4302043df81cf0e420b643fa8d8d08ea07440c98361072e4b8c30c8089152229646d386ad14460b049c98d1a928b1d6c4ee88288e431efc5e994090f7e2f4c39087f526120d542f1800f088e32dc14f829b12892f4e2a782db26111c863fa87bf001e153498483550bc6111c6c64177813605dc0a4421185b24dc20e7c7f50102084440594c713161efc0e7872117a62ab463d874107d531ee0068c431b9e079c97484ef181b120c9494aad93160204985800f244e12145564bd380662c5c3df873b07d6568437886ef031613cc120910293174ad40404721839e0204390874105b202043fa87bf17fa1e7414c83630b964dc2390c0810422202ca63800f0e821efc2408d8c8e370b4c58244e790ca2e2a0e7c2110fea02043df917d08e62c4c0e78db3001e139c38d85d90a661d041f595631b9e361c1b28a8f14fa565c35689cd1c3622ca38dc0330fea1efc28e875d098614643a192e9229e2512273c7f51b6645f404087bf0e760facab18dcf0de611b497441cf842211cc8be87f501021efc27387b90a9a003c38d87790e8236345fe87210f3a0a4ca01829927aa0d6c2eb838b25d20e3424981cf064a08aa38dc08109ce15343df917d001e084423987b90fea1cec4c68bfd1e021e7414c8bd306b5139e108917d0fea02042ec85dd01ce00d42738acb26e2003a273d5af08e61fd43df943d088e0e346c68d7306b61ceca39877926cd11ce432920c84231fd404082110f6e1b0c362800f01d2433c8be8fc11599084610880330062139c3fa80810f7e1d042418c350a2e))) (q (q (ReplayFast.packedGroup 6 0x3fb65de84c92462008c91c4fe980920b727eac1e90e513f3e16d85c49f6f0b4c9fe839304c60d827c1c7f110aa04fc91885e31eab111c6234f458f26481236fca8f0dbe292279dc6c30f753c8e2a3800b05b603a4a90809d22fa15bc02b4ce381ce05da317c1752291072e7e7959482cb072c42b8165151d0b96511837b2b49059631781cb10ba151c3f882e50b321d1c237928119c6199495880e90bc648a40b24f1b8b3a2572172c113149218bc0e5885710ba1ef43f8859927da0b9454f91d7150a29f451193fb14190b962a3949d0b323c6c583846127da2c1c22982e49b4701642f2857885cb3a3454289f514e629f4511800f02b202441bd82c102f2368c55889bb07820f0c4e6805b121e2fec1728fdb237614fc7e68aea9e3716642a382d316161eec9f68e8d150a27d453e8a0d0122077439a8f11121a264c1888313251e1c2c16683c305963f6a788c987170645147aa417582ea044408a85788c5f18bc78882470f7a16743f3832902262a7c77985991e22091c0e5885d02261ef42a387f11ee611bc67192810c2615ec018941d25624134abb88549e23072c42e81130f7a19943178a9f0b3a475c779874719c52a7e2ce8547228e01e419094df0b3a0c8454f80830fcd3b9e518958513dd27261b589c91219338e2a385991ee611bc940861322d614c4252462f8f7a044c0e5885d10ae18bc52486df176328ec595c3b906ad18be3178b0b8b322dca36fc9f514e628dcac592348c5f2a3c52489f514e628dcaa78bb1246910068428e4286af28ec5268a7713f21004513435586aa28ac8f98a1686ab0d5492389cd13a6240c446915d1c850d569e390e11429072e08987bd0a8e1fc436f80310066199410a884b1616145c28e85d90bc64aec595862f06aa0d3c1ab87bb03961b1c6718ecf8b3a3b9a671cbbf19c51b1e18f94688397556c3bc82bb04ea06440e586c723a600642cc8e2e96571b7c33287bd16551b7e3de87f10dbe1e6c955884a9b470c3c5d8932a97231fc41f38849027e178ca8992308dbf2e4436f4c639252273472190e12afd01f62a3857d293e01f4227954a9723151c3f8860b2a0e19744af85d88dbf044c3de85470fe22e4442683e31b46318c2ce8c0f0dbe491c5118059120a2a3c2ba85e51e225154a644c6382261ef42a387f118c61eec2cc87e10fca1b7c3a682f10655318e1f18c631b46044c3de87f125621de42cc87e10fca1b7c3a693d106560be417d94812575318e3de85470fe2318c3dd804919c7166436f4b918f7a1fc43c1829f0532213c671859d17223af67ea948e9723167436f807700da1f9405d8059181e1f8477385471d7a1eec15f8b9127da1de454780830aea179430985c70a62129c23a8e45001a0b741af836514fa201c4e6890319e60ba49198a209d7b45ac9588779010650ec25380250a611b7e3f085471ed215ec36f921c99c71ef42a387f119c634a475e87bb0b32238c3f087e50ef2020c58382f10af53afe882835e9d7b1fc46718d290f7a2dc48b5854700324ac43bc85992b2a020c25384890ae934a62a3861504aa206c7ea91050af9338e3de87f10226338c4eb8d2916e316645b84e1d8a8e4ebc82d4d29865634a236fc5470fc21b7c2bd411390be044c70e8ead8fe219945e34e1d8fe2217c0898d3b1b6600d269dc3df25e92cae1238b2a8227044c69d885f19c71ef4631cce311c71d1c59541139b66217c3de85470fe2044c3328fed1d59044e69d8e1d18c636cc8ec885f0f7a1fc401a83df0226213400c829322d61664aca91ab11c5387642f8f2f1781318e30585950cba318c8208fb69a7736cc42f87bd0a8e1fc43dd8e1d00120b6469d80350cca3ab6425851d247d34ee3de885f1b6638743f885470f760b646d182d5001247641ef8c63109a0a4c69d8e23a1da01f270ec7f10f7a151c3dd885f1c3a014c71186651fce212c30995769c47151c3de885f1b6638743f887bb00a60b6c6d180490016476401a923107be197442682931a772cac471c54711c61b7c90e48e38afa15ec8748d3a82270c9442f87bd07be238c159884f0856044c7294e1d8a8e003c8ec84610b3255745834db390be1fc433383e104292c1616b8b049a63218c3f04ae58f7e0fac241852d15c9177e43185de95a71d7422389688e37570c51f44678eca1bbc9f644079cc228da14bc0810f7e1fd40e782970062199c1f280e7118a3fb46318857219e101c16c835d0e360e547108176880f039c1f28667005e00c43fa8ad91746153416985dd0e362c5c6984297852e073c3fa80810f7e217c1ee8fed25ea2b4a14bc0810e82073c2338665052e1fd404087bf17fa36cc00582db01d200d4a6883e325ea0d940ff88570d02101c35e8e1d1c430c846aa4e1da7da03a416d854f013a015c02c8ca297fb1b1416c803527b61e545fe4dd583d23ad26d9c1cf08ce199404087bf006a23d63ca800f0902311a233c297039e1fd404085cb11ea1d0423348f581021fd40e785cb0012153c074917d006a178c3c984c31aee23d22e5c3e321e1119e04084670d8a073c3df80350f2630d2233c1cf0fea02043df92b308cd1226277853088cf003c1fa8be321e200d21fac793090a1c9214bc1cf0fea020442e865d18c62f1c14b41cf8fea02040e784890d861b141fa80e7028e31ea203c4671c4645521fac0810e82) (ReplayFast.packedGroup 6 0x4bac0cf81b51532329c3e58a3714f626c4504419b97821de404e854700fa53ac2bb86670fe215d482d9277293e05cc914828f0dbe0f7c64c874f062e0acc0cd88370855066e1ef85470fe20abc159800f20660b540cd87ba855f02742a387f1089e13143dd802705e60bd417882af2902108c825428f8a8e1fc43e092b50f76270c16a82f305ea0a3c14a800f11ea09d42629382978301f42bb86670fe209549d88837178211849a9849d0916003c6248fd69783151c04e807d04aa20dc71185771782356482d4e238e622a6447a92b505aa426a6acd4eb21c132662238e44917f29cc4fa88bf1491263626f84d90ced24262a0892c85bb1d140f488f50d8a1c9a132c6ad150101f62bb85470fe201f495482dd08a611ac48293530af2037c24e848b093e009c1329018908f1aa48f28e8c84cb02743f88bc10f960cbc51189b7136a28dc4c38ab9108e0994356898c907f1f0484d42658eca207c40b836504d609bc132883f12120a8411681d11932278a4c6c6d515321ca40f49386908f4db44c642dd801619942a387f120b6527c26484eb20321fc45e08d8f103d01f62bb8667013a151c3f8807d08a611844829353001e15e472090f709163694975881f1d1a2a649d1407d8cca38742988577013a151c3f8857520b62bcc2cd949f022e369403e84c9088e207c00693ed1ab22a643e389b70e9e0b743dd8837108e42141598e22a10b54aca84504b90e621323a7c74f224d35663e08d589c3b008c2358af28aef199c33280350cce19943f883e30aee0b4c70e91371ff20d6c11d956c9c3b02742a382d3210a0f8c3f885a908d64e046c48e8d15321f1c4db8a8f209629f2705ca990f8e26fc5dc89b71d1a545482595169b134ad48f3457787c602742bb8a991b12382c41b90bf25d238740748ad6a17f008c012846b2876416c074805915ae1f1c1b289b71d4724048c78a229c1736242bb85470fe2382ca4e8e1d8fe2199433392e91ff2003c230809d15323a3484293ed07c6151c57980e10f8e178422089b7096208bc4ce87609c171fc42bb846b004a008c2a3949d2875369e20b841d2291362604e8577210a4fb41f187f110e621343d68d891c3a3f0a6c4ca9901d2038457984531f052bce2a3857521fa416a2bbd08507c6199c332809d0fe21f0470588731b4e15dc26492e9217d15de43993ed0a8e00942358ea3184e003c16d80e903fe534414a828d06ca105c9978577143e1ab46c44577a7da15dc3548d888aef0a549f6868113861cc42bb805915e61e846c44da78a8e118424086c30e5e114414a8da6a10b42143f88b311242207c1b292e307320e6c235943b20ba4aa402c87cb136e26fc4808bb9231e28744f2950b142d42161f1809d0a8e1de46d2908529d60b4c8de90bd129e095411d823f01d220dc013800f21361b0c9538a9921c301643e789bf177229cc4fa950b1491431696a8a70a10b0f8c33386650fe2421485984c925c642fe8a98ff9001d42ce2a3846b09d64f742f0508580161184a1d93dd15f141ee2a385dd177e416a828cc8d1259410635a9550825704ac1a44eed8b2e3bb281cc3c315d540de685800ea05f2074013881f04de1bc2802c85b2ab52bd664a8af52579387670e87f101c2045c7fed4d115a93fe616c8035047e3fd69ed835a9fdb0c748994f9d9b4a3e727ebcd0521ee54dc7204fcf84e644d25e0c85b17813f367eb881a9f073a3476ec7c71c8f26dc721c987289136267038c639502289c8028a10988f1af43ae895f0dde5634ad44bb58f8200c47c14bb1a36a53dc6508a4c8dcf1b9c0414ac98a8e1764019802f12be546248bc7c10f2a43c442583df10e5236e9f68b83133a2a3c581950e88032164aad43f59b12290a1d6c4eb103d0e360398fb686ab0f8c7e7800e85630e34158842286731f0436183f483331f040cc42a38a8e1af490086ef2b4e1eec943943d159106663ae86c51abd05d676e89b682cb29fc3b38a92826b0dec579411383d20ce204ec09d02ca044c3de87f1176a3d145da81650a8e166499b87bd0e821f8442b93ed013a21744d481130fe2236c230890524623fb409a80e5006a05d43ca90f117861ca424780c30dbd04d62cc85470e8226a499b93ed11b624142bc92bb0bca118491880cd1fda257c3bc8ff5247e1b149b88199031e065409a82bf05aa1cac1d68475091e09d406182a3080228ac5218a4d148a27a450b957f28aa0d5463186ad00b6271c9218bfb122e3f34a62440194e62ec474789d3111a390c200837b07fe056448d89e6976b05942a38599266e1ef43a087e110ae4fb404e885d1352044c3f886650cce20ec46d8461176a003c3629371032a1c9a5dac5990a8e1d044d4933727da236c48285790b8e05d42cc85790bca114c99b93ed0e8226a45da86a90f6e015c0438e471c42475c5478e8f139a35c44878a49248e0c3c1dc936d24821b6a5dac0350f7625a439389d7009e123c0f490370655236e2cc85470aea15ec2f2861300b214c4257912b01760d545d88a4c813b1ef42cc81650e821f8442e89a90a8e1fc410888db0b963fe4018879309064afc61a8c4703da1edc5da800f23ae084c074809d095615cc02b4ff98a8e1c847fad40b0a8e15d4309800f0a62120425248db8fe2151c0b282110f7a16643a087e10cca199c41f803511ea0b6c07485c511b5)) (q (ReplayFast.packedGroup 6 0x44e49fe83dd0576087c2b782212425145e3f880cb05a6079495d8393100e15dc309809d05624fb403e85c315324f2c01a8aaf001e1ea422587c71b0226dc4df851717721d3c0df91e927fa01642b795151e22545a403c3e3299507961588779013a01f406585c327960b4c2a387f10bb217749c0922901ce079401283930b8a48ec00790af099208f40dc8d810a3244e413a87a90e9e18be1078f708b8b1fc4ad7909283cb151c3f885dd01ce1764914905b27024f2c169809d0e5a130ca7f874f2b5a4f6c01a8ff903ca06d4ad7838b033a21cc3d4884e8563027403e80cb0b862a649e587f10a8e0b4c42382df0c2a2ddc8028397124241742ec80e70eca44d4133827100b21f3c124835b25b226fc1f181f5177248eca8b82b1194e05e40d788e1112e00547a689f48b870b4c04e85470fe21f042e591e70d8a1b0c1588d8115b2128e3c98034856318549c0800e81970274546807d01960a8c3f8846f0b864aec2a382b10af6128c0dd80e900da178c9148519094a129c3a580188947032c2378547056215ec02c807d0fe2170c95d872109461d9451182c12562569c37a8731033e2d6a251c07d0562032c3f8846f0b86128c95d85e50b8a1eb494f85770e621f249ed89b71706201c1b2835b047600d22e2c54700fa1c8406587f108de170c25192bb0bca480400786bf0b890ac603e80cb05461fc423785c30c2a4aec30b809d0b36221c0dd862f05621d943d487ad17ae1bd43a5897704de3fd2443c59b00123c8a0ddc03308de4ac455795a7037608f416c8b2c8c5f166c03e80cb0fe211bc2e1809d0c2a128c15192bb0c2e17942a3872105621ea42e2d5a70e62214a158cd811fde1e6c91092b102e6213cad388730e960cc415842a388de1fc43e0873d0545032e04e80cb1519170e2a385dd22fa038457945778fe20f940738fc08197032c30a93ed0bca349406584a38c2a2a3a065c5470fe201f42ee80e10bb245f404e8af308a650d44af94b10a324bac54c80cb06ab4fb47c140cb813a1fc42a385d922fa17740708af3296250d44af851925d62a6416c884708a63874971881f0f921d94723407d813a2a3403e846f0c6e0d542f292bb0c26185406593cb038a128c2bb92b12866342c77286f70e621f1c4db8b83236a53dc53b8887149915de0e295a70dea1cc43a5873d0eca1f1c4db8b830ffa270a251c5c725761fc416983931ff9032e1aa86150bca032c24bc7cb136e2e0c7478a8e81970d542e38613257601f423787f101960f7422085c504c6099c3db86f481970d5495d807d08de199c3328547092e00d41f1823b03fe2c1c2e192bb08de0f8c95880cb2b4e1254749449786aa01f43338665006a11bc2a3859b0af601b42e18667013a0f8c95880cb25023a4c3a584971a1218ba1aac07d08de151c3f8905b0aee49dc9c0888b06aa527c42284a3256256a24e1ca89142228ec35989b086ab01f42a385770cce2a6c2cd846f24ee05cc9c086650fe20b4c1aa83dd07160d6c01a92b1051a1eec41b842886ab151c03e8a9b0b3611bc82d805906a9256e35e91e6911711bc9c092b11ee915de03e846f20b601642bb888b1386250e547895b1445222e03e87f10a8e11bc82d8a9b0b362efc2f08ad50aee211464c809d00b20f8c445894305b653441b289c39d462d7a4a1c46f055e0a3411f823b20b6151c54d859b15e644140078111084636ec3a5833091170274439846f20b6151c54d859b177e1fc41f182af0532213456b81171f8521163e0873d188d095639e8c4123c2062c12a457780fa11bca30905b00b2151c54d859b06ab29cc4fa8a490f96056444589be855f07fc2bb42558e7a1af48f08dd525cd01f604e807d15190646a008da50efa3584147407d8cce199401a809d0fe201f441d8255108a199c33285470f2a2a64157835508c211ac78481910bc21794a2141919a0a003c16a87bb032230c489b8ff886ab027403e879515321fc441d82550f8e26dc1aa85e528710d56157809d0fe201f441d82550f2a2a643e389b70cce49dc9e58173052621243c185470b52416c02c8355293e12c49148c9911b61d3c18b842a86ab0b4c9948e0a855f027403e879505321fc441d825510921e0c2a985a91286270c23082af0197171c95d87f101960d524e1ca991d1a09549f685530b520abc2e185c7257617942a381ff0b8a032c1af87b7001e0d943e48451136e26f423a8b83132e201c3838a88928701f414c87950fe220ec12a88490f0602742a985a9128607fc1574943813a01f43ca8a991d1a1fc441d82551286114c61993ed1c85250e03e87950fe220ec12a8783013a154c2d489c3055f2a6474682af0f8e4e8c4db89bd09be265c54287070862116c4988943178214148244bc1933a4fb43ad49c380fa0a643f888490aef151c2ba905b0b362efc75f42558c2a095440b881b216609cc3be444fa0c61eea03ec07d0c2a0b762f293ed1a4a2a3a157ca992885066e3e082dc80fb199c33280350aee199c332809d0a8e1fc403e94eb03360b5c9c08073108e114c23593530af2037c245849d004e0a3c9f682af15323b72157d3ed0e5207445e192f510e61f2c51b9431136e26d40cf898715721b6c4f882c918dd0a3ea008fd92559066e2bb8bc1013a4fb42a3807d0cce1fc40cd8461120a4d4c007857921ee0b542458305108e) (ReplayFast.packedGroup 6 0x30c08a86348b9b1ab44aa456f8a6a16222b6c3b91b061e9423a8915183a1ca212ac07d01021e543de856e817b2a3405e856d04aa01f413b86370b9a1cc452c8a850e6e28340e18a850a6a1f2c4da8bf50b162dbc65f8097012a27d47ed831d002e05e456145cd817a1b242b6825505be01f413b863714b229cc9df8a49150a1f1c35989bd136a26fc4cb8bf513022ca42c58b6f220e11e43e389bf130226d45fa8cbf012e025455488b71266019c60c898d08b910062a087a32072317205ec56d153201f43e389b517ea18dc12a8a5916de11d44db8b4f0a6a26fc4c089bd132e2e0c4c38e8d14e62a1453e929516523214547915b2a7629f474686670cca1fc41f182d3072e253c4908ff9100e206c07487652ada20dc0078ca708be067c3f883e308020b4c332807d072e253c20690a3293a0bfc40f80e100fe02f405d9553094d15b62b68a8c8adf199c33287f10add15b612a856d0b9a18be2e887950f82199c332863700fa1fc451b862f0ade29f2317c7950d5a1ce4506849708ea2dbc62789608ba301f452c45cd80fa09542b687c7136a2fd455c89b70f2a1f0431b8a59146e2dbc23a8711189e0b24614830c87eb0fd451845c78f8e0a9615289b68b8729bc51882a58d5a0a922b7c6bd23c21cf40f58969261612049a4456d8f2a1f043f883e305a632742008873129e03a46c44255951a09545118a850f9626dc16086b300fa4efc496432d95e2162a16dc7c7136a2fd455c89bd132e26dc5a789871d1a09dc52c8a73277e29245118a7d150a511c5ba8b290f2e315c44c4255951a0b6c3ca87c100fa199c33286370fe215b439e91e10d7a07440f481eb12d2491c19687cb261623d44da8ab917ea09543dd848f09160124027830d018e50a41dc871a8adb288c9df8a7d1d5628da28bca370d5a533a16dc2db0a2e2a3216dc7f107c610043e086670cca1cf45fe88f505b6256a28bc3e30f2a1f0403e86670cca18dc28b873117fa23d40ff82950e5211d459b8cb68a33302c3e5451780fa1e5413b86370f8e26dc4da89bf130e2d3c4808bf51302296453993bf1492288c53e8cb716ea54a43cb84750cf613f424b8a0c89fb06ac86a855b23e9125e3a28fd4889f206c7ce8816881b2b342e38af888031ee42e88aff26150d566568a52865f10a405b842485e74b2c3e442a38562178a110c017044d066616089ba83231ce450640eb9dca4ab2065ca8117a22a2204ec74b260901f62a387f100fa182c32e859316d23e6c20085d90ef202744af8083006214b428c869d0d3e12b4430810902e202d47cc409d99fe01f604e8a8d013a0884237807d019603ac0cc87f108d606442298a9906a906663f8809d08de11ac0c889170f821de4041890508c2151c0cc86170ada0bcc91485cd2962257c15182b110aa3d1495f9411095a516410681ec85e71f042a387f10bc60bcc07292b5089d0bce3f885470bc61f0491f80351ac200247a292bf266a07b20ccc7c10fe217649d094b112be50fc1f3884b03321c0c20682dd85ae0c020c8c9050a8e18545bb85d909fa0642110c0eb019601f4197822124ee151c3f882dd048e0bcc3d495a92b4e4aec2ec42f3848e151c3f8866d05e64aec0e295a70dee1afc772903685e7151c3f885dd043e546216ec7c1108a1af43368d2f13ae003a110c22105ba179404e8a99065e510a16ec09d15320cbc06580eb279601f42a387f10bb217749c095192a36416c9148031043e3fbc42887ad10e61f1c4db8b83151e4e7c1b282dd247a1d3a16ec31705ba0bfc0da944e85bb3f943964221865e0b743e0832f019603ac9e5807d013a151c3f885d90bba4e04a8d905b0aea48a46d892b5109e21543dd88730f060b5417882f3289e003c211872d09020ad481282210e6226dc5478ca514f90cbe07593cb019601f404e85470fe218545bb90052a66417402c832f043e1ea47ba8a990f9e26fc5dc88bf2a890cbe3f885470c2a1764258905d00b2546c9c0900527961f0495a88551eea426c3c182f3103e1d943e589b7137e26745dc95170d5a1d6a075c09d151a125c075846f01964062075c49708de032c3f8890500fa02742a3861516ee40147b485d9159246bc24f849d12be4624018802101d6002428b8a990f8e26d419781f315724c7caa74517892e1fc42a3807d0c2a17644af80cb200a1f047a24497813a2a3403e87f10376032c30a85e5092d0aee39e86bd2b4d0ac628c844724610a8e00684c9215e146497542218b361f1c00c8cb4843f3fbc09f885483cb0c8c61541bb8a8e473c83d40cb80fa1fc406581e527320a8c10f82d30fe24aec1c98577100e06ec01a421f80fa0794065846f05461fc49cc82d30a8e17642ee905b01ce087c0128393100e06eca88421f8e5a13acad681bd2245079604e8a8d0fe2032c03e81e508c211ac10f877904424aec2b98fb727fa03a4a28422188d644dc23082d3013a151c3f885d9286a375c2e284c90a3a08f40dc8d8106b609d489c87a907ba18bc15d421f81960794235913708c2114c16982df00fa02742a385530fe218545bb900512421764a7594351bae36c43b282710992147428c828f25b24bac02c81f515321f3c4db89bf130e2ee486292bd2a2d079606582d30fe24f2c158877903ca4aec3098577043e145c074838c843f0b4c1c98807047a06e401a835b04ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac69598aae84bf1f0400e804900fa1fc43a28035186a0ce424182210f6a0da45f342218d8a079c1f542078f8201243f888550f26081c3da82210e7a097c2e48acc8443081c2a7854d0f721f043f8804910aa007425180e718f615dc4a7836306ba0ae40c6819306ca0e6c671835104420ac40c8ca8d032229f21a8c7310e8a0ac65468a7d141a1c6451142078f821fc402488550f261c8415892010e7a1af47d78207001e118c37542b18f821fc402488550f261c84427807d003a128c07392b50bba178c4a79231056217944098acd0f7610bc1af8249057e08bc1a887310e8a51b452c8a8d277e29f45068a230f8e33b4356845918ca3cfc03289b7113222b443a435186d2409200ec7f1009201f400e808121e20a6c1a8807d01021e543de87b51fe50d46019807d003a02043ca80490fe243c414d87bd005e0a5c1a891e11aee4fb41ef9231019a1d045f187290d5211d4200840d14b210fc3ab8a8e887f5554526440da76628eca6d92432a1a491c4e68e2117f631cc4f34401946229dc5218a6f0ece1d5a1b4c3af24520d042de84a4865b28c41dc8a4282eb1fc454c8a7d02ea1f1a00ec01d1519059654986b30a6a17ec53f8165252a49144e682cd05962fec4c8819b11523f6c9054043a13e1f2a00ec04303fe174400e8043065a0da45428737151e4dfc5068401081a2922200c7f10092007402183e3219e1744196836925622a1439b8a0d087e2a3c9bf873107e231844398a2310a20b4c7de81c3053249e41ad8ee5286a1bca1b4c01d008617441b487c7136e2e0c5428b4f0a6a0cd4547937f1cf6200465687fd204e0b8c3b692c486d300742e887f100920f8c1f88873109e21443d6829906b60d943e389b717062a3c9bf8800865b2a6453987c7136e2e0c547929514f90b6e185870a8337191481d404380fa007402487f10f8243c42e5879507be0a6c8f080430f9629d452d8a3914fe2a4c0b285350d5a17ec9244043936e26d45c1950d04ca4be200ec043003a5184524401d803a01f416d818915321f1c0cd8a3685b701240218a4907c61fc442d8391109e1eb41964043803a01f4021818903ff28dc3e5819b950a1acc03e8c4f136d010e54683e307e20074019804905b60da414c81ff2562010c06cca850e6e081c506404385b60f8c02483f106d20a640ff92b1217a1e0c2e88335003a09dc01985a90f8e26dc4de89c1169e265c0cd8a85243e29cc51186450c821acc5e69447113e1c1c4668585040e03640218ed71419066e2e887c7003a14d44de8997136a2fd42c3804905b60fc41b48783150a2ae40cd8bcc86d3263c1f180330fe221543d487ab0f5a1c841968813073620441cc95af1bae380c37a800f03164fc40db82bc85b70f8c1f8801d00fa2a641b48299217a0b6a1b4c3e307e2012403e87f110aa1eb4196839705b50cb63f8832c868348a499c432d8b8a201c56642078e96384412f419b88f211ec200832c803b444c52487c10f2a01243f890f1053600bc2e583510ba2125c26c8a8d0c8219141db82770b52066c01b86410c8a14d43e589b7136a27045a7891915722234814889f114a233406b8a37059239840bd8ca1003a22620bdc36907f2092c1a0401d913e22ec3e589b712022d3c00e85f919da1154033817b18cd066e01987c10f2a0a6c8f083b70df209dc01792b5001e1cbc5f1817908ea1cc40cd8ea70f8e270444689b5157226f444489b7169e14d404a8091205200b455488a911ce225400985af1cc2078c1038efb08a916be51989ff16ea081c43d435180161b0c1a8872e89b3174402487f121e20a6c3ca85cb0f8201f48f084d9151915b63568d8289b31e543e087cb136e26d45fa8b6f08ea5104a9d44978ba214d453a87cb136e01243f885cb21e20a6c3ca87c123c2170a1a8c54d088e48fa05ec73b0d7a25a2024c04915a9028e29a8cdd18c21f2c67689b7136a26fc5d78b4f17062fd44c08d9d216a20047a8867700ce13641be8ea880a717ec4db89b5137e2ebc5a78bf5130236746568b6f1e3a19dc33c84ff0145012603e87f10092014c040885f1a75014e546805300fa01241f882770c6e174405e8a7329e22a3c54286b306a22a6439b8a0d081b2d7c29a8b4f170639ec656880100b20d94171935714450d4629a87c7136e26f44da89bf175e2d3c4cb8bf5130236746568b291e3a028c33c40bd809201f4029946115323a343e389b72a76216c1ef8391081a376a029ca8d0ba2014c3e585350092444c3ca87c10cce199431b807d136e26d45c18bf516de11d424b835112d21aa435e80bd125a4fb43fe924729b64de431785c686a314d488987310e7a4fb41a887fd29b6171c9bc435184ca02f2029ca8d0f96174402491130f2a1fc43e083df0c6e26d45fa8b6f08ea393402988f51a361ca2029c637136a2fd45b78475092e26dc5c1873d0ef24fb40418053201203a66438a7280a739341698ab501d2014a051c12301463a1a12aca2d0b5e297205ed2c906a1014e98592b5001e1cbc22882950baa0d8a027cee714ed012605e804900fa0a5c0408637277e292453e8a370d5a013c710895513e9013e3a08a7d0d5a1e5431b8a23058615b2024c07d01021e543de86670cca1fc439d86bd1d6e09545f1872725ea07a40f588571d6a4c2c247848b0f7623d423691db009e014c024832b275e) (q (ReplayFast.packedGroup 6 0x2040088049009e1cec00e8207017a095435e930b1b660a5c06c87650de2067c0de8a49151e539c51193ad1399036602480a300fa020400e804f040e02f46d98a4900fa028c04080110fe20124027873b003a081c05e82550f7a4c2c0bc8db30d920a5c37c8a59151e1ff44e689d312ae240c487888d01b20a8c69086de8547491c3888a2303ef07dc88440d98d7a28c485a8453188203640cf9203142902f635e873b0f7a30d458480bc84ab01f405180810f7a0044027873b188e1af402487f10bb2178c58b95a101b63b0c01342078f7a01f414b80810fe23ab442f8f44809f028c1518db3002201f414b8081009e3c9436f409b8e8632f2027c07d01460a5c00882a31b6602040278e210dbd013e03e80a3052e00449f6804f054636cc21f854f040e20f43de808100921fc49238255019a13f4018809b02ee052401181150899013e00880a3054636cc03e829700921fc402785e50bba03342008a590bf62a3a027c0a3009201f43f88011245a489c10382a31b6600c414b8081009e48c406680e5001e4dc49f6843f057e0b5412a443f887e28fa12ad3ed0f7a095427ed4b90b5d0956200825509fa1d5c595404f8f061d049f687bd09021b0c22884a50962169446d87bb04aa243449382bf087e013c27e8bb1139e26845479235160627c227eca3309fa28ea103c0a300fa02041518db300220a5c02482070b5f2a3c36f8a7d1c4253ca21fca4314562914356843e89b30b24356924287cf518c80e42a38546028c03e8081003a01243f88bc700690a8e15180a300fa0a5c00e885f07cd0a8e05187bd00fa020400e80490fe2128c42a401180fa028c04080490fe2215c10a8bc7054604fc008873b0d7a14e4a5080891dca3052008c2a3002201f4051808100921fc442b8bc7042a16bc2a6854f001e248c26c8619290614c494945af80921fc40518857042a0a8c09f8db3002201f40408d77178e1ef414b801d287e2e442f1922916d64a4a151c07d0146020402487f110ae2f1c00e8034802301f40518081009235dc3f88857178e08543de871d16121c5409f87e10916004415d8acd0111004603e80a3052e11d43de8049205a1fc442b8215010235dc58487150fc204fc15185331e4a087424883b7146e0dd400885e509b3205c40d8fcf27a500464fa84d90022291226cc2c928f62b7a1baca4313de29bc164947b194108765168dc9215647ea0c9c21d14e106260c981ec81b31bbc6238c412b4e56840de8d8a81472a3405180d900fa06221b9d47d031607ca0c4ca59146e14d4547937f06e629ca051c07d00920364051818914b21fc41ee90cf003a2a3c53985fb07ba01f43f884d907160b4c55a835b01c20dd422ad3ed1532214a1bad171037a0714120418988aa174403e80d903124dfc9df8a73146e0dce16487cb258626dc4da86b90d762e0c55c8bf510021ff41ba819b06e61db41c444fd8d5a49120c4c4550ba2012405187c101b200746c0879309fa0e2c1698189006913f653984d98bf614d43e58ced136e2e0c51187fd05823cfc032876d0ede4b0c44e86b91d81125e356900688ab03645474389913a226443e82a7012a3eaa143c5dd0112176c22687b90dce13ac5d18ef106c5028e0518a8c82f71b144d540a380fa03640bd80a283131fc407383e506b9028e52c8a7314922a14547937f0d661f2c05192c3136e26f44da86410c8a0b341658b4f1706265c55c8ddf230e1ff41be82870eda22740f083c10f1207620bdc07d01b205ec52c8a7314922a3c9bf8a3707720dac33a80a282f71fc406c887300921f04425801d118a128a06cc07d009205ec06c946107120624206ce8d153254ec619438990b61fc41ee8391109e2d1c3d68d85159a483206cc0d915190d460e1831d05fd03660bd80d903fd0b6e359948c81b301240bd8a850d66174453987cb136e26d45a78ab917ea0b6c39b8a49141a2a6420680d9131e0d441db883d03c20e241894351803a2a1439b87310f9626d45fa825f0a6a066c4db8b4f1382223455c89bd132e240450688a901b20edc81481d903a2077c37f858d061602444fa8017263e0c741a88a2283b31c3c18684792219036654c8731003a01240ec879b01b1103639b85350f061bf437d858d071302443988a0d153227d400b80d9076e4424511831d1d61036654c87310fe2076442a87a901b10b6e3e589bd132e4bf429a87cb136a2fd40cd89bd132e1acca1182cd05963f6c16d858c86a34244798425f88f6097a168d50b13e507663f88351267e14740ec85e5159a331c2e4845305a107668be85db256207621a8c7ab0f521d2c708917d0bba076664080e1103905ee02487f10f8205ec42d884f178e485a0bdc1d900fa16a452c8a73151a28dc5248711277e0b243e592c3136e26d44e086b90d762d3c48c8ab9111a32841879029012a21f443a88cb116a2d8c675817b00ce22742fc8cec854f229443a809521ad097e3208b6e840f1f043a28bb50f6a354c98541d98f82007410383e503b2263c41e92e683b3081c1f2801d094601f400e8207076e0f9452c83350ff2097c5398a8d149229f4506919f0d5a324439c84fb136e27044c38b4f111a321481482a70e7232444db8987190a26fc4c089b5157224045a78797221213f40ec9060854f0a9c3b58253194d0a9e47d8389054e0fe215cc2390ec1) (ReplayFast.packedGroup 6 0x2d1203ec07d151908ee0e8872880fb081c03e8a8f049a2cd4a978a7300222a4431b8b4117ea2e84413882b1bee1e2c3c68883128232dc21c823a849b01f41038a8f2a5e29cc0088a9107e218dc30a824d14460a8c3988b392a5e1fb40089495117a20ac1c890230d7a0edc40e80e106be0d743d682d90d0237fa151c2c10c2a151c3f680111aba1f244db89b512022d04a4a8e351bee408c781881d123e03cc070935320ba3d6c02c838704b20baa126c6150fda151c1d0824d103e1ea435f86e30cda40da126c6150fda151c1d08f75103e11c42348f0926a61bb440e9433001e3bac07082d51861081e5468a8f0c6e0044126820715322bea126c7ed00fa183c4338be1049a0a1e53e8a59092e288a126c8670c1e2d22103c07d040e29f41268739141a29f43568011152229643f686371c664efc1458a370722401c51182d3062e0fcc457866f098e06fc0da9163159a55b415884f5124109363568011152218dc3e389b5168220ac11dcbf5277e162c184888e840f01f453e82070e7228340088a910c6e38cc59c8615002252544159023076e08ec18b88af098e42f211dc6150fda42cc3be82671b0a3dbc157420780222a4430a86370d5a00442d487c7136e26d44c3899d1682525471a88271b36408c3c5878d0eca2aa436b8e3911e224bc824876102fa093411c407d8c6e004403e40859672525203eca91151a32cc524401180fa0044660808480fb021403e8bd283ff167c59741d984da09cc2144175838a1bc2090c73f1f7902160428a8c81eb048407a8df2810b05d411d80851d5a07fa042c175040e021411d81d900fa00d48388a2b147e0b6c523420783b21fc400880850f82292488a803483b305d40ff820700fa08ec0ba80110cba1fc43e0884f076e1f2c4db8a3717062464627836b05923c2c8b9417583b20214103823b050e004432e87f1069e29241ee901f109e21443d587830a3a05d42ec860d26de4ba46c2835b04c60a8a1a7c23b010a100401a41d9810a081c03e823b050e00442008673104616a401a84fb14b21f2c4db89bd136a265c55c8bf517064efc5428e7b0d660d3c88684790aee41944bc80970612220c3c481d8869f461c1858e070ffa0df4301889c86171db43b7889c83b314d488681d908f20c2c8324287880210fa11dc287040e08ec008807d146e0dac43087cb1c0e26dc48c8a372a761c441648f0a847700444308a49069e004403e820710c208ec52c8535091a13f22bbc5af196d13f60088a850d6601f4339820709f6296496182c114461f2c4db90a91706461c15f853500620cd404288230b524e6c6af84fd0c0615dc95881bd0b7a381c3b2933c8b7b1f2c4da8bf5136e2d3c15f853506ca0df4182889d1132016488689750ac211e411985afa4da19622bbc6031706261c54287f927da2a6453e939f257a2c5422b896b265913f63fc84fd08a90d3e10385d10022218429a834f091b1794306936f0ff21f2c67689b700b22e0c3fe880114924fb41bd92ed14450d3e042823b00624e6c6af86c502f2081c2e885350f261fc4008865d0f8221541db88610f9626dc4da8b4f17062ae4524834f22de024404a92e7091913f63e589b7170631846768801144601641b2917a891b1fe49f6939f14fa1ff4558837d0c06227445c887d00ce115c2b0434fa0ca308c189423b8022021432e87f104761e6c01a83e501ce0d3c42a423b840e021401a87f100220f943fc865d219e4ad43e088550f0608ec143c01110c2292211dc0110f9626dc5c1899d047617949b78c550aee0b4c511423b81ce0f94008865d0fe2515c14384b1160629f2103c20704762a3a200c0110cba1fc41f280e7118a0d3e89687ab0c1a177211dc0110cba10049428401002240f4042879b002219743f8823b109e183c81e851d27560d3c65c44018802021421fcead00691006008865d0fe208ec427860f027e4f4c57e848c84ab24b4608830c810b2a34008865d010a09543f8844d03fd09565468085002219741f1885105321fc442787ad06b60d943c187ab04aa1fe4867807d089a29642008e07072605d43b295b9133e0a8a12ac255087e2a3a226c7c10f2a212a21fc0110cba40f43ca928484ab0214008865d0fe20f8c4278a8f04771eac008865d0c1e368206cc6bd2691021654680d900fa021454287cb136e1acca9d408580fa004442c80d914b21fc404288350cba08ec1f190cf25620954200c7cb136e2a1429a8e1b1cf509567d7930b037a500a11dca990f8e26dc4da8b831d1a14d4547823b25c223b211dc2bf111d021612a83e30fe2004432e88550f5a1eac42c90cf010a0a541ad823b05463b94139877f09d61762151c7a9267908ee008865d0fe2558c15195b8810b0f8c3f880110cba21543d68859219e2184019823b054656e49b7800f2b5e06f404242a384de201a12ac2070022216406c87f10cba0f8c86793ed15321f1c4db8b8314fa3a341f187f10022197442a87ad194e067c11d829519120d6a11dc3e30fe2004432e88550f5a1ea4017803326aa003cadc880704764daa103c01110b22a3a06cc07d00222164430865d0fe21f042e5879521e20a6c8f093ed01b2296c51c8a93149629fc29a925481b34fb40518a8e817b0b2451b40a3aa72381a027c6ad148901260b19504803b1cc4394401180fa0044a78807d0146))) (q (q (ReplayFast.packedGroup 6 0x5132058c4f70c5902b61918075009b05a470b4045809a0c8c02291c700f24ae40b1857b29d6027c2798622808b02c409e874d01321cc402680870646005c0229149013e052c0b780ad05ae30dc1d7ca73075e296c5288ab720290ebe53983af14d24b1c31c8cd720290ebe3e389bf130226d45fa89b7169e3a9c80a847514d637ac85a8dad0cfd0e7e6688f1c813300440554045827a1d34398804d010e0c8c00b809902c6385c03a804508ea0e7a022c143015e01643a68731010e0ebc022845f094e149c29784ef09e21394a6b841f0742103e40f87af0f6211421d7c143015e05143a6874b0e62021c0068207081e0ebc2538527245213bca6b841f94e6107c3e389b7136a2d3c5fa8455202a294222ac5350c6a157a20fca5b14d24054691853a875f081c0068087075e310ca6b841f06ca196220fc1b505aa4dda207c52f094e310c34f4207836a0b541d09376827b02c40268323002e081c01881631f0e471c09e800d243504f60268323040e058c70b807500b2471c05880171f0e00c48a1813d028601142e48ac309560bd40df82fd08ea111c013852f09de13c4a6b840f0f4e0d7440f8e8d08aa1f647318a590a6a2fdca5e94da881f081c026832302c6385c0228017016201d42e484ab088e00c48a18ac3037e009c27794d70a5e471c7c38145010e2dcc320902d08a9081e058804d010e0c8c00b84ed1c2e059420f865d02de05a45b98207006a39742908513013e12bc0048ac303e606fc11580270842103c23588510c81081e026841f01620c8c00b82b328fa08ac0da82068b93011422f8703004e0ad42e440b1809a0c8c00b87450dd602c401a8483083e13b6035809e81631d14191801724b6013404c814302c6003c70b848100ea12b425584ed015f1c0ca988026809b0c8c00b85a10b3619143a2925b009a00c433d836507421a34381404d802e0c8c32287450dd619940578165016216842d28035090601343818675060e082439587b7266919d6381809f05ae30dc435842c809b19143a28017009a19d2375c1e9056608aa346c0870132003c95a848126a2153432c467b815e19143a281650646005c92d80b1060e10ac01a80990286003c95a842309020824395467589060da629584a8809b02bc322866d0cca1d140b28323002e496c058859b0b42169422f84f3001e0b5c2ea8051009a30dc18083af0e8a0d941c58675045607a41b44675810e0acc32c80350bb617843d78d728cdb19b4a1246658b3602bc2d0808706460044332830706ca0e8432c466d88da2d42332c59b0b4219941b283a10022021c32cca8f0cb227345fd866794ce405453946658c8a1d1405781650646005c92d80b10856199410486670845199695f80350132003c95a91168c8b191419185a50b4202bc2cd80b1002e1974332866d10b60c1c00886670846086422ac5c51bd6115454645c595122a045498a5d14ee29ac64a85e70c721712336c4270ccf0f8416e809e8ccb19140088017064619742cd85a10b4a021c1b283a115324f9c4db89b517062fd432c8a77202a29aa32ccdeb1001191600b8323015e19742cd85a10b4a021c322830706ca0e8432c465d8e963e1a32cca9914b229cc54687c7136e26d45c18bf52162483a322c1c30b3616842d280870c832a6452c8a8d0a6a1f1c4da8bf52726162a31acdeb0bce29aa311c2d726691726ace842b806600bc159822b1786108a20fc323002e385c25684ab02d213b4201c7032682009a103c1f3006600bc31a41658646005c8ea81650456106c6ec82070f86005c19191d502ca08ac20c80c105661eb43d49133266a0c0c0da8403083637648e38207083e00d404f800b0c46391485b441f810e1eac3d48099001e4d4423a8a99073f2a347538a58840f0c8c8ea801702ca08ac20c8e170b4203048e382b30f5a0c0c0da838b06ca4cd461b87a922661e9c3d587c11522081c01a80990b92003a103c48306821ca43c18523177a398c5478deb0d19059619187ad060606d48ea838b266a30dc3d491330f56005c10482071cea385c2d081650f8207a43919351001e17541b4c3ef10d610aa0b2c3230f5a0c0c0da8164840f0c8c3d68303036a47540b78163080a10746ec820703e600cc14e87c3002219ac428420786461eb499a8303036a05bc0b191d5083a19041cf841f186e1ea48998dd907160d943e081e90e3e1c8c548803506d214ac9f685250c6e19a410394531b89190600b80b10c8207a439180350a5612b2320c1f30066565431ac4870c5f002c04f416586461eb461b8e75238e385c2d087c303e6004413b8165151e37ac22a416594b62a1c0b28a748c470c8c2ea91d50f5a30dc3d49133002e0acc20d8419006a37648e38e170a562a642d084a908a653022f1cdeb151d175604c85d182c6374a2e4c48126a1171e4c39161034a1e5c5c186ad18b2320c9f982e1070624b444e85431eb917164db89b5137e2d3c5fa8981198e432433b84532185170e40b84f10d4d16f63a38599253d16be1d08865103115de4318819102e13f63118fd8898f0b4c180913900f649fa24bc67314da398c246c5eb19b110fe2f38cd88803078c47288e710f200b429f864108ee161a1f9c7bf23c10e1e1e2916d069f243c12b42db947247cc51242b1907620f40a442afa2ce32ac08b881c85471fb4482424d878a) (ReplayFast.packedGroup 6 0x3f7c8a38ee5020905967f0807910263f64235857e82c728f45188a151c1a279a0a4c75d099104f6a0380f197f632da063c22b04520ad40e640b98902118c25440af804e20743bd40ab94b64b1c6564045815a166c06381ef015e009c02280ab002e0c8c3a286eb0b4202e403585d5006a19b46e981650a56120c1a080f106ca0e2c202841d027a30d429287af0c6e21345478a91273e3024a4a413d81e20e2c1b2801701561d1419186eb017201ac2ea80350cda031c3c1879315222a3c9cf89c7168237b2078c323017201ac16e40b983de02bc01380ab0646005c3a2925b01e2443c05c40f188be003a05cc1ef015e009c0558323002e1d1492d86eb008a003c1b485d1015a02e402c81ef015e009c00b80ab0e8a166c2d08b510682031c19186eb0b4a1b0c1b48d2f065e1eac39580f105fa0824211842d07c221aa078c0ad0b36031c2d0832305fe0d949f68ca2818f07bc057802701560c8c00b874524b61bac0568373018e01ac007848108be12a2057c0ab0e8a107a055c1ef015a166c2d085a5008a0c8c00b813d01561d2c24e849501e2100c013806b0172528c1039523015d03c61d0832301e230dca9a90ef05ae003c19784e9075903c61d08323017203c4159842307b21032078c06b040e003c05c809907420c8c0f9816305ea19a410c88af05fe088c07887b70f721ecc0a484111d09086610c842307b610320b1c06b040e003c05c802507420c8c01a80ed09820cbc389821902c6108a197c7b70f7211420b1d0eb07420c8c10c842d10b62b1c1f740ab827a0e840f780ad0b361694191801701560ad41598027018e01ac05c8207001e0dcc22f8ce106d212a4224832f02c60bd43e187bb0fde103217ac85b07c2109a0b1c2f51585031e1d080450646005c61b8dd32a6a0b5c0b18369001d02ae09e83a103de02b42cd85a10b4a01141918017045651f40e881c3036a103c61b8dd323aa43bc06382d702c60ebc0078e330156398c54c8b00881f51f40da8323002e08ac09e83a1015a02e421581f286e70e842d08499092248a427784f1103e1ebc3d890ef08a2550a09ec13d00b20c8c02280ad0b4a16842cd80170cba374c0a5842106e6067c54c840f15122a045498a5d14ee17143e386ab002226fc59f93971302156c33c440f802e0c8c09e80590cba02b42d28a990b4201146e9814b0b36103c0088a59151a29cc3e385fb137e26049c98678881f005c191813d00b2197405685a515321684022859b1ba6052c5398a8d0f8e26dc4df8b831302103a210c731013229cc54687c7136e26fc5c18981081e106652e8a6b0bce3092207cdeb0cf23164739436988be00d423f8368875f02b42d080c700660a7414d824710a90dce02283231ba60c1c20c947c865f070c83986f319c2003a0f7c045064601d40b48dd2827b0c8c00b865d015a166c2d085a51532296454687c70a6a26dc5a794f10abd031e191801706e608aa056c0450646005c0638c3903ca016403c814b027a103c056832f03de09f404c9594865f103c02281e502c6005c19187450dd600d20f7d5950e961d341d740ad808a005c19180c700d60cbc0f28163081e07bc09e814b00f201640568c39001e12042248447084213b43a684e489db01140f280170646031c0358c39015a01e409e832f081e058c0f7800f090211242238421223e00d41598475029601648a18ac304563e1c29382fd05ea2f0c14a8359075e3a343ec8e6314e6296429a8a8526d252f451e442184fa0264284922b2285103e210832f002e0c8c02280c700d601e402c81e5015a30e4207827d013213b415a80270a56130c257845309e611b42848a8d153229642998c1889db1084022801718720c8c063807904fa026403580ad045651f40c5800f038606fc985847f2af24d440134421815a005c3a28483095a14ac013841f837e0ad4a3e440f806601140f281630646005c207874d1bb2369c21092cd2b39103e09e804503ca052c00b8323018e01e402c8c3909ca3e1c1d7ca731532107c20783ae89cb1cc41d78a73083e103e3e389b7136a103c5a78bf508aa29442c290c8883f296c53492c708aa18e4442432f827a01140f2814b002e0c8c063807900b230e431b832f1cba1cc43a2874d013229cc9f3840f936e26fc5a7898108aa19e46f58a5c865f01140f28163002e30e412341ef836a2c8401a413d808a07940b180170646031c0358079015a30e41d08207001e07bc197840f004e06fc15a947d0e8a04f4123432f88fe091e33580110cdd07be00b8323008a031c0358079015a081c0078c39048e12040f780ab802209f470180ab037e2b0a0f7c045002e0c8c063806b00f202b4103800f03ca058c23f8035056612041978bc307b2358c0f7840d881a2a32197c04503ca005c19180c700d6447c03c80ad040e003c0b1847f006a0acc2408475074230e44a7832f10b62194731841f03863a3452c840d0a6a52f451c441f802e0c8c02280c700d601e40568207001e30e40f2816308fe00d415983a1065e216c731848128fa088c39881d11601091e00b8323008a031c0358079015a081c00783a11872103c01381bf29463ec415a947d0e8a07cc14a824704ea005c0f980332aa6337c02c947d0e621d3452c946d0a6a3064963440f88be129c29592292aa613bc207413d806614540f984a72946)) (q (ReplayFast.packedGroup 6 0x84316828e81b323d443188570aa2398c221886511da0b4c1cb87ef098e10fc22480d91482291c35e8b0500aa34741db90b9164e1c6a224c44311ea0b4c1cb854b00e6342c18081c50fba36542bc40d98fde0e5c16988ed0886131c00480d92ad20bfa06cc7ef072e0b4c47688f510c6219442b84430aa2398c263843f006e002c19a87d50d8e11241db80d900aa253a21fca7914da10fc52744c791ea218c42b85511cc6110c47682d3072e222c27683b7098e29e4536843f93f614f4391843f14bd1c8e2a5807306021f742bc85e519b1154622188f510ae073c48f917d22a63c249c044ed8886002416983970fde253c02392cf21c9131e7318037066a131c224c42b0892298427689ee889310ac22489ed0e422942263c2d30a9601cc18087dd0af217945398a670e4627d2224d0b913b627644ef8bfb123a26042c3858b1b92054688385e70a7605442dc85b709fe035421b90451195110e47682d3072e110c49084c70892154418088919b4a01fa363c9f30d8e2a2a2a8c449098e0a5c221892105a60e5c18f85511b4a4072363ca570e4229c22a8d1d11b4a225a224c8f505a60e5c2a883010fba11222a8c44312421ddc1cb82d3098e0a5c47a88ed0fde4c44563800d24d61f542a88af6889323b41cb82d31afa0064221892111ea1fbc18090a30fb61f540de86ed0dc6003c3dd84490955131e221892111ea0e5c363881d0eea01ec26390a30fba1bb42bf46c78d8e110c49085990efa23d447684f509e2523c4488019115a1f6c25748fb8b32523a472c5750af213d439646c78886248447a885710ca218c47682d3072e1fbc012802104ce1b1c26390bd06c2225c00c87db0fba1f540738547291e0fb49848033256a072a221c8f510ae219443188ed05a60e5c3f7880f123e439c2218d950c521b1c3138263047a006417f83050cca003c3ee87d50ad623949848031089653ea221c3e7031a098c0078917023223ec18086bf0fb61f5422186ee922f003c03f80270602439427987db19e923d61cb87ef1036245c47a8011123f18540e74917872e1fbc40c881b09ee20ec169800911f6009c7df8047255d23ee010811921c923d61cb87ef1032206c27b883b05a6439c1338d95004e0f9c08c818d21c923b616983970fde0c8489082ff06020a5c03a806b112e098c01388ed103213dc40d48ed85a60e5c190830100d60bfc890829700ea225c0c682630fde219442b8de111cb0b4c07694d107da347244bc2d3072e1fbc44b48db86c22316a6888c3831a374245fc017238122b616983970fde0bfc18089ad23a201ec44bd2f32179224616983970fde0c7c966942f060201cc03d8fbf01da00bc09f82412179222e4328a48910f2fec69b48859cba5652422c7db0fba12ba41dc2d3072e1fbc40c881b103a1ddc0879463037a2b1a41bc8570fd60c6c2d783a12aba46f441d859f106d20ee42b87bd23a520de41b8427042a0454729483787c20f7c874842d04da0ada41ac3a71031201e30187f18eda1ff2386c2eb05ce040c12e90568a172f7c3c7850b0e1913f642c8cab09fa20623cdc2c11cf50f2e4da8ab903ba39841e583cd05922fd458f89b11fc622a20ebc9b5157207744de89970e6e1c243d08311061a04bc35a870d03ae222404880951fb621d44488f7e8f131f0439f86bd0e551e1e5e5877b9d0e19e23b3c2c119f91d5e16193008e9f43043268d6e8e5f18e4391c53d19b11c860489095066d0e1e16083868a13190c284471f8a6e33bc8cb471999d246ea38ac3c5058207ba389c5bd1305030e03b816b01851c3e8b3861f04e632aa385c52f1c611c1e30f85788dff1e0c39446fd9d7621a45df831b0fd11bee39e87288dd7164c30f8a9a873f14fc7b3435f873e1f2a1acc35f0f660d62373c61d1b791a3652f85fb152d19fe3f591bd0b5e369405843bb8776209a33dd319084519d63df86bd1d6e19b6946872a8cd71eb43d48317226519a63d687ab00f64462332c4f3060a518c2b9862c892b125448789db179119764fd8a4f199e28f232cd14300623974322c69d0d4a04540b8464180b201e42af8a5e8c6b12ec3c3875a8c6321a42cf8f3885c71524234857d1dca1bd2103c31728d100f65c18b4f0a6e42743fe855d04ba040c27088991102007c45d8939007a019c1718f67040d00f6001803d2015081e5a78dc7040e21d2311c7f32b45175627a8b5c8ba71b9ca8345d189e618c22e4c5951f31171669b89f08b0b0a5c73145218a4227e224bc53d092d14ae5e291968a4b290c4f78ca1146114862908a4c8a1314246014521952e4e5c600850993b6243c5fd8ddd22d913b665f8bfb13b642e21bac375146113a63218bfe89cb3e34008842a809f0f1402744a186c20d6c09f9088893b297c6e48a5121822c9c41444999f8a174ca5244959cc2517418944919b920c4a223c3c5148110ae29a8da8884329342f88a3e883f174c730441d947e05644f5440fa972348403c83210afe1f9c2508dc2881b47cca6489ba880b196c296869c87df1fbc30f8fcc875f1ff440084d701f24b121d6cc01078a50144ed4373956652944144369943a35445214341a54a31ac511432f85b2230a17ac44b18ed0b76a1780268453165469841558bda0552002c935000a116a10cc7ef1032205c1cc8d92840f0b140f9c6bb125907be1bd8f26839b) (ReplayFast.packedGroup 6 0x12248a14a878582465c38f8be5075a276c4ec8e2b08ae02545fd8e8293af285c66a89e890ef236480a45859bb221dc2c28161052e18ac06c87ef0bca10ac4e189d713e929fe2918fef048d28d669f937093ff369440c49d78ec6336450b49c3943a332c4f7498f94362904530922513d921de2c28161052e28fc52985e51bb227ac2158cd88b0b0a5c7258637052e18ac06c87ef0bca16143de8d49109e0a7c1db83e5006a1e4c2158877143a29c416086b30f4a24545538dd913dd21de2158e5510ee376431c89ec90ef21dc5ac8a85058241f20b0c2970c5603642f28a59072236d443284f71e9e0f740b08a1b1cc6376466a89ec82c329cc14b862b10ca36d427b83911e9e0f747318a591386028414b85e50c5603644328db509ee0e447a783b707ba05844ed882b131e28a20b0c53702c1270e52c8537052e18ac06c8865171636d427b83911e9e0edc1ee89c313ae27944fd82c10c7a2c924ebc2970c5621946ec49c394e229945108a8b0c7a20ac4ed89571fa63c1a4ddc63d1a2d043e1ae8d85021e009a485c595121615e479a807180e2003a053c0a71e3926b6a7c817293571ad476c498b8a96152400787b512d311bc04e494f8d8a07ac727872692174a2c98e48918de21bbc0e28b968e3b01ec31085788cd7152c2a4800f037a3d82201cc430d06129a1edc03503da355a159cd7312d104f639f890a81e31ff454b40ab828a4522037c3db06b5012e02283a1062e012c05582d7186e0bfc03782710386009c98384f7237a2f8490687af0e8a03c409e842505660824112c72707d61e7209ec139279e2f8a078c42d084e082489287268157012c1d0831701564d5c8778be109ee369420140ab8096089403f932101561cfc6d240ab87420c5c5f087af0f6643bc899889080971d14404880f10ce216c4d683a1044a0c5c02587ab0f5a475433582ff00b24c4413880ab226a1782055c0f114ea27dc0558a6915b634da078ce63027a1f2c4da8b4117ea20ac1db894f079e50a2025c04b0742089418b80f10e3a242e35e91328e3b3c5c5a8413d93f6297c048835e81e336947e4877c809713d4275804b01e21edc3dc898b261d03c6025822109e213d40118867044a26b42d3880910b60e8418b8c3705fe4c447df89ab042e12ba025c225135a13c427584f5004a008c43385a710b6202440783a1062e12bc252847509024c3c61b82ff262201fc0da820d042e012c0788fbf0f761784122871d1cc6267c15083b7027a242a078c0351c520d847758e6301e2276ca4a8a90935b1efc3a189c8844b0c5c11282dd09ea13ac27b89c3135a0e844dd82fe939321945be49ad844a0b7427a89ac938701cc2a5857c937706d400786c30a9234ba485c90b13f50b7618b8e5b0e060b724d6cb510ef108963a287ad05ae0b543db800f0f720c5c2308b51135a1df41388224935b1ee43db84eb1a5d08963be82b5044a07a42408d2f0e4a1d743ce8011099526ae01893cf084610944338172933f2a544fb8a691472193429e8ec6932313d42be441f9392107a0f2c16f0b4207924c7c4e5155a2b6c759498394be17c453649798c9a29aa4baca35148e32844f9496b94ce288c4fa8a73151e18e40ac85eb1a2124e64308d3a84c3098415b492f8f6215d42bc846b00f6009a493c593153516065a08ab91c6a1604764491785960b3443e88f5897a3a7a456cb391c75225e2cb8706911742e459390c08fbf4aeca7547dd834a000486982e702063d4a3edca4f002229023eac879077a10c42b04723863a005c3a581c31fda41cc7588c4105ae509a363c61f10351a5e3d687e489df209c144882a89db1d243ec439b8fde086440e86250736206a263c31b10d21fa223fc7470e2611bc2de88e3225612bc34b8f730afe1ed46ba444b902e1bbc2798c14889327d46ec8a0c85eb291466d8a3281bb3f8437c80d901ba1fac3de88572aba2c2c40c881b003213dc6ca92af0ad615cc84d81cb0a6245ac25341cba83a2134291884e81bb03640e580dd0f5612e458582f50636112221fcd950ad64bda17ac4b90f5603645ab8448839703643d387ed1616398c22480ef86362d5a06ec6f901b203740e58031209a03ba0e5c6f901ba01ec21f802500e63f84298847f001e072c17f942f04e2006440c914305ea38ba0e5c6f901ba01cc03d843f004a14c423f800f2256072c8a1844b0fae1eea23fcfe1001a4b340dc848700320bfc25384ad0ae61f6c40d40ef8df2037403d843f00e60364077800f259a06e417f831b098e185423f44c79fce11fe731844995221be4a4a8eb913b6564c221c90f2a9910fe6ca8027103e0e3627a857481df036437c8fe108c211fc2ba8d95039650bc00c80ee8397118437c80d9063e44ac077c4ab0e621f7a06ecfe101b20c041828f690af215ec8958d950c52118495781b90fb6003c0e5803101de32ba06cc7ef072e0b4c47a886310ca215c221800901b21be406e84ed087e152c039830121ca44ac3ed87dd004a15ec1c680e3039600cc1f6443f81ba23d42a884430012218c476843f2622131a06ec5510886002447a88630892131c2a8844911ea218c476839705a635f400c844301ba011c40e830112421f6c3ee862d09de13cc25744c785a60e5c3f78361158e008401282670c5a248221fc5510886002447a886305a60e5c3f790e5004a)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec2a6800f10ca206c5ae84f107462e2c5f090a5129e090c0ce81d10112363401a847529a63e140b14089806235cca92407f8546020495a81770f7e00440e787ed00fe1cec044881d189a40bc40f86f10f7655246c740898546020403f873b256a05dc3df8011039e02740db800d011235cc1f585df0bb607440ca95630216043424c830528ca12541fa408980220a8c0bb807f010206dc150873b0f7e4ad46c68475013a073c3f683750bb2022429987b901b600d44a781bd093208747c290f486eb05dc1518081256a01fc0db800d05421cec3df8375098600446c68475039e1fb431b82471c663bac09d80db193614cc08e83f30932197410e80592ac620ac6208eff13b5130e15180810e76004408688110bb61bc4719818b19360fca1bac2a3010205dc03f92b5013a1cec3df957325050a8604081eb90c643420dbc73b256a1efc3f681b6813b0a8c040873b0f7e1fb4008809d036f4c2c2f08eeb0bb204346b9853910c6091a04ec73b0f7e06dc11081e71246027493d848f0f3a1a24113407f8546020495a81770022073c3f6807f089e218c0f58da5103e04342ed85e10a9a38cc0078c9b17ca4f320f5c0110546073c3f6807f089e218c04092b502ee4f3415180810e8600440e78c4d0f7e1fb43dd8515261608840f3879d24f501fe0bb82a301021efc00881cf0fda130c03f8c4d054207ac1ba44c380463694a0042a182ee0a8c04087bf0022073c3f68c4d05420dd6007854d1e750a860bb80110546073c626807f003202043f6937125ee009c150881b103e0c0427a84f110890a86151807f0fda02040bb8011039e31349b892f7004e1d043f682a3010200440e78c4d26e214cc3df86c5098613d4564849914b20dd454882a1006235cc6614515802200bc7198cc289871fb415180810022073c62693710a66130c278881121a2004415181cf0932006452c8375152213a663e84e889871fb415180810022073c62693710a661b1456484f9093229641ba8a91054200c428a8cc285431efc6c6847509d105de15180810f7e00440e787ed0aca207c61d86850aa2008c2628d8f00fe003c987817703d70c7c550417780220a8c04087bf0d0a154426184c5001e1b143f685651592207c0e78c3b1b1e4c3c9b885d70b9e008c1f48177006a1a040f582a115221e0cab383728d0b0a8c5e94565854602043df801109d61d042a8c5511eaa36bc0a445518a3a1e74857802f256a2b4a222c11704de0bf41d542a3888a23ec1518f04888b18542398a490aa211142cc8564888b16747b4806d123e29f435680111522154451187ed0d0a218c30a85472726111410888bd150a3ae44ed89d91ae2267470e92e3103e1d94681875b141a12c491185d8888b004454887ed0d0a218c9c986150a8e16742ba935301ce3da403b806d08a61544511891f14fa11cc0079435085e111423291ed1c66091c97187651bfe13eca5592a5152a276c16087ad1ae2243c71c8c5d0e6235cc542491f8c2a151c3f68bff0b3a15d47b48077123d2ffe2a88a230fda1a14431801117fa27d22b2c6150a8e1fb42b24bfd95224e4c04883ac923f11c440e92e48d0b004448f82971d7a206c2ce92e30d0a34a25fbc3291bf5113610a8bc7089a467a5f3cbd11b2a1ddc88e4709873605445e842bd9492288c50682c11cf6077457686b3121a264c5488add0e121fac42b8d0c83e30a6c0f842a18542067413482bc97cb079c93d416182c2297a5bdca670c7a17021faca1d0582314c5bd83f497a31fbc96f4bcd93e629945388fd1144112ee25d92da978b165464787e4978728143268a1297830f3c4e54bbdaabe52125dad56114bd2ec617a853d14c51c7e2f3871e9747150c44e405780ae003a50fc6ad143d08ee23a823a972f21340a38d4897270f842144b918c9a298a5c4ca2d277a25525bec7f30f7a217c8e14b77aa5a213a087c4f71dca043a5bac16f0b421a9a5b4ca91146e299c3268f7a8cdb19b439240b1903602c440c49ff875227fa5adce550c8600445144b59832a28d25abc7bd2ae12d1e35e831f03860484116826d168d2d2603a8ef6968f070c7ff4b458e8e34843d487ad02ea2b6c1d48af6966f218c2bb8b17075220723a4c74919792cb636081c68dd3206440d881d0dd2518a595cb2b074e0ea440e8b2696571fac42c8b16964f364c65546658cca207a590cdc90b192c5e40c881b0eee364a0bac77702e92b663308ad896230c6c8d34b078fd6259257fc7eb10ae29fe10a8a7f1099148e291824695f721945c44af990d22df257bc32116212bce213842d05220ada56dc747015d2b66331803495af4fd42ba4ad58dca15f224bc49714d92b264318816956f27d4048888a955f19342f8925e955b0b4c1b049cb859233924c7cb93180116162c3858d0c72272a08dc077023615e2244c32716ad05862f38a6c82a30a5c315858510ae058406c85e51cc610ac2449391155a054451f8a5319b227aa0a8ce63131e29cc19a8aaf13b627644ef895717f624744c08c5b1b8e54a466385871e5616dc4f48233131a054474e90c716492abe85c83c513ad2ab650c89e5143a1c8450b44898652355424448139492299c5438a9089130a5c31585851026215c0b087ef29721eb42444a9586c20d6c09f83ec89130ca43a680170b4a1224018803307da4524a8f835c8913) (ReplayFast.packedGroup 6 0x2d045cf897d1b3a366c277877a80b7016c7924375858206ac8d642e5858206ac5ce42d7949252a455842b38e823aea135c32704d50aae1ee842684d7169413542a38f7e4602135c7410fd1016e008885f10ae2174524805b066a299c5478a730bd609ac04e8a0d054627344818e2114460decad28d0f00b2067c0d58bed14f90a8e62a880114460d94190912085430dec1608d1e84d7299c5478a730bd618e429e80a114b207dc4b0897d202a32dc0cd91070cf219dc043809508ea052c293826b198e114c6e6929284d7254c4ab88f7139a16dc2dc909d09a203541be8efc83ef29645338a8f14e617ac5a7803d08a9016e2d28857151e217c5248a370022299c42e8a730bd61efc37c8243058631544e689d31206243c446805b14fa25745068bd50e2206840fb405b8022299c42b8a8f10be292442e8a730bd628dc1218c55139a240c4ab82c305be14f44d28a0d013a2964663805b0d9a4a6a121ce211445051e5ec82e680c3051c5f1405b83ea0b7c0088a670bd6372c4e689cf13a6255c48189a1111a090c194832513ea29241728fd302b20dec91a8d0f00b2018402d8a5926560ffc0cf8c7107860f041558bed097623e453e88ef200206945868760848700445338dcb139a255c12187bd17b5090e2d2859913ea3f4c52c42138a8e4aec2ba857926a611ac396413780f204da0d9ca710f0a29e20ccc74d00fe02249f6819906520c7c1928a23058206cc2e495070c1601645df9353151e1fd420641b380fe00440cc831f14460ca44fa832527da14840488243149106660448ba501120394109807f033207a40088a7327da1e9c2cc87e910de06cc2f28d348367151c2ba857908d64d4c230872d008e2efc00782b5002e06cc11642439ace06520ccc089033216643f441998332004403f8089042621bc58592cd0a8e1eb43e991d505ba01cc3098b8f001d084e0cc80890b2a1724a83860b0fd21f9c3d687a7120a4d4c0238213285e4b34ab68465001d084e04495070c164d4c9ae85c90b2a151c5df82130bb21a446e64227a54a1c5c6e2421392be144400b8c44833301fc547807f0ef2022410995070106172402c859506ca4fb40cc87a7120a089c2359136844f0224109859500fe1de4a8380830b92182c9f6836500b206643d393530dfa045c5df83b1076a0ca4135913e83332d340cc8a2284270d9400880e500fe29cc0f493ed16aa1ffa0f4c07f151d0396044859901c907663db8d65256906de50b83c514510396044809d0e861efc03f8011021a42043f0832501ca1ebc43781778b920526a83860b112503963a187bf0fc201fc0089081064a21bc07280890e861efc8408325021a02742a380110b92541c3058059177e52c42f085db0fea18dc64d865f0566491c0f48293091e089c548819f2956276c48182eb144503960449081064a01fc3a187bf0fc2151c00881b702ee00d40a487270e4a079c240800f01ca0764305865f15ad076600887e100fe21ba0bbc4830e52084c256852d10dd05263d7810d013a05dc0a441b781121d0c3df87e121020c94086809d00fe004401981e924f61ebc43781778a8e1724a83860b177e30120a4c07f00221d0c3df87e121020c94437409d8b3a0ca48404089810202241948d548113052400881cf00fe022454893ed13ea05dc04e8a5882ef099451d93b929c2293204ed2471446018c206408982ee21a40a48011039e01fc04e8265011228ea0bbcb8b01010276923809d27da29f4356945b02ee0dc49228a1c82ef279c50a94db276639da0a4c081021a167c03f93ed0022073c0a4807f27da00440e7936501d102264fc9397011103a64e689db292a4e5c0748a58813b4fb404e814994f228f454184e5152e1a3426c409da71a52544ed89d917f62e0ca14939f04ca27e4044d3b912a901fe151807f159a022404e83a7029206fc18f9021060e0b5c9904149854602043a0807f054602043df8acd013a0e9c0a487ed0022073c0bb81b70f761aa4044810a836f1edc16a930f090219b20cac011152102760bb807f0c1e022404e4177811201fc30c860f159a17941518011039e30ec4328b5d04da058c18d924702ee1aa452c89f514464efc73b417780fe2b3461d82a3010209c41338c3f0f7e00440e787ed02ee1eec299854d0a9e2a44007819d03a228dc53e86ad178105de03f860f0112219430c8b5d159a30ec13682a30102186c3df8011039e1fb43dc955902ee07649e78b131e3204fc91841779ca636c487480312461058e2168425027243a2044c07f0c1e02220a4c7b90a9a153ca2883e680ff0a8c04087bf0022073c3f6807f0292218c2d18b2f0fca303c193844e8293022403f40dba7264efc356828a81130a8c04087bf0022073c71094b9279901fe15180810022073c3f6807f0a9e036c0448b050d52042e0858a48821b1efc897408981b60224431809d80220a8c0e7956e8113036c03f800b054602043df87ed102e022439d86bd2ae6528440e87e30292027419540898fda205c40d827300fe153c6d080db054602043df8011039e113c89a877d01363bac27a84f10111042e5488a3713ea4efca7040db80fe153c151808100221fb461d8865103636845ae8afd09ea13c47758b8b01133034868866e80ff0a8c0408741054602043df92b50fda05dc00881cf00fe30fc61d8da5189a)) (q (ReplayFast.packedGroup 6 0x11520a3c06b10ca2a3c4348a730bd602b419385a50142016c5428d6b15220b041f886ab069a283439a81ab028e0e041c18201130e2e0c480892d1dc641b43ee8ba284031cd40ee88e9121a264c4ec82010262076c28582ac869b016c54286ab0d9201ac4328a8f10d229cc2f583270b4a02b46b58a910c7a0b0416f874d29721eb43d3853d22a224b4459828b076e27644b68a372b3e106c82c432983ba1cd45c6412d871622bc71f9319085902b603583270b4a35ac548812d0c9a14f43d48a230b520fc402d8a85014202b43a38b450e263aec5478a591bd603d45398c2d0762025c4be89d90d26115433c812f89de39c2056c06b064e16946b58a910c9a016c5428a23015a28340ee8a7d0e6a2c02096c06b064e16946b58a91144602b42d4805b0fce400c3988b7b14e503d65398a59066e07dc4b0406b80d61d3400b8dd9065229242d2805b025a299c07a86c912ba3ac438987bd1446296454892a50582103207ac12d14ce01ac0978a4901ea52e43de8a910c9a0a8671b925e825b01ac6ec812f0ff229242d2805b0022020454882a110dd03d60358dd9025e1fe452485a500b603d4548886f025a299c04082a196863e641f58a22825b04bc0358dd901ea2a442f2805b150a29f43558a490b4a17c452c94b90f5614f48a3837681eb004442e8a670bd629ca035c12f1492169402d8a85141a0d3400887bd14ce04b453e86ab00d617942f88a59081e288c1bd853d06e901ae506805b150a04b453e8735025e292403583c107860edc1a6801114ce03d43f987bd03ba0cd41508a2306420b4c1da8a590a6e0f9c84e836519ce0bfa1f3c6ab076e004453389cd138e33cc45988f723422f3c3c1850d10aa22a431b8916825b292403583c1078604bc1a6801114ce1ef450680f5066a169402d8a850e8e3484ac18a2314e60dec16085eb2b4a31540a38059139a271c0cf81a703422fb448188f714b214dc735805f11661ad480b887d119622a4259812c80d704bc1a68a0d00b62a140ee8a490ff216940358a2306f60b04884890d1706240468782e9033e06ac02c8a7d0e8e2fb4ac194f118a901ae097834d0022299c3de80f5141a29242d2805b150a0c8469082d30d321f9c53e8a730e6217ac1f3913722720c0457b806a87cf0b4c0088023099e0f9c1b2830105fe01ae03591d110290f9e35581dd100227344e98d7119e622347af8c69179e0fec1fc850d02ae3e421dac5a506421f9c39882d31a421fe47ef807906ca0c0c0cf86a2869b283402d8a8503ba292407a812f15224a941a68747069e288c1908d212aae1c4c3d4846d14b202043778a670eca2aba1a7c34f22110d365488a0d00b62a145248a7d1d72466207ac05b01ea2a442d2834d14e61a64ac187471de50d3602d954f121a2e0c07a8a910022299c09782bd949228dc0e7c36b167503d60978a49146e0dac02d80a12a9e03d467b8eca81eb28dc52483bf141a2a14aa782c903ba31e4486890f0f1e1e4448c8929068a03d41fd412f951e29242d2805b150a02840e78a23025e4efc1a68dd9089207741da8a911d321ef439882bc876b288c160891320190d3602d81cf144604bc9df8a8510ae218c54893930d264a9491782c10699073e52485a500b62a145a288ed039e29f451b885710c61aac54893931ef6276c4ec890f076a059462743b580b62a143d694b92a99073e02d8a85168a29f435588ed146e0c842d28dd9181e1a5caa787ab0f4e24340e68c4e825f04bc53e82df1492169402d8a850142073c6ec84491d7a1cd4533853d057a2bb490a41cf8582016c542812f14fa1aac42b8a91254a454403f8a66825f169402d8a850b7a1d1c4ae8b571a6228349528a91272607749ac882a80b73c9402d81cf025e090e736886e825f04bc12185531e4a21941f983ff14f904be02d81cf272629cc1da8b4f12fa254c4ab8f251522028452c93bf1c42288c0978a8f10ca0f9a097cbf5066e27345a08d9d0bf62f242778b9f18aa19e40978e86839f0ed44ab8f2510d2218c54783f51c42296452489cd14462ac41bd909d14ce073c71b43f59e4a218c54788691c420fd451143b5848639b416f805b15221efc52483b514fa1cec1f98a59039e299c23285a31a622a3c9528ba688cb2a44533864d14b2292453985e708ca0cd4543446594ce179c548864d146e2da41618e2a839f016c54887bf039e563c41c440d8c9a2e9c85c8a8f10c629cc2f38e2a87e71cec52482df00b62a443df859d013a4a94160840d14e634c454793f907e642e4533440d881a074484b900c881b1af439d87bf1a9e1cac940878308ea14cc5cd43b5876a0ffe02d8f2514b20fd45478863272629cc524809d141a06ac54880a105824a941ff837900fe299c8cb9151075a276c35786b1012a240c43a8ec505d50ffe0d58d0f13aa23fa1faca49013a3c9402d8a9105be1fe443783f314ce19349fc8c0087e7167402d8a911f320fae02c8714876b292416f8f2500b62a442a983b508a616941f38a8f10de0fac53381cf10720ca445f80170d364d1c38a43eb878a2e9a1f3c55305be3c9402d8a910f7e218ca5c8a73272620e401581cf14ce179c40943b58a6a154c16f8f2500b62a443df855d076a2a3c4318a730bce299c0e794b910710ed62a986c905be016c54885f114ce073c0cc88388763190c4a98b4f12ae) (ReplayFast.packedGroup 6 0x217447188e727b60f94296805b0c89239e42e859f03a61a0c7f888e394fa167c42e87bd109e1fcc0e988911171235614f94748d9b0044215868d0a7a29aa341c6cd10ba1ef42cf87e5063e560c80183e314fa1d0445c449b8d06126c2bf857505e21ed40ce807291a314f482948b9802228dc38888b91402290452381dd0a7a1aac4e548b994ce2834542853d0d563f2a366c85d0f7a1b341f1889111721fac27f902b172e00d41ef8ef2917322e436688c79122167cac1873114fa00445118a6727da3a3429e888f130a1b5c0d58a0c917f14f45334757949228343ab8a8491731ef442e924707c71fcc64e884b07c62b6244dc53d0d5a0b9205bd2e30afe02dc2e1489385aa28d2448c59f0e9a560a422c9cd13b637dc44d482d8fea4d4a047c53d0c9e023c2c5454d8be2153209bc31d026d20562fb8b86867742b440041238106541a07fc6390bd626dc4da89bf17062fd44c0880104ba247429e858b01fe19e449685b90246010444c833b118d204e9458eec8fbf327c3eeccf7183507ce16581f28fa7195c8c6478f8f564f8a0b3c16717251e165ef878f21151e06092815e8ef70b0409847178ca60f2441547058be23a3a370c59516fd0ffe3788891038a06f41ff46cd90ba434235ac59903a5071e19289a88317062c0e346a388de554c2988bd70dee0094596469b90d21a5e2de88e28d231afc007468d90ba1ef43f58bc48bab218c30f85950f561e9c2ba881b0baa205a342c31b260d19be4a9855e8ccf273491b44898b4a122232ec59d0fcd18d63d08705062118863568e268bbf2d046fb45d78a6e2a8a2e7ce51037a01ca2d1c323269915963e589b71706180c9e482ec8ac3461c403889921763c0c4144555a0d64b5c562455187922eda2a7c649024a19e22a6cb4f007a42622a5c2c700be0baa29ccad9109d078e47381e28a531e9c3d789cd138e243c5a08ab316da498a28ac86116e914362cb857901da01b227fc8570fd6411a26cc8231f4513463d08fe2892f142424b421f8282087a261c2c11f8d0ffe03983fe89671acc31a40e381c631ea256c5470fbd0abe30f82ae81db152479a40738a9203b2007c073001d038e071800e80db01b4007405580aa003a076c54b001d011e023800e80a301440074037806e003a005c00b01d9002600480ec813f002404f44218842290224ac7c90e6e2832247c0770c42307a241ca6b0c7229da23cc05b081911de02d89f488cb016484c4455979a295a224c5f11991103e5478a9100b6288c4fa92a5149253bc52c440d92d629221ffc62112150fe65478a73146e27d452487111702299a1faca5d14a228b44f58a3f1702294a1f9c3e7152108062168201084d0fae02d83e7956e299a121c2431e490f0e2298fa681bf037c00743b5a9ca381a1bbc535173d0bb629a8b60854f05bc8c1425f87422f8440c81192aea207413884f70f024a1c31642098f3e1ff42aa86d4840713dc2138425022a09b401341958ce6056e31c80c7272504be39c90fe81fb1fac8de84f7103103062cd93bf14b20fc405082ed136e26d44df8b4f17ea26040cd80c10022299c31c85e70a764324656867909b613fc29480fd02b623544a840c18b36296417689b517ea065404a93bf0336021c4df898115722d044db8901169e261c104867307e2028454893931c6a2dbc51b820304be288c16095290652179c2fc8a67025e0c8c00b834d06ea364423b814b02b6030446788d100b20a9c499856121a611721bace8727fd0d361ea8df9105904be2f28a23146e1fbc1c893bf14b2016c506833d00b204bc40f8765103a4e1a19ec2eb0ac208cc79e432996de331c33c86770466056c27f88cf127611f212fc05b151a011418c82d31f62283461b819f00b201d467685e512421d9440e8f1314f9080e339939305da26d45a08a911c6a28dc2cd8a5900b62a345fa8b6f032a02549df819b137e260455c89bd111226dc5a783f10142097c23c8aeb0652288c0228fb1141a067c39b81d704061e447d043298ce64e4c54882c12a5231741ea88a51d0e25245f78f56832b19cc19b81950ccd0bb602d833c8413166c02d8a8d0ce602841048291802207dc5af42098ce6166c5478a5900b62a341f88a912726014c3e5420185224c62029c9b500a62d0427741058fd601e48de8319020a4a646ca412f82d244a207fc0ff020e19e207aca91018f004453340ad8bd626ea02dc06b015a299c02d808119260c9c3898a7d025e288c54286ab0a8e154c2d280a1058203d45c18901125a051c50684490c621d34a5c886514e61eb43d38a8f1bfa14fc2a08fb50402031ca35889c818f005c51180a1117221f4034817905da031c561952312860824acf4201833e0694a3e887d056a1b8444e414785821aac39a8ede81eb01ac0568a6700b602040978a23058203d2097c547064e1f7c54f8079073a475207ac06b064e016c0568a6701021c4c53e801115222a1405080f50332283207ac9d91326243447481dd0e6a0ca40ed850b02623e82056c06b064e0fc42d2805b150a028405682c11ad62a4407a844917f21fa453e87310d5606ac29e87a5125a0b945b392c1040103d603583270b4a028402d8a85015a35ac54882c10b520fc44328869151e29cc31e85eb028e29f478087470e261ea452c80f5277e30b404b8e2b12fa1a4c33c83b1025e))) (q (q (ReplayFast.packedGroup 6 0x101217dc8691f090be63268a40817f167c3f087a70f561ea486880bf0a5e1fa425080812a0e172423082f900b633c217cc71d05f20bec0078027120a31fc0f88dce8943074c54881d321a211dc9528a0d150a299c04890b903ba559214dc35b09422a5414d87268cb33af404040bf8b3e1fa433f86a5017e434402d86588cff1a0c2cf867e8d07016c00c467f9cba167c86891428ce300cc01786708cbb1ab456845d58b7a1a5c2098f0110dd113e30f88630f4e17543c78fcd089d15de30f88630f4e1e3c363857709ea3f62209c6970e2621bc18d83250032121a0b9c86506360e84212842d0272104c0b945cb8fe600cc01782470b9516be5b791ff12c1163e193865c82f71edc36286c3001e05ea206c85f1e5108ee2d782291522163c3c1823b151e004453381d314e617ac23b805b081a18e429e8b7d146e250c69b895512c21d44ab5458f8b5e08a4548840714921e0c11d8a8f0022299c0e984ff94e617ac39784768893021c0668056880f0c6c3ec423b8f7a074c3f588571aee2e5c11d89c901b2072c123423b89fe0edc0e980110d9908a62d78eb90f7e11dc0858a8f00fe299c048864d0a7a162c4b38915047629641148a730a1229244e48a231d922a9c51b83b7101508ee0858a8f1d7208ec0f58a728477042c547807f14ce193429e84770122162c4b08b4f1d721efc2d78721053a2724524410b8476296423b810b1446101c14b841f8892299a203c4770582018c3fc8a371286503434183cf12061d4a178c95317ea4302085c23b1046016c75c87bf0f06042c35e8d4f03a20bc452492a5080e0a5c1f9440790464a9451b84070592107c1b5890f0ea50bc63c18eb90f7e16bc08586bd1a9e074411d805b15f20c6c539907305e24c3c89981ed005e1a2414d89ad08460d941c58ddf146e273416483cf1005042e23b80910476296453e87f927da3ae43df85af01b60a5c53390c11bce455a06dc6ad00b6208c51b810b15f2036a178ceb90f06120475b423b9d720bc4524823b0a530c6c4d4423b8b5e3ae441187bf05e229243708a732726288c23b8783108a02444878bfb237608ec2c742f190460fc42d792a51d7211dc3c1809105e2299c29e864d2172276c4878bfb062608ec2c842f190461fe41f88eb90f7e16bc34687e110de1f9c33f8a230b920bc4294840b87de102a294c8230ff20fc475c87bf0b5e1a343f0886f0b92541c33f8a23146e24141b58529190611fc53e468d88ee16542848a728cff0e1c23b43ef8d861b1400740b78b2a218c3f2861f0fde0fbc36380b7178916be2d787411d7116be3468783152213fc1db81d300fe1d5c52486cd0f7a215c3f581d300fe20dc18f87490cfe46f42d78ecf02c51d5e54881d30f061ef434688570fd62e5c6bb824709fe0edc03f83f1283a0364366469588ee299c34a8a728d9b11dc5338a7314461a5634a8d368d4f286c4f28d411a6d058e6ca8ee504da058a351c59520051a6652085eb14991a463f98fae8d1b1d043a38eb9151e4fb4548801103a6299c53985eb08ee1ff444389cc8d070dc461746698cd253442ee85e10a3600d2334c0e715cd19961c08f931f75198e39b8e7b186519861d0820105fd192e18c89c48a731f044308d3b0a71191638b88a51e063d020bbc2df00b60a5c3fa8177002229245fe847686070b8c0e28fa90af60c04234930e85c70c0c17183068ae718e432187da894f14f4551449b8c96193c454448788de1d1c2cc84af0956144c351440b8fea0a5c3df914a88071934a5543959596256a171c7b705c64c3a17bcd95074e0bda1c9c6c10d210bde3148d95103a071417b83050f6e4c3c23486f485ef36540e28629103a15cc17b42e58fde2f9c16982e51b2a185440781c50cca0c1417bc6f529ba1a42172c2d30fde2f9c2e78921103a1dd4438807b0cd24ff456a909a853b299c23b8fd31445074e2cf81d30e8e560a149c5f7113908660058aca83a7086444882930d06074c56c8795117229f210cc85d0f7a167c3f282930d06074c56c82990f2a210442486610cc6004414e82190d3244ac169835b06c644dc1ca9325001614bc35384870805086610c8a22853b0864149868303a62b6414c829d10822124511885d0f7a167c3f295830d320b4c1ad839305ee0e54945849b1f7108662cf95830e621a0c0e98ad90f2a3a343c18a7d0022129c0d582190a661e8c2158d071326102a10cc89105261a0c0e98ad90f2a29f410c8757146d0866253885d0b3e560c398868303a62b643ca8e8d14fa0b943b2821927d9129e4488a0c882b14f456843a386ca0dc41ad8a36852721742cf8f390f7a400c34181d315b21e54746884114fa0044ac1903f0e620a4c3fc8f2f0d1a1b3451b9247111e296447f8a231e1a10543b2881907462c9a20ac8b115c2235c61086d718ca06ac55f8a0513c6034c04588a285271a0c0e98ad90f2a167c42e87bd0fca560c398903f1e72400c14c82931082212433187830022208c9f68779082a491c463441580323a3432287b9057e2b2ca398415004605b4a5f4415801646a4a4b83590a5e117c1b284150d4e129c2bd85e508ea1394458888f132e271c40280ca8c8b0d6c1b1838f0016002402a892a881714f46348a6483a71a0c2cf885d0f7a191480186230fca074c923840b109e1fac463440b881614b491046458b3e) (ReplayFast.packedGroup 6 0x35e945802708d61e3a067c57b02361742015c7bf0c9500061b882c305be2e0c480830b0566067c015800114263e144d782e9150601640678f0d080a297a067c2df061600ac0008f850ce624041b882c305d20acc50981a11d2e2e0c8f5880109c622044b880cf0c0e017c33a400183ea09440fe825103ea0c2c01582b312322e0c1b882c314f22cec8f5880104b6138c44088cd01ae155c000817d025509464808b8306e212d440040d785662464827817d0aad00ae4808b8306e2200425a8b8323d60dc440084e30566096c48c82c311022334149802b03ea09442ab800102fa0d0c1a483d301ad155e1598b8323d6096c1b8880109c63d62149c673052507f616182b317060dc440091eb09c607f4496825b0ce62404174855704a23d72149c2b3170647ac12d83711002138c48c890105860f3c5f582e9096a19fc2ab85b284a30acc5c191eb04b60dc440084e304a20a4a33ac6030aae19d444e45b38b663d7233fcb8323d62464161892d079e383a128cb8306e220042fb91eb09c6246416182510cfd1a265338683a13a296233fc1fd125914e63e088610a720f7c3c992168617004453389011632033e5c1837123d620042fb80cf061519d67c4892c819f138c48c83710586033c128892c819f1aec3b780ce87bf213442583df15b110862f88a54819f246476d8755019d09462d9854302fa507a067c0cf069107f612d932703f907fe0ff80fb17060dc41288a6d213a297a128c1ff17061fe40e9867483ff004407d8a9080c335cc03040fb84a203ec0ff8b8306e21a6c9cf42b386e235ea151d0751c6909465c18371273e1fe441185d503ff2e0c12881ff211e29ca0ffc25103fe2e0c1b882a30d92565a151cb8306e247ac3b280811202295439d86bd1da9094607d81ff141e020207dc0fb149107fe07d8b830ff207fc2108d2683ff2e0c33f825112020dc44348a6705660a8c192868903fe1a0a344c37105860ba458c82df135e3ba494442a384a2299c434837105461a0c5c1837114b217c464546839706427452a425184a2299a33fc7f90ceb178c69342518586094452b842b1cf509465c18371213903ee5c18ab118aa138c48c83bf17d603ec16182511202413c45088e11132208c16f8335163205f433a81f51bd119d682881fd8d9e07f2202c46f0b2615ec2bf87b50bca101437a4633804a00843194505886a16dc5b784d31d2a141422e8e9108f9194e23091a90af519460e08f4a8c9721bc04d44e9a6161fd47bc9436898f1fd40738ae2888f166c325444398be372a20fceeb048e176219ec6ef2b4e1dfa04cc73d01310cee410911b04df01ec40e425f8b9e11bc17b857d072601ec40e8b99104108a6036857a82e709bc08b802682a708a40b940db825a03a454881530f7e1d047108a7d04be0a5c06d42f985f21c6a17dc827067a20a20edcb91199a27c20a9c0e902a62964548808114ce2a3c2f88229151e2a440b9d25714f9054e0748a59152204b45248081141a29f423b8a67151e2a1439a8aa50d56194c32885f102e6076c4528899254a054a0edc1db0f220f1c4ca41738ee226247d6415382a60dfc19d412d81d22a440b9859f10d2283c80180810f4e10ac0968a371dc22a4402d844282e72a44074841f0e8202040b98e6505f505ce18d83a110ca4c1c2448173088e1ecc245c9ff0161111e1d0866105fe26b40179318883f2a4411480e9083e111c14b8a3709164e5c263926489172a44114848b13b22a3c263cb8327da4eda245c8271521111e54880e927da08a473185e31a2e2a3a20fc31b1392219498342fba7da178c68a8a8e81d32a443a383e700b60bec074841f088e398cab388bc888f167c263441f87ce0bec18d80e908561d1c8398a910452283c7318d6d0ce903a63a382fb07ce0c6c839808b00b62a4404082970d7a283c8ed8a370cea11d42458467151e03a44b189eb2ac2464a074c9ef05920f3c8df80e885f70f9c20f8081052e0bec51b429d853a29ca20fc08b15222a3c511841d88ee107c52c42fb9f0a0bec86843e780b62a4411483e7052e28dc55989db121e0fce4fa8ca114910f9e02d825e867b1934223425fa54a0fca05fc52f08da12ba045ca910e8e097c03f8229017e0f9c364842b1cc6016c20e84e914c2281c52989ef143a2bbc880874f0bde17cc4ed808b12ae240c5fd833d211a2e52274ca590bce299a254ccc708a619dcabe8b6e883b398c2158019083a298452989ef143a44045678c5a883b209c567882713b6277c5fd89810cf219dc2c3852708ea12a4229855d08390f9e1f380bf00fe097c3a38a9110ca36d4405839108e61ddc40e83b70bca0454114842b1cc620bc57989db13be0c9c4ab890f130219fc33b852709d2286455389ea89d30064663845309d119fe4e18a5288873b1c4fa43e784be28dc7c280bf8e8e218c61e80be84bf01fc06c874704be1ea435e89c9152208a451b8373150a110c4ed425f8e8e03645a2817515b60ea412f86f308c64c3c17f831b0cfd097e3a3817515b60ea41f3825f01b22d1433f425f86362724432825f23a90f9e548874701b22d143d389c907cd19fe24c83f287cf12641f3456399f64c3a250c321010212b403c8bf31fbd0c0e03c8302880b1d94402412d8b3e2eec3d6831b1b0e38fc1c5812d23a2158c556806f02de4c4488580350c16)) (q (ReplayFast.packedGroup 6 0x67c175428d8f7a2a443df807f010216f432193ed0b321e9c10980250f5a1eac25089f50a12292418d87031a2e475417f85e5037215d4230800e81bb03742cc83a71fb236545d940dd8b32037213bc7bd0f4e1eb43d48a9527de44f2134c60b01010986965885284034a2c2c9892e8283050429141f7859228e20b0c01107421fac42d848a82631cdc542409f80664f3c33d406787421984579842d0f6620d2028c045063201440088067013e0e8423287eb10b602c440c81690859027e02880670142027c14840d3851a098204fc01100ce10ac022831902de1684430809f0f9604c44db89b506ca1c0c5c1891d17ea14bc28090690a2a0b2431b85e5125a20045358a1114ba0f2c2dc82ed01a61412098c01115e6080421684270c66520456c86a0813f0e2c1554099941a324453e406780f20c642cd8659186e18bc381846b0af601cc98a857f0bca14cc1b287cb136e2e0c03382c904ed019e5c1892d10020992028c09f00a2166c256839d0c5d0146028831901420fc454880990f9626dc4da89bf169e2d0455c89810262366c0339011073e05845298a5d0c8626e430085ff0f163c0c74393f682c32d0455c90111b362fd496183770a6a1aec359888311522504134887c80cf2fd45a087a3173e0584529806714ed05863d1864317920c242c54067859a0b2c3d18d9b01420b7c30293c107aa0c244528aa90b1a22d403387d482631f2c4df8981136a26dc5c18baf07e2058409882c903ee09de1b2838b100228ea134c0950b6907de3e589b7169e2ba4098c7cb136a2ae45a089b717062d3c098901103ee29dc1bb856510021ff48ce936083ef1f2c4da8b411572404409889bf13022f2c4528931136e2d3c96190e30a6a331c321843509b6155c22e41619682294c52e85df0c8603c204cc0510f9626fc4c089b516822a4405083f1277e02649e083d507ae29cc9c98a5906ee17e42fe83748133014404f8a91008a1f2c4da8b41136e0c643e2816100b230dc15f82d3125a525435686b326fa4e5404c856282c333b452c40f189de36743c3409f80a2011404f839d01e2166c31740f1863202841f8827701e209a4457409f80a2398c02280a107e2027c3e5827701e226dc15b83d9051a42f40fb40f19cc60c6405083f108561f2c4db89b5169e2e0c48e8b4101e20e8413b82d30fde3ec461b805900ea058418385e5054e0d52183c7ef103e207441591d129f90a9e676905914a1058653c81610c8109de3e589bf130226d45fa89b7123a2d3c2158e63010a284c53c8a6d02c2297c51e8f6503360f2c19440f18f8a21ac5488e6710560edc21283650716140204fc0450632166c03c948b0cb218bc61b934f06ca2a44235857b0afe01cc2f29315292a276c4ec8baf17061f2440092c880a301140b785a1013e11941a58025099e14bc07882a70c6e19c415b82770cb2014213bc31905be0fc43e589b504ee2d0419a838b151e108c18383b71056260a252c5f114b10c1e3e589b717062d3c18340f188ca0d2c29784cf013e16840b7831905be0fc43e285e50c3a13cc3e589b704ee2d3c5c1833501e2129423a8519060f20043fe867514b103c619a87cb136a2d044db891d17062d3c1f8873101e2131c4bc8827060e1cf460344c788562e1c3fe84c71c26294496280f90b71131e33f8b8681e32a5c52f80f10cea2e1a232c8670c0d0d2e2d087030c5e027c0b783190f9609dc9bd8a91060f1f2c4da89b7169e10ac52c8a671682366c5fa864d2182155c0438a8108ca031213bc9b5168226dc5a78a9104ee021c0628059060e2ed485c8a50860f2d041838a2f213228ea183cee11c6909de5fa8ab91d924304517409f8f9626d45a0809f0696366c548409f82de196c2d08277008a2d0c04f87032a06131c01a852d0d3e17943e589b717062d3c18c87f526f60c1c02c868d195a2972183c2d3060e03148e8935d06c11a362f285819c6e1ff2263c703023e0d2c16984c686971f2c4da89b7146e2ae45a089190b520b245488ec920220f3c1a58ab284ef196c0b785a1013e2a4418c87030d1a09dc3e589b515722d044db89190b5228dc1648ec9079e2acc098834b9752227c2c088cd111e1d641a1834b01f22d8a32dc3190cb6197c01a816f0c6e2a443e589b5168238d434b838b29291a5e51b868d87b244f414684228cff1f2c4db8b4f0aca19d681392c48c5f19649d346078742011418c816f0c0e1ecc33a44478a6e179c676409f8a5e183434f405182de01e49d38447073a05143179317013e0142325d30f0f72166c3254675903210b6216826d15e5196698787b90c9701e4699460782de011418c88670cc107067a581c11b291746040859510c61962114c6c10d7e08a22d9c2cb1b55155e5fa8f1d012a2d041bb882b09de0c247cb45199526297454b89790a3114065168a3b213a28ba25acb5b143911a639886ef1531106e0178a9485e3371c04a82f08457106c115822d03ce4ada1b9c2fb052e0dca1b8c60313650d265858a22802b3e3c00a430b85ee15f423884691fb253b2159c74b03860bfc3db8f328093005c191816f03ca45240a2814310260ad4024429387221e9c3d6920d021f043c40c425b84b647bc0da807284b701e48f781bf262d09462f5872e81972a5c7b180ca83fb000461941a18a0219e2095c317115d046e013928b1765) (ReplayFast.packedGroup 6 0x28406b87bd01ba05940418e6315221efc0bb8a41148e1a6429e81cd147e0ec41769099142e016419091d506ca13620e6c16502ee033c50b82c1052105de3de8a91180627645c18177019e07342f58d4a839b033c01e859d0f7a020c54887ab143631546d18714819f00f42ce80dd01ae020c3d687ab019d05de3de8a91180627645c189db12ae00f406b80dd0106398c2f1924f24be200462a836506fa0dfc0bb8a1b14a20c84712417781ae1ef406e8165010627645c185e310020d9451b842b123a398c3d387ad0b7216dc06684d706ba53441f6811f02ee3bf406a417781ae020c06e85e30856276c5fd89d90f7a2a443df82cd012a24b419b817714ad00f606b87bd01ba05940418e6315221efc29081cd0856178c0f789ed13d227ac4f783c5180641fc01e89d883df02440f78cbf11162fec1e29297044e09da0e6c0d70f7a059406e85210106398c54887bf05e207bc0e68307143a0e1c5214307892e291c1138a1685e3035c3de816501ba14840418a9113da27a44f78c030bd627645c185bd18b227c20e6c7bd0106035c0b281ef0a7a024416f8e6315221efc3d587a90b7a166415381cd0bca17ac2bc857514e2290c03d846108d61aac1e28c01001e009c14589db037228dc48790a718fd0a9e522850914dd07be5308497148107360e68a4307a229ba0e6c53d0122125c0e69014819f3f8403c80cf17b9059606e8165151d05de29e87bd0106035c7318a9102ee25844ec91f90b2105de29e87bd0106035c7318a910f4e1eb45c1891d100216e41b280cd20b20d744ed83b7121e2fec0f7416582ca0a9c0bb4227858224f20bbc165044e14f43de808301ae398c54887bf0f4e1eb453885eb1da228dc0bb9077197d05de3df817681e325fc07842ed85e214f434982c120820bb435b86ab1c5621f46cd84ef11510bb629e9151125a22cc1eb896112fa276469b80f08557107454842a78f7a2a4404180d7044e14f41608e631649059611380dd01ae1ef43df853d1446059460382a714e634dc23b42a781ae1ef40418e6315221e9c3d6896117f624744ed949514e60e2c97841cd97f609da0b2c7bd01062a4406b8e63104e276c5fd853d197e11da06ec0dd059228dc096c0d91c3503763de808301ae398c54887bf025a39244ed895717f6037421588b302ca162c02d809105f211544f283c50d6e31b20b2c0d90f7a2a44041849907d5037609687bd0106035c7318a910f7e39244ed890f054e03640b280dd12e905963d387ad0f56059206ec0d70f5a1eac2de80dc82cb16640b2832103990a9e09682918f7a020c06b8e6315221efc72489db117e22cc14883c5252e1aac2de8a448523020c06b86cc83df0c542c8412d8106035c14881ef085604b436642a18a7a286a096c865025a1a120f7c291047607ba148c8650f7a2a441db83cf052628da0f7c7bd0106035c7318a9124b220bc4ed8bfb03de333423b41ef8f7e07bc746428d9bca295a0f7c8650f7e4ef4096c12d0f4e076e3138d9516ba1ddc40c412d8f4e0e9440b40d781061ef454887bf0f4e035c21581ef051a2594318812d052229640ed84768523035c0f786310f7a04b470d41db81423a3446b87a5144623645b381db0ece06ac5e18ccc851b016c15382910542077414680830f7a2a447708a2313ea024438c8ccc854f035c52c42a1851a07bc06b80830f7a2a4431889fd083a2842148c28d0f7a020c06b87bf14422a4420e8a88851b07bc06b87bd04d109de4b689cd13b616e42db8e35075d09a631880da83df035c52c81ef044f020c53341f184ae243c01c41ef8f7a2a449518a490f7a2a4406b80830f5a1ea40f781f101b653645478ee10be24fb492f41f183de035c3de840e83df1ef4548808301ae10ac0f78477144619346a141ef8f7a2a4404180d708561efc3d38b3701b228dc11d8e8d0592193492c417780b627ca091ca89150229ac51386ab0829035e2ca80830f7a2a443df87ab024616f40bb8ee1149248bc1e289d91706035c5118227058217942bc805903de07c206bc26902461ef454880831dc248bc4ed890f14920f142ca87ab0f521c7413b857917ba27d40488ca1062628dc0e880d708c2003c0dc8c7e84ef048c3de81771522020c2de8ee11492179454787bd05422a42134c1230f7a05dc54880830b7a3b84524878f0bca0a845474227878a288c1608c5503e32a245408a6b0d5645420cec7ab25160e3401341778b7a15dc2274147a52e291c5058a65210e42e2091c5bd02460c94506812306361efc5118595064e27d40488a8505821eac0ee8311121a051c53e41238f7e1ef454880831dc2165443487e90e6218c42e040838f7e02043de87a70f5a1eac3d4808304d21724a83859526a62414073812311ca09cc138826706b605dc2e980ed0dfa011c9af819c82ef541c0cc81f118fe5052091c7bf01021e9c041950704d24d4c2ca85c902461bf43d387bf0102020c2e49507120a09a40bb8227144509d628489e4844f1efc04085990f4e084c01287ab0aea15e49a98461120a011c89b823d037209da0f4c5731485020e0f487bd15221efc03f80810b7a29cc32188bd13b22e0c4ed89030ef24fb40cc823b0b321e9c10980250f5a1eac1468a23279a089c68b87ff05824ba42f285750af219a4041846100b22efc0238327047a1fa41d1841104ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15c2a9815b0022299c29b8a730bf634f44e689d112ae2fec4c0855d0cee114c293929308ea16120f6c0890e7607b420380b302b60044533853714e617ec01e821908a615745a7897d01ed086635e86f3037a19b423a84ec83db015c0cbc55302b61fe40cb40b380ae056c044801114ce14dc53985fb0e8602cc36486bd07d611444eb84c718aa27344e882c112ae2fec4c0833f116502ce044874302b629cc2fd80b3080e038e2c089d1130203da059c08900ae056c0088a670a6e29cc2fd80b313ae41e42c089cd13a2255c48189810abe157466989e518ca480a059cbad0111015e04480b3007a52e402b40b390be09aa02bc15b14e602243a085a50022299c29b85fb007a038c3da87b70d8a1b0c35e8581139a271c4e8895711ee260465690b50b7214ec02c8453019a149c059805681c73c94279815b14e602243a08e210892004453385370bf6154c01e87f903da1e4c3ca80350a0219b424080e324c25394a7389c711ee344c2dc814b0431140604487f9007a154c22487411e4a13cc0f687930f2a00d40ad8a731c42004453385370bf634fc10887bb29ca539c8ef89cd138e1cac5fd88f708ea344c2c485b90296021c10cc0cd056107b600882190e4e07b48ef91f689e7056c53980890e8238842fd803d0f5e1fcc418872529ce11d44e68bfb16dd1126044801114ce14dc53985fb0aa600f47928833107a1d04a5c815b09e6478439487270b0211d424087b50f6e1b144e689c712ae2fec47b855f0ade16e402c844889e72d6499d44ed985a25845b744dba2ee157219fcb6f067e14ea07bc47719a6292201dc03b01ee0352085c4bd0b6502260448a9102b6042a044c0890aa603a2085ca730bf6054a044c4db0aa6022401e94b914e62a44533863d09da042c41344ed8aa6559a274c63d13ca285c2958cd289b700f4ac787f9152229cc2fd84db10de2dac0ad8275261a275a26dc03d2b1e1d345398a910aa617ec192815b09b6020421584e909da45d42638c75292913b62fd86a9117a4a8451144e98aa6020415544db8aa61fe40cb84d185662d442368702898f27946168961199912b602d8a8f0953074c54884a9095a0edc4059452895b07ac2cf81d3007a34c43a684a901de2a143988a91141a288c6b481dd058235e2255c64d152112a60e981eb10c600f42cf87e51a621d343a385d114ce2a4419580d9146e3a3429e864d05150eee4b08bfb169e276c663855f08ae0eea250c4590bde331a24fc71709de2aa224bcf031131124e28188a51e8d122e3ee8ec8890b0c9401e859917b5119602d832a85c700f47fd42958b320b8a0c4c2950311117e00684850f824d0a10cc21910aa214401e887285ab0b548bd445d91e22aa2228c1c30e8600f45a68b47093e3102227c05f00ca2b02226c01110dd056e0ad8a7287571fcc226404d80ee0132025c3a10096207a0cec80d1022187c08b8273004e170c278869d027613d42ba854900e606741d59325237a47f21d5c69d0276045c013851500f202d41d5870b07c62c2472242ef864e01643da87b10ad61bd440f819f06ca0bbc3e444458c4e365430a87ef25c64b4419742298f6a08a2220c7b50af10136191804c887f171c619442d877e454209bc017063a2d2409b441d914223f2058c8191b4a02c20a0c85f03a600f45bc862302822df2134c6a304d1106643786b4882b569c37784af18961dfa123c7470b320ec210fc2d320610866019802f048d03163f58011018a11041ad821f043110463e0879523c1103e8fe857c87db3d944bd815487d70c9427643d993da18e44f743d18c6e176c73143cb90ca3a921d8c46f095612bc289916b1fba4a021d7c03d14fd0c0e2ce832106050b8e23787131ee61d1c7ee857f13160b8a10ac03d03a62bfc42b821524422e5a0e0c74b0c5220740e043a580e615f21d1c46b21bd0e7621f8072871b0b5436287ba870f003c2bc430380f20c0c98a807286eb477c3dd436990ca0caa1aac5c514c509d613a8a1686970e8480d433793de02441b44215807a091c01a93df04290ca651187110d290c9e2bf857b1b2a5374039431580f20c7495c94ea86271b0c6974309941a1cd4542425193ea094453342e381760062086c1c3021a0c7c5a8857105c50c1e3da92ff00e50bc60e1874b1e950bb622286f485272cc440c862716b90a46a378a288127024c43a4277a76a13a2131c23b1519089e35f86c12a8507be4c58f14834f069c1c08d9683af06d409541cd820e3d720c6cbbd14f505de62f858082cb166c2bf41238ede1db444c40dd94ea4e2c31c801114d1035e2df85bb0a8617b444e40cf822201dc1988af2818b216c1ee829281071e844da8ab903ae13446fc88a8807b1ef4548808301ae398c06e8165007a05dc53b8a4d1806276c4ef895717f626042d280cf0bc629749078419195a12a4043814b00b21f5c06240cf81ba05dc3df80d714ee020c3de8a9102ca293460189db019e16f4091417782ca035c04187bd15221efc0bb8a6114e2290c29e83c5031a033c0f88a1c831b1ef404180d71cc603740b28a9102ee290c60089d9123a2e0c4ed890f14c214f43df8a71007a1e9c3d687ab0f52178c315925f00723bbc40085b90b6e16943b28a1d06ca0334258832115ee0d74a68836123aa0bfc1f68263031a550ca9e802708be124c2284177807a) (q (ReplayFast.packedGroup 6 0x2d4940859908de027c5a882bb17ae4a1c0f78387019e01c4057807d2b52505c9a583951522166c5df83d10eca0edc41589db13b2243c5d78b8328ee1ff43e58e5e819f01f439e86bd016a4a042cd846f013e2d445eb82bb250e07bc5df83871882120469791a903f20444067820d1b3214741ac878913b901f604f873d0d7a2f5c23782bb250e07bc1c380b5027e1e9c0b986bd00fa1cf409f87a700c20edc05a92810b3611bc04f8b5117ae0aec94381ef177e01642cc934b0eca56a405785db0fee210c08992e707c204e41ab413f80fa0edc04f846f16a20e1c39e86bd17ae0aec94381ef1fd202d4940859b177e16649a58c41033e1d943dd87c1224a044403880272b5202bc93a83d1027e062c4b7818e8223027c39e846f188212040fc820d0e5101f604f846f16a20e1c39e86bd17ae0aec94381ef1fd2044404f873d0d7a2f5c23782bb250e07bc1c380b50f4e01f40b9c0232b1a01c43f681731a5d01f639e86bd016a4a042cd846f013e2d445eb82bb250e07bc5df805903ea16649a58c41033e1d9401395a9015e0ecc267924700fa004409c8a93144e27e453b8a3b14d6120c654853d0122241c1f6836d002904e609c89cd12dd04e65d787cb05b501f63d3819f0fee0f444358a910bb604fc03e8e331ca649441128a490416109a088c73d0d7a02d4940859b08de027c5a88bd705764a1c0f78bbf070e16649a58c41033e1d943dd87c10222009cad480af24ea0f4409c4111813e1cf435e8bd708de0aec94381ef070e02d4940859926963104ac680cf00e2044440d81f910e2086c10b8422827304fc0c782450271063e4fc8a9701220a8a0c5c9cd138e243c5a0882b124905ce3ae84ca819f045c77281ee817f18dc73187f5257606ea05dc6810481027e39e86bd016a4a042cd801908de0aec6208bd703f202fc40e8d950afa01c40c7883f0e7a1af405a92810b322f5c05f881d08de0aec6ca857d00f61dd42cd801903f24d2c620819f013e288c4388bd1248e02ea04fc07b066201c40c78977022205cc5df8d95019e20241b0809f28ca132420f83d1010a267a05fc18b017d07e605a934b08de1cf435e8bd7017234bc288955283171cf42378c41037a02d415d86bd17ae4a1cac6857d2b5234bc00740bf8e7a1af405a92810b3611bc15d8bd71d6a4a1cac6840e816b11bc15d873d0d7a2f5c05a80bf0b322a342c9873d0d7a11bc620898b0cd61eac15d818b0e56166c23a814f8a8e14cc3e589b517ea161c2c6809107b104fe51c8a3d142a28ec4f3814f146104e60fc8e5f144a2f5451c40bfa50e15fa05ac5670f56262c237873d188219ac4bb87b90f62067c35e8bd7016a07b43ba82ab00322efc79b813906c60abc9238a23017701645b293c4816b159c02c898b0e7a11bc620866b12ee151c3dc87b10f56067c35e8bd70eca02d420a8019017637d409c813e816b02fc0e980b4817f262c3d5873d0cd6159c2a380730f721ec409c829f016b159c3d5898b08de0aec39e8c410cd6062c8f08d9f0a8e01cc35e8bd70f3a563419e867123fa02fc05a86e6853f016439e846f188225dc15d818b033e1af45eb87650822563419e91fd189612bc05a813f15b21b9a09fc13f151a07e63e58e07136e0d945c1835b12dd04fe5498bf1144d04e62b3856b00b2262c23782bb0e7a3104335818b23c2367c3d8819f0d7a2f5c3b2806117c60a7c09c84af003207b43ce83e107ca04fc5498a4d144e28ec1b38ca8827f0ed416d4139827204fc46a805912ee1d94625853102e61a841b082b1248e0fa480d940d03f10f0618b8f6a870f1b044b4438180e60e1a078cbaf03e203c21b9d2f515b108560e5821486d3006412343278ff212b4243859908de0bdc2e78574855726a41b486b484d712dc2db41e183c20f041864227844e4d1211ace37156108c60ad867884331eb43d983de83db207403b8326829f1f2c4db89bf1c0e26e45c18e0113020e043c6878b03da053a0ffc4b70bde16da0f8c9bf130226d45a0854e83db17fc3f841978a822baa0a3cd3713d1050652481411c6e2ac44e38b4103a6304c548414183a605040a3803d1e360dec54889f5254a2c3c9b941478282074c5488cc5146e03b40cb814681db165401e860b2a0e1fd42a3882d01da48049da419783a62a440a0837b0b2a299c0cb85e50c9a13620cbca91078a1c540f880590a6615e20a0c0570102295c02b8a3f03a62a441e2842b03e103de5f1868106b1038e3268b4111ee2e7c24f85b90113232406a40578ff2154c02b81d30b3e0224511855300ae074c07b8141146e07fc4ec80e282831fe42a9805703a6167c04480f70c6237a207bc0570b3e074c2a987f9052e0224511805703a6154c15540e3952208ec1b94089807a2dcc06d4057832e02243fc805702b6038c51b801114ce14dc542805b13ea1b7c4aa84070d561d1c53e40e3832e02240a0815b002229cc2fd803d01c634840f68bfb12fe03da0f6c55304a21c6a071c15b14e617ec071419b8cee149c63e8b6e832f016c0cb40b38022299c29b89f313ca278c05981dd0582410449687a51166223ca16896112da254c0cd85b71b8e54a426980071e7a22ac11a8231097502ce16090410d5641540d5892d11621e94447942d08f623a44b0899315c22d9c4a984590336152ca9490dc80af07b40448e370166) (ReplayFast.packedGroup 6 0x299c43b899881db022c542403980722a440088a6703a603b427f8a8e81db074c008808b007a00fe06c8aff076e1b3201cc3f10116208c1e28039151e12b403f80d92936398c4ed895717f600fc215858b01da016c1d98bcd1b9103b601c812d151d00fe01c8a8f095a03b403f88231cc6299c19a853d007e179407b808b052a29ea07bc039151e01fc53384ad078a526c4ec853d0f3603b606c8a2280730f1407b89db13c2240c487888d01da288c16090872212480c848820b03be00e412281b081db0f1407b89db121e03b40948e37011600f41818b0b06d104a671b8057078a208c045829714ae10ac01c8a190116378c14b803d1a421272076c3c501da03de045937281db27645c18057078a208c04587fd0ffe041c1be80ed052e378c52893bd128a17d425e91510b662272076c9d917061ff42f2808b052a29f205bc23b151e38dc1c08a90815b05041a4408b811601f407b80ad0eca03b471b8a8f095a1fbc6da80b7103103de05681291c6e2a3c3f7876501164b8c3138817095a03b46da80b780b60caa056c08b00fa02b407680b70116016c15540ad81ee03b405b808b151e056c2cc8741015a00443fa854704262a441218211004a00840a980191e6e194c2f28276815b022c35a80f7151e056c076823b14ce071c42f8a9102a6209c0568b4b13b6287429e865c838f03dc07684788217288c53e889b141903de3a0808b0b2a03b405b803d0fce1b8423240ed811603641698a8f01da165408580f714ce102c7cc410b8eca38dc35e873b07fd03de01e808b01da1a8c52480d9151e022c07681d3152200f4351859508fe03dc0a985f70bea52ac4ec8b830ffe26744ed890f04760df423b8a7d113a45b40858b0281ef03b40e984aa81db022c29480d90116106453980d90022299c547808b1c4201f471b931b12c209440a340e59a6e278a05bc08b007a2c2c04581c701161ad4045807d053a074c548808b0476039417d89d9133a2e0c2ca80b7151e027471b85810ffe17941b280ed0d521ebc3db8441177e49741b040ed853a074c548808b0476039417d89d9170602dc5478e370ffe0d943a1803d01da1ec43dc80730536079c11f822481db0a740e98a91011608ec07282fb13b22e0c05b8a8f1c6e1ffc1b285810bca276c5fd890f14ce165404e8743007a15e45df853d0c9a03b4018802f1b1a089423a81d10b220e94048929081db1d0c01e80ed006603da076c74315ca00d2072c08b01da039214ec0b7089a022c04e80b7151e299c0948e3706b227345fd829d143a34dc4f2429d8116027405b8a8f14ce38dc1ac82a103a227345fd815b0e8600f4160853d11661aa43958475053a1642150ca8f14ce38dc1ac89cd02b60cdc5338a170542287424689e4866f243c8dd829d853a52ca094c07d011502de045809d007a02dc094807d0657215c548823b00fe0bec4ed890f066e09d414ec2c117f6299c1aa853d1d4104a635a808b94b2015c54784ad01b21fbc0458f2f10ae0eac31b812902a21c245fb881b102e0d943b2829d1a32287214ec057151e036414b8a670bce275c53385e70a6e336414e89e513e20b0435687a5285a2d9c36982e6853b299c2f3853719b227944f882c10d5a3be4458942d15c2319436b41298116296402b8a8f10ae3cbc06c8f25007a0cac73c408b94b2015c54787ef095a0a5c094829d10ca0e4404580b0853b2924548823b078a20a44ed829714b2015c54780d9095a255c14e41299522296402b8a8f01b212b414b84e71cc604a45488a67030e30044ed890f068e016c19b434794ce10ac54881871802276c5fd858b007a179ca5c8dc8830f28fc2f38a4282530a5c2158a67066a00f4094803f143a52e42744129807a28fc06ad4b913ad00fe1608c01075a263c67c89db13b2061c481891d0b7216dc01f8129087621f4465803b068e03521d9c6f914ce2a441d989ab13b239221d9ce6308562a4402d8e4913b6255c4878bfb08aa0e942c5869315e10e9680695b706210e5629e91b70b150e060568a7286f30c2453e43599b961ffc50e837b14850a7614e8a588337179c88089db13be255c5fd8981198e114c0cd43579b7e0cf21a7c39306150d1e1bc82e8861715f418584710dda500219ecfdb058e2422198cba90ac1092e1df911107ee232443d824b068d0c361c986e528e10bf603c93ba85b7263422d42bb903e0d947ad42b18c6a1632157c7eb10b6444c3e08bc716ed03163f7839110b60f7490688191b2a189c31482670189076e3f5885b03b60a7e3f5885b266507261c582d3060a0c0418b81c8848b323446e42278ede0964703414d8bfe1db442940a58c521112046c14d011a029210dd13708e21bd40de82fd074908663a58650841b01cc998838084170dec1a782c127d507e62e786ea83770b04808418f8f8221843d9821912724454251418b862e13420b9c9b51572327a09fc073171e0e0209bc0450b3604dc18a41398386089c3914113a3720b2c186411182060e12067c4570da216cc44740bb8f9626d45cf88a50aca226205ac057151d01f604f838708de2d4439e86bd016a4a042cd8599269631040cf82bb17ae1d9494381ef00b22efc03e80cf00e22b2c1ca95a9015e0f44548811101760d940898a931952289a089c7ff138e2d044138e0704c502ee1ac835d0f4e02ea088c73d0d7a))) (q (q (ReplayFast.packedGroup 6 0x10344f28a1f12a9001e00a806b03a600445338823004600e451b803d0d923c043a3840709ca01fc547829f0bca296404d808113ca255466686bb0d7225845a7891d198e157c0ff80068137074c0ad408183a60054203882309ca01fc5478a590fd6217c3b1847680ff00e451b805702b627ac50c809f197d01ae0118a9100d603a401c8a37002a1d1c171803d1e022bec547805702b63724151406b804601ac03f8a8f004604a203fc015007228dc0f584e716223e12035c015007a016c24484a91d1a0204731842b152200e41458a36805702042158039146e27ac14689548047008c01581d314e500ae00a8599005600e418d83251bd100ae00a803d0fca21a45394023832a005401c8a370046476454883cf105627645c18015007a163c1e58a8f0b3a476433980390e9a4f343178a9f06ca2cec53340238ce6005401c8a37007a00ac2cc806b00fe219407786b501360edc1e78022813719cc366406b8b32005400c8039146e0b243398a8f00d6091c04d801114ce557429e85eb1d1e27345fd88b31a6e0d5404ec6ab13e5026e01c8a3715221f7c4fa406b802a00e451b86b51352217c18d8f848057121400a402395fe2a4200ac039146e00f404e80b7004600ac0fa809b142e07a403589e90122005451f8b7105462a440088a6710ae4054547809f8002258200ac0910f32335403185f906da0dbc00a80a68137008c01c8a37013a027c04d8a90813f02dc04f8039146e0d9c1dc802b03ea008c92381951836122c4ed89d913c2025c04a8cf912320004446827b06862a3c0c1807f14ce14f45fd80ac813f008c01c8a37077200ac92380b7007a027c548801129721a9a04fc023005602dc01e94b904e900ae04f802a815b31b4200409f804600e451b809d01370044194405b82522a3a003c05d000d00ae01c8a37013a3e14011c05b013e026c3a38023007a0c7c5858b6b0566070c0408e090055027e00c809b0046027c19380ad07cd027e04e8039013e00441fc409f813a17541f3409b80462a1404d8a67015e015c547823b0a6e008c7468039146e00f416488b313b6027c5b5885715662a4204fc09b013e299a04dc023013a00f413e807f1616026a057c5a90046027401c803d013e2c2c4f5842b1c962e2204fc039146e0b240118e8d013e28044f183b911a1027e01c8a370e2200e451b82c900462b7448889971d1a08ec1bc8c68813702dc01c8a8f0136004453385eb0cce02dc01c8a37121e2fec4ba80e51a6e53a44f4409b813a056c54880390932566c05a403781ae17a42dd402b951e015c04e8039146e52d41fa4023813a00e451b809f0056008c54785e300ae28fc47589cd121e38848fd4023813e02747108039146e00ac21580b7032a00f406c86c90e761af40ba80af00460b2407688570fd6072c04d9413112614c400c866d0bca02e423a80370b0e08746c185af17f610d44bf898d1cf9036604f8e21005610ac05b8195007228dc06c89eb199e28fa06cc09f0e82388401c8a370056299c21580b7032a1be401e85e701b6036489587e30476215c54883bb2182209c17c809513b20a2c38f891d0a09036e01580b7013e3884215819500720bd206cc02b14ce02dc2f3809f013a388401c8a370856065406d8a9110ae1fac058836505920364750891b1da5036e05b8741032a08ec0cd402b802201fc04f809d0056036a076ca91016e00e451b848b012211da04fc09f013a004403f8418813f388401c809f016e06545d88a67146e036423b409f821a027a06cc53d0b990356a4d8a90816f29cc04ec09d01b102d601c8a370592432c13c8ec8813b02dc01e8b0b016e074c54884ad007228dc07680b5013a1264923819901a903b605b81d3152212b401c8a37007a3c6c24c92471f36035653390b913b6276448780fb1f2902de01c8a3703a62a4406a89a914920efc9b984ad016e292401c8a3714fa0daca1540d581aa0c8405b8039146e12b4524836b03a62a4424c83f3121a243c5c189191252276c8b9923713460fec2a890b909c6040412540d583a62a4401c8838816b02d425640b78b2a12b423f807d016b050451140ad807200f43f588570429022e0ea8aaa807f276c4228c96807302dc0568a8f011600e401f815b025202d42e0805b141a2a1439a841314f902b601c80b7015a01fc40583b70d2900e601c8a48816b02dc05682df007200f4076829714ce02d40f48a3f030e035205ac0b701da054452c8473016903b601c8485149102de05b80ad05be03642ca80ed0fea05247cc40ed94ce14f404580ad03a62a4416080ed1d1a22cc4ed8ee1117903b604584ad015a050434d80d9825212b205bc0ad095a015c0458141007a2ccc52c40ad807229240568a23095a1fe40e9803d04d102b601c8a49047600f401f8a91015a01fc06c8a67143a440424489db110e2792056c03f1446361c05681c3016e066453340ad863600f405680ed0fcd04a602b8a5881db022c0ad803f0e621702056ca8f00ae166452c403f81161fcc42f83dd075d00e601c8297015a015c256803e815b296401cc3f1011600f40768039015a12b201cc0390d9203b40cc803e81ef117411c403f811600f4539847700b609442848a8f007e2a42076c23b01da00e407b81d3273a2a4207bc08b00720c2411d80ed0d5a29cc0ad8a0d08ee170463480910022) (ReplayFast.packedGroup 6 0x844199929d15210cce1db90bd09310cbe98780fa81ab08fc06a81f90422179401582f70f9612644da8b41157242e42928a4f0e5e27ea11fc0d503f2008c056881b10421ec43d98da50afa0c14235927e847b08fc784823883f3187c2c981f9041a15e42bf87b125ee11ac65841838fde08f4197806f0011008e056802281ab00ac3e5818301aa26d45a08333042103564da8b410656126406a432b8fde0c7a0c1c1830c3e164c145833700550a364da8ab904dd0a2e0d881c7051a0a2c2ba418380561fbc30f89210306164c106807b0656046c0e383378f9626d45a0833388062a42195c00d261e00940dc823d065e01bc54a80090066071c2648c270476016c31b840915210ca61f2800a81f70c140dc80fa85ef0bdc3138d95014a0ca20d9ca79148606cc12640fb81f60c12194c2d327fa03ee0df80fa864f29243268f7b146d0c960068fbf001600bc6ff806e84df0fcc51b418384de060a190ca8315ea2a2a176c305060206d405a40e585ee173c3f58b2b03060d3c072807b103a500440f847105d90c7e056881a82cb01e42358164863704cc8c5430b8fd613f2184c63f1551045e3be80271b2a15e408b881e83cb11841894199a61e4c0c007404d8f724c0c03940498b3601343a2801702de01240f241458bfa17e482b41438c6e08ea024d149028a050c094802700920664a9843038422207a17dcb4106ee366c55442f98daa1b74358825926e90bd61ea83d71d110bc6a22842484330ad4139942081931fac29c40ab819202ac35041ef8a7a440427787d32262143c59141c1808600ac00c807d0382164c0a98731150a1f244de89971522481c50641c1950a125454889b51682056c5d040718dd61ec44b240438056010c0e081ef00e211bc3a586f3033e2a7402c8bf1144501c602187af03820e1c0f786bf00e2207440f83650e9611bc37b819f13160d3c02c802b1952288a021c07d13160bc40218219124e00ac54894d50f9508663a5898b05f64a044c582fb1e9201641c387af0f6e1afc02382f92516086413382730eca0d841788a8f14460bd4a0642f980fa0bc4021802b0bca11bc17c42fb8bca0bc4021807d08de164c01582f985f208643e58a91136e26d45c18b41117a4e5c32180bf28bd0be62f2802b0eca1f2c54889b7136a2e0c5a087fd097d0bc63a5898b08de0bc454e87b7072615f407595a08087031c17c853d00850be603e8a84808700ac51182c100850bd61618a3685cb0674115823883ef13bc32241d583aa07dc01342e38016011a16cc1eb12410ace1808305038602d2140c19d17a2206410192e281ef0a0407b42ab86020bfc151d31105290a860d8828c853b52ec16a429b896208ea14bc6bf0f750a564628aac852700bc461806e851f06c440c881704062d7211bc6ad046e06940ef88aa851b08eca4c823e85173c244af91dd047109f62cd8bb282ab00ac1f887c7136a26fc5fa898102a909ee8b28a8484f3216413c415594e629f4524815b13ea14f43b5876902b2055433e8d911f3d09e63e08373109d024e29e88dd11be229424d858b0466024a0b3c37d10f502e635e8167249602e213bc09510f1043e15f92470722043a13ac9c723d500e63cf8038813b18e404e419b83364bea029c64300a5058e30f8162832300840c84269804a0a3a0c1c5cf0305059e3c98166802b216c00a40fd90b603f2128c7ef17cd092e2d4862c801316a4004400b8b52002a123c5a91a7d09162d484ca848716a4266423f8bc2299a11dc5d914cd08e62ee8a6684574ed453340df81be299a10ec61314cd085630b8a668427186c53340e181c2299a073c0e714cd084630a8a668417131453342038c32299a0ffc65f14cd07de3088a6683d7183c53341d58c1a299a0e9c60b14cd072e9858a66838f151c53341b18fda299a0cec7f514cd00e63d08038813b179c19f403d807a02720cdc19d22cd01262cd80488333105c1154163901e058a0c8c2731f91061e631809c8237164c08d418385ee0c2a0bdc53703fd059e019845e82a701f41d8406f80de106a072c39701c905460128fb6809b166c026414990c2059a0a0c6bd02f503f61d080fc82733b94101412d8b36123a082c85b020904a62c986e681731cf405c40c38b2e030a090c31d0271029616c80a4821b1af409041018bb6299a003c0070321037600380dc81f7001ca5640ef800e07da076c00708d103a60038f6c81cb001c17240db800e4e1a06cc0071575035e00392d8816f001c81140b5800e0cca059c00710d902c60038a74815f001c52540ad800e21c2053c0070b4d027e003886a813b001c549409b800e296a040c007144901fe00389f680d7001c3e1405b800e2a6202bca71151217aca0d403d95122a0435582c9197500e635786b107110046008802b0f9626dc5c186888057001c546402385ee0cea00ac7eb0525001e003801500d6217c0e98023007a01fc3a68741007220dc8e98a8f00ae056c0154039804601ac41184e5000e01fc3a0874d002a00e451b803d00b6122404d808113ca549c4aa408183a6026c01587eb002a217c0088a670ec627bc2f3809c80ff005442f8081013601fa040cf29002901fe040882309ca0054203885f03a6004403f8a8f0fd602c41b2935a813b1fac00a885f0ec602cc04e89f08103208c2728015080e074c01c8a37096a)) (q (ReplayFast.packedGroup 6 0x32144149029092d02560018a590d5a0b7c0fa87cb2586021c16582cd136e26d44e0898716822e7c44688290f1a3c0c55488dd10f2115c36d8253035d021e32b809706bd020617d8a37059255ec0f9839f04ed01b64da8b41149215445118ab9136e0d0416081bb03e602541cf8aaa809f013c16c4041a9764c447df403183960b92011c7c127b61e4c1f140038056292400180230102031c5118031008601f451b8a850586125482189b68063000c03e846f0046288c01880410f6a01cc2b480ed014a067c8e49082808300c40438003010201f4063806d0bca36541248a850f9626fc4c089b517ea26dc48e86390a7a010458f867704d63e7a036c00308de008c0408a230fd60b0415d4031810e000c040807d04a2008c51180c70062203c3e589b7136a26fc55c8bf5177202c4039817900da432205fc46f0b3607b2058c07d08de031c54d857d0b360164160904305a1021e0188a728103008c0188003152202b41288043107101fe3e5806fa01e26da036ca7314922a1480a919505820782001c003005501a63e589b71d1a389a001c0230f96000c51189b7018e14f43108a7c8083055c2f68c2480072a4402080230062000c0e3806f097222b2001c023000602040578041146e0d9c1df803101623b3403f806f0b3608440724003804600c402087cb136e26d45a08bf500d201b485c9101290e030c144800314560b0c1e990c90a7a143c49688a90d5624fc21c40038512209448e8f7b0e2e432429e850f1f66000c05f81ee80d31f2c4da8b41136e24640208211036200c40118e3b0c6e12d40f494c304720efca3f40419522008c018833500d212e40208081015e14cc074898e8083071c03981790a661f2c4db89b5123a2d045fa8b9f09de20ac41387d31be239a455488a9000621e449f804108fa1c044964069952201a407480230102021c29e803101ba263c0574087806202c40578211027e142403f406980d200c43e589b5168242e409680868007000c21b8e9e825b1f2c4da8b4121724404144882517ea26dc48e83350a7a2e7c5d0853d03de000c47a4087968244044128086817f1aac19e4069806202fc3e589b5168201a4096413f8fde09f4971831e80d31f2c4da8bf5168226dc480855309de209c5d087d10d5a1e2c1608d9b125a0e7c55488a90a8222dc49f887908fa434c0d28e5900d2040c173412d806202fc0968023036e2f22096c031010d02fe10887ef00460c7c1cc92e308d602fa08bd135016d030e09f8a42810f3004521407783ce1ca2037c0af1522020451b80e9058610b2036c64d0521013e070881c806300c430f8cab0e1e164c0cd857f08de11ac3be403180562a44018804f0b2e008c375807d08de04b440e87b501da0bbc511404f8062165c30f804f01ca2ce4193404f8046288c01887ef00da1ed429987ab0f72071c039840313b627644878baf0f921cc402d80070582079c1108017044a01bc027892c80df00bc1878255010e277414c80c300120d8a036c7ef0062165c30f889704fa15d403b92e3022e1184841827104ce2b2c03687cb00de2a540c189b500662d04613895f02863922018c02b0b26008c19b8030828f1ab416084a68063187c0d881c70aea1c1c5df823c8047008c7ec862702ca00c209fca79077e28c207dd0b9152100c6011839706ca00ac07d80c70062051c0a7832d0f9626d45fa813e828f290c3e58cd1028d053eaa38a72827f0ee406a412994fa28dc4fa82c90d5a234207dc023072e12641b2802b00621f2c4da8b41157214945e48a4f21f227ea072c1c7051615e2018c0231fb2189c1d483a708d6164c08d852f027e071c7dc800d102213e4121851b006205c409440d59a6e279a049cb3d0db9008e01580230fd603948b3809300f2166c3258137239a067c06a839d108e15ec2298007167e29f206ac64b00f2059440f82690ef9024e049802301ca1fac015815501aa365431382f701f61eb49878461029e0c4c02d828d0f9d053e0a780c681ab055440f80d50af905563dc82ed00e503562358461065e1df2049c02322ce024c1ce862700b20394063802b166a2ae45fa80d51d1a016c3e789bf1772545c539814702aa329c137819f05a605640fa80d682b3365412485e500f6154c052800f05a6031c3e789b7130e2ae44cd87eb05be329c36a8159076e0f94089800b035e0d84470822f126e10cc3b041599a3a03340fc40d58fd6031c3e083ef071a20fc00782d3029e0792049c0230fd6207c01191670eca016407280c70056024c05a80070f9e26dc4df8bb92a2e03547468ca7033e0bfc15f8f7681ab008c3f580c70f8203543dc82d3261e0794275814f848a146c28e920481ab0fbc04980190056008c072916701ae20fc1388567029e1df423a84f11c61024e011916700560394063855303ea024c3a280d50f724c3c0f2833909d60912049c059166a2ae43b28e8d00b61f3c4db89bf13822ee44469517194e09bc0638e8d00b61d944c38a7317ea051c36a8ab913361fac16f8159076e4f6c08984fb04a606bc470893708661d843ad8283012505665fa899b0eca0b7c85e8d1d045e099c066872d099e29cc0a3876103f216c40f9815883f323dc5f441598bda4dd4638815913e903563e083ef0e8a20fc039814f03ce3852011c02b01aa01e432581f905fa473401191d1047e) (ReplayFast.packedGroup 6 0x1c600e807114e629642f385370c7a288c3e58e67058226dc0f881f31db6008a038c07100c6012c03e80bf08de166c75c822901da36e2038c01d14e5018e00e80630f96019e4da8bf524cd018e0e0804b80ce012c001805114fa1ab400183910fde012c51182c100c64b0c52c4063944629f4031800701b6051c3b2830280c700745398a7d00060c8c0318211103e01c427a877d056a09c400b822d04461d140e88eb904f501c60e38211000603042ba4063858201fc53e404b809627d40038a0d14fa00746488a73136a2d046fb8bf51572526c1ea81951aba396465f878b0b0614fc2a0808a80bf34ac4f7404b803a017c0018063062e012c0384063809600743e589bf130226d455c8b41136e24045a78a5914e602143248647120229f451189f50d5a0b04031892d0376434c044408594fa288c4fa82c1069a018c790906719fa252c41382590f163d0a03bc259028901c600183a10fde0b4c45782a3186d012e025806796720074a4a84dd2985012e00e80030fde0e440338317040e04ac0eb82d3009a30dc6ca8117052a0a4c0078e5b0096002c02d8eb91b6e08ea033c01d14461f2c4da8bf515722d044fa815b012246ec72c88bd104e074423a87450dfd017e0ad8084809f000c18c806680771d94085401d9522000c00e89650362219c1cd8b390c9a525200ec03b003a000c52c8a7d277e288c160812f0d5a283482f805900c627d40b785a28077000c00e805100be07ac01d804e80bf000c0288867241a0d2c02781b0807718940018867014a03ea00ec00300e2007401d800310ce187c906805b1d1a017c92384a6803b000c038803b0006219c30f920d00be491c5488a7d146e288c35683cf0c9a14f42b694cf1396496423a89b503a21e0c00e87cc80bf00ec00188670c3e48341a583a10f664e9c027ca91146e0f3c094403b8006219c30f920d0362071c14789650d8e09cc89a8b5d05422642011cb4f0076371c74d4003805601dc0278a230046031c073809d0005008e5248a7301ce013c063853700061fac42c8b1706ca0e6c03b924714461f2c79089b7169e240449680af05d2017c001804f0fd6216458b836500ee0e6c9238a230f9626dc48082e70302031c51b83b9004502763e589b7137e26044da8bf50d920b045a78537013a24b2011c919068a03443e589c1111a0fec0ae8f7d119d000e01580770046013c51180c71046000c27280e300d21f2c4db89b5137e2d3c5fa89810d5a027453740e394aa1ab4034c2c11d5d008e015802300ee013c5118823000613940344023809e039c0118a3700ee1fac13c83b70006292453e8a23018e491c1b385370252145c356812f12a623fc261905f139622c450680af0942319c8098185089e16843a28017157e3144217843d08ea4862056c7eb10b227fc05640238fd621640118278817b18ec18440b185a602d41554077805602c402780c701ce03ac03b8b2b0f9626dc4da8bf501c626dc29b80bd1cf502c607480e701d6013c3f580c7072e0b4c22387cb00b226dc851891d0161038e29b8b4f0abe157448e80e281d3013c074807681d701dc0278b2b018e039c2f38a7281d32cac53940e38a6e28dc0ad82c91ea21414961407780ee29f2058c295019a2fa203bc0030162013c06382df14e6292452c87cb0a6e179c3568447136e26fc5a781f3215224b44c084a10aba01dc22b894d10fe068445d82ce816329f402780c701ce1fac42c89ff015a28dc29b82a50f9502b618588590fd6031c1cb82d31036364c13380eb217a2ab41f2800905c502261de8aa880ef1e8c4ac403b8a6e2d3c48e855f00763caa027c02b00ee0cd402780ad1522039c077853701622f4441d85e50f9633b44db89b5137e24745a089812202288c85c8a4914e6209479f806507922f2c24f80891e5502c607380ef0a6e013c5488335015a03a42f280b101f61f2c5118b391e7e33b44da90b9149201941e480e281f71fbc1cb8818816303a46d284f7016103be02780ad01de2f441408213103903be02787ef015a03a4109820325c62064058c0e90bca039c00180c3004e09c4971800305a60c140588059000e305a074c0030186013c1cb832a81cf000c52c40e5835614dc35687cd025e26dc16282c7130e2d3c3cb86d91fd602be29b85f32a01025607381ff0471020675c8e1e809f00ac524804f00ef2a44001806d94b24efc51b87cb059226dc4da8b4115724044040404f95220254001807700da0394027406da77e2a143e5869300d9013e0f587ef05a60e5c02782d906ba53440578fbe81cb2ce420140af8eea2eac9d2800d0992040203bc0950d7a1cf43f7800314b24efc95287cb136a2d041bb882901f63004036878303d6013c16c863705a60e5c0ba8101158e0d843ba8f1f00ee062437d409b87fa468c1fd40959522025400180e5015e026c13180e9146e14d46a289db01de22ca072c09514fa1ab451b8003291a296204ac0950006030a06ec64d03ed030e143802a81630e5c16987ef21460bfc18e8040812b025449082d90bca364c0158a91149202c41e280070c9a356a058c003037e428c52c80590a6e33b204ac02b152229241e28094814b0e5c16987ef1b2607ac0758183064a550c02040958eca000c52c8a7d277e1ab404a8007141a1f1c6ad8ca7136e26d44e086570352261c5a78b41111a)))) (q (q (q (ReplayFast.packedGroup 6 0xfc3e540b394ae02cc50140018132000451640bd969e17c462d854c816f26dc5c180ff1b9502ce39b906e815f17ac5f440579e06386445240038006015a01ec003007902b60018466814f000cac640a5800653c204fc00301b1027600180b28137000c04f40998006297204ac0030ef1022e0018a3a80e301c453e408980062a046e58a6e80ef1f246ae8853136e16b445340718006008403b8089018e022c544807114e1022e045808980422a1400180770042288c5478a9100b61f244da8b41137a265c4db8b8314e63ed46fe803b00b61f244da8b410c9222f203bc0770186008451180890117031c29e86ab0e66269a044c0030ce6154c0448a8880ef008406180771446154c339808980b610fa042c7330f9226d45a089bd132e46c44db906b0d56261c5c1807f138222340428125079245bc20e809a810b1ccc3558785236200ec016837f11fa47145c3407f8ee61ffc12c86d680ef000c0108a890d561ccc54b8a270f9226f44da8997168246c40018a89152e1f244da8b41137a265c4db8f6301963574414813306ad01a61bf88148093226462888ef057100860018049018e01a4540802100e229ba010c0690092288c5af800315022e0c000802114661fcc29c406f80064fb2034c049018e01a40378a7300e338dc221406f80d2012451180c71c6e14f4356806f0fe614e416b406f946e145c13a40698006012451180c704ca14f403440499522000c5478a23009229241bd93ed1c0d01960ce80948093012453e403f975e00fa024c06f00ca288c024804f14e60fc40ad87cb137226dc4da89bf175e2e0c5a08bf5130236747da946b105613bc44c85df05ea46cc4524049809e030c33985530f9626dc4da8987170626740008b4115723ed471b87fd0ffe0b043bd81cd09aa137c02489f515be1ab458186db0ec21e2c0d280f680df29f4037806514461be4061855300e238dc3e589b717061ffc3fe81071f6a26fc4c089b517ea2d044c3807f0e72281c03b946b113224ec04286db0f3e1abc8984085834a1b2c170905080ff1f2c4db8b830ffe1ff40838fb5137e26044da8bf515722d044c3807701263c3c36a81a505c2281c3cf86af28d61f4c1c44077820e137c0e6889d0c8624d411982da80e3000c03787cb136e24047c28a231b8201c4356818680e30fc43b482c10e1901be00180c30ce6288c2a98007087e2a3a032ca7d00ca1f2a024c0c306460122032ca23058201ba00ac16d0029018e2d8876080c3041c36b93f304b23d72027c003151d012e1c1860500ca2d4a01dc6ab0f0a1552011c0230f8d00de3e589b517ea2d043e980ba806b1f2c011c54d136d00561c780148043000c52282351501007604890c080373a340c64003800600aa00ad4450851000e001801b10461fac00a91bd003a008429c8b07015a187c7468a3709ca40d404c4021803a006c411802309ca008401b80030036008c00a8161003a216c8de80fd018e092c08a804f014e00641d08b1d0fd60afc37494630dda3cda010c0150036000c8de8b1d01fa031c011824b02c200d408c83a105aa008400e885b22260abc3e082b71e320f6a01ac7b70dc6518a011c01d0006006c00a885b04be008c0628e8d14fa28345428a3713623242011c003163a46f46ca827104da0e741d0885b0fd6444c15787c1071a3c641ed87b707de0c1200ec0030036005407e8b1d237a216c0638317003a008c125802704320642011c003003600548de8b1d074204649ab8da4803b000c58e91bd020a058a00ac0030036208c00a81db053e007401a84e5004600de5068663150900d600e801b0006005414f85e5160e076c511882309ca008c5398a8514b2056c66a89f501821acc6c1942d08ea0f0a011c00310b61fac92383dd021d007600d801500060abc31b81db1046139458386bd0f82444c14f85e51446216c3f580c7003a00d408f83e1021e283452c802312c226dc2c387cd08ea1cc4336872b048e0dd2011cb4f120224740f98edb195a05ec2278e97004500d63e080c7006a148c1ed851f048e4baa00ec00300360abc31b80150d7a1f04889829f10b6031c39f80611ae600d409d801d02723b94214820f0f1211d43e589b517ea37ba00ec00310b61fac22540158036288c00e80070006031c53e8a0d01ca296401d8014803b006c51180c714fa0b04025805b150a1aac03180370036288c160804b00b629f454286ab0006216c3f580150d8e187c3e6836516ba26dc27a801c806f006c0638a230582012c02d8a7d150a1aac01b80638bae296201bca730036288c025805b14fa2a1400180c7002a03143b28a370f9a1aac16089b7137a27044c38901123224744ce892d1db6265c11b81ad0966151497e88791d163cb405e8037068a0dbc628404b8036288c1608a7d0006031c06482af14e6065429e86ad125a360c1ca89b708ea02443e689f50e62005c0608884803b240449682e90a663e0200dca9100c6006c0288002803701fc03880630142012c00e800307e229cc5118a590f9626dc4da89bf12022d0455c89811bee06ec04280770bca056c5e586770cf2124c00d8e8680ef29cc6fb80a100060fc405b8077103a2f2c0798e870461021660d8a3680ef288c1608a7300060fc43fc8335072202dc40e816901c2047402c949300ee0baa03fc07100c6012c0e382111cad) (ReplayFast.packedGroup 6 0x44e348800082232de4000400f801e0002087c1d900010436086800082170b740004105840e0002080c03f26e903fe01f838481fb4b3c00040fba7fa000206bc0d7000103de977800081eb00fc96240f3a26e0002078d139000103be7df800081db396c00040eb98ea0002074cb510001039e457800080f701ec000407980f2000203ac0750001039655a800081c70c1400040df8602000206dc2d3000103661c5800081ab071400040d1837a0002067c1c30001032e0da800081930c5c00040c5863a0002056d2cb1c6e3a341798261136e26f42f885f50bee261c49689971406295452b855922c238f41668bcf08624362051c3c5147d026600081d3038e538a041c7cb136e2e0c2c092cb0f9626dc4c389b517064f9471b8e8d249a08249f98ca70daa01fc30280cf1139007e01f86ad0ffa041c00183351c724fcc03f801f11420e144a388f3078a3004126850702261e3415c405380a6290a040c001033a01e40e3859b29d615ec10a821d08c2009c9fe81b904560542025cb4f1706012a036c0011c0a466c653403780020c5c09e40038006013a010c00100f20b5401040298a6a00da00ec01d152100463b280988007000c008802900fa01b406280c680db000c014807d002201b4548405180021d9405686f108da118c0e281bd01be009a022c4a510a500a671b80a3002300040148003010601f439e818b00a2031c3e589b7136a2d3c5c18bf5002212943fe40118002031c29e86bd0f821d9405686f108a606f4008866d0ff611d42ae8b208053020c01480c700731f2c4db8b83094a1602014c001007e000c0418051018e0fc437c8081000e1f244db89b5137e2e0c55c8bf51772011433985930a721ec4100808b0b0209242f285f70bea0e140388579113a22040bc82c900b224fc2a188d3125a00a40af80391a5a27c2022c0450f9102060008003010601440408539031e080401282dc810338dc0404083800201440418a9081830a740004083810628da04fc00710a5020e04189f48103031c3e589b7136a2e0c5fa80891b961ff406082c900be16ac7404003809e02040638003013e031651b8a49018a2962052c54d14b1027e00080810006027c05b80c7150a28dc52c89f50be214dc16480a50e621cdc50681c3062e0f043549345111e016433740a581221f3405289b515722fd4158409f80b654fc001c001019211bc0018043013e2a1451b8a491c5a12546a689b70bca2e0c49391730eca0c1a064c09f00b61f244db8b83136a2ae41378001246e179418a954e813f0004001809f00a2010c2c9801901921cc40a940c98002027c02180510f9226d455c8a85146e27d450682c926c5027e000805100b629f45428a3713ea1aac052408b8f922e149cf40038102031c00187cb008b26d45fa803d82b634ac4fa4003800602dc01e80010242027a01ec003016e020404580c7007a000409b809e800702dc0228081018e000c24a89b7136a2e0c55c82bd0325030e000846f00f2166c7a4857f00e60c1c77282d4813314dc26d402380462962022c0010102031c02281370242016c51b87c9136e2e0c91b85f1018500f604c8537007903162f893130f95000e04080c718be000a061ca3f039e294a060c0d5146102065488a37079e020205ec131141902de0288000814b0b2404887cd136e26f44da892d132e2ae42a0853f15be48247d583cd03be2bac7ed8b1a810705cc3e540718002164c106404b807e42740889098807f0b7c000c02b1446013c000803f0096020c07a404b809600fe038807d0056013c00080a5009e01c4542803f0e6e010c506403f807e288c160800106f601c406387c9170e04d46cb89b70bd601640cf8b83080a29ca000c0011491029601f80c71446020e0628a58807f00ac548804f144635fc00092a504ae2922000c00100550086039850c802718dc0604001809e004c010803f0a721fcc063808316be2e0c3828000804300840274097885e00c2010ca231522004c010807d00970b049df87cb14b2012c4db89b5200e021c5c1890116822ae433290110175007600e89f48107004c03e8020807f013c01f8a23018e004c010807d0f9626dc05e8a58807f004c01f87cb004201f4033403f80262a441f880a114e61f2c010807d0149004e009804e805314f4014864f012e10e42c84013950a288c01f8495141a26d455c8013018627d2009ca85144600fc24a89bd132e03244db8a0d0026296405e80c7016d004e5428a23092a26d45fa89b700e2283400980cb163e14f41608abd125a0c6c04140cb818e071c0e9819d0a1a01ac900403f94461f2c4db8a85007e0b049df8e7a816f481c548401394e602dc06380131a7227d205bca231522004c53987cb136a2fd455c8b41150a27d40ad91f1058202446fb8cbf2082065c188403597d240547378c248027013c53983f1006a028400980c7150a283439b80b680272a445118a85141a125439b82c103ba2af44de89b5034e0f5c1ea8889132e2d0428588a9055a2254009820481932a1451b8a0d0e6e07f2052c9b5168202940ad80f0806b00d4027403f808601c201ac03f018e01c40508035019100fe0278a2314e600fc54840c98086296205bc7cd0d66053405b400180022862062c5f118c1030e160936281832e0c4ce87fd0eb6179414d40bf824622642fa87fc807f)) (q (ReplayFast.packedGroup 6 0x9406081cb052e08aa012c1d3004900ee4528aa90246214c703860302cd00c602c813a804b06740e3805324021afc0184023804a0354078401f89c203d200ec3c71de90016002804e8037005c00181c703a601949398578800b006c06380051c6e0112002c003003600143f980c7002e036c011808b06ca007c0fa80b501ae045406f91d111b6479c03d835b003a01ca00fca7d003638dc42980c70f9226d44db899d1706261c00f40238006006c0028e370fe6031c00b83dd0a7204a411787c910a626dc4da85eb133a2fd4537805f0d5a16b43b0401d87ca002200dc01b0039007e356803e803b2a440458e3714fa1f244da8ab9168226dc4ce8b83130e007a00dc0170f92004e4da8bf50039001600980c7000a006c29e80ac8037004c71b8005002e000c17989b717061ffc1b289bf177226f44cb8889133a031c13085f70bea3a3406d801b07e20df405a80d710f601b406f819f13e2282453d805921b612cc0468aa8803738dc002800300260bcc4db8b830ffe26f444480c704c217dc2fa8335007603fc5048a7b03ba478a009c01b002638dc002806122b20bca00dc0131d1a38dc0028003066a154c00d8023009a1f341308e07194e26dc4de89b50bea17dc1be8987133a265c5a08899113a1b5449a80dd14262a2c0d1928f23960122009ce8d1c6e001400b8013009601343e682611c0a0df44de89b5137e041c4cb8bf51772018c52f8a13151627ec19084e50c064a3c2ad8b2910f6049c55440638096001400980828097001400983f1009601860598a5e8027000c0ce8e8d1c6e001400b80db038e006c3e689b7136a2d0400980b500d9004e7468e3714f62a0c9c780131741013601d8a44803700141f887cd137a265c00d803b8f9a26dc4c38b831d1a38dc0028003066a0984702807f27e6041c07f4005800a00ec0638e8d03ea1f344db89b5130e2e0c4ce8e370b0200fc210403b9d1a38dc026800503ea1f2442989b7136a261c5a78b8316821ffc01d8061020e08241b8807f194e02ec5514061947e297c52a808514ad00d63e389b7170617c401a87fc809b0fc40028a5900973a3471b8003066a1f2442989b70c0a180c4c38b83133a1ffc07f807f049e29ec541938f0c1100d629b85f100060cd43e38b871a8e26dc12e84e10095001600280c7006a38dc0fa80171d1a1f2442989b7137a26d42fa85f7130e2e0c4ce899717ea1ffc01f89f114f629140478b1f06fa4f6201fc5f70bea1b5c03f810102fe05f4031888e800b00d471b81f51d1a154c3e48853136e26d44c38b8316821ffc083803b27e601fc36b810102fe223c00286730a7a018201dca7b12e62a0a002c0170f9226dc4c38b8310a63a340d985ff000a27c41538a82800b214c3ff81070aa601fc01f86d7113a001408040358006036c06c80c9025a04640768021027a00d406387f302220f740058129005e230a01ac00301b203240968021027a04640cf804d01b603b4082810b1c6e00ec08d803480773a3400180db033a0874105823b0c6e1f1c03689b514f6519c54140358f8e26dc4c38b831b96022458a8a7080473a34541938f00ed00860828130802f013c0108081002d008601080350006036c08f80c3000d008600b8023007600d400180db00f2165c3e48853136e17945c1857f0ffe114c1b281390042024a01dc765002e00ec05b80031492008c03c87c9136a2d047fb8a910f8201bc35e811300e604fc068847101f5005e00b809f000e000c01a873100761af403a80b701321f2c4db8b830eca1ff43ff8107136a2d040638a9114922964952837d10521e3401440758dde1bc423680d501e6075401380e100ea05ac08e409f806a026405b87cb136e270444689b516822e0c0638a9114922964952809f22d2366c19840178076000c06d80c5025e005c05b80c7013a00d42d080990f9626dc5c1806f0ffa1794055814b14b218143ff89c1111a26d45a08a9114924a941be83fd105209fc014409f806a026406380b71522292452c92a50f8e021c6ad8e05136e26d432a837d17062d042b0403b814a027c011809f0076028204fc0a5016200d400180790b2e027c42985e5004215fc23880f2813f00d42cb807900760294058800301b6027c2f282f30afe26dc2298b830ffe0d9409c8093833e024c53e403b814a02c401a800301b6047c02280c7007502ee0bf81008077000c06d80a5016202dc5488a49150a1f1c70289b7137a26d41b2837d06fe265c5a081350aa200ec53e40a5814a016a058c0f9004603e405880a1818e02dc3e589b7138222344da8b4117062a445248a59141a2a1495293bf230e15448bc82a90175008e050802281f3030c03740b1824201ba052c12101790206050808080a7036c0ce81c70f7500d6050803500a602063e580a5136d014e01a80b7018e2a443e58a59136a014c5a088c0806b000c3e589b5010226fc4c08bf5136e24745c18a7300060cd42f58dcb17d200d440086390a7a03e4466825d0b6e135c44040018162000201fc03f05f101060208000809b0134000413f860e000209ec199000104ee1598000827347340004137861a000209ac351000104ce10d800082430484000413183920002097c13d000104b60eb800082570e340004129843e0002092c2d50001047e12d8000823304ac00041178726000208ac1410001) (ReplayFast.packedGroup 5 0x26dc5a780f303ea029c020819d21320052007c07d0011002e71b800f14b2002c70381770f96041c4da8b41152229241be801d0051002e0078a59000603243e589b7170616042f8800a801f005c00780130f95003e007809d0f9626d45a08a912956012431b85930035003e00280090e62000c06d80d9020a04b40648119021603b40108073021e046c007809b090207949a884c1042e0bc200fc7fd1f16040c00f4015802e002437c89eb147e297c051801d0aa245b42488ba9005a0b2c0f1400b833a000c06c801701b6039c06f931111b500260278009017a0012004c00b018e002400180db019e008c52c85370be235fc4e6909d06ca0052011c043001100568a680e28017002c6bf89db06a5002e0028009000603ac05e400980b600160278025000a000c06d800912b6005c3f980c7001600543e689b71706091c34183650276000498880ef021900560058025000a000c06d80090fe6005c06c811107ba14e41ad9311024a03f42e582408017001403e8009809e000c01280c70016002400b87c9136e2e0c3418365000a036c09d8059169e426452c400b8012001400b800301b6005400587b5026e045c09d857d0c3a03ca005c015000600243e489b71706001401180430015008e1b280f30ffe18743b28132802b009400b87c9136a2fd401e80c68017000c0028025002e02d401187f3018e036c09d80d700f6034400588db0652011a005c7f3018e036c1ad835d0482011c017800a8013000c01287f3018e001400b80db01b204441ee80eb0252006406980092622049407180fd11863664019802f006a218400a842910a2002c013868f0d161a1c1218fa522850026002800301d600943f983dd0252034c08880d9018e00d4430814908520424004800b00e6003c07e928b21e6009a01ac003004a044406680c70f9226dc48e80af14e500960278025008a2a4401a80690f9226d45a089b71706037405f8123219900d601a8a58804b2a4401b8025000a1f244df8bb9136a2d044db8b83169e01f401f94ab0ce600c42a88655003a1f249528a5922de00ea018c0171682000c06d8a3f13d20ddc8ce808700ae048c46787ff0f020d940188d2c8093056ca55403795220094001800501b600dc06c83f1008a012433980170f9226fc5dc89b517ea2d044de8889136e2e0c5a780050006283452c93bf13ea201c6cd8377233a33340f980570246226431b88cf10a6089c3c085e5050a34b4454805900ba049404b887c8093005c03387c8808b009403e8004807f005c03340258f9226d45a08005002e000c06d8a9126e622f41db92a50c6e01ac06c86430c9a29cc0ce80e501c2))) (q (q (ReplayFast.packedGroup 3 0x1f2c4da8b41001e14d45fa87d306ee26dc5c18b4f233a1af40028731185a26fc5dc8ab9133a0fc437c89f5141a024466681f300ae419446787811a5a02a402e81fb1cfe4284412875e8027000c0ce80050012001c35e873101b61d9402888db0de1003e52c800d801e001e00580070009002e00480170006002c3f9800d019e0434074800f09ea03cc07d80a70081003600580c70072001400580090f82000c3f980c70e6238dc04a87cb136e2e0c9cf87fd1b960d942f28a7300e2003436280cb03ce04ac1108c7f01ee090c1d180268017002c0078003019e002408680e909ea03ec02c801701d61f2c4da8ab91682) (ReplayFast.packedGroup 2 0x1f4c01880010ac20d946804013800a002c0068007002e006400487310006036c06c80130fe6256c088853901724c44092805480270fc40078003066a1f2c4db8b4f1706004c2f8909d003e4262009c00301b2003c0098a910aca381c1f88003066a003c3e589b717062d3c8ce80ff049e005c00480070016)) (q (ReplayFast.packedGroup 1 0x31c00040038be200443fe4001802e002c0098009000e1f2c4df8bb9136a2fd45a089b717062d3c007800d0d7a00143988003033a2a441bb8c2d0a6a) (ReplayFast.packedGroup 0 0x56013c00480050e62001c35e800f0f9626dc5a78b830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h28 h43 h44 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u28 28),Z4035,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1614,Z2345⟩,⟨⟨(R Z471 u66 66),Z3327,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1775 100),Z2462⟩,⟨⟨(R u6 Z648 6),Z3564,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1318 u122 122),(R u7 Z1967 7),Z2606⟩,⟨⟨(R u1 Z802 1),Z3762,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R u43 Z2183 43),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3210 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4057,Z995,Z995⟩,Z1633,Z2368⟩,⟨⟨Z527,Z3378,Z527,Z527⟩,Z1158,(R u100 Z1841 100),Z2484⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R u71 Z2003 71),Z2639⟩,⟨⟨Z847,Z3806,Z847,Z847⟩,Z1520,(R u100 Z2267 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3251,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4093,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1673 65),(R u43 Z2387 43)⟩,⟨⟨Z574,Z3434,Z574,Z574⟩,(R u57 (R u27 Z1220 27) 57),Z1879,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3651,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1449,(R u57 (R u43 Z2080 43) 57),(R u100 Z2681 100)⟩,⟨⟨Z884,Z3864,Z884,Z884⟩,(R u27 Z1539 27),Z2303,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z433,Z3300,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4132,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1721 100),Z2416⟩,⟨⟨Z616,Z3495,Z616,Z616⟩,Z1274,(R u6 Z1924 6),Z2570⟩,⟨⟨Z769,Z3718,Z769,Z769⟩,Z1479,(R (R Z2141 u44 44) u58 58),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u27 Z916 27),Z3886,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1570,Z2327,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1618,Z2353⟩,⟨⟨(R u27 Z477 27),Z3335,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1826 100),Z2466⟩,⟨⟨(R u70 Z661 70),Z3570,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1334 27),(R u7 Z1974 7),(R Z2616 u59 59)⟩,⟨⟨Z814,Z3778,Z814,Z814⟩,Z1506,(R (R u43 Z2192 43) u44 44),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4062,Z1001,Z1001⟩,Z1637,Z2374⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3385,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1174,(R u100 Z1848 100),Z2488⟩,⟨⟨(R u7 Z697 7),Z3616,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R (R (R Z2034 u8 8) u36 36) u56 56),Z2643⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,Z1526,Z2276,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3257,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,(R (R Z4098 u56 56) u120 120),Z1057,Z1057⟩,(R u65 Z1681 65),Z2392⟩,⟨⟨Z578,Z3443,Z578,Z578⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z1901 u69 69) u117 117),Z2541⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,(R Z1453 u61 61),(R u121 Z2098 121),Z2688⟩,⟨⟨(R Z894 u66 66),Z3874,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1544,Z2307,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3309,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1095 70),Z4137,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R Z2429 u107 107)⟩,⟨⟨Z625,Z3509,Z625,Z625⟩,(R (R Z1292 u28 28) u58 58),(R u70 Z1940 70),Z2580⟩,⟨⟨Z777,Z3733,Z777,Z777⟩,Z1483,Z2148,(R u53 Z2759 53)⟩,⟨⟨Z931,Z4019,Z931,Z931⟩,(R Z1582 u91 91),Z2331,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z984,Z4046,Z984,Z984⟩,Z1622,Z2359⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3351,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u71 Z1144 71),(R (R Z4164 u56 56) u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1830 100),Z2471⟩,⟨⟨(R u70 Z670 70),Z3577,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u71 Z1988 71),Z2624⟩,⟨⟨(R u65 Z828 65),Z3784,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1511,(R (R u43 Z2196 43) u59 59),Z2824⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3239,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1011 53),Z4082,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z560,Z3408,Z560,Z560⟩,Z1191,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3632,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1425 u91 91),(R (R Z2061 u72 72) u120 120),Z2647⟩,⟨⟨(R Z868 u2 2),Z3841,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1531,Z2281,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3261,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1687,Z2396⟩,⟨⟨Z596,Z3470,Z596,Z596⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2551⟩,⟨⟨Z749,Z3696,Z749,Z749⟩,Z1460,(R Z2112 u107 107),(R u53 Z2701 53)⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,Z1549,Z2315,Z3083⟩⟩,⟨⟨⟨Z454,(R Z3315 u120 120),Z454,Z454⟩,⟨(R u70 Z1102 70),Z4141,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R Z2434 u107 107)⟩,⟨⟨(R Z631 u69 69),Z3519,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1298,(R u70 Z1947 70),(R Z2589 u122 122)⟩,⟨⟨(R Z786 u72 72),Z3746,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,Z2158,Z2770⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4025,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1587,Z2335,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3206 u122 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z990,Z4052,Z990,Z990⟩,Z1627,Z2363⟩,⟨⟨Z501,Z3372,Z501,Z501⟩,(R u71 Z1152 71),(R u100 Z1836 100),Z2477⟩,⟨⟨(R u70 Z677 70),Z3591,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u71 Z1997 71),Z2629⟩,⟨⟨(R u65 Z835 65),Z3791,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,(R u100 Z2263 100),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3244,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),(R u43 Z2383 43)⟩,⟨⟨Z566,Z3415,Z566,Z566⟩,(R (R Z1213 u72 72) u120 120),(R u53 Z1864 53),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R u57 Z2072 57),Z2662⟩,⟨⟨Z876,Z3860,Z876,Z876⟩,(R u27 Z1535 27),(R Z2299 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z421,Z3293,Z421,Z421⟩,⟨(R u6 Z1074 6),(R (R Z4119 u56 56) u120 120),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2406⟩,⟨⟨(R Z604 u5 5),Z3483,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u121 Z1260 121),(R u6 Z1918 6),(R Z2565 u58 58)⟩,⟨⟨Z758,Z3712,Z758,Z758⟩,Z1475,Z2126,(R u53 Z2713 53)⟩,⟨⟨(R u27 Z903 27),Z3882,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1562,Z2323,Z3095⟩⟩,⟨⟨⟨Z463,Z3319,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4146,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u43 Z1760 43),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3545,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1307,Z1952,Z2594⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,Z1493,(R Z2166 u122 122),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z955,Z4030,Z955,Z955⟩,(R (R Z1609 u28 28) u64 64),Z2340,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3182 u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z975 u28 28),Z4037,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1615,Z2346⟩,⟨⟨(R Z472 u66 66),Z3328,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1778 100),Z2463⟩,⟨⟨(R u6 Z650 6),Z3566,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1319 u122 122),(R u7 Z1968 7),Z2607⟩,⟨⟨(R u1 Z804 1),Z3763,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R u43 Z2185 43),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,(R (R Z4059 u56 56) u120 120),Z998,Z998⟩,Z1634,Z2369⟩,⟨⟨Z528,Z3380,Z528,Z528⟩,Z1163,(R u100 Z1842 100),Z2485⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u71 Z2004 71),Z2640⟩,⟨⟨Z849,Z3823,Z849,Z849⟩,Z1522,Z2268,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z391,Z3252,Z391,Z391⟩,⟨(R (R Z1054 u69 69) u117 117),Z4094,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1675 65),(R u43 Z2388 43)⟩,⟨⟨Z575,Z3437,Z575,Z575⟩,(R u57 Z1223 57),Z1880,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R u57 Z2081 57),Z2682⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,(R u27 Z1540 27),Z2304,(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨Z437,Z3302,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4133,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1722 100),Z2418⟩,⟨⟨Z618,Z3498,Z618,Z618⟩,Z1275,(R u6 Z1925 6),Z2574⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,Z1480,(R Z2142 u58 58),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z921 u3 3),Z4015,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1575,Z2328,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1619,Z2356⟩,⟨⟨(R u43 Z478 43),Z3337,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1132,Z4157,Z1132,Z1132⟩,(R u100 Z1827 100),Z2468⟩,⟨⟨(R u70 Z664 70),Z3572,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1336 27),(R u7 Z1976 7),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4077,Z1002,Z1002⟩,Z1638,Z2376⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3386,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1186 u8 8) u56 56),(R u100 Z1849 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3619,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1422 u91 91),(R u100 Z2038 100),Z2644⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,Z1528,Z2277,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3258,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z4099,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),(R u43 Z2393 43)⟩,⟨⟨Z579,Z3445,Z579,Z579⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z1902 u69 69) u117 117),Z2545⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,(R Z1454 u61 61),(R u121 Z2100 121),(R u100 Z2689 100)⟩,⟨⟨(R Z895 u66 66),Z3875,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u27 Z1545 27),Z2309,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z450,(R Z3311 u120 120),Z450,Z450⟩,⟨(R u70 Z1097 70),Z4138,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1730 100),(R Z2430 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3512,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1293 u28 28) u58 58),(R u70 Z1941 70),Z2583⟩,⟨⟨Z778,Z3735,Z778,Z778⟩,Z1485,Z2150,(R u53 Z2760 53)⟩,⟨⟨Z937,Z4021,Z937,Z937⟩,(R Z1583 u91 91),Z2332,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3200,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z985,Z4047,Z985,Z985⟩,Z1623,Z2360⟩,⟨⟨(R u43 Z487 43),Z3352,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1832 100),Z2473⟩,⟨⟨(R u70 Z673 70),Z3578,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u71 Z1991 71),Z2625⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R u100 Z2260 100),Z2849⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3241,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1013 53),Z4083,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z561,Z3410,Z561,Z561⟩,Z1194,Z1854,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u7 Z706 7),Z3633,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u91 91),Z2064,Z2649⟩,⟨⟨Z872,Z3854,Z872,Z872⟩,Z1532,Z2283,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3262,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2398⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2557⟩,⟨⟨Z751,Z3707,Z751,Z751⟩,Z1462,Z2117,(R u53 Z2704 53)⟩,⟨⟨Z899,Z3879,Z899,Z899⟩,Z1550,Z2316,Z3084⟩⟩,⟨⟨⟨Z457,(R Z3316 u120 120),Z457,Z457⟩,⟨(R u70 Z1103 70),(R (R Z4143 u56 56) u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2435⟩,⟨⟨Z633,Z3524,Z633,Z633⟩,Z1301,(R u70 Z1949 70),(R Z2591 u122 122)⟩,⟨⟨(R Z787 u72 72),Z3749,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1490,Z2161,Z2771⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4026,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1589,Z2336,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z3207 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,Z4054,Z991,Z991⟩,Z1628,Z2365⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3373,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u71 Z1153 71),(R u100 Z1837 100),Z2481⟩,⟨⟨(R u70 Z679 70),Z3593,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R u71 Z1999 71),Z2630⟩,⟨⟨(R u65 Z837 65),Z3801,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,(R u100 Z2264 100),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3245,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,(R (R Z1214 u72 72) u120 120),(R u53 Z1866 53),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,(R u57 Z2074 57),Z2675⟩,⟨⟨Z878,Z3861,Z878,Z878⟩,Z1536,(R Z2300 u61 61),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z424,Z3294,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4120,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1715 u2 2) u36 36),Z2410⟩,⟨⟨Z610,Z3486,Z610,Z610⟩,(R u121 Z1261 121),(R u6 Z1920 6),(R Z2566 u58 58)⟩,⟨⟨(R Z760 u8 8),Z3713,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1476,Z2135,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z905,Z3883,Z905,Z905⟩,Z1563,Z2324,Z3096⟩⟩,⟨⟨⟨Z466,Z3320,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1763 43),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3548,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1309,Z1958,Z2600⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R Z2167 u122 122),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z961,Z4031,Z961,Z961⟩,(R (R Z1610 u28 28) u64 64),Z2341,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z976 u28 28),Z4039,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1616,Z2348⟩,⟨⟨(R Z473 u66 66),Z3331,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),(R (R Z4154 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2464⟩,⟨⟨(R u6 Z651 6),Z3568,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1320 u122 122),(R u7 Z1971 7),Z2610⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,(R u43 Z2188 43),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4060,Z999,Z999⟩,Z1635,Z2371⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3382,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1164,(R u100 Z1846 100),Z2486⟩,⟨⟨(R u7 Z694 7),Z3614,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,Z2005,Z2641⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,Z1523,(R u100 Z2269 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3254,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4095,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1676 65),(R u43 Z2389 43)⟩,⟨⟨Z576,Z3439,Z576,Z576⟩,(R u57 Z1225 57),Z1883,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R u57 Z2083 57),(R u100 Z2683 100)⟩,⟨⟨Z889,Z3868,Z889,Z889⟩,(R u27 Z1541 27),Z2305,Z3052⟩⟩,⟨⟨⟨Z440,Z3303,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4134,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2422⟩,⟨⟨Z619,Z3500,Z619,Z619⟩,Z1277,(R u70 Z1935 70),Z2577⟩,⟨⟨Z772,Z3722,Z772,Z772⟩,Z1481,(R (R Z2143 u44 44) u58 58),Z2753⟩,⟨⟨Z925,Z4016,Z925,Z925⟩,Z1576,Z2329,(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3193,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R (R Z4044 u56 56) u120 120),Z980,Z980⟩,Z1620,Z2357⟩,⟨⟨(R u27 Z480 27),Z3339,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),(R (R Z4162 u56 56) u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1828 100),Z2469⟩,⟨⟨(R u70 Z667 70),Z3574,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u7 Z1977 7),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3782,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3236 u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z4079,Z1003,Z1003⟩,Z1639,Z2377⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,(R (R Z1187 u8 8) u56 56),(R u100 Z1850 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u91 91),(R u100 Z2042 100),Z2645⟩,⟨⟨Z863,Z3839,Z863,Z863⟩,Z1529,Z2278,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3259,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4100,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1684 65),(R u43 Z2394 43)⟩,⟨⟨Z580,Z3446,Z580,Z580⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z1904 u69 69) u117 117),Z2547⟩,⟨⟨Z745,Z3691,Z745,Z745⟩,Z1456,(R u121 Z2107 121),(R u100 Z2693 100)⟩,⟨⟨(R Z896 u66 66),Z3876,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u27 Z1546 27),Z2311,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z451,(R Z3312 u120 120),Z451,Z451⟩,⟨(R u70 Z1099 70),Z4139,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),(R Z2431 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3515,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1294 u58 58),(R u70 Z1944 70),Z2586⟩,⟨⟨Z781,Z3737,Z781,Z781⟩,Z1486,Z2154,(R u53 Z2761 53)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4023,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1585 u91 91),Z2333,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3204,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1625,Z2361⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3353,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1833 100),Z2474⟩,⟨⟨(R u70 Z674 70),Z3579,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1993 71),Z2626⟩,⟨⟨(R u65 Z832 65),Z3787,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2261,Z2850⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3242,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u53 Z1017 53),Z4084,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨Z564,Z3412,Z564,Z564⟩,Z1200,Z1857,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3635,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R u57 (R u43 Z2067 43) 57),Z2651⟩,⟨⟨Z873,Z3858,Z873,Z873⟩,Z1533,Z2289,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3263,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,(R u43 Z2399 43)⟩,⟨⟨(R Z601 u5 5),Z3475,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1251 121),(R u6 Z1914 6),(R Z2562 u58 58)⟩,⟨⟨Z752,Z3708,Z752,Z752⟩,Z1466,Z2122,(R u53 Z2707 53)⟩,⟨⟨(R u27 Z900 27),Z3880,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1552 27),Z2317,Z3085⟩⟩,⟨⟨⟨Z459,Z3317,Z459,Z459⟩,⟨Z1105,Z4144,Z1105,Z1105⟩,Z1746,Z2439⟩,⟨⟨(R u6 Z635 6),Z3531,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1303,(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨(R Z789 u72 72),Z3750,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1491,(R Z2164 u122 122),Z2796⟩,⟨⟨Z951,(R (R Z4028 u56 56) u120 120),Z951,Z951⟩,Z1590,Z2337,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3208,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4055,Z992,Z992⟩,Z1629,Z2366⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3375,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u71 Z1155 71),(R u100 Z1839 100),Z2482⟩,⟨⟨Z682,Z3596,Z682,Z682⟩,Z1415,(R u71 Z2000 71),Z2632⟩,⟨⟨Z840,Z3803,Z840,Z840⟩,Z1518,Z2265,(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3246,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1661,Z2385⟩,⟨⟨Z569,Z3420,Z569,Z569⟩,(R (R Z1215 u72 72) u120 120),(R u53 Z1869 53),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R u57 (R u43 Z2076 43) 57),(R u100 Z2676 100)⟩,⟨⟨Z880,Z3862,Z880,Z880⟩,Z1537,(R Z2301 u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z425,Z3296,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1716 u2 2) u36 36),Z2411⟩,⟨⟨Z612,Z3488,Z612,Z612⟩,(R Z1263 u91 91),(R u6 Z1921 6),(R Z2567 u58 58)⟩,⟨⟨(R Z761 u8 8),Z3715,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1477,(R (R Z2138 u44 44) u58 58),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u27 Z907 27),Z3884,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1564,Z2325,Z3097⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3321,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),(R (R Z4149 u56 56) u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1769 u3 3) u36 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3550,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1312,(R u7 Z1962 7),Z2601⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R Z2168 u122 122),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z964,Z4032,Z964,Z964⟩,(R (R Z1612 u28 28) u64 64),Z2342,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3184 u58 58) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z977 u28 28),Z4040,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1617,Z2351⟩,⟨⟨Z474,Z3333,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4155,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1798 u67 67) u107 107),Z2465⟩,⟨⟨(R u6 Z653 6),Z3569,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),(R u7 Z1973 7),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1505,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,Z1636,Z2372⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3384,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1168,(R u100 Z1847 100),Z2487⟩,⟨⟨(R u7 Z695 7),Z3615,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,Z2011,Z2642⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,Z1525,(R Z2272 u107 107),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3256,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4096,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z577,Z3441,Z577,Z577⟩,(R u57 Z1226 57),Z1889,(R Z2537 u117 117)⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1452 u61 61),(R u121 Z2096 121),(R u100 Z2687 100)⟩,⟨⟨(R Z892 u66 66),Z3873,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1543,Z2306,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3306,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1093 70),(R (R Z4136 u56 56) u120 120),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2424⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,(R (R Z1291 u28 28) u58 58),(R u70 Z1938 70),Z2579⟩,⟨⟨Z775,Z3724,Z775,Z775⟩,Z1482,Z2147,(R u53 Z2758 53)⟩,⟨⟨Z928,Z4018,Z928,Z928⟩,(R Z1581 u91 91),Z2330,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3198,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z982,Z4045,Z982,Z982⟩,Z1621,Z2358⟩,⟨⟨(R u43 Z481 43),Z3341,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1142 71),(R (R Z4163 u56 56) u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1829 100),Z2470⟩,⟨⟨(R u70 Z668 70),Z3575,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u7 Z1978 7),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3783,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1510,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3237 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1640,Z2378⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,Z1190,(R u100 Z1851 100),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3627,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1424 u91 91),(R u100 Z2048 100),Z2646⟩,⟨⟨(R Z866 u2 2),Z3840,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1530,Z2280,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3260,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1065 6),Z4101,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),(R u43 Z2395 43)⟩,⟨⟨Z590,Z3469,Z590,Z590⟩,(R u57 Z1234 57),Z1905,Z2548⟩,⟨⟨Z746,Z3692,Z746,Z746⟩,Z1457,(R u121 Z2109 121),(R Z2695 u120 120)⟩,⟨⟨(R Z897 u66 66),Z3877,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u27 Z1547 27),Z2313,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z453,(R Z3314 u120 120),Z453,Z453⟩,⟨(R u70 Z1100 70),Z4140,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1733 100),(R Z2433 u107 107)⟩,⟨⟨(R Z630 u69 69),Z3517,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1295 u28 28) u58 58),(R u70 Z1946 70),(R Z2588 u122 122)⟩,⟨⟨Z784,Z3739,Z784,Z784⟩,Z1487,Z2156,(R u53 Z2762 53)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4024,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1586 u91 91),Z2334,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R Z3205 u122 122),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z989,Z4050,Z989,Z989⟩,Z1626,Z2362⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3357,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1835 100),Z2475⟩,⟨⟨(R u70 Z676 70),Z3589,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u71 Z1994 71),Z2627⟩,⟨⟨(R u65 Z834 65),Z3789,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2262,(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨Z368,Z3243,Z368,Z368⟩,⟨(R u53 Z1022 53),(R (R Z4086 u56 56) u120 120),(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z565,Z3413,Z565,Z565⟩,(R (R Z1212 u72 72) u120 120),(R u53 Z1860 53),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3639,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R u57 Z2070 57),Z2656⟩,⟨⟨Z875,Z3859,Z875,Z875⟩,Z1534,(R Z2297 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z417,Z3291,Z417,Z417⟩,⟨(R u6 Z1073 6),Z4117,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,(R u43 Z2401 43)⟩,⟨⟨(R Z602 u5 5),Z3479,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1252 121),(R u6 Z1915 6),(R Z2563 u58 58)⟩,⟨⟨Z755,Z3710,Z755,Z755⟩,Z1468,Z2124,(R u53 Z2712 53)⟩,⟨⟨Z902,Z3881,Z902,Z902⟩,(R u27 Z1553 27),Z2320,Z3087⟩⟩,⟨⟨⟨Z460,Z3318,Z460,Z460⟩,⟨Z1110,Z4145,Z1110,Z1110⟩,(R u43 Z1757 43),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3539,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1306,(R u70 Z1951 70),(R Z2593 u122 122)⟩,⟨⟨(R Z791 u72 72),Z3756,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1492,Z2165,Z2797⟩,⟨⟨Z952,Z4029,Z952,Z952⟩,Z1601,Z2339,(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3209 u122 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z994,Z4056,Z994,Z994⟩,Z1632,Z2367⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3376,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u71 Z1156 71),(R u100 Z1840 100),Z2483⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,Z1416,(R u71 Z2002 71),Z2638⟩,⟨⟨Z845,Z3805,Z845,Z845⟩,Z1519,(R u100 Z2266 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3247,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4091,Z1041,Z1041⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z570,Z3432,Z570,Z570⟩,Z1216,(R Z1874 u5 5),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1445,(R u57 (R u43 Z2078 43) 57),Z2677⟩,⟨⟨Z882,Z3863,Z882,Z882⟩,Z1538,(R Z2302 u61 61),(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z431,Z3297,Z431,Z431⟩,⟨Z1079,Z4122,Z1079,Z1079⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨Z613,Z3491,Z613,Z613⟩,Z1269,(R u6 Z1923 6),Z2568⟩,⟨⟨(R Z763 u8 8),Z3716,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1478,(R (R Z2140 u44 44) u58 58),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u27 Z913 27),Z3885,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1569,Z2326,Z3098⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3323,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1773 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3563,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1317 u122 122),(R u7 Z1965 7),Z2604⟩,⟨⟨(R u1 Z800 1),Z3760,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R Z2169 u122 122),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z972 u28 28),Z4034,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1613 u28 28) u64 64),Z2343,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
