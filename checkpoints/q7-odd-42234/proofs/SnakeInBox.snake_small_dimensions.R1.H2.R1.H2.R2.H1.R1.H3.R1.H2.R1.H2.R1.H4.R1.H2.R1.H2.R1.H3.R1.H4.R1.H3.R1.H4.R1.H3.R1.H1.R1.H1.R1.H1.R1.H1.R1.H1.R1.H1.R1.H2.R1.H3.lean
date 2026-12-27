import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17249050861) (lf 286739) (lf 286739)) (node (lf 252227970163589128) (lf 1753174) (lf 252227970163589128) (lf 252227970163589128)) (lf 35738289111072) (lf 122060489179290)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1468220762757849154) (lf 53332622835744)) (node (node (lf 50031738707987) (lf 3211615) (lf 50031738707987) (lf 50031738707987)) (lf 12819308727) (lf 14027432139) (lf 61030076801067)) (node (node (lf 106113677910169) (lf 139650057355316) (lf 106113677910169) (lf 106113677910169)) (lf 12953542813) (lf 46734814781461) (lf 13503584176538449985582))) (node (node (node (lf 13423149193) (lf 17114587327) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 68725718556701)) (node (node (lf 47832447049751) (lf 3277089) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 981886983952629915) (lf 3219847) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 7449862223) (lf 68727060930667)) (node (node (lf 3422871587) (lf 109963645616186) (lf 3422871587) (lf 3422871587)) (lf 1135012671697354908) (lf 47834326425623) (lf 62129856716849))) (node (node (node (lf 13825851550) (lf 141303956250849) (lf 13825851550) (lf 13825851550)) (node (lf 129205167022243) (lf 131957099724906) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 963870386419851410) (lf 3244337) (lf 963870386419851410) (lf 963870386419851410)) (lf 864788446912544936) (lf 8560262142083443769480) (lf 486444291670442020)) (node (node (lf 2214846491) (lf 138548666662936) (lf 2214846491) (lf 2214846491)) (lf 136902151184567) (lf 53331750412361) (lf 110016824881924623630434348)) (node (node (lf 95119098552483) (lf 123158187999296) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 136904298930391) (lf 141303419314353))) (node (node (node (lf 29138736029715) (lf 3326211) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3227975) (lf 119307817394325) (lf 119307817394325)) (lf 30789882757140) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 30239724199971) (lf 136352864600136) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117023) (lf 9150593986187843141784) (lf 2089143)))) (node (node (node (node (lf 1335443) (lf 8523726942) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 12953575585) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 113263121064130) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3195235) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 15906513101) (lf 486447590205374506)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (lf 16980074677) (lf 46734747664404) (lf 140203907735759))) (node (node (node (lf 147339658756124) (lf 141304359002353) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831894059) (lf 139653010145376) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 1826911)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914795126824) (lf 128106595147913) (lf 6778806307)) (node (node (lf 1946378261) (lf 102264782405656) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 14966989007) (lf 59930565189709)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 47834259308566) (lf 62129655382064))) (node (node (node (lf 3422724115) (lf 9482770506747171700960) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 136355548954736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3277113) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 50033081278531) (lf 128108474179749)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 131954281152576) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 136904298930389) (lf 8892402629997261095088))) (node (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 101715631349897) (lf 3293515) (lf 101715631349897) (lf 101715631349897)) (lf 12416622757) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 34088820293674) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 100616656707747) (lf 119860995244116) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 52233044189211) (lf 17249018089)))) (node (node (node (node (lf 1122313) (lf 69826371108926) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1785946) (lf 128104447385737) (lf 128104447385737)) (lf 106115691323553) (lf 68725718605901)) (node (node (lf 954862087519273109) (lf 3277079) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819226791) (lf 1646665) (lf 141302345441489)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 5436465223) (lf 131407411765419)) (node (node (lf 1008894837821505688) (lf 125356540198966) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12953493661) (lf 14497259716) (lf 1144046262788374734))) (node (node (node (lf 13691617436) (lf 141304358904001) (lf 13691617436) (lf 13691617436)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 118208171548823) (lf 3309863) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 128107668906181) (lf 1876069)) (node (node (lf 6241361941) (lf 117657945423896) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 16040714443) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 14967038103) (lf 132507192107185))) (node (node (node (lf 5570224147) (lf 9482761497348356702400) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 139654620758136) (lf 7315234859) (lf 7315234859)) (lf 11953868503918762827842) (lf 140202833862875)) (node (node (lf 252215324504653832) (lf 3277119) (lf 252215324504653832) (lf 252215324504653832)) (lf 3691405347) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 12396716473473078771788) (lf 139104127639757)) (node (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 136903762026649) (lf 811091))) (node (node (node (lf 10182836931263069331474) (lf 3260685) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288719399) (lf 1026937276964839618) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3244369) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 5167996997) (lf 1117020815994978472)) (node (node (lf 53330676293663) (lf 119858847760436) (lf 53330676293663) (lf 53330676293663)) (lf 279255615845777434) (lf 6107619411) (lf 69826572574827)) (node (node (lf 100066833784994) (lf 128657088397396) (lf 100066833784994) (lf 100066833784994)) (lf 9371810785588751548590) (lf 423388948615282714) (lf 141303956185305)))) (node (node (node (node (lf 145140367032329) (lf 141304358887647) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953460897) (lf 53332555767837)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 40136872591368) (lf 1153045214564909264)) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 6375989323) (lf 129758144315562)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 16980025517) (lf 14295793812) (lf 1144045712696787118))) (node (node (node (lf 148439304618014) (lf 141304224751809) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167038635) (lf 1966192) (lf 129205167038635) (lf 129205167038635)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 118209782145171) (lf 3260715) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 10805813397) (lf 1245208) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 55528894308389) (lf 109964048269376) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 119311441764553) (lf 141303419347177))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 119307817394327) (lf 3227973) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 129206509478091) (lf 132506789388489)) (node (node (lf 14966595743) (lf 1376296) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 1026919682631049378) (lf 125357748158536) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691372719) (lf 136903761928345) (lf 2089209))) (node (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 6241755205) (lf 61030211084363)) (node (node (lf 53330676293657) (lf 128654940913716) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 6107586579) (lf 69826572574767)) (node (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (lf 9371806279240076607646) (lf 14899962058) (lf 8389492828))))) (node (node (node (node (node (lf 548883) (lf 17181941996) (lf 548883) (lf 548883)) (node (lf 252227970163572744) (lf 128657222615126) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064398032928) (lf 53332555817045)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 113812943986883) (lf 53332488618016)) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639143) (lf 13758980293) (lf 495455339820105802)) (node (node (lf 123705863954585) (lf 102266795671606) (lf 123705863954585) (lf 123705863954585)) (lf 16980123835) (lf 51132995510293) (lf 140203907735787))) (node (node (node (lf 368669) (lf 140203773386943) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 105180088500219139439820828)) (node (node (lf 10256632915856673923090) (lf 3293473) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446957) (lf 128107132035271) (lf 1153045214162190496)) (node (node (lf 981886983818403986) (lf 92369177608216) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 4058707078566841499718) (lf 62129722712141)) (node (node (lf 6644097059) (lf 116560715481146) (lf 6644097059) (lf 6644097059)) (lf 1135012671697289372) (lf 52232641372183) (lf 62129789829200))) (node (node (node (lf 1204243) (lf 141303956250817) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 136355146301546) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (lf 1080969475564880044) (lf 8560262142083443753096) (lf 59380406452260)) (node (node (lf 2214846487) (lf 139648178307096) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 125357211287616) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 123709622509721) (lf 132506789224625))) (node (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (lf 1450157) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 101715094446217) (lf 3342663) (lf 101715094446217) (lf 101715094446217)) (lf 252230719546621972) (lf 129206509461699) (lf 136905372803273)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 1008921229322191048) (lf 9298240007368016167116)) (node (node (lf 1324083581899038754) (lf 138551887888456) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 105015911309487) (lf 9150593986187708924056) (lf 1761463)))) (node (node (node (node (lf 1597587) (lf 8523726910) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 139652339056726) (lf 128104984289447) (lf 128104984289447)) (lf 17248559295) (lf 51133398294605)) (node (node (lf 810733705035423890) (lf 3162391) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 117661167575234) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3309923) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 15906480325) (lf 495454789460115498)) (node (node (lf 123708011454621) (lf 117659958689846) (lf 123708011454621) (lf 123708011454621)) (lf 16980074669) (lf 414377900465750036) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 141304359002337) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 1867876) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (lf 11216124835161333678124) (lf 119311039013061) (lf 7181459523)) (node (node (lf 6241361947) (lf 105563317338136) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 16040730831) (lf 59930565189677)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 51682885550102) (lf 132507192107241))) (node (node (node (lf 5570207763) (lf 9482770506747171700928) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 105784551419033653416149022)) (node (node (lf 18143619751945) (lf 3309881) (lf 18143619751945) (lf 18143619751945)) (lf 3557187619) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 62128917192777) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 136352327729216) (lf 125906229436579) (lf 125906229436579)) (lf 96111964126363120197550110) (lf 123709622493337) (lf 9445818464107209818288))) (node (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (lf 1941677) (lf 954875284611965122) (lf 8265145767599913156766)) (node (node (lf 119309428072601) (lf 3342667) (lf 119309428072601) (lf 119309428072601)) (lf 12416622741) (lf 1053955576194228418) (lf 1117024664621449416)) (node (node (lf 35736342749213) (lf 109963242962996) (lf 35736342749213) (lf 35736342749213)) (lf 34088820293658) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 51133398278171) (lf 17249018073)))) (node (node (node (node (lf 40134926082057) (lf 17249067247) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 128657491050586) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744801) (lf 68725718605853)) (node (node (lf 1237015) (lf 3326231) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 120409073885339) (lf 3162479) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 6376005711) (lf 130857723322570)) (node (node (lf 1008911880453079196) (lf 1490998) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16980123829) (lf 118761551593620) (lf 1144046262788374702))) (node (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 138553766936676) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 118209782161559) (lf 3162411) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 94298575369917379513745432) (lf 14966972615) (lf 62129722662989)) (node (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 14430036119) (lf 141303419363561))) (node (node (node (lf 5570256915) (lf 3162371) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 11953940561512800755778) (lf 123710025195679)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691405331) (lf 12175328519692063703115) (lf 129757741613220)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 136904298930377) (lf 811059))) (node (node (node (lf 10182981046451145187346) (lf 3293453) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228259887) (lf 1026937276964864197) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3293521) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772796951) (lf 5436448837) (lf 1117024664621220008)) (node (node (lf 35736342732825) (lf 123157382692916) (lf 35736342732825) (lf 35736342732825)) (lf 12819325099) (lf 5839151171) (lf 62129856929871)) (node (node (lf 100067236446375) (lf 131955623329876) (lf 100067236446375) (lf 100067236446375)) (lf 9371810785588751548574) (lf 423388948615217178) (lf 136904835801273)))) (node (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248559281) (lf 68725987057741)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 43985364631560) (lf 1013431976446263456)) (node (node (lf 120409073868947) (lf 3342703) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 7449731147) (lf 130857655943338)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 16980025501) (lf 118761551593620) (lf 1974385))) (node (node (node (lf 1433759) (lf 141304224686305) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 2031736) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 69825498701855)) (node (node (lf 819742003801809042) (lf 3309867) (lf 819742003801809042) (lf 819742003801809042)) (lf 132503030833321) (lf 7969930299079227113608) (lf 59380406698052)) (node (node (lf 1319069) (lf 128653061865496) (lf 1319069) (lf 1319069)) (lf 101717107974297) (lf 1712209) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 136903762043093) (lf 132507057856721))) (node (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 119307280507017) (lf 3342661) (lf 119307280507017) (lf 119307280507017)) (lf 31339638579221) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 10671579287) (lf 128654135607336) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 1368103) (lf 1638472) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 9150593986187843240136) (lf 2040023))) (node (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913945622) (lf 7315497029) (lf 61030211084331)) (node (node (lf 10625612834976808796184) (lf 131953475846196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 104466155389082) (lf 102157552558725185994768402) (lf 69826438324303)) (node (node (lf 2066251531580122365960) (lf 119861129461846) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1581121) (lf 14899962010) (lf 1024108))))) (node (node (node (node (node (lf 548899) (lf 2089087) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (lf 35737886392352) (lf 53332555817037)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 118210990497987) (lf 123710025179345)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282290327) (lf 15906480331) (lf 495455339820105770)) (node (node (lf 123708011454623) (lf 105565330604086) (lf 123708011454623) (lf 123708011454623)) (lf 12550840493) (lf 50583239802948) (lf 132507192090831))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 105181121531399715726917660)) (node (node (lf 10256777031044749778962) (lf 3178789) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62126769446953) (lf 128107668906183) (lf 7181475939)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 14027448523) (lf 62129722712109)) (node (node (lf 6644129827) (lf 117660227125306) (lf 6644129827) (lf 6644129827)) (lf 1135009372759752860) (lf 51682885648454) (lf 62129789829168))) (node (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 138554169589866) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3211577) (lf 18143619768341) (lf 18143619768341)) (lf 1080969475564863656) (lf 1663051) (lf 130307766132933)) (node (node (lf 4228128799) (lf 98967321215016) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 125905424130211) (lf 1572928) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 119311441666201) (lf 9445818464107210014928))) (node (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 119307280490633) (lf 3162443) (lf 119307280490633) (lf 119307280490633)) (lf 29140413874196) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 34638576115755) (lf 1080978823360118984) (lf 9298240007368016167084)) (node (node (lf 1324087980348203042) (lf 139651399532616) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 105015911309471) (lf 1794139) (lf 139654621479094)))) (node (node (node (node (lf 1597603) (lf 8523595838) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 123159932829786) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 954848893111279762) (lf 3211543) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226795) (lf 117661570236615) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3342691) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 1062963875027697860) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 119858981978166) (lf 123708011454617) (lf 123708011454617)) (lf 16980074653) (lf 50583239688212) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 141304359002305) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 128658162139236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 118207768879251) (lf 3211559) (lf 118207768879251) (lf 118207768879251)) (lf 11216124835161333661736) (lf 128107132035269) (lf 7181459491)) (node (node (lf 2214830101) (lf 109961363914776) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 13893198023) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 1523770) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 14967054551) (lf 141303419363565))) (node (node (node (lf 1812127763) (lf 9482770506747171569856) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 139654083887216) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 31338296188937) (lf 3162431) (lf 31338296188937) (lf 31338296188937)) (lf 3557187603) (lf 58829979607107) (lf 129757943210180)) (node (node (lf 6375596059) (lf 109962437656616) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 12396644407632502292552) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608856825886) (lf 136903762026697) (lf 9445818464106941382832))) (node (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 1026932878649893058) (lf 9371954918371161194654)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148056213) (lf 1053962173398212802) (lf 1117024664621449384)) (node (node (lf 35736342749209) (lf 116560312827956) (lf 35736342749209) (lf 35736342749209)) (lf 34088820228122) (lf 5704933443) (lf 9298240007367613317292)) (node (node (lf 100617059360931) (lf 125358553464916) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 52232909905947) (lf 16712016089)))) (node (node (node (node (lf 145138219417609) (lf 17249067231) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521225897) (lf 131956025983066) (lf 128105521225897) (lf 128105521225897)) (lf 12953526433) (lf 53332555767885)) (node (node (lf 30238247673875) (lf 3162395) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 44535120453641) (lf 141302345441441)) (node (node (lf 102815008776339) (lf 3211631) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 7449747535) (lf 130857723322538)) (node (node (lf 1008911880453062808) (lf 128655075131446) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16980123821) (lf 14497259668) (lf 1080995317913600174))) (node (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 139653278580836) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 100615985488019) (lf 3195179) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849705) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 94300641436780481776779288) (lf 16040714439) (lf 62129722662957)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 999917878962077846) (lf 132507192074449))) (node (node (node (lf 3025491222364862709779) (lf 3187075) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315267629) (lf 11953940565911115702338) (lf 123710025162959)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840803) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 123709085573321) (lf 139104396091621)) (node (node (lf 810742502202319010) (lf 119860189937736) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691405471) (lf 123709622395033) (lf 679987))) (node (node (node (lf 10182981059645553156114) (lf 3326221) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449485359) (lf 1630279) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680279) (lf 6241787981) (lf 1925227)) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (lf 12819325083) (lf 5839151123) (lf 62129856929839)) (node (node (lf 100067236438178) (lf 136353669906516) (lf 100067236438178) (lf 100067236438178)) (lf 9371810785588751483038) (lf 423388398255423514) (lf 1153058409375531192)))) (node (node (node (node (lf 11275534473) (lf 17114718431) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248559265) (lf 68725987057693)) (node (node (lf 47830836371475) (lf 3178785) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688745) (lf 43985364615176) (lf 1153045214564909216)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 6375989319) (lf 1941613)) (node (node (lf 6644080675) (lf 139650191573046) (lf 6644080675) (lf 6644080675)) (lf 864793395117523100) (lf 1761367) (lf 62129856946257))) (node (node (node (lf 1695903) (lf 141304224686273) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 2064508) (lf 129204361715875) (lf 129204361715875)) (lf 42336097181763) (lf 52232909938767)) (node (node (lf 963857191877664914) (lf 3178801) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607917) (lf 8560226109437932765320) (lf 59380406698020)) (node (node (lf 1286293) (lf 131951596797976) (lf 1286293) (lf 1286293)) (lf 106115288719529) (lf 53331750412365) (lf 68726792429613)) (node (node (lf 10773132750418941878306) (lf 117660629778496) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 34638576148527) (lf 119311441764505) (lf 141303419347153))) (node (node (node (lf 84672462880915) (lf 3260675) (lf 84672462880915) (lf 84672462880915)) (lf 1417387) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594008) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 30239321546787) (lf 128656283091016) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 9150593986187843240088) (lf 2039991))) (node (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 1468216364308684866) (lf 53332622934096)) (node (node (lf 50029859659795) (lf 3277149) (lf 50029859659795) (lf 50029859659795)) (lf 252231819058266134) (lf 7315628109) (lf 59930565173291)) (node (node (lf 10625756950164884652056) (lf 136351522422836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953542837) (lf 1744981) (lf 69826438324271)) (node (node (lf 252227970163589156) (lf 123159664394326) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356162593) (lf 122060489179290) (lf 1024092))))) (node (node (node (node (node (lf 141841429446674) (lf 69826438225983) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 136353804124246) (lf 92919941079177) (lf 92919941079177)) (lf 12953575601) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 10404369013426501156891) (lf 3342687) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552431766) (lf 14027432133) (lf 495455339819909162)) (node (node (lf 106113677893785) (lf 109963377180726) (lf 106113677893785) (lf 106113677893785)) (lf 12550840477) (lf 50583239802900) (lf 132507192090799))) (node (node (node (lf 630829) (lf 141304359002361) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 138553498501216) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 105181121517887267174711324)) (node (node (lf 10256777044239291965458) (lf 3195173) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11215908654132681343016) (lf 119310502125705) (lf 6778806339)) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 14027448519) (lf 68726792478821)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 1135012671294636188) (lf 51682885648406) (lf 62129789599792))) (node (node (node (lf 1812111379) (lf 141303419248833) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 139653681234026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 13745439023113) (lf 3227961) (lf 13745439023113) (lf 13745439023113)) (lf 3691421747) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 6375612447) (lf 100066832859176) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 128655746220096) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 123709622493385) (lf 9445818464107210014896))) (node (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (lf 1417381) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (lf 30789882642452) (lf 129207314768067) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279255615845777434) (lf 1080987069898670284) (lf 8855504637150434525356)) (node (node (lf 96218610196643) (lf 117661971955796) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 52233044189259) (lf 2039929)))) (node (node (node (node (lf 13020446866) (lf 69826371108926) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289445) (lf 125358956118106) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 51133398294557)) (node (node (lf 954862087519248530) (lf 3227927) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040452267) (lf 117661570228418) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 1695823) (lf 130307900137643)) (node (node (lf 864779649745649816) (lf 123157516910646) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953493677) (lf 119311307415701) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 141304358904033) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 131956697071716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 114912455598217) (lf 13060772240729089523746)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 14966972619) (lf 68726792478765)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 14564384919) (lf 132507192107217))) (node (node (node (lf 3422740499) (lf 9482770504547611443392) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 138555109113976) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 252219172996694036) (lf 3211583) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959873587) (lf 12175256455500821782594) (lf 129757943210148)) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 12396716465226540220488) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 139650862661696) (lf 125905692598437) (lf 125905692598437)) (lf 96114251522628260181950494) (lf 119311307448473) (lf 9445818463007429755056))) (node (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 1026937276696404162) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217803412) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 53328528793625) (lf 117659824472116) (lf 53328528793625) (lf 53328528793625)) (lf 32438948806682) (lf 5704933395) (lf 1957999)) (node (node (lf 95668787273890) (lf 1736788) (lf 95668787273890) (lf 95668787273890)) (lf 7084410014100092207262) (lf 423388948615282762) (lf 16711884985)))) (node (node (node (node (lf 145140366901257) (lf 17249067199) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289417) (lf 136354072559706) (lf 128104984289417) (lf 128104984289417)) (lf 17248559289) (lf 68725987057749)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 43985364631620) (lf 141302345375905)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (lf 16980123805) (lf 118761551593620) (lf 1144046262788145326))) (node (node (node (lf 647215) (lf 141304224751841) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 1917034) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 118208171532435) (lf 3244331) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607919) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 1286299) (lf 125354526933016) (lf 1286299) (lf 1286299)) (lf 106115288719541) (lf 16040845519) (lf 68727060930637)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 123709622509781) (lf 132507192074417))) (node (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 120410416455883) (lf 136905372803301)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 1026915284316102818) (lf 123158724870216) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117051) (lf 136904298930329) (lf 6577340466))) (node (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 47833655337027) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3277139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30239992635415) (lf 7315529805) (lf 61030211084387)) (node (node (lf 53330676293661) (lf 1474612) (lf 53330676293661) (lf 53330676293661)) (lf 12550758555) (lf 6107586627) (lf 69826572574799)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 122610245001371) (lf 2072701)))) (node (node (node (node (lf 13423018121) (lf 17114718399) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 1835104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 68725718556749)) (node (node (lf 47832446984211) (lf 3211553) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446959) (lf 128106595147973) (lf 1153045214564843680)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 7449731143) (lf 62129722712165)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (lf 1135012671697354924) (lf 52232641470487) (lf 62129856946225))) (node (node (node (lf 1695919) (lf 141304224555201) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 2080894) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 963870386419859607) (lf 3211569) (lf 963870386419859607) (lf 963870386419859607)) (lf 132504104607913) (lf 8560262138234951729288) (lf 55531914428452)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 62127843434573) (lf 110016382146554406048989228)) (node (node (lf 10773348923201055662114) (lf 119859653066816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 34638576148511) (lf 123709622509769) (lf 141303419314385))) (node (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 3211591) (lf 88520954912905) (lf 88520954912905)) (lf 30789882757156) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 14966579355) (lf 136350717116456) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433495704) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 30239724216359) (lf 131954818023496) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 9150562459341049888920) (lf 2089175))) (node (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 1468220762757857351) (lf 53332622934048)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913847318) (lf 3984911095072614334532) (lf 61030076801099)) (node (node (lf 10625756967207516225564) (lf 138550545711156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953542829) (lf 51132995624981) (lf 13503521126143666798638)) (node (node (lf 252224121671548936) (lf 125358687682646) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738289111088) (lf 14698496154) (lf 8389492828))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316600f82210446069c0fa4c578d3e1a640c685de98ab13943894c538a6e14a43e64c518f8e14ac3e74c4f80361302626c4e50a71312e1878a9690f3006c07b486d97f21dec01c8879124221b43fd872f0e5a00a2624c231052d311e23286d4988b1d3438985030d99310e2b889e6988301840674c3f8f0e30f63c2804098771d1c3a480309873094c16f4c3782621ff243bc877007130d624d849d08461152619c28104fe0be2618c3c9185f18ec4064c2d82620b82439c029120a21ca615c63f185315c42d24c278fa21aea612c7210ff5308e30389e898431f1c28487cc983f186c3fc485790ae001a42cc2a70052216445f48d9923a236260ec27304e20be2477c8ef11af248446b4c1b8dd217643fa4c198e3e27c260bc059026a023a60ac01b01d9304e00d85d901e9304630387f894f329e401c4c0f82aa04cc0c8453b887614ec25d4c0d8ae227a2605c8470ac21f32604c4650d992bce04983068ecb0dec09b8a908eb31d6457947638ec600bc3b24c07854e301601c88771179237648f88dc98070b3c1e0836a980329c44058bff876226125fec02d00561d9a5fdc5fb0bf209ac1f9c137154600c21f8c3f300760fc25fcc61d0ff92fde1e48bf58c9220325f9c28f04892fc6319868117df14442d24bed805a00bc1ce4beb82ca0fd25f4c2ef027a02325f3c5090ac52f961678be387560be25f0c4930cf92f7e0e286ce97bb01045edc15d0bf52f6636b86d497af04dc0184bd584c60e721f5c3eb00812f4e16482c7130516ee2dd859497a30f7c0204bcf8d4a28da5e6c1370bfd21de48f8876979717fc5084bc9886a13aa5e3c13d15c1244e48f8912978b00e4051887d122e22425e1c7350d792f0615287a8977f0ea44054bbd8a9605e43414bbb8ede202a5dcc6d915dd2ede3178808976b0ec44054bb38e3e2dda5d8c2c905c121ee43d8038975f1dbc3e54bad878220325d5c4590dd52ea62b88b86974f1c743674ba5903a1c4a5d1c09300b92e8639887f8973f021c07b4b9d858e0b7a5cdc05f173310ec2cb4b978f2e1c4a5cac71d0d752af655e8038972701b41714b918a9619f25c7c1b905bd2e36059833f01e9037607380dd00b92e2e0bc867e97130ea44064b878136169a5c2c44d0b092e0e2b485849703152c5bfc62b0cf92df62b4858696f715a43eb4b798ee220225bbc6a50d792dd6414880296e71dc45b8c63510112dbe16782fa96db152c3d14b6b8a961ea2225c44b0d752da62b9885296cf18a42fc4b6587560bea0fcc1f908092d8e30b87f896c310ec2cc4b5f8ada15bc53f4b5d8d4a1ca422786ba96b70b3c3eb4b598d4a2d5e38f86ba96ab05cc03480ce96a7001c45688579242215a5a8c17715132a2401c4b4f88ea16a25a6c25308092d2e16382fa96931c9c3fd4b4780d20b825a2c06d15992d0e1918aba90d721ac0144b418c521a7a59fc5691675215622686ba90a721544294b3d8e4e1fe259dc06d0b0d2ce603682e0966f1c843fc4b3580721dfc43f890512312cce26684c714fd239648f88e4874310d42818470873f0e84015839e965320f45944aed8abe2bb2561c39715852cc628485070d992cb65968b2f8ebe200a596cac710052cae0c5869c964b28742e089fe8ec3200c3af876116492ca64018b278eba1d6c592c39700612c8e192801301a92c8629885250f992c7e3c485570f992c761a8818d01e92c6e2ea86a09633195434c4b178f9e2c5614487c49627079c10f4b118e3a1b32587c62b0cfd2c36233859a96170f045754b09876e202a583c635160b0edc4064b0380720f2c43e891711a1241e1cd8399120d2c060e886db0e861b3a572c51315c92bfe1a28ad4920f1d6c0184881920e218e01c886311012bf62a5868095f71f542c44af9858e0b8a57bc62910192bd608d837a95e71d5c0184af18c72203a577c4670d992bb63ab87ce95c31d6c5704aeb8c6a2032574c29100812b9e31c868115cb14544044ae38c522022570c75d00612b7e2318590912b247c44a4add901a14844054adb8072041443c88979242225a56cc5a50a3e202256bc77710112b5615f841e95a70bb43694ad18f1215643e54acf88d200c2566c5690b112b2e32f84e50c012b2622e8590958f1d840184ac58c5e2032561c39500612b0630387fc915f24744574abf905a200a55ec87b11c3247447048b99136245c45c4abb85920b7a55cc44d0d7d2ade1c8838f00612ad62b587d69567109427884cf08a6239448f88d495631b44367850b0eb200c2557c2410e352ab6352871f0e092aae35287270e052aa614a8040954f135c0204aa58a0a17fa551c50510052a861f48a9f87ce010254ec93500da25ca54dc1af0da52a6608d85fa952f026c17d4a958cce19940204a7d800e06ec53e4a93871a29da548c7150e3609ac547c50500612a3614881ac95171e3c3c68040951321e4543c02910b321644364a8590aa019c429c853000d2a0e27387189503019c0378a7f800e29f60148853123e21aa53dc0390a9a29e643b891f11d929de3a98751006129d62728a738cca17e2538c3c1101529be39887fa94db120c535c4e1087129a6003803910ae248443c4a6790f200e2532c4350e25298e1a180f494c3021c2cb4a5f83a21b4252ec3231309296e4c2832d128d296652b89850646259252bc311062e25a252ac1350061) (q (ReplayFast.packedGroup 6 0x19c2c344438ada110c2c24d9585920b840338cd585f630cc66a80a49b0f227444f88771aa63616572867c9acf25646b3831f138a25646bf8d87100636446c24d938fb628026c3c1b91b0d364638e83970d7a29dc5e74d6792b235fc6b38aba9b1f0dac07c85fa9b1b11343614d678372361c6b38d8a9173041445c822e9b1720346c4c3b11389361e4018d85872e1d845948a771b0728bc3b88a2c9b031a945014d7f9ace20226bec2370e2935ee2b485a69af305c42004d77859235d603782e09ae7225c45a822f06de011c0824d71916a299a6b7c74f0da535b6009849c9ad71ccc2a487a29a071a943be8d029acb0b241d88d6499e333c41b1880d076235ac5c7876119be2ca45168b79145d35ae401826b0e3a0e745fd8137027a17fc2cc852f08762f243a589c31ad306e43614d5f872e2b0c551850b0bfe357c2cc4cf197f618a440683b11296337c5948cf112b5359e3148bfa95b709ec56d4d6585c20dac1ff8c610802011c093829b1ac701cc443887a97f72fec4014d5d900609ac5fd8d5d0e961d7c0188137027a17fc2cc8d618a5e2f226aec80304d62fec6ae813d00622a8c2ff8d5f80b2320a6aec26b0b2a16642e6850b08da00c421a8bcc9ab71a9c2684d59889a25aa67fc56b0b0a17c42f7880d101203fc278851b19fd355e3be880a9aab1dc45384d538c3218545434d51864e353e1648d2a9a9b0b8c2c0c7d10b021afa5afc1b1036a2d7a6a5c6030ad62cea6a4c56d0ade214a6a3c6151a653516217885a9a871f5c2b589ee9a8302cc0784d3f8af2216a69ec741005224425cdc6bf17360b8a685ca1f1a1628fc3178a109a771aac2bb87d69a7305ec3414d0b9a1628fa69bc5bd0b21342e6858a3c9a6b1814699c5450cf9342e6978d0a9a631b44366826903a92cc659885629a1727145948d0a9a5f0ec44064d2d854a0ffa695c1b505bd34a6101820103320792484c2a51211349e3178a1e9a4b15e42bb80ff14d1348e15287a69a4329042a589dc9a3f23944354d0b901a0ec46858b791471330e3018b3b198534763a588029a372eb468cc7dd1325345e30185869a2b1b5c3674d138fba262a688c2a5063e0ffa687c3550fe934361e082fa9a1733ac4e24d0996522712683c725150d34162b88a109a071af45338729150d34061e28cff87862a2267ec5710fad33ee35287d699f3031433f4cf7901a28fa67ac3b115d533ce0808a7e99e32de44ae4cef910e21ba676c07310a6220a675ccdf146d33a61e188090a3e2af423e4ce793fe18ac5074cdb885a14442c2849309e6336a672c07119b2220a671c2c90fad3306660810299c3111c23e4ccf8d52333a66fc803072e29da66ec51719b7114c46a8cd991ba11f266bc3c317893356447887a99a7142c4014cd182f621844504ccf8a2e11f400388e2999b1854665c44f0b0933264b8862b12dd331e44f817a998b22740bd4cc38ad6180c33e867f15ca21c4450817b024e17c2660c89714cd32fe2b885a6997b19fc5738615151132ee65d832d0646251265dc94b064e25a265cccb906360c9c4b24cb9928a0c444a34cb5996a32dc506863f13f932de317863513f532d65148a0b0c56286a659c2cf05f132c61198716995f28943038a16995b14a429984c099570eac1ff4ca984821d920baca25149224fc33f867d02ea05bc653c5490a862a22652c9af138e328e1d5836a994312ac25887c8993f327c4a38331124d327e18e831b1245327621a85fe99372654393899099330cc40098202992f1d6401884690da5325614782930359324e4cc89b3175a2942648c24118761c52647cc3b0e25323601f852f0e36097c1214c8b8a6614bc21c4c8982c602fa63ec533091d2ffe5ff8c7c990f0ec41e0898497ff20345d68bfe990332045238727146932165d6899716f22652641c15f023932065238c7b146931fe5e787270d7531f64cf8b05130531ee35286ba98e331c45208727145d31e64d68993059e0f041b44c7780761e5a63ac5370f2e19b601d86708cd319b401e866898e71ecc3dc871286570cac4a3831512450cae1958313124d31c63908731145931be23084e70b321c4c12f85ff0e9a2952636c28b008131ae12c871498d310d422e8c64924300244904c67805a0472632c71304be1db2631c6d3120b06a44824b8f83722aea490c081123f0bbc13381d6923b139c26f846d0b21245e164831f171d24361d5831307fd242e273843884bf1c4c12f871a921305e41958404920b096c0ea48fb858e319247bc83f1659234e1418c628053234c014400791a6001a449c8d3112500e6482803890bf241442f48f3920a23ca474c90511d1228e48288a290e3245c4384861922e218242ec91710b9216e48e885a918f247446348a9923a22a2447c91d111d221e48e888690d3247443446af92421aba473c92111f5233649088e6916b248445a48a79242229a442c921110922ce48f88cc9117247c459487f923e222a357c9090d5d21f648686ae90eb242c357457b91ee15ea01cc87f007121c643e8038805321d4014486f90de00a2430c8710051001e430800690bf217c003485d90ba001a42dc85b000d2d561908b5498370d5c60d4c1386ae304a595c83f16552f262818bc898cb1f4c16881bd0d79318e12c82c298c305e4190840098bf00bc1d34c5d803603d262dc4e50bf1) (ReplayFast.packedGroup 6 0x36545384d398c7234e26b3c6351ace37f26e3c4370a5a12226b3c6390bca34e66a88d531c52005a649cd0b06c6359c69c8bad1926251c4c48dc71ba934e6164863b0c7218d469c895f129e251c65c83c114e2365c66a8cb3186601b459d8a6705c606646d94d398c7218ec2f282c91a720c946f389f713ea26246a883c114e235944dd8e3505f632cc619883d012a077453389f3112e22d43b88105045e0dc26f3c5e51b3e26641e08e329b3f18e431d8dbd0786367a69cc6350c7218ec1648d3913ee27d44c48327078229c46b289bb19aa0bec619883d0002000c022805114ce27cc6cdc2e30fae1dc40dc86ae9a73179451d8e2f1a72005e1938d9b002d34e619386390c760f041e183b1190e266c41e88771bce265c44e85491a71359e1648d0b1ace37fc6e3895f129e38e61948b389b8f20341d883c3078a0c940ba89f713ea26ec6a8883d13e638d46e34175864a20341d883c3078a38e452789cb107a353c06181749c7336146de4dff9bfe256271bc74b0da537fe6ff89ee9c6b0b245a34dff9bfe38ce2f28d9f80da0c941648d9f05c537fe31d8639078637fc6dec06d064a0b246a882e3036236f26b3c9591ace38c64f78dd5147538b611287149bab20341d883c3078a354471781fa9acf18d46b387e313cd359e6858e2d0c7218ec2f282c91ace0c7c1ff836b0536299c44b8dd49acf18d42f287e3140e005e1938d67002d38b671686351bfa38be1938d769c5b18d471680270fc6281c1938de69c5b0ec41e186350c7218ec3f18a09137a20f443b8a05194e227469c4e2b8ff609441b44e29878a0f0c5334e2795ca147c24d4d0d859e3432685cd0b12ed38961b4836d05ae0412711c5cf1bdd388628085629c3f05e42004e1d8a3e335a611c6171845386e56089529a17342c50f4e1986d617a44064d138c1a1ff2685cd131a162b045084cc59b0a19fc43b812d1989385e3ee898c9c2b2b046f84149829201340824d139a2628fa709c14f028a034a6f1c14b1bc53846023804b06de1f5c13c8df89a27344c50f4e0f85921ff43fd84fd1a9e382c095836a9c1b0b243fe87fb09fa353c5a38e0b8c46382643088fc9ba713f431188ff1aa200a2689cd0b1ba6344c4ac4da585922aec1b4880b04ae3692689cda3061a0c9c689880c9c0f0f640204d138c6a344c6ff89989b472fe440686390c761ff430d8d4f150e299c40582c91b45381667780729c070b243fe8bf906d6203430d863b1bc5374e6e989589a67186c6994c7f8dea31fa700c5ab0b4a0144051489187620f0c1e282c91c021ff45fc87fb15760b8430d825700c22244543886110d621cc4048a671136222c487886d0eee041439f836f036608ba700c7fd17f21fec55d861b04ae37726e9cdb11ba537ee0398df3808a15d42d34ddd950e37ec5334dd39a16374c6f9832713ea0c941848ddc9bbf06d417245418a821a02637c9f5146237d4637808500f6164438a800f08d208dc0184ddd8782266449f8dff07620f0c1e283a90bca0b245fc8ddd0ffa1fec4048ddf0c361c743b7886d150e290c128873d06de28c407c810518de17ec2ff80430e2a14bc00781ab047a0c1c05780409bff18d46fec7e3140d37ee31c8d8515ca186c66886809bf31bf41174db187823462620c4df0ac522461e183c1078a0b2431c86350cf221c4533889b11222a1c128836f020a36c46204df788ce1b526fac59513e937ce2f28df18ffa186c5fc83c3078a0b2455d8d4f1bc606c4543887306de299c45d8639045e21b44044de787620f0c1e28de69bdf119c2c84ded9576353c6f5c1b114fd37a62ba804d0b4d379e6a78a8714ce18e46ee4de588c216426f1c2c91a9e0b8443080471bc3226c082457b800200142bd4ddd913e37745334ddf91362254438889d0c723776572817b0d01376e0a2867e9bb321cc45d822e9baf21dc3fe861f0c42353c4354dd5859235dc17080670209374e6858dc9143d2b663238ad89ba3147c2d24dcf8fba249a689c7db1a25373619382c90ffa1fec6a88abb1aee0b8427e81b100ce15fc435886f10b61f5c44a888b0d5604146e5c22f06dd372630b87fc9b0b18e46c2444390ee110c5334d0b9a1625da6afc8031abe2fea6e3cca70cf9371635289789b8725e43b8897a9b8321dc5338d531b66161c2c2844f088e21ac03288569b7f36cc2c24dbd90ee299c6a98dbd1b66161a6dec06b00c6110e435844310ad36ee35486a710ad36e631a8d7a9b6f13e42c44db594461dc45104d0b9a1628f26d9c56d0ade215a6d8c04d014d36be43b8a6710f6216c4358d53088536b60d5824299af0f1466b4d9b9b3e2d0a6b3cd4f1aee06c46cf8d9b078a0f0c40381fa9a17342c6b38a3e9b5715a45054da9939e0eac4ce4d8790c621ec471888f0146019c23e8cbd889a16220fdcd8702f632f200bc2c905c601b40338d4f1aee202c406863b0c72369c6cc887714ce219444e88bd10d6225c6a9817b020a1a0c1b885450a92067c00b82ab03f5369e13a827f03f9369613d8a8890eb1f5c2c4842910e9367e40686390c76202c6bb81b10592367c0da82c91aa6299c6d1c27b06d1367e6cb8d9f0ada16146d0c4290fad367e42e885b113621ec082827b06e1367643b8a6710d6354c227858c9b3735dc404880b0c7618e41e18d9990ee21ec533886b1aa6110c42d8d978ade))) (q (ReplayFast.packedGroup 6 0xc9c6a8800502ea202a101c5c7165623da0ffc20303fe09c41554ea39d1628e46758a3c9d43193434e4e9f8a9a00a447a4a858592353c6bb82e3150a21aa74ec44f0e6635a2675cb7919d53a6e1cb88f699d320341e2856919d13a261928e350592353c7148e891a0136de4f6806d167e15a46db8d0090fb001c43e4e9799be28b2674c5a50fae10b46744e8b9bf23a2c6c4ce931d2a362474b4e998c16161274bce93059229244e483b11a9e2d0c170836b06d22b7440581b1029a011c094827b007221c453388571176226c1178d3b02093a567498d8916bf34bc4e445a18b9617e434d84e509be159224dcae50a3a126a053c3270592004c71a8e1b02fe151c06980a709362d7c2d081b10fae068c0ff4e93864e0c7c4e54e8f9d1e36266c48d2d13893a4648b8a0e9d1f0b2433a8a4913920c9c1d88e8f05c20dac1b48add10161004096814d04f63752747ca49064e2e3c51782c905c2368c02f89f3161b171c5864175864e35dc0fd40058c7e191c6bb81751b2e0012746c5c71bdd3a2e41f8a3c9d1306e439982e30d7a01846dd4e878ef2202a742ce7f17f221ac741c61b0e6e1fe20b7c54b172234cc340861d02dd3a065fc8d3310d539fe39c87fa9cfb095c3fd4e7b87860f144318d0112361dfc73cc72f0ff539de2c88e75886a39ce281846c9ce325342cc4df99bf225da737c17900e539b607c836e9cd71aac42d4e6988ee342a733c177026219fa732c4671cc716e42c84e5f808a029272dc5bd0b2937e600b8a3e9bab37540be41a5834a37e272bc2c91c9317a41b54adb90e622ec1648ada9c8f13f43d14017943e005c4ac4de38d9e1b4c36e846a9b470c9459c4cc38c2e27ba56dcabb1bc6395a00bce49002e362c31a8cc31b460c7c1868ada99870ec46614d0b8ae6169200bc0171c92342c72d88431cbe391c3fe86390c76186c30e880b0ef2398653387fb0e722a1a723c6351c8d397e1e08635140239763f189929cb7346c00b4e59861a34626ecc7791bb1395e1b781b1045d39563ee89969c93256400b8d0b1c9228f2729c0931af539462b485a49c9320e441a8e489c9f10b423e4e499c9239364e28e4b87623442724c9c907622bac723c7db140939162a587a69c370c9471a8d4f150d05be0b78a889c2b011c1b84e038c5217ea6efc2c91bbd37c62e68dee907b20f42fc4da58e861b3200bca3b143e005c448c32712b1005e00b8df11c361794448880d15ba18ec5fc87fd0ff6186c6d24df1802e38543178df11c05385670a880c9c871b4c720c9050e3138fe30c806f16f938f6445822e9b3f18246cf4523950e21ac53388530eee13242914e3b87623182719c54b172204bc3404017802e287a718c5470e461e8a053c0131646034c03080a69b3f03ec2f840179476005c51e48758026126200bc01712b120f60af85fe802f005c6858327107a21d468580171b3d37fe33f8d851bcf05ec6eac871114134e634084f50cfd20f640683b11a7220f26dec0131c4d367e40683b11079359627c867c907b20f451c4d39864e3544404880d0f361ddc4278e351ac92d7e04b88570ae61f5c21685a4929b04d402c808a907b20f44e248759aa220243bb880d07620f0c1e28b5f10e2324c4508de6802f28ec51e8875065218d43178629002e0b246858d3912a6254466b85fb0b7203e44a6836b0c7218ec1e183b1100e00e44a588c3107a25742a587a30f4e09541534d3990ea18bc69c8a110c520b246c74d9b8222003a69ccd511a160ca471a83b10c6a18e469c8d65137934e669c879b109e18e46b2cdbd1c5134e61d883c10fc6261441e899699af1654662c05f05c121d643a8016998726f43f18c8699270b2461648758c6a18e431d862f0afa0b246858875196a254c50c87e3064e26346b283c114e226fc66a82fb186620f40008003008a01445338d9b142921d651e86290bf617e407c863510ea25443f18c03128d21d619386390c7615f41648d6506d618d41e0887515b72614481c7e3137921d616482e100be16642818ac2802f005c50f41fb85920b841b5836900ce053456d41759c52375427a8a86800b0f0c1e083c51c52335c221887b10e22a1c00288e11206192c2b485a90b0a112423e40179a1607ec00b880d078a0f0c1d8817512a6253c2b58cc282eb20341d883c3078a2024718832502ea27dc4fa89e9137620f46a889f30eee38d47148a87194e181433e41759a9605d450b86190c2a21d25afc80d07860f141d882c9198a0b8200bc62f0c7618e44a98a1913d2285c6cf8d511c5e005c1e183b11c5221c44df8d53114220f40bd8a15194e1a0a0fdcd0b192634e44ac880d07620f0c1e2880903f60c945af89f713ea26ec6a8883d13e61ddc71a8a671b7b2a1c2778ac296bf186430a8a3b10eb01b4192880d07860f1440482c91aa20b8c0dc81b11b7a21cc3bd8b5f10e907ee0fd89ee9bcf05ec6b3cca70d0107ee30c8a3b101a0ec41e183c51aa207ea69cc9591a72359c4f74dd5900e38a43d18d9589fa2a1a6b3c3250c7218ec2f28d9f149e36544058c61139620f452487791ace299a6cac3250c7238a46b3cd4f1aa534e631a86390c7618a41648d3913ee27d44f383271aa235942fd89bb01f220f44f987e313120f045388cb318660dc43b881dd14ce22d41174d398bca359c31a86390c7634e44cc83c1061a) (q (ReplayFast.packedGroup 6 0x1c74351818d003a39ea5c7c93f171a24da4eac2c90cea0c944ea85c70b6e2e3c6a782e1146227644ff86af1c96383224dc32507860f146a887fd0ff638d427e89db002636f4404849b0ffa1fec27e8d511a0136f66de8a889d130c945c78a2a9633156458c4e7b908e158436c84c10d461f3c3e28535030a396615b80409cab346c72a8a3c9caf2b844014e5587623422724c43b0b2138be41d88029c3720ec707c755100537f632188089bbf063419f841f04c60e9409e86a301ee15840104dd98abe1a8a6ebc4c71511372e2b585f09b63015c0454da3810a16526c4c2bd0f9535ce3268bfa9a3700144ac4ce986d22b6e0cd824f045d168623e85a88a4706740df4005800a37e42918d1b0b4236c472c8d7315b52e9e0d78ba698df019c42d49e19c16190c68045a19a36168463789e10ffa1fec30f86211a9e21cc4878ce9171e1cfa674c2c916bd31be4f08adb8cea1ff472b8e0e93c30c3472a45a187823952291c0051bf2148c6378adb0b4227846748325127e170c2e58a0713ea19243238d418ffa39fc310861f1b11278656d89e11bbd33a656d8dd713c327846a08325127e170c2e58a0713ea191c73d49e187620f0c1e286750c8618fc43b8a07113a16fc2e185b713c224fc67489f49a830b246a08e7b0c8e368a6a0c67513ea172c706893e8b4331bc56d8d41061a26646e58c6f15b60c344cc86290fc6281c3248647142e3a4c3fe87fb1cfe1cdc39887211462290c2d086211b132a1c6c44d419a8237646efc2c91c921ff26eccc6f1baf19d47078d7385920dac5638add029a375a6a0cc6f15b61ff43fd8e7f0e621c845218d731a8228c26b9ca170c8635ca6a0c3b113960f044cc86290b4235046ef45a193ea37d42fd8def129a06342d04dcb8c7e37f26a0c6471bf92b6e16483270ffa1fec73f82df158e324c39b872103622b6c1b48dd910152b6e64982c910d62b6c44585e91b9531be164867514920c9c5c78d510ffa1fec64984fd10e6243c39f86af16bf0da437d880a8d5f1ff43fd84fd064e324c1e283c31a02190c6e68dd28a4700146fc8b5f0d5e31bc4068d410a460c9449f85cb1d11148e6a0852315ae386c7144523859227d42918da39b46281c2e1893e9c37172c49f8e1b0e6e1fea6a0c3271aa21ff43fd880d10122b1c6498737078a1ddc5444c6f94920c9c5c78d510ffa1fec4068809192613f468088730ef6243c39f4b5f9d262d7c637880c99ff0f0c1e28d511c5e37343068cfe8d5f00146fc8d410d5e20341e08c6f064e281c3f189989d1712140074c6f90121ddc6a787fd0ff6324c39b8d008d5f37e40028d410d5e0c9c192893f031a2034357832718de3a264fa88090eee39ee3fe8e7f1bbf188430f8d0098df1abc1938325127e0c241648c6f142e15c440487771bbe017c07880930b4d377e6ef8e118ffa35ce30886131a0131be2be8327064a24fc2ca805f010a164417281b9146211a40188a3110122de43b78a430e9e31ba357c80d0a4735cc2b88abb0362353c5c788090eee38a445a8b7907860f1416482e10fae1ff43fd86af085a324c308879d1c22148a6b9c8090eee2de41e183c5157606c46a78e2905920b843fe8c931ae5387608080fb00e535065248e1d140a39ec4f9832705920b846d1805f127a06346a08bad132d350619f8d409c3b0c9c1648e7b13e615a41708da31af637cc2d2880d175a38744044e7b864e39361648cd69c9715c43fe85a5101204c430884791cf50016002895899d70a7c1ff4b2586422ce2002c0051bf233ac5928e4d1496392c4e64e4d8c520d8c41b8a391c9a17042e98e8b1d12392c4de4e8b90062fb4135839d026e04ec2fe869f0a4a1592726c8370c520d8c7264e898c7e392c4df4e4d8d3a200c09d8d9184d60e72592cb25147936265338e291d0d361e5428a6699d301b41928d7702fe2c8a592c2c90cea28e46c485d70b92170474d8ce9164a24c44f381b9064a2e4a674ce9b1b12174c2eb88450c92191c6748325126e06e46c8880299d333a43b88ac71b0e24dc4ec8a671c62386a6c4c8451b112206440864a9b1318a440186990a122b0a675cceb1c9a28e2675c0051bf228e46758a3c9b0f06e45d94ceb908a33aa678c71f146d19665bc8a368407019c6dd4005800a2562053c6590caa0102002cd8904063a2c51c8a3d1bf2029c51d80050ec233c43b88a71171a27fc3f18990971b0c9c5c74ac787863a1a0bac75f158d00161938d510cea0d8c31f876102ea33c43b8880b1b0e357c5c680051b6f11345ac4d87864e2e3c5074cf1864e1d84674ccdf171e28b2002cd770c8e36dc0024b8d864e27565c789ec82eb18fc19382c906c627544ec8d5f03722744171806d02e92cae0c685cb0d39029e6fc8a3b00422cac66f80a68b03112424b40a790121ddc40683c3078a2de45d683fb0cea27745018c850b02299c43b887b1276227444780a6965720243bb8b791d362cac4048777101a0f0c1e28bad059227bc2b48ce91af6169423b8a2b1d12361a595c80d07860f1419382c919e23a5c66f81b914260b8c2b88a671be62a166dd87d68b0306342e18b8c840737e41018e931d1e3a52101ce8b1d4628e451d8a3d064e0b246fc82030ec228ac0dc8e9d05c6160454287d684070c9c5c78a2b0c52080c4f74a858d4e1aa454248f78ee2202a0bac63f0c8e) (ReplayFast.packedGroup 6 0x150631c8540a01b18ec805c3bb1019402602282e09e830c847a050078c0e2cf2802c73510d5400e3f68590a003088c11081a703b13ffe3178b049ffb1d144014ffb8e3a2a6a7fcc12f08012e7e2e58b9e9fef0b1c1704ff58262382a7f9c6130c222a1a634c46118d13fc6004811c9fdf20347f6c14f0b4d3fae31087fc9fd3187c7f3c4490b093e0614f8f809fcb1de47f1c3c710153f8604c86490b4d37462908dd09fbf1fe4588c43b16213f763988fc49fb7144c29087a29fb31dc45da4fd79da62e4a7eac4e70bf13f4e15284049fa31e5c38a4afb86522ce40368afa9f9f016c2fd4fcd84aa0ffa7e5c79f07fd3f2639d87f89f8f18443fc4c37986e0b9a7e2c60d0ff13f0e30b8b369f83046c2ff4fbf83ea087259dc60d1675203e1e38779101d3ef607b80f500ae03027ddc0870b293ee62608ea909853ede15f87c69f6b1c7c3814e7394ca39ca7d9c2410e313eae177813d1f553ec61c2838700613ebe17786cf0da204f47d6c50b1f5709ac0184fa990c6246a7d3c6351012169428f847c951b1c341348a8d0ec93a1e1398e869f4b0d341a7801c9f47007425e4fa1822e17ea69fc5771a7d33062fa85ef029604ac6604f9f90060e345704f9d873629da7cdc5610b8e1a62225c73b08953e665fc861b1cfe21627cbc7fd1f2b19e42004f9390162b74798827514cd3e462b088470d453e3e01489110e7d3e3635a8e7a9d7f3afc2fd4f8b858e0c2c17c4f898a9218547b34f8782ee186433f4f85827a022a7c1ca0105f6026c49c4f8185462a22685c4231a153b167628b7c9eff142c2364f7d8b9e022a7bdc5cf01dd3de628184e89eef098c1614f75865e387a7b9c13702393dc612d82429edf18fc4044f6d86222e726a8c5131aa13dae0cf81e29ed319241dd880e9ecf18d433e4f659056200a53ec44f088e29f228ec5a90a3a169a7b1c83f19bd3d860d982cb05c53d7e19e83069ebb026c0674f4b80da3d2a7adc5d31df13d6637287f49eaf18fc6974f558c7e2de23d7c7af0d3d3d4e0dd82e69ea315c431585a49e9f0b5c1b44f0d9e1a07ba7a6c185083d3c361498f0c9e8f15c47a34f4b83723b243e98ab89e93110435386be9e8f18fc2d3455195ca15427a2c76f0e293d0630b8f409e870a7c6534f4196721f5459d4f3f87762a2279ec63f10193cee2b8862b0b4d3ce629a88249e6f185c5c14f358bf23cce29b87129e6305140a3880c9e5f01b478e4f2d830a1a6a138c27d04e106860d0819905bd09c613883fe9e570b4c2b787d69e5314442a84f278d06144c2a74f25887e29fa791c44d10aa1f442c44f218e3a1fea78fc4470b093c762b5860d0b0d3c6e23d8b5396a6078a78cc2df1e2f094c1ff4f1580ce0152789c5bd0b2d3c4611f837a9e1f22a40df4f0d85161c52785c8af03c53c2611f871a9e0f0a541fb4f05847e0f9c1bd4f03858e0c2c1da80a105f537ae0da8dea9e03191c23c85a49dff0c2c1d584009dfb203456e88809df718ac5c34ef990861b8c3fa4ef78ef621da77acae50a990f261e482fb02a22032779c73b1ad213e43fc4ef18c3e1fe2777c1fb1c153a562eb8e94884b10942674eed8142169a775c6670bf13ba61d78d78985f0f146174af18eee2bc2773c7770c8e203a772c4f309ea2e0a771c401025e04b45be4ee18eee18e44044edf853e30cc3d24ad78c8e2b5a76ec1eb07b20c1a76dc1bb05bd3b661e38c3310153b5e11f87149dab0edc17c4ecf9d9e1fe2769c6b70b113b462c182e29d9f1f5c35985849d9b06e435e4ecb8d4e1aa44294ec983720b8a486c2a512193b1e2b48b8682af03dc079815703253b166cb81bb03663b0e0378ec1889e111c53f4ebf8a5e17fa0acc15903253af62db859496ef06ec5bb4ebb8e9e1d340184eb9805a00ac3b54eb78dc6130a75ac399073600c2759cd5d1d63200c1c5838d0a1600c2757c1130bfd3ab603685889d5715842604ea98866123a753c5610d453a963b787c69d470dec12e83a69d3b09741bd4e9782aa1a6a749c1d10d9d3a2635e8e7b8fa60b7a72ac595129a24742ff4e4d82b2063a725c13d0b2938363a7874d05de377e09e803094fb06cc53e4dd38e7a1fea6e6c6a905961f5a05dc15b017536f628e8d5182a6299a67fc2fb04fa0bf25c7c57308ee16a24f0c06113ab0b34170492d8d8e1b2428646af88c6398a24dce551a361e6c6fc8b8f093628ec33a8d510d5e33fc4ea892c89370d8c3fb839f108e28ec1e183c50f36126c6e6892d864e1ff464982c905c21fec6a886751b7a24b42e185cb13ce27446e986af1c9524b66de87fd0ff613f41938c9305920b846a88675125e24b42db89e11ba6392c4984dbd8baa171c497449b8ff61c746a886750936158436c87c50ede1abc4044b8f9a3637e41b18e550fee0e7c42383c1075236f46ef8b8d171e26626efcdbd1a3637e41b18e550fee0e7c42383c1075226445c7ce0d1bbe2e3a706ce891b7b346c6fc83631caa1fdc1cf884707820ea473d8dbd1332377c49f4dbd9caa38341938e7b1a3637e41b18e550fee0e7c42383c1075236f40108e4d1d253a560c680f69d270e7c4c4892f067e063420f80f704c604f41d24dbd86c61fdc6de839e9cf728ec1b18e550fee0e7c24d80c3003a346c6fc87fb0e3a39ea747c6fd06dd38361e183c51b9b344c6e64dbd9bf2346c42385610ff6)))) (q (q (ReplayFast.packedGroup 6 0x28128d3c9f312f62d1449e51a59bf226b28d1c9a50ad2268a8d0c6bb0ff245468a889eca33f04742ff519d8816200a8cdc6650bf946663149192a2d745ac2fc5197945628f48cad1610d7e31fc4bc81b912b5464e406918a881f103c20687caa3231c9c766518fa31646368b8880ca31732045295189835e461e8b086bf145546164178698a3070e848bf5181a2ee28f28bfc3750bfd45f635f8a34a2f70b048bcc84d0f9545de50f91759b9227ba8b3c6df22cd45ce51c8659147d454e8a989fea2e3287c31a8a00a2df29345028635144545b651c8a3f143e28045b98a36a2d718a48b4c3a919ed459e3ee81f30359459651c8a2b22c72d6451b5161979e28aa8afc6bb145545768ae8a0aa29345245258a53141229145b98a26a29345248ae8aeb143d45765148f3713f1456e50386351449456632c8c80a2af200c1c1884ea2ab185c50f51538c6a28728a8c6171439453e35286bea29b27b44f88b5913e5452e4ff8a0516b2280a8a4c9fd13ce28147e18a02a28f0dd475f51458c2e27028a1ca4b148a2d64519514192f625e45ac8974a27f12ac283846aa27b198c020513b8062137c647513985220fda89bc15b00b6030289aca3d0c1a2842899c02d005e0e92898c3bd077e299a6ecc8471bb144be159912d87b2107a895cebf179217fa662ccc50b3144a6401874b02ea04dc09e91279d7e17fc5e48598a24b1f2c3e2828304b21b6c1605123991e30ec7395121970616142b589faa23f115c25e911d8a0210e23cac03b007a1e5258dc5611635446e36d909aa2330b5c3eb4b118f462c4424b51178b7a3eea88ac0871e2533ce07d8cf29a5b0cb46965113874212f2888c829120d443e08c8040a21b0cfc183510b803e0862884c8c30551441e0bc8a6f055144160d98852a20707ac18351018d0e164287fc2b3043143f62738712a1f705e451450f9850e1f2a554c53702ca2aa287bc2b9048d381e1ed8e06a1eb1f343e28265058143ce454886ea1e3139c84550ef8276063a868c78b21a13ca624c8f29093943b6110821f04c20b0a875c03108d21642874c33100260342873c5cb0b2943960e582eea1c7121c2da50e1804203cc07686950bb542163299084a1bf0ad43e44ef78efa3bda2c0cee50b0116a62b485a89a2f15ac68b50dd8bf617e408984df006136561ff84010ff61ff412a8f93025e365286dd0db12560c5c49350db865e0c744c250d992760cbc4e34e4d8d46393434c43ed83060fb40578166a1af071436850d59c5a0da2483c90710053fce1648e190ff938467f98e1121a71ddc6fe4e119cfe38427f9cac71cfe203456e864514ce3fcc3fe50d18f120102867c01d097538f61d58e3ca19b08f402050cb87620da2864c1e90de5431e32e8040a18b1df454450c38f7e1a72860c38106fe00c285fc38d217b0e2c01850bb90060e340ba50b9807a31da85bc8291f3d42d641d8f9ea167254419689bca163202c56e8b34a15f25dc4f78959127240744ed4ed586260b440ee8ed4a15b14dc02050ab8f0e010261ec7130e320a3c61e50a980f6408a853c7450e2d429617790a38386003a850c26703b1427e03082e0a13b142c2cc509b83a23a4c368850b1f55426652683b7139138f618b8e3ca12f185c59e5095875638f2849ca770e29424601887af89b617e23d6c7ad0f5d423e29885f8a11b16542cc85c708d9422e38c8713051e090a40fc81f0e25422614682429f3b3e7440150879072337a7acc35310863d62271c00d09c60912842c4df210700c4840c10d0bf541fe0e28c94a09b056c82647bd8d3a1ef434d507d8272063a83dc16517b541e62268496a0ef018c6dd507584721c5281fc6e7207d41ce18e8964a0e3059482e48fb854623ea1f5c3ed07d541be15183fe91f721ac4378877115223ec76f4e3d859e1ff43fd8e7f19660dac1b484fd02561c844358271033e38f22eec01b0bb941b637387cea0d70f845e840b7816e003a834c35710f1419e2928e20a0cb02a4007506384b20b02830c68d031630ec3e5505f8a662ba282ec64f0081416e40688090bde0a0428d8b34a0b315842e98698a0af1b8c2e984b8a0ab0c2c5b25053935606e44a4505186160c7c4a3504f93621cc44d5504d80b60472825c3150756387a7a0c9ef12ee287c4e28f411271308e61189eb0c1a2832824c5250a02159a823c3a10bf141162479043897e13042838470a083006c111503f8036088281ec2930081346e61187f899b71f4466d449b85b2126a002c1f700092dde4028d1a802f0b6400b47938e562dda3c8c791007e1e4a24dc1f70935001640280049a370b6468d4017900a005a7dac2c9167134ae3528fb4999f0c7c695442f885e333a646c53719193b7619e8edca0771f6451f41a584a206926d6c28b1b593dc60d48f708177016c05d4527897e149c261503983aa1b4a81bc4670b3140d61e08cb2a06700240e58be8973b0c2c5ce4b5182e22d42818c06105c5022e004808aa05f1714261502d80da0c3c170502b810e40a61a582eea04f0edc7c550259086343a0ebc1a903ad408e2e78594a043021c2cc501f84821c525b7c3ab16dd40761a585cf010e21e2154c401080a09cc1544c27984e161280dc2c705f9406635481990d793ea67d48780a02f150c3bb87a2a02b0b1c62550138016022a808c2550809403e27e84f70d05) (q (ReplayFast.packedGroup 6 0x288292dce7508da1bc42838a731dd617e4020878b056a496640a87caa4af0eac4e1525594721dc451b52538c9e14e2928c6d70dc611b28d3d1a71409493e5ac89f0a49b1b6c373846c9b0336044ff524b817616d2924d01512813136332878d1899491e38a871909ca1e5a922c58d00da24e2921cfb3001d49064ca8721132d482e9058a0aa47f20e43b0523d8ffa28f291dc2c91c7148e64fb8b8314110fe601e83f8a46f0ce41775235934a026c4945233835a003a917c9a313f22ddc4b652278a720102910c82d0ec1486e19d82eea1f337e451f89a515d626a2856c16102ba2f7602e800e97b70a5487c43f9807e0fe2554d1c50ff22d5a180cbdd060248bc55491c717b6118483d921b24612f6e1808aa9238e48bc5ee8bdb02ca467485691bf88b6003a856cbdb02ca48bc18091c7242242b2554d1bf20f648bc5ed9221233a0c045ee92271cea2aa491952319532003a8dfd22f06022f741d091bf1f8217e491890ada15a48ce38b83790bfd48c614a8a65001d48be18091c717ba2f6c0b28c8d008148b60b2804097b70c048e38bdb2457316c0204c81a422320423552299faa003a913c459001d489653a80409ce739cc38952238bf217ec73a91d9236d48868e38300a43f26dc5d88980990300bc845430199020c0290ed1df2255486e007919d808214bc7e0515da2ba294a67bca99082617e2180ccf7233a0c028d9ca43149e309452443f180f61652180c3f119ee0c048d98469156e0ea490cca3f12ee28dc51e9217935a0b2490acb5f0ff5484e8bf8a3ea41346a42b49208a35f287c51e916b8ffa185c4f88c2513e50c068d991db06020fe401f8bc922d545268f48a52a0e3294c52389f9149a3f0c51443d981b60862180d1b319ee476c1f886c9075210ec1ec87e3060245248d786d920e146be90885ff01f247641778629101a26dc8da8980a29317e490886d9235d41c61d490712291470e4d98a512386257a8d7c3a908762f242929211096246ba6e1cdc313014846281843508d5483e4bb91b5135947a65238c25149946ce67b83f107520f748f48469225603e455b91b317a72f4c4bb51e987ba0ea421d87df1042205c2fc85fb1792140c21a852501f211ac2588699147a2adc50f8a011e6e268c4b68bd306d545a64d991b512f933de8f4862919ee45a2906c9b514a62ddc4bf520b934a2ddc4b752098e42280a903c9f9240b372451451e9a3b633dc8f483f4a407291c3908a4c99ef208467b5201a34626945c38928a3b700f45e491bea33328fc4e28977236a36544da517f92ee2ddc4d64cf78fc217ec2fc815d1792327601f83ee87e30fc4640cbdd2256046c209917e904721343e586ea882710d400743f199ee41ec209912b100647642058595096239d42fc881b0d0e0fd48ed83f0882733dc83d88231902327420983f9233247a2209c41323fb18a48b9518fa0a6259a209d1fd0fba460c83d918f1792149420951fd87521f8c8f8d18d147d463e8f885fc993b32044118cf720f6463c42391fd07f20a5414391e90f9647bc256850708da16548ec8c9ca3ff26741888980a3fb463c640907b07b2417467b8c81231e1f741ec8847104641ec1d4843b1f361bc415f918b10161dbc3e591d58ab201028c7cc81104633dc83d843b231e0fe401f829505220a1c8f491e30ce2103c3e5884323fa12c42de801f23aa1bc28fed07b23e547ee02b800ea31f208c8c751f98cbe01028f6ce750bf1463e1d4843b0fc6463a640c82320f60ea41fa91e90c5247b421d8c81228547de2ca91f58102003a8edc03f23b502e605c800ea3db33dc83d882307ea0a5414391e9007e47b48f791f3a25647c68ec8594a3df1a1434387caa3db478c33887cb109a16ec8f5d1d9225547a601f91e7979217e28c1c4b10dd51fc68f187cb0fe22132411d12b02ba460c3328823103619448f1804108760a1c3e58c71947a28ac63891610d7547964d789ab16b226c28f1c4ad0a0e158a8c1ccf7225605748ec85f90a0610d48c151e18bfe477e08d800e94bb29744cc830b1395297652b8a5ca3330ea421d9198a3bb04dc82651db8fc619c267bc3a10bf218a41d4882119ed476602c91bca34345845ab8c7123412d5e5198a4516ae292a8ebcc710ff547568c4821898cf11bc239800b18cd474e256850708e5474628387caa39f00b401783a2a28f127c219846e97bb451c83d8041238e2f728e6c6e30f96141c2364bdd97ba0dd48954c81901a32025eed14720f601041468ae917ba1b240d651c598e247145194bdda38e00ec5ee800d001244ac08e91bd005a460e8db846c97bb451c0068bdd23061b2455091cd008204640b285fd1792137c120846b0e2a1b643cb51cd8522472e11d81aca307460c5ee51c98c5233da8e2ca450e3e292a8cfca35148e2d645264bdda28e467c36491c51792471c020816517ba471e14a828d0e2947162fc816500822ba414681aca38700144be519f801a11c41d0802d233d470642387caa33f467c8dfc16502ba17f28cfc009233d46f609a811ca3771b6c8d250f78de6432419e81ad21ee08628dcc1c30359451e8a3803d00123dcc75f51b7896216528dac2c906d546ce1b589aca36306b43f081f2a35f4524209c69908261a6a8d6c959138a34444bb51ab81e603d409c808e98c3287c4e2897718c224e28d4c9f30ad2) (ReplayFast.packedGroup 6 0x17ec96f8813256f4a4c6cd92b6a5cf288c4d489c1212a263a972cd7b1b9227f2971c9f3131226ec84a89a2a5c327f430b89e6a5bf29d418088250f1e01025d2cba50bf14b7690892d9a58e0102946d28d235d4b5e5e4803f0056044412381ad08254a3e5e4929f0cca2092946c1b70db2484423585f90a0e1994020878b102a1f2c15b91ce9e833d0451e521fa1e606f2823c9c90756265a74bd2d9131139ce2c481310b091fc65ad8992836f1fc40db8e73007a20f45e484df1cea2b0c25884ad1006411c42786531d2e17ea823c7f11ce620f41d08e7509621654401803d1792137c3338813251939ce3f881b725ae4a3c8238e731006488c34386290c9e165402f9291027a137c73a80311d6a12d4131826704ba1bb4849876f207a08641848809243d39ce96b8471074200b401785ff1ce60472968ca0713ea4b444cc52db941627e44ce8ec7128548069008982a51f4b5c3f881b70dd64a3c231880324462b0c40a884ea5b30eac4dd51038672440a96bc7f124ce18a40db843b259e4b568cf92d3a4aa2022968cec7127d493e92789eca59f205440152cda2aa27ba95fc34505dd313608e90cd0a6e17f23f8cc4d0fe2194c8f685fb096212b474b47f1836e1fc46269047257e18a432786eb0962010496383a10082165495e92c8a5970c1c3f252c9a58e137c949871504664a52963c713051e1c6295fc5f924460e8294dc3110652249a831c9ab14e22642823c65123da17e42fd84b1095a0e8434d8155244531363f881b706024a6c8238c4d20c600f401d866302c61e5c95f92c704ba1c52963c03b04861c5295fc6291afa1c546d68a3d0fca3d7c51f89c51a5e413c3fd5063836e1fc437584b1208e313483192bf0ce21394962d2910b294afe0db87f10dd6411c62692bea58728fc960c9ad175a264a95fc4b120c6118c2ca865f0082377c31482330e2a4af63b792bb901228fa95cc233256a003a956c2e312ed31360db87f10dd612c4823849f095a313483184630cce165495692b7a56600c295ac1e703594ace93e8040a55f26449578974a563265c4bd92af86220b82956c07f255701043c7914da526003a831c471074200b40179062a08f06dc3f8914d0dd6411c23184b118ed4aa60e081aca54b26d46008a529ef73dec079835103254a1601d8797251531de2fc84e50b2a488c63b928ca4fb1e3c932c2330e29460e0209159822e003a8a6c7f10bf617e494d81b70dd612c4823846306021654911928d14aa01640aa8711001e07043f08813035a0834105841f147628f43fd904f228626445178e3d1385450e3988a388fe306dc180929b0fe2460c9324aa9a4fa26ba3f8c7f1087611c423791d3074200b425885f90bfe20f48268aa90c9e193402087e51dba07ac4258e4d06860c1a554c629229a450c8b08aa90c2e456451147f196ae460c3f84b57a38a10ec1d085f922c219445548b570d764542932d28524c94a7e2988bc8a0bb194c82e441585de473c20b84150d454a6e0db86ec8fe3499489585950cce47620dbc1b70fe24934281883d18791fc60db86f109621fc47fe8b290f664a7c23185951d6a04f41ce825d212543e66fc90f91cb3267c1db89828fe31fc472c81b7253620f426f8e75249a12c495292a7956e4692952c1851f214a6e0db929b249a1b9c016802f0a06418c8f652a186de26da94cc5952522139494c9293a19a1c523f8ce59036e4a4c92686e7005a00bc281846f23da17fc948883d1906002461f87170486165401f82b523de1fc2945c10d022e4a2a949ce590de2127c2589293253620f41d0859525424a8e33187e4a54317ec09a904d0b6a1f9294fc3a10e254a4e72c81b70de212c494784630b2a1f8c94d92930ede1ecc94f865325394a7e93a929da53e4a744d6529f939e26f45b889c0a53b2ed451f5293a51a194c94991a4a53706dc37884b1251e165494884e508c642ac38a90cd25334a5494bc23300814a569448030a5270224040928ba51600c2948c5f9250617fa947c471074200b401785f920c717fc6418e738012422a72cc1b70f060c0453a8e73095a418c41888250f96199c72c50639ce61b9c25684b1036e1e0c389871509be0e842ca928d102a1f2c1419062a51b17ec52a8059251735f4007528980fe003a739c1b70f0639ca943ca3f250326b48b88d8aa4e7280c510926915d52ebe72c8bae836f49cc71781b6a4c70f044c451f38372251a0dbd27324ce4a04258928508e200bc1d085ff005a320c004824923e61b9c18081b703e21f940af865f0082200c3d99262836f4a140db8a3ea50b44ac2ca928382be47620dbc629087611c41d084ef0bfe057c3f186710a1e2034594926924de453c4f78959135a287c4e281b71f0e3402940d27324ce47cc1808e7508da11bc2ff802d1652320c8268bed00b2165493f85ad0fc949fe3788339246e0824183527d8782265263fcc7f147949ee52b8a5d12c949e651e8c7f146d49de4da83c1133549d625884ad0d3149ce21d9271947a49ae9358a36a4df26ac1d889c2a4db25644d6849b12ed49ae63f8a2aa4d326bc1d889c6a4b7321c4d651f396ea496c25884ad230a1f7c8f95261856e1f2a8c2c651230947ce933866723e628f421d9260a4cf411c932c5f9244600f45e452638f820a5a930d25d18fe497e4f689ff22a22e0a92ec9f11b92))) (q (ReplayFast.packedGroup 6 0x20f4866510b810a439a79ac4e51e693cce2728f32a13f0ec4729c9a90c6a26926dec9c518db0ec44d6449fa50a4762244c263074901a66de8c6d01ba06dc364849f0de6313423484891ca628ec3148ab70bca47742ca80690e2a089412e8031024a4b048ff8bd3136e29345298981133a4a8496b804705c101a63148bd30dea17943b78c750a6e442c2de8797207a007c13682b304320c24404915d136e29345298a29130226744a18e8500d22aec84f888b15b64b5a8eecbd300be04f41d2825d0e2a1dbc8ae880923fd45764048f9985c22602729cab703ee0fec2fc85fb09ca03e4942813700820e94136824b04ba1c543b78bd322ba1ff47298809149a28a44f28f991c8945764da8a5324ee0daa729c7fb0ffa13f4729880b02a6457430e8639151145764d48c03131d394e5268a291f3219dc3d344899e5a122472987e49e8b324c7054e538c9a16dc8ee4c4da42211ac64087130e324b1c0168009189a00f43cb449f9b7a037463681b70962127c96f87e50c9a47726ded1cf18da03740db86c90d6210ec72986f308d63d140fb839f239e1bd43f2910b22ba02041778595061216b42fd922b026e09b41d1824b04ba1c543b78dbd136630045284dbda54a4b9c3fd87fd09fa18744398a871186243c39f8dbd17fe26dc4e78e3d133936f633b87a7054e3e5c6de8153092e299c77089e4a2bb3dcc75f915c9e8b0e7c8e78f2d257245743f280811d79394e8e780dd109631b40db86c9087612c424f84670dc228f47298ca52216477451d865f0c520e7c8ae85b100824b1c2fb805d027a01e41d1920504ba3d12902cc9f25c6202490251dd8bf647742da510b807a4a1433185fa9ca7037493a864d0fc931b663680dd036e1b241808e5325be1bcc19e92ab22664bb43f1910b09ca1c4c63a85f8a5db00f401d92850f2e17ec38a816304ba36b418352df88ce1b842328ab7245e37e49068dc91351394e63680dd036e1b2472986f3255644cc79692b92217457419e804103d63b7415980ab22154ae67968653250a17ea955cab7246e140c9484e5381ba31b40db84670dc2119455b922f0fc61b842328ab70876482c79685690b12017c7294f2d89ca193c2fc4e538ad212c42568f2d08ca2adc37086c922ba00240208f0d258e4aac08885fb00ba18a472952ab86020e9412e87150ede4aac2fb904d24ea105c18352ab8bf6017431480931012169c505515d9fa243340074fd18e2a40f49194f2d8ca63cb2636c39f239e03740db86c918da457423586f3246e4a4409e808109ca0e8c12e92b91fa1457621d84670fc63296652915ca51b463419683b1129132968c68ca5076226d44d48dc9134532964dd89cd13823cdc4de4c6d873e473c06e884b036e1b24636846b0de648dc2c79291027a021c27285651c9931b61cf86c9060212c425692750d46194c327813b0746393412e921b06761c5406b903d060d03760db80dd2442200c9558c6d0fc24bac3ef88150bf2140c5e48eb50a1e2f4c7b9804301f24b7c5e98993135a1f5c65286ab25194bae2fd85ff0cca2f22955c0dd1006205495552e586d2052c08252ab81ba200c2fd85f9026e140c018825d1026424a8f3ca01212b2e1c49c4fd39c7224e2775c9a91382263c1d582cf06cd38163d382550f4533be4f589fd12e62d1449a4ca3938a3f4c4ac420d86de0dac13c822e81bb0c0406e8667036e234c63686f5007600f436486b11dd617ec281810d02aa045c9458031001e1c4412587e1102606b48d8820d04161b8420f846b0aca0e7c34f82ef010e28ec51e90db25ce26b45fc87fb0ffa13f401489110e7e264c84a89c498db199c01e91e691a7199c01e8eeb0bf6140c5e48783251503760db830119de11a406e86510bf6234c53a92ab174b0104088927d0061234e32885f911a603e494787e1106628f44c987fb174a1c844d782cf19492e964d882cf208e0daa469c651105e4a3c1ecc783104903760db8cef08ce11a43648301194629d470287df174a1bcc1ec88d300821e3c93e92c905661c54018859518da044406e48d3994629d47b985fb103a45321ecca7510a24aac020878f24fa4b2438a88251b5a165446985f701bb178406e83d900b94b5e73f87fb0ffa0dbc1b484fd077e37864308de09c0b33bc6518a7523c606dc364878325261c5470285fb102a1f2c89282bd056e090a702c7832526366c9598c96994706dc677846708d215f4364912b23b2165465187e10fbe1bcc2f080c320522f4c51d8977147a264c18881370062047412580430ff61ff417084fd02623812651c1b719de44ac3648301194619948f18815103a1f2c09b8c9705620102747c35b01d9328e36d912b01f21b242fc8bc9251e1f843ef803f0a1e20c40f992d7023a010c74789b5139a266c1678ca29d1f1fec74787d525bf28042b98993194a26b4946c36b06de0ef41df822b14d13a3e4c989ad059e329474787d699df4a3432881b708761f7c2fc85fb0a0648448ec84b1096a12b437086d924ea1a6c4198133031e00c408e904d018603cc125804306121f8496f8a3d06b60b643fd92e30ffa187c31092090b1233bc03852dd943e3cdc4f7528d836e1f7c9468a7525ba11945d292df0c5220742fb9293001e010493e8031027a017404992e525d327dc6bd8a08a5cb18a404992e513dd4b7e53a92dd08ca) (q (ReplayFast.packedGroup 6 0x1f2c917800ea5ef3f0492152f580d231dc6b68fc10d920df49718c730bf2193c329800f25e7010411d81ad03da1f92971c8d30db211ac28386c900d23f042fc881d0cca205400787cb224a0104917c285035941c63c1913a9adb01a41c48c771f8235b4235837d0a0e4b8c9799243245e41c2979c84b0d3218a43278a3f25a64bc638992c70f2d4b8e0348c771f820e2421d87df25c6490c8f4d25d23d228f2971cc77254f19442fc4d6d88ca3ec263bc5031f6101a69538068893f36e450040bda15602f2034c06925c6127c6b68c768cdb00fc3364d6d8dc635b2977ca2b25db2d2451b4c7780d24b8c24f8c771adb39d43f692c498ef01a43748d6d25da469425892e30b2a4a14971846300d212c42ca808900620204976849f1ada31dc3ed800f18ea35f2976c06925c617242ca849f25da1b8c97752ed80d24b8c2e48595093e4bb4977ce7525214bb66b680690dd2484c9718463156e01a497185c90b2a02247dd84ad25cf1fa472652e380d2127c23786e31ada0e845cb92dfa38a4b763fd8a3c893f127c953c069252f1fa44015285a52244ac5e491bb807a476224fc0691ada1b5c36f849f2425378e5bb8976893f378c2348ab71bc601a436b8d6d093e2e5c41e91ba972f4b1c79a8b96893f01a46b686d70dba378c234849f179200f48ddd12b23b21fb42ca449f89ca15943f687db0fd216547dd8089093e0e8c72685fb04ba31d438a4de380d21b246b691bb1bc5485e6de8a3ea3d70f044c951bb8dbe1b5c8e792130dba4844364834925220bba8d6ca2b12b2271448b8976a19726b4862c9c50756264a6b6c7d900d132069708a08989b06dc4f745459496185c51141b7a2aa28f206eca01170627ba034c0dd189a06dc0348803190215142348eb5158646ec42745458a8a484494b8b29147e4a042fc86290fc64b02640c0dd189a01a4401883b107e4a8a639c64d0bf131360db80dd00d2151463986db189a11a451f89ad15863ad44bb89c51b7a0b248658bbb844a2eec38a4c7390061514379883b18e6140c75a91a48a8b1b8423286d91d6a2b0c51f920d1b7a46b220acb7701b72ed44b4406981ba06dc0348c8101b61b6436d8415254e28ec21d921723d628fc8d29117193e26b451e8a371326276c4ac8a1f12720f041678bf91c5635b453883c915ba15148625217947e4a1451d8a3f25ba4b5c4d68a3d146e264c4bb83c1242d4b7651f8c9f257726b450089931272026c68652a7882a06dc06d86d901ba4aec953921116ce4b02953d211254e19342fe80f9147e26b46018992a57710ec96480dd036e036c36c8a3f08d6141c64092dd108e315c314864f25754b768e7846a882b1f8c20a52a7a40e294a20ac0dd036e036c36d8069082a11a496e92a7250d4b7636d85e508d24b7490cd219147d49b63e1841ea43349b490c52dd8cea15f455b8a3f14764b5c51b8959138a36f449c832d147a1fec3fe84011f9a1cb40b98e0aa5af172c7dd441588761054964ca3d25ba280292eca451406288479b89f0a33349745224415836e036c36c846b0a0e484406e86db19021b2418084152332211c62b86290c9e28fc95dc041056e4aae8e092a58ede20228ccca3f242228ec65d92990bfa03e48cc4415882a47642fe864f147e4a6419b8041056e470481e8c9523f60c1a94cc629240b36f44064415a436177c20a40db80d2037406d9204a3d747ac75e51e9a2d6309451150f7984a265a72cc7210f4930066008e591015321627a8d6c8e23321438889ae994b41342fd484994e2264a06dc7e301ba320403481b70d9232948f4929908d24a8c19e8ab7255647ac2ca92a51092178406c80ab01b644bc87b800ea54b179451d8a3d0ff64a9439c872f14814aae0db830101ba01a46408ca523d24a6423492a3156e28fc92a85e51ebe44ac864800f23b204442ca8031049628ec4049171254b15f433a85cb147a25dc3fe87fb09fa26b47a28329127a1c8449d52a3947e4a8692a929d9b7a202a94cd211252f28fc917d25515c617e2906c9b116ee25ea905c9af16ee25e28f4c6f3194b037403481b7087612c425684670dc211946528ab7245e48349058b830c2e47a492a88090c524a5c6fc89a8a52f12b425892752293107434d4ca59096329434c862925a64522942d1712581496e92d8da99b5226da93bcd6d127148ce4da89a90c2e268a8cccdbd233132060348c80a40b28fc8eed255132629c44d650ab82c642aa8aec3b7133d456e8ad8a50a157056c2fe4dab9b5627e2640c03d179220f2388cb79136101a606e81b70d9201a464084691e6a1c448ae90ab0e2a4a4c94285fb252e3cd433890ab0e2a16b494c515d8e2206dc6408f3501ba01a4364927723c64812388d15d036e320423480dd00d21b6c364871125164a8c2fd4711807607cc41e876f0e22477408b9232a2bb06dc6408f3501ba01a4364915d24ee42ac020871525264b2400792850bf601742d88670a40b42ac4269204a52f09741219295056e47bc2ca52779e6a42ac93b52859b364a5c64b52779e6a4a4c38a8041001e4b2414182330b2a47bc64b91ff822217ea8aec1b719023cd423480dd00d21b6c3f1915d23c64a9c8ae884d23fe48168928714a3ff1dbc94e51dd8bf618a495d515d8ca617ec94581550f6643363da869e990306dc03486d92422320438987190f0a) (ReplayFast.packedGroup 6 0x459c63841f983824a5c0e087d9017a47f405e81c10dae45e205ec06903f201a4180924d017a0e341c5921d006102f61808069249a47848d3830100d202f428185f7074239d486084b108d547e609e8ea2a34f0c0403481c1017a1b748d392110a0617dc86087ed08d7392c75141c1838201a418091f908d549367d985f70415487628191e0a3f3469c2818fd1a34e17dc105837b047208fc018813d001e3f448ce51a78bfe0ddc38c4fd182c60172256c66702363c148ce446b838201a40fcc5f90bf64374272823902322a641338fd0838311ac3cd81c1243a07e403480bd060210ec25686291ac217fc41e91a723f207dc92684ef16523ac41bb90b50f661f0492780410a1e498651f8a3b22c2203451586bf0d76095c4048977050222f650f89c506460eec43b8a89117a05dc154524f83ce0a5a8fcc1f9017a10ec8b08a2b12ee1afc0dc8958a34f07e48bcd2ef147944fe5158cef8e4e28da256c46b00d207e405e843b23da4a9c373838b232d11ae180806903f248740e0846b1ac220f42ff82350f221bb41bb91570c9e193402087e503ce44fc97a4235887631c20e0d21d03f201a418092eb0232070411a86e71cea29cc020878b0476079c15a8296846b0704034921d03f202f437884ad046a2dd49758113152a1e2c25a83a70fe70ac492c44b58f1620c4930423580d24a9c1338234838301a497581130232487400481f9017a10ec37686eb096212d43ef846b0c5219440e0838b070600c40c98463011e1f8489b914101de4b448d3924f15f624ec5ac893683834bac08c846b0cca01040f3811316ae118c01881c1239911ae21d92a7071631c20fcc069017a10ec364921d001233bc36d86d9004208d40fc8b29216a0e2c1c68c97254e0564908808f0bfe20f41bb81ad0fe600fc32f81f30bb60c0c18291ab08d51fce31492f50ce20d6c3f980f7228e27564ea8a5083f31b2490e8cef0db608d436c8069017a07e46b085ff107a47e4131837f24fe1f9497a85290a6e193c8bc527f98e6197c8f1884d25f547e60898d610876325c8b587e3257e4bd28b5c7e518e646024eac981133a27e44a188d3858e38e20fcc79b032e10ec2fc92a717924a7c12591cd007e143c29281f304c60dfc3f187cb109a19d451d8cbb147e07e44048977101a0a0451b880d147a28044ed89c50ffa1fec73483bb0e5a21ec544885b026227520fcca3f146e32ec4ac8977140228f44ed89c50c921ff43fd8d9507721cb443b8a8911da30dc09781f91e5108d603488d3046a1994328881523c64bea11ac5f9254e2f2411a803f236133be034921d0d9233bc8b5915707164a9c327864d0ca64bca8b5c6c9087645ac370927f254e35842ff883d022600c423491f91ada4b2632f92bf8c9e4b228fcd0c903ce47e43f252a78bf217ec2818113006149fe8e690c906fe48ba929c995076e271a8b5c6f308ce11948fe86f30bf6044c018837f109649d48c04cef80d2487436480bd08764bac3f087df0232044c92985f90cca194440a8d6d0082200c0f386f3096212d42338465182e28f4018837f03260d6c07b916b19dd494e97581130fc2065c36486b10a062f24018803f0a1e092c11a91cd2362076c0fb838b06fe264c8d9927b12ee406c1638f6d05f206fc0a788a510ee0ecc4e2521da43a01a28e6c2350359451e64d880ca27f083c14b5099a132265a851c84718ad15162a289f2993727141db8992904705e449c446b947625dc4f7821595f624e2105c24106f502f605e87ed08d6165404080bd0fb6003c05e806908d611bc1058be923da18a473a87d91f6645cc236802f107a19c401f85370dca1fa48e6837d0581082e23580bd0b92165404492d700d211bc5f4846d0a0e0df497340bd80d20e24235843b041612c42c7846f1cea11b48f68fc10a0e02f4378924321461bc431482ef257e40a410a85e10cc2208c952918a817b0c042358069041612c42c7846f0b6e4b5c73a8fc1017a49fc95387e4841711ac2ca8081001e01a4235843b06020e247dd85950102494c2378fb10a0617e43148463003e1bc441e8507227e451c7d98a730cbe14dc8c580bd147a1bc41be82eb1046082c18387fb14561c9c64d8b05138d494e23580690b2a11bc0408fbb227e2fa473a86f1003e47b441e864f001e451e0e1804103ce0ad41758218a27f11bc3758be988c63ec2237c4691f6111ae0348c7708d612c43f9846f0fda176a3f9c5ad0bf111be23584b108de1b240348c771f8244fc3f985d717d144fe0348c771f8211ac258846f0d9244fc8a3800f25f217e4327868725f5451e639848b1f821bcc921800f25f24a9c929446b80d231dc7e08389087611ac23791470dc6003c7d98c70a5fb47148af52798c2e27c28a3c46b00d20e2463b8fc10876451c0078fb3145631fc8cc525fa4f2497a97dc0411ada325414287caa5eb01040f68d6ca4bf497c5195147887601a463b838908d64be48a38c3d24e1451e0348c7725f211ac8a391d31f821bb4953800f1f66070c929c79124a64bd297cc1190ca617f297acd6d03ce0102235c06918ee3f0423586d706fa1f6492192e38fba48be51f91cba4aa45ee4c9880b076e27126b6d1cb008111ae364806918ee3f041c4843b1ada1b6436d846b005e141c1be92e325ea4bdc96485f90cbe45ec3cc8c95001d45ee426912522f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c709910d808243a608c85fa9daf1e1c76b4e1389ca1e143894ddb929a0dea54dca9b147d32161e8910c95372a6c36c86db00d2376c9288a3b233228f44ac89db1402493431488090ede20342be85e50cea193c32992d70b221664020893923de017c1988013056e43a470980d5013632128ccc6292302193c3298a3d13b628dc4f78a01008215a41368ad91fd220348cc8d7aa4a3376c54d86d90db628ec034862924a228f44ac89db146e25dc5008809101a0a0492b8a1f10da04fc1dd8671138a14a4297850d2181495e31488090ede2034193857d0bca19d432786530b22166402085cb23de017c49c82b721d2004c591809b1c263212928c809101a28dc51e89db13de2804140877b0ad235ec7f49199829e1ff431091979cf22a22789c5ad0b21376e03486db0db22a6c314864d0cbe198c51d8ddb147a25644ed8a37143e0104136880910da20340a785910b3216f402f90e91271376e404880d0502466451e89ef143e21b40db8dda953728fc92891970db21b6c0348a9b1e2649362c88599010e1782789ca3b147a256451b897722e2280450f8327101a20243be886d029e169c3ea8cc49537465c0348a9b153217ec2fc924d0b312a6e51d91970fc61b6c0348cb912ee264c16385fb24ae3c4c02f8a9b05c5495e0348e70a4a3465c03485fb153217e42c885990b962534926c6d303a6072c8c98a54990b004c1988a37138a05cc3fe924d1dee23e431184f919094936405880907720ff4323887b115e34a291cc9ef244f06dc3fe5197a32e4602270c4e1001d487600791a789c201025f9cbf32249465e36c9197234e428c8f1c55f2181469e54c806918e617ec08991a70fc61b4c8f18a3aa3d3362401851e3835e45f68be8976a32f01a48cb51e18396003a8e8cad91511465e54c86d30bf217ec08991972315469e369919783a6072c018919389b6003a8c5c267074d45f67b68992a2d7010408c8600a27b1e2c4124da9976a26b2643c9ad06d6321c6d44e8f80423a3a870c263052d430e245922699071e0c53241f983ce4aa20e0d23903f22cdc92e406980d210d40e085f898ff17246374c67a35a48ca624c65f22792b364c786171311085693c8a20838301a421a80bd03821f6410a91fc88e71c8451b421580d210d410a800b0bfe04dc641421583820854180c835100508560e086d70dc62b34239802f00d210d441e87d9060231243ed86e50ce200fc3f482149893070436b8069086a02f4372843b06fa465a566c069086a11740e087dd0fb202f421d90c1147e1b5c3148a2b18fe11aa180c1c11082200c03481c1060210d432986e30dae2b3463385fe959b1724962430180d2194c3278041038210d42ff811306021f6436b864d0dca1b8c314800d0876312434690e108e600bc861818f074e0d3c48f805f13de2b3450050c390820adc86150e19082117401882b121874af43e54c49886a17fc08986530c9e010442086d71892474c3f686a298932104372800d0b9211743ee86a3006207c43e187b5189107060348435038217e2637d0c30d352d5e6128a3c8fe7495c4d541c180d2070400584350bfe20f47b942afa40a28fa0e0c069086a17fc08981c1055e1fcc85b86eb08ae42f23f9c069086a17fc08981c1055e1fcc22b8b570dd52eae22e90bc96af1e6c03484350bfe044c0e082af071202f441e842108761fcc277845708ba1bc40fb838316ae42d43388a3b0fc64584314927b228e291c4fc8a351302273c514917d133a3e1c3c981b3058e21bc63782e096af18a4287864f24c11fce03484350bfe044c85e81c0855f117c85e41c180d210d405e85ff022620f40e086650cc2194402091e30fe60abc5d58b56855f01a421a85ff022602f40e086610ca220f4332804123c60aba80dc09b20350abe3f9843b24be1fcc3c5845908ba1bc401882af24b11fce21d846108be00c48f4878b0fe5296e406846b16f242620fcc9f30a8a2e0c50241c1838201a421a80bd0c5210ec96a8069086a02f40e087910bfe044c41e83010876116c230845f0de64b240188041055e08c414b81eb22d507060348435017a20f42ff81c103f10c0e4e18b0513210706089830108760ddc93887c10f660034005843b08b6118436d845f25923ec48608041011e213414b864d03e20c0c4bb830521c207024eaca5b062e0c6c4a5421580820b048b341f980d210d42ff883d017a07e4089821513aa115c7d849d58c5210ec37891d100820ad47d8918b0a0e464a10ac069086a17fc41e80bd03f210ec4ea821500d210d42ff883d017a07e4089862908761bc48c591d10082478c8d351d188764b248b3845d057600c28d3c2b523274a943e551678a5214dc3e5421580d210d42ff883d017a07e4314843b0c9e010410a89d58dce465a10ac069086a02f42ff8113060210ec37882b5042a462c8b389d52556141c8605167856a07ac952829693ab462c64d919288d7271c5828994842b08c414791d1006107e6089862900160c0421d845b08c21b6c22f802100624b24020823105623ec41bf808f03f2478c33881590f961f8c2d685b101de1dbc40489d483f319343f28a3f004218a4404876f12ee1f2c14b91ef0d1a0c0c18280f5038327bc10a8a3a817b20f479a92d880d30704034843b017a07e42fc85fb19ee4a9c2818bc906ee0e2c1339251007e) (q (ReplayFast.packedGroup 6 0x1c744ed8a3916da287a690ca41144234843d14ca58d8a0e5c65282090da532966528f5e81b7036c4b34ef5953629849504e0d94c22a6c02d92a10ec220fc8d24e03936229c44cb4d8b94c22a6c8ee4c878ca617ea54dc05b153605d40898a610e96380c9694a79a40a2ed450f86351379298602d87551536386c5948a61240a1f8c8b84a61935a264c4e282cf1a5e18a42fd80f9190d016e02d8a3e841f188430f886a82b719342df85b480b7016c51d407d8b9e298202dc05b00fa074436290f7147901f60ad805b1c1a4af403e820f0de511ce055800e841f12442398a3d0d8a083c3b78f210e26137c53c8ab71b1529e63b78629252e1b4c38981d303963bd2107c6c510162ed440483a907860f14314820f14f21c7494b86d303a6072c8458ef589be1b1e01891ff001d083e31486c513920cdc3639297041e1b4c18381cb1f9e003a239d0d1147a4b4c1e283c324aa124451c847314f31fe43d18fdb09ea19dc53c8ef49c1b016c95e807d0d8a47ac370921d13591b1e3638e0ca43b477451e8849258214844038993059e38ac90e871d1d761fe40928eef14721de44ac89ef0636187c1e48a88a43b0b3c5dd5219a4aa21228f5c05b00fa1b143798a3d03a243de79086d297472adc4e2405ba57a01f402d86e122fd083e786921903da491a02dd2bd00b626b41078ba31479083e10782c912ed2e8e36292bd00fa016c37990f7135a1f8c1d48ba31b1625dc19e82c90ff63fec38e8329252e1b4c0d781c504120b94007830700be02ac0498599126235ec4974ba38c523f543fd871d0da617e42fd81c5039e137c5d1800e9ff71fec7fd8abaa1ef016c95e815b17a647ac1074ba3822200c2107ca3d0ff61c745dd415ba57a26b202dd2bd00fa1e448bf8ba3135a495440583a9076225dc51e92d3138a0b243fd86290e3a1b142fc85fb01f20dbc11286d3038a08241078f5f052e056c02d921c9a9f39c42fd4ba3935a495451e8a7121ee26522a8c96d0622262203eca3f14761b146a785510e861b4c0e992bd0396422c26f80311dde139c36c86db17461f8c500800f13de044403e805d012602ac6dc8d7b0bbe287c314813b18dd2e8e3f2908b09ce137c01889ad1746251c00782cf0782044403e805d012602b464f82fa9747422c26f8ba306360cb455b89849747422c26f803109ce26b44c9800f1a1a044403e8ba29ddf02242cc4d4f9a9e28ea5ddcbbb06d1353e95e86db0bca26b46fc8675147a25644bb87fd0ff6126c1938d4f09fa202c4068add19263bba90cc1ab1e1948561648368986b0c9c19889248aa328fc51e9219257a485436d89590db226b43cd86b113b628dc3f18a01186a1dec3be87fd0ff613f439786fb0aa220341b6864902562a222a8c77b078a201c7148d011dee39a446b86210c3a23b44f78455143e154496b9276986b28043cd86b1101620245b883c3078a45c4323886311b623d43fe87fb09fa1cbc54485510c4230d44f7801325ae24e290ac9ad146e264c16783c124291b163628068a4334af436d9218a57b2a6c955cf21147949668688a3ea33b1da48cdc5050bf1434692a880a9e67044c2fd4bf3990235ec4f747c38f86278a496c113074d1f0e4e8861713ad138654d80690da63ccc0e587c307ce0fa4270919d1531138627080408f8701a43698f330396074c54d8fb106fa24b43df850d0f8620542fd47c39f62135c0e5811b02320ddc3e1492d953624b41bd8bf30a0217fa496c11b02320ddc27087c38fc21b6c0f880410f16003c14b84db0f8624b2799c0690da61b6c54d890504ce3ccc418918b0226205c1bd4f3383aa241479983e707ae0dd455082c123361e2429287ca9e67069c1bd81130232462c53980410cca3cca539c78b056e0a5a270c4e114e53f463c487ca9e671e244124bbf823243444124a9b80d22a6c5df86d30712200c799929704ce0e3401884df25ed3cce36d87b3120a1c525dfca3f153601a43698fd124aa2efc0e281cf1006455c1c680311e66003c5718a989e6749c426d868b12592efe54d80690da60e247e892550f221bcc4828f330392069c4019157107e0e3416280310ab6143426b8bbf24593f4651f86db00d22a6c3698389120a3f440e481a710061efc3d987c1071a00c428684d7245a0ea41ba8af70bf548b61bd8297221d3f4636d8a9b00d23cce369838924a12a6e92c8a9b25563ccc7e891c724593f4679992f109ce137c7e852ab80d22a6c92c86d315324aac0e490dca55701a4007929789ce10e4389853525e149fe7d98241035a139438a82930f2d496651f8a9b24be496403486d303962a640e987aea4f7121421c52599536497c92c52718bf617e408984db0061496692c927124ba071493cca990f5f17ec08980310f5e003a938d25900d2073c3695261898a17e292cca9b24b2497e31492d2a4b32a6c92f806924b20464369890506f5497e92a8bbea4b349740348a9b0de6099c0ea8009120a0dec09b918b00623df40ea81a7120a1bcc3c8925900820a5c20d841924ae46ba7bec5991efa164292cc06924b129b6536800ea4bb01a43695149a2921a6292cc55309ae143292bc69f096e1a72928c26703a92a6e9288a9b1dae1b6c03492590da6072c0f7925702ca058c33182e92595496676b8e1318c61c642fb804102ca0dea92bced71c260102928ca9b2333) (ReplayFast.packedGroup 6 0x16c98093091e264932884c9131202016c02b80dd1f6228f4373930901ba19d42be81f70f361794404880d050216442db85cb218225dc5008939138a374c19487fd0ff613f47059109168e1f5456c530980d239d47578c3aa60f015c37389da85370cf415f86e701ba211c20f818b030a0634018829b003e099c2ac821903d60102489c6f51202016c02b86e70f36276c51589ef147a374c7f58809101a0a04982886b12261dfc28f851520f14c1622587d11fd144263fe83bb1c1600e40979108a6070b742c440dd8abe0372980c38521b9240602d8a2b147a240497652e783064762677ca3d22c227bc67792a990aa276a480c90118761eec3dc871d0c52016c02b86e7255217ec2fc8135259b39d42cc52a98c5241ec8ffca3d259a1fe283dc69f026617ea7e7d199001d240648080690c5241ec7e78a3ca0f717ec2fc84df14aa16627e7d07b12023f3c8bb50819ba621aa7e7d0f100d218a47e7803123fe18a400790812333384c8cc50f1801a43c293dc00f233301043c39292920318a483d890100d2015c2fd919924f601642cc527b8bf63f5415d802b005e01a408e928b02ba05543d9839f083e0d44932cf850b31466601791bd0ede2adc94e4901a0f618a44808a3d00ae3f548cc800f0bf6045c61f92652455466611b8d7d0ede1ff49198a71159a07a49544901a0f649ec31491990c523f541cf8847001e35f470987b5120149ee93d802f156d49ee3148fd52332003c6be92778ede4a728ccc5fb1e5a045c0208c3f24c943f600a849ca0f718a483d874921b943e609d869ea0f718a48cc4fcf8abe4b9a02bc05714753cfe65490fd001d2b2e08d8a9915960dec331823f0081362e6ca836187723cfa02bc05b00ae28aa064c4e724f5015e02d86f11b16032497f8fcf16521d147fe80691d6a164473185991076173c4a6813d06c23e142fd8ebf0062002402b86710cda0e2c83d81ef060e43e27e7d2ab1f9d46de7778089236d3f3e93b805b0de2362c06492ff00d22564980897703720c9c7e75301901a3ec455b8dbca5933bbc018527780b61bc46c580c925fe18a496491710b7249dc3a485fb14aa165293bc05b0de2362c06480690c524b2493b52ff8e8e137c97bc55d08c614328dec5fb1faa10542cc928b23794b262e385fb1f3631bc7968fd50f721ecc423813302aa01a40c792930b262ebe03d800e8193362c02d86f1019225645158baf0e8a01a497b92d5101a491c6fc8ce1a17e26b25d7cbaf0e8e137c2ae80690a192ebe51e89ef09221e6c97f89c5175e287c0db8bf916c620244068d850e761cf414092c8975f3c84423856119c2194c3278baf10114bfe1968d2f135a3ec43fd87fd12ee3e340dc85838b061afa97bc74525b3137c2ae850ca52f01b40be49038d0223b42a7429b987647a2064cd8b0f36032496a8959143e240c68486290dea0fec14d8da71b790a6e31d90b105360ffa7e6cfcd0d79240e196831b1652240a6d3c38b21b9032696c805b1b161bc44ac89ef147a0324913427d9b4e202c139827d03f903263148ce1138a0cb40644ce18ac2037442392f70f0a24063c3864b808208060c2869e81bb1d1c03492e6819319d44f786f509221e6c2f283fb1fd6374c064859d0fc6264c64d880b15ba08040198c330c961f4c06e8900840322043bf83c9122a1f4c06ece0d150d03266e989ef1fd6280432386490ad203745439297113e237c14d83b90806202c0be827f0402032c064858919c216a206ec9ef089e187c06e49039382261431a8902a5f718e431d8a6717f22a1a97bc561108e4bdc3a48d88a5ef00c40c59256a5e708e401852e78e8e4b427fccff90ff94b6602d8a2aa5ab20ec7fe52d189be1432150c2a107fd4b2e27d87f89f93186c7e452c980522a1c47a8a670a9e3cc434052bf8b8e16425cac43b172a01a26bcca871af2299a0ebc25b03ad3cfe7f58f3e9b17362c51b52978c92299c7f58a869c1b113c39d86ba9b17362c02d86f112b228ac7068b49147a491c4064e0d94562d2451e9297257a38348b852bd9076241a706d16114562ca44e2924713de397476a8e0ca52f241c3dc883b00d249de73191709c1b202c3be8add065a2d7479592770e56383490e8ee3151149de56e8c7b088e216c90e887a9c1b202c3be8add0bca1cac90e8e0ca48f2ca41c48dbc9b8314642124b1b908e063458d4d8b946e016c6c591610de225644bb8a2b1d9a06e4193871d0e561ca40348fcf13de2ca44bb8959064e28ac0dc91ad1b8226b27e7c59900be0b9a6e0c9c51f9e1dec6e0880d0776340c03782e69b831dec3be85e5100e48746818ee31b81487679884009f9f2714404880b02a60ee47e790b522e147ae0aa91918266063a7e7c6290bca16746e08639143e20ec7afc5610b7e1a626e0c881151237041658d749deb16642e7894c9b1728f402d8d8b146d38366e088809b1745844ac8977232228aa2c1c58305cd2a6e2a589da8ec30cb41978922882b02042cc405b947e28ec362805b0ec21d2c36981af153610540e881c5039e422c26f8ac312ee2714530cb4313591056362805b0ec21d2c3698a61153610541c98f63234910563a58ca5120a1c543b7841513593296133874b03963ad426f908a8ec3016c3b083931de91d866c58a611536016c7068ef50ec220fc370925521a24b4c1d48629194a))) (q (ReplayFast.packedGroup 6 0x4bfc3c1859914ea10548de92910cce139c93d49e387be29ca3e1c9e30f861ff26b2c3e10cce20926a8ca0919021ff23ddc7bb13dd338602088218cce17ea1bcc8210fc20de23ddc0570f7633849138a3c99c320a47ce4c73815a003a5cac079001d1eee02b8651105e03743dd8ab717291eee3dd907b18752e5641787830ca22b963f08825103e471c38a84e706f317ec945837907dd015e02b8a3e94f30214811415b80ce29f2064c80307123ad4285850500b74a442cc405780b628ac51d805700b61794064871d1472056c8b09255146e1aec3d187a51a562de440584f315ca3a1c21288cd1aa1056e53c897718e624e402b805b0dd643f4064815b19c227bc5ca88090c5245c42fd85b916cd2e5687e80570192016c375849114f231cc4bb89391472056c38e8a1f202e33844f78a77024a1de45ca87d10d4e359450085b91c9535967d38fe115792e564bb8a1f202e1af45ca86bb0376398c2cc9171129a17ec75f8671027e329c6b28a8899c348ec54989ac82b729dc092897712721c743fb85e50cea056c4f785c71c95056e194806d02b61f443e98fd682b71af435d81bb02b52d9e4a6859489472534895415b889e29f401492471b2d032602b8b6700d231cc53c90fd00b6015c375897712720ca40648a0119c2056c26f84a282b72b0c0ad4ce19afe4afc4f78b450ad242fc4d682c919c61adc5c940c980b6015c37590fd18e629e44bb893900d2398c4f780c92476455c4d6415b943e271471d8ce08193056c06444a3a5a2154c978415b907e35ca064c069019235fc32685bf257217ec8c8869b0946056a639c05b00ae1bb437590fd263631cc5b34ea1a2e24b4a5b3ca3724aa28e46958b79098a2d9a639cea1143e28e41a88491263a12dc2e784b10b8a27bc8b88a010ad2169c049932314ee061c60a805f0b12111c770918d10123e9c0a78c72a6474b44561531d86a2006c1c18ac3072e137c2ff9291209a03ca750c351003620fc0c685d524ae3a8432786531f7a44bc020531b9476015c98d925514f228e498e89c5143e25dc51b83230e3e1e8c40491710cf61f8c64d8400a643173c2c8531d80ae016c37584912636458451c92550bca19d451b871f26394c7e3ea8586a63b2d643d1880909e6144c2a6870311da2394212531b947629e487e805b00ae1bac2f2931d14ee2a4c09e902326354c7602b931d109e200c87e531d94f243f402d80570dd617942ea931d14ee2a4c6d1931aa63b016c02b86eb14f243f42f280691afe42fc95f931b938a25dc4f78dbd135a0c8c988c2c905c201bc5da880d15ba07ea930c9c5064625da5ddc3b105922eea53cd0fd072629e2639c779157929e687e805718e649844278f9d24aa28e41c4865914f2394a930d0fd00ae4c4492a8a390712202c90292690c524984695531180b6015c37590fd07364c4298cc02d217d4c5e26b84db091d4c4653b80691f3a3ad44008d7f8ab64b42639d0fd00ae31cc87e8057109e3e7492a8d7e82b7056c3f180ba98e731cc51c93170fc64c4298bcc73262b137c75a5313839a00c2988d255098a34ac92990d0a61f097c86e530da24e2ada985ca3d261329bc51c50ff83ce43fa983c029248f23fc312512788c64afa88cc3111695442612081aca20f28e45158a3d13de06dc5d050fd80ae016c87cca39145629bc51e50cf8ab61a62830cbc710053cfe02580729c431f2c71087169e27173c7dd4f099a924464429405780ae28fa757c00105aa066c1b4836f075e0412713c7bb21f22b826eec2b70f0e41826a6cffd10062b845e38137224d3426344818d219d22f62b48988840735343eb408d80120232066c345039a086202bca3b00b6080c06680571bba28ac3148d090c5207dc3cd8b29216a0e2485f84ef146e25dc4e28793101a20241dc877b117937760668ddd135a2ca42fd8bfb01f220ec9028c031cba45c26eec057019a2a642fd85f917f604643d987c1071642fc1bb837524e2135c007924f00811efe43390fc8407080c06687bf1a1334244d647bf8e8a01a485f84df0a1a1efc4014d099a5e3422101c05b019a015c1018a2a9b7f03e48da4da786460ffa101c6e70e8a01a410192d522e133be4d282c912dd2b2e4d482c912e5244e0aa8040840718a410185fb0bf216442cc84df0b7a3ad44a642038c5216744ed89ef089a244c50f863915961f4435385890b0a19dc2fc907909be120475a88df040625da565c63b0c7211343148da7135a1d143cd8ab910aa095c565880b248e38a44bb8d53036636fa565c6290dea1dbc40390b104da3f542fd85f909be13949458040922720ec5fd40cd819a016c8bc490199de28aa066c0cd14750a6e6548f3f001e30ec2738eae819b016c515829b15962404404880d05024c1c489920507f628f44d68a1f185e2fe46e98d331512377428a851f15ce389c24b80cd019610ec7848bb112ed3c262cc929109be2ada14dcacb12022034404876f00ae0ea4960829b1b7938064b38d2f12d131262c88599011230ec01891bd057647ba565ca3d22123c4c983890100ae07dc3cd8809101a1dbc1408acb189225dc5008a1f193627146e98d3317f23a04178832307762a1c43f88bd117e147c8838e0098934c248604acb90121dbc40683a919522b2c00784e71faa3c2462453098e8e137c2ff83770e2d3c4e48980570dce) (q (ReplayFast.packedGroup 6 0x4dc0ba86d304ce0e72865c057150617ec07c91ad0f562fec91086c50fc2432c0e888010da54ab65018a97127549ee51081791275483e1d5920ea4cf074491b47f18fe226b2923c82d17f5488e4e48bb313851eae06e86ed20f645843758a8300ae488c1c987df0fc21eac4d68a0113de15a43f85239938e0c5c4ca47ab8bf6499c16c849103ee15f43d585991e26055402f90db103d42be7ba893c903f280450f8993138a207c85752279352267c4c189a5103e24a2911ca8300ae2fec2fd882d01f247863f090cb935a2f4c8654c9d807a32728dec2df12ed46e62fd826717ad46de5a18976a35b20ac5fd51a990262fea865d0cb06d53bd677a859091730ffc200826f028222e283dca8300ae41ec8c8c82d19bd451675a84df0e2541ee541907b21fa26b486585fb01f246d44bb50fd8fc2015a83dd3150bf13d060f391b8950728f406e8a83147238ee6128a3696eb0eac4e24a8380ae38ec3c78f4116ea316c36280411ff641ac369825b03922a0c7d04e3b9e822dd483d86c5007638ec3a7906aa0f7015c5ba8c5b20f63aec87bc1370bf541ee38984df09ce41c695b85fa98ab1e3462a506ba10a17e27d0cfa1001d3fee75d870d021a17f27a0ca3d1e8248e20aec15d10493d065ba86c51e8206dc3628def0bf617e42cc85cf021a045c4a68ffb0062141426d91e10da53fee0e990f69e83015c3ef8b750fc21b14926899312ee0c447fd89ac9d8b3aec7624f33a38a1fe274bd08f00812f46548825d07452d6e8d48b5b132d2dd651e80dd159b28e4522ca6f14551eae91181b689c3292c5198bb31489037606e8a3a895b1e2c1ef882481bb037436d86d90042015c3d587b916ea199433386610ca22b342ed84ad09c21d5c3ac87e11f62430409d813d1e820d6c07b44ad895a0102566c0570ca219843dc86d90db61b1456684e10eb216442cc80850bc12dd602b80dd0f562dd42708f330eb12dd63c187430e2a08e486e47ab81ba015c3dc80570f56194406e86d90db61b1474b91810ca21984333866516ea49345e885990b22178407380e1010a107c15e83a496eb1944330924d0fc22dd2566c6510cc21e0c3a18acd0e292dd665d8bd316e93a5e02b88150f552dd66628976959b493463147ab81ba015c3d587b98eaa2dd23d5c0dd0db21b6c362805720d61f843ef87b9104a1eac3da87b70da63a5c51e88250f121e2c3f08acd202f17ec489869e959b06bc566901705d2107c48985faa02f2f4c65c8a1f0ffa0b7c30b896c9d2f405c74b86d2a02f17ec2cc869f1fc305548ec4e97835e49345e98cb90b32017c95647b980ae1f8441788310f7228f4566cfe10ffa48cc5668e97075645123dcc0570fc2037436d86c50db21f7c41787b90da6493465c8bd3035e20c480b859900be0b8c4b38965075625a280bd01700ad41ae02b83a9202f1f847f0c5fb01f22f364d68bcd13253f5e26b80309f9f1e0c3a18ec482bb17ec2cc815d23b13b168e38e3b8e2a38867b886d2895b3b5c61d81131e090a6e54a878b07ce12b414d4e0989ca4c3a6bfc74516e9037606e8a3a93a305740db40dd9456274459480dc977f1f844cd4ad187ae2efa06eca3d1692037451b49d180ae274485b8ad099c30b1c6624215842a2912624c9c3143a27fc4c8881f126d31064e68a271336282440f894094e729cc50149d180ae2b444e886e722222b968d689ac93a3015c5728ad11a9a03748b085e50fbe28dc8888a2b135a27446248c4093a327444e9896b18cf15a46714c498fee2dd438e8ae10d76215409284f912da189c3c98e08988326b462089d11372274c4b58b831d8a2d0a620cb750e3a21544f74bf3807a00fc3c483ef10492f36167836a95cb015c4148ad1947a03749774a73938e288449d8995103f05e47ae47c3939a26d44bf87bb864612de1648cc4873f062c34f437987ce32a400740dd81ba1d1495540dd873e2f3402b8783073e20c46b280dd00d21f0c53a81b70ca20de402084b5096e16421bcc05710621e0c3788379057e1f2a0dbc1b70bf50e7e06e881f1a9a29cc3dd839e903f1eec02b882914e60e7a0dbd1d90b31037602b878317e61b9c06e8831057e1f2c3e181b706f30de433285628f8700b46bf43798f06209440f8e13188106de3c188310ca22b44835882481bb015c3c181b717e61b9c06e83790cca199c02082b50f9638842b18233005a41c21bcc783104a207c38a91c709be0de206ec0570f0606dc32880dd15c90de62738378836f29cc5f986e70f76015c414882f0f86312431486670cc246646a88e69017a003c0218a3d0ffa48cc8a887fb0e7a06dc4b689bb13d60c8c55d91051d0102f627380bc98931e0c709871309be139c2fd928b174a3f3a539c0570f0629cc38a823f152a43725f9c0570de231245e68b2918ce20c483890f10f0635948cc87df0e2a42246cd8825001e18a4328813d00ba024c9748bf30ff9319e3c188311aca36242ab92b2979b015c5e6838120e1312602b8b750f76312467086f100d2015c96c803118ce1944417856120f5319e633923c99c31eec624805720e2044c7098ed719c1312602b8b75073e2f3602b8a738f0641d23ddc7bb14e630ec77791b71cea2f32539c7bb00d229cc77786e700d2015c6248d7f805e41c2624c78300620e14624924d0cc246f2539c0570f761bc403492ff1f62) (ReplayFast.packedGroup 6 0x48c608c820b0076199c918937f89ce45aa1bcc78f047e0de4273871aa6fb20d47cf537b901a20241d4876f1951304e1db8c12a6f3056c16f53778ba61b743fa52b38bae3ef2597c837165d3e9642085d30ac21fd47d28fb886570cac3288a3f0c524aca9b8d37114753f7e30b8fdf1e6d4dd60e8925d9f5e0a12652c74b194a497462542858446087c14281f4a6e705e40bb8070a6e30cac31487d9256628fa9b7c847056e1d0c3c387c6899f34ac5ae84cea6db0d4c37487f4a6d72c5c02043598fea1f741ac4ea78ba63a9a9b4c5d30ac23d649b3c01d1f714d9654b818d06aa175c77c86e500423ef407b80f5015604f4047469386a61a4a58bc8410dc6158458b536393862c9449b534f856a4d3a9b0c74b263a4d7e7b88714a6bb48fc8439160a6b71f345f387c6a6b3319c4d65357946e2dcc51c4ef986aa176477c535586164d4e190892699db0c2c5ce82e1036633b29a8c743238d4d3e37287c6a69b0ae40e78b4ca69711940184c4f8baa1584627461980de18642c3519580de161a436c77d10d9315600d8c54974b045c5d24f7b8cea005a78ac2cd1e2907ee29081fa9a071dec6814a5b900a296a62ac5cf1ef52e9662a8ba49a131ac48ca449b900a126a346c68d1a1105860b08a96a0b3210c82c4a8d84822a32002c2d9000937763478ddca67f00bc7d852098afa48225bfc60316fd415616390549e2b15bc78a43798f1e0de2066c2b901991976164836e87db19741f6512f867a44ba82bc56120ad4cae1fd932a895b20c42564f798ca246b26e0c4f11b81297616c8a5c89c700fc271442589e2109221ac4351ef12d361a8904084a7094c12b8b4d0cf61ea298ec74b0d9d384e0b8867e90731d0c7094827808e0832195c32b263a1f6c1958839210e4a0441353278e961b3499386ce904f209c51f4c4b8e96329436748398fba209c195933f1072312c9a4ca3f24aa30029a3d1610fad311e4008c471d694d168f38992a687279c4dd892f24ae26229a0c5050ecd4cfe5fd832aa67720d470753398f9e31442b14c4b865620d45fd4827904e0cae3ed832a86833ebc0e88223043e0acc0fa432b868209241958c4b06924ce442287f50ba62adc2fc92110a0a1b3299cca010fba40ec99d8a1e96d315d45b44faf83963eba625c7dd0656312c99c533d8a561a7a625ca01135a092454b87d9147e2f4c4bb899312720f04625533b8c6a4b02834c5d920d14ce63ec92d0a66f2c2c4c9533190863d6415f84ab0f9d0cae1958a3ca65f175c997432b8fba26b44e2824906824604998832b266a3a964c98a39121a2562195c7d90492210499989ad138a1f7499a8a3f06563a9299ac1d1069a3eba752c3b107fe1fec40582990e3a3a92999c5d7069e1fd2998c7dd266139063a186cd0d9e484472053318fb226b44e28977147e264c1d58c12a65f0d5c3fa532d8eb21b3490885f8a657466c18a8924a6530b245925327a4224c969638f710e314c8e49583ab124d0d061a08a3c9a1f174c95c4c138616365254bc8450bae343a1a0c341145517062fc85fb074244dc2e9801b18261a5c2614341a612460442085c1061227bc54b834120b20d241a9835517a63d2c4ba8b39126d3d2e4bb895912723d2c4ed4a978fb61f744d685c1061227144c98a0107560b3c54b8939069e0d5c57252b99082158434c45c18b8226b27a5c3251e95170699187dd0b811a4e15f82210446069c85045c1a302092442087f50b821f642eb85d3003e1a4c4ac8993147e0f0495c4693857e088411181a703ea0a4c14887cd0d26107a991c7dd2302092442087f50b82175c4e289391326280492bc3ab062a0b3c54b519b86160c3c4954e278642365263fc5691d9d092663f82491c4e209e4138bfaa1ef25d438f897887d71e341f54e27849231fc7139323106e200c87b8174965f2cbc75a4e27849231fc8cd9323106e200c713826b264a2fb41ce8767026e04ec2fe869f09ca495c2b2532595862a8c2fc531d906e2fea968c9ad147e47c650f8993161628028cdd31d049231fc8cd89ad147e264c1e092d123e1466e41b880323363ad263fc2490fb231fa987c7e1132531fe63f824926464c3c63f90f8a64726b451f931d13260f0412487db23194c763ee8248a6370c341928926a0c7418c51a53158b921642987c6dd0fd21fb42fc92e98d32149629285010ac94b6622689e4a5a31f6c124526d89be17e263fc2490fb228fc9368c7f0fb645c4959c7dd258149b612487d924da1f6c4d6897704921b5c51586e313b627bc22686e5140237e45a2893925662b92936c2490dc61f6451f86e512b226b4010926d10821f6c3ee899307824ae41a785d70bf61a7489b818323b203ca95cc9ad059e24e418c8f82a4db28f412487db13de092437189db143e1b5c515844d1e6e28020b0c8410dc61b940108355031a175c07a86a11f7a058493652b3831a175c6375263834e003a8d4cb0b12a13f860bc80d498ff17ec2e48c7f1fc216528c1d263134543f63f18a00a197135c2fc507b8abe2ada3cac7951ac93e86186897c8493092451d4a839faa3e820adc06f02b51eae04f82fa8493015c54191a91506015c06e907b235a1eac91086c517f617ec2fc90cb21fa4acc40b8801026e0e6475a86d3058a424426b81cb03e2092414b918295a71664777817515a54ace2fd92210d8a)))) (q (q (ReplayFast.packedGroup 6 0x9a622d8465001e087436791cd0ed10876482938b2315085e3ee86dd23fe174c00d932f06ae085c01d8fbd0d1e2a6406091aa842f43b40fa81c51eee088a0b0d1ff065608741be821d042e47fc13483d507a20f4c74b86930042058274bd1ff10821b5c020864f211e389e2ac864f0f9a2406208869e84d3085c10e8269120247fc349803b26ca389a5edc225052d2bb61bb85fe92030adc8ff88410dae123657690c084d347fc246905d04d23a5a246c21723fe0874246869300421f740b0ce2702c2194c959469390821b94349932f003d12368ff88410dae478c3e2828b8eae430210ec21723fe42d41458f4b043a1e1c480421da3fe085c10e848d0abe3ec2246c21723fe42d47a5821d051621043ee848d17b64aa47d883750a0a17f2246c48d1201087610e876f0fba45ec51f4b39847e1d9210ed3870439123611f848d0e29242e75c9398891b4e2c61d421d9e96087410b91ff216a0a2c24683a907c628f451f899313de28ac3fd89c50e7a1cec4a28add1b15123684a8f4b007e123410b91ff216a0a2c54c8b3923a6242c8bc50959e96425410b4287850e44e679087c6a12b47fc59c855f216a21042fd811300620ac49cc87c6921732a4485800e9e9747fc10b905d167215649de80409673210459c4e279e9627ba59cd32d0bae1a6258ad0e907ed2a3613182c084d300f49bf8798843b085c8ff88410dca4cbc00f821d0c9e194c02082b504d20d343fa82210d0a0a4c3e64269842e47fc85a88410fba1b94997821d0c52193c3298041003e0a2c13483a91e0e4d3c38e92db151a1fec4fb4a8d93262a347638b1484d342d442082b50dca389c9a790951d460dec11f8eb8843b47fc10b88410dca4cbc00f8b39056a08741a682210446079c0e69278843b085c59c82b5007647fc42086e5265e007c3ee828b216a49247839139269e308410e826921ba1daa924c217167247fc42086e5265e007c85a82b50dca389c9a785fb212b044c9cc4e27807600fc147903d06f60874089918a967347fc10b88410dca4cbc59c80410ab24cb259cd3bd23fd2c564de896f1c4e24c2546ca09249225fa145d1ff042e210436b87dd212a193c329828b167201045468b15050e2bb47d84b15a6ea044c3ac933f0062157c58a8aeca6eb0dec7d8828315d92a3632986d710820d643428a8d1e0e390614387cc96730a2c8ff90950ca6193c3ee82170dae21049998e4100822a34783828715da1f1c3ac81130bfe4844275800d1a612a3685a8a8d0226462c5584a8d86f608ec2ff92111a610a2e10b91ff0fba4254329864f10821b5c997801f26ea010415a862925b60a2c89c8b388517085c8ff87dd212a18a442086d7265e007c9ba86530c9e010496d82b515da2a34089837b05162ce6110830916724eac4c94b39967226ec58289889673264c763896f167224c2763cec712714cb634f91eb0bf5425684a82168f5f2a6411d82310f5d425636b85fb02264cb2546c2b50dae1d64018934f039e40f410e4217a3fe0cac8ff8a8d0c9e194c9e287dd0c524e5c02089ef13260f4c5008569212a211454b8355031a175c7de86ef042e107a9cbca8d0c524e5c8b952b386aa06349595397a72e4f129e4ca5b147d3d2e7a58a2aa78f20dc9c653878c524e1a9e2c7dd151a4aa63149147147d49fe41b90ba951b47fc97c927f13de2a3495452e9908a06342eb869ca55345848e292a9145549fe8ff927f108a4ba29e1c01f04454ba62fd85f90226484454787ed25d12a3e9df8a8f0d994e961aa818d0bae03c245ec8bd13152a368ff85fb02322a32816c2c72059490e7ea8a9924864e942fe527fa3fe43a43ee922f151b2a642fc8f2d21ba48a40208a8d04ce49fa9e0c74f21b94efe36882690d994dfe9bf81191532082c007537f807600f49bf53bd8232321a97cc83710060e0c1c690bf0a122a8c34f869925f2175c0c753bb949a1cc451a53b980da0b929dbc30f17254ed615a93b383d60882144c7cf0f8a0a2416053b18e4e25e20ecc1d90509159e26084bf0a0e159a8aec2fb1a1a45729bac6df069a4dd24a2c30b062625129d7c50d217d43de87b897a96970c2c5a553ad9322265438f8996812304f404853ab858e25da9d4cb9113b547fe3ed91fea73309ac1d3538d9526200a8ffca01273247fa84bca1f145628dc84b8a3ca47f0b1c68c51ffa47e4e248ff8b2927194e9e6198b34a3ff47fc9ccd3890fce0df49b84c4d93de31345be51ffa47e4e648ff93890fce0e0c9b85399a47e4e24843938d943e27bc51e87dd0c2e15a44bb8a2b13260b1c767523fa7121f9c9b8837d247d4cc627285fea47f1f649c49399247e1f9c9b89331143e1f7451e8a3f146e264c5b88bf710d94cc636b8839271a1d0c9988e4127424302998c8430dae0afc9988b310f9d4e663ec93990fb24e243f39371272f4e5c86053a582263aea9d1c2d310b54d5e9ab8a3ea3ff47148ff4aa5954a1db29d0c75718114e7e016802b0ed14e760e59108a73700ac0e98ab0a73328fc92a8b71143d4e5e3a684df172d4cd636f9334a72b1d347d853938da601a436742459d3a09129c8c3b3053e100a9c7c54b1f021e9a9c6c6d71b494e2e089837aa71328043ec8a1f147e18d49c3ca3f0fba451a9c2c29f0f494e0e020923187d248c29c0ca7515432a849188f0580820de61bc811b1e09) (q (ReplayFast.packedGroup 6 0x1e2448981b70b321644086894d01ce46fa33cc4130fb2091c06e90cf0bf617e43e18e751792140c01e8679273600c4747c1111ee519e63ec84130f864a1486785950bc2030c1238d4d0bf603e42be87e10cf233da6fdcba7157519e63fe89c5146e287c4bb89ad132637ec33c8efe99ef27344cd897f136a0eac7d247c38fb2091c6a6924d01ba104c95c859900be1f0c3f08bd324fe1fea209c7d9048e037486785fb0bf2044c2098e7519ee4a9c3ac8aa783921b3a209d0cf0bf217ec08987d9048e03745479229048f1f7c8678247248e2d5a1bac10d151d091e83f90cf0bf21f64123885106ea104c94791db0fc20fba209d0cf06ea1f642fd80f9249a47821bac2470fb2214483f90cf0bf217ec08c80410a620dd441242478fb241fc86785fb0bf22a9c124915f25724a142ca85e10a061f8489b91ab0056044409982470826271475a8a5917a63a3c0e281ad03b6264c5f189aca35705d401882670d9d457e73a915e954f433c83f85fb0bf2046455390bea0ff433c2fc803f179200ec0db90cf0bf200fc5e487d923560f7c25685fb1532044c3d79265151e1bcc159837f24e2003c83f924ea4cb433c8d584ad248e4b7a8d5c7df0fb2433c2fc803f179249343f091ab132549260b88f80a487499402050cfa19e1f6406e92491a9a19843289243257211a4333866500821944332856325561e2c40a87c49bf727145008a1f12ee26b416483230ff61cbc3968bf910c20b844448dfaa57316642c892910bc2021454752a986460b8293fca59255e0b849d852658f1620c415b935aa493433c3ec80dd2486207440a90cf0ca2199459887c50eb2044c62fc13d18bd490e86792299a9a45e2867d0cf16ad474e1a5909aa39b271471e8a3c96af28e45ab8a36a37f122420f51ab94b233844bb50cfa19e44a640a9128a19f433c8d5843b18e2357c40a8803019236465fe8d90a3574b7c86786510cc21f646af915fa49a28ec876c9ad12ee1eec4e24d5f905a357a867c7d922c2198432888150fc2433c9268a3b132625dc16383111989433e21d8eb125f942568b0915ea11f32ec170505d8bf200fc01d8bc9036d35364148d4ca0b3263c5f289c0a0971c7c3d14fa5a36a26d2393ca4314621c9c5274945933225f44a282e09e974c8c4944ec782ee1002759c179126d3a7674e89c896cf2d9c2fd43f187e2003a74ec93d132e288c82589b09b6b36d44e24e979cea1c6a720c937132226ac92b89fe9b6b24e450089ad24ae264a6c1c595250a1642698ceb30b21343e0648eb324c9317e97585989043046441049df93be25d258acaa31f812bd64e683b713350916122837a95db27fc4c89015126d17062e089f293bf27b43469362925b08e43a487149217277c3b889dc8d2f360c51a4693805a317a347c9d313ae277c5b989dc8d1b25d416389908b831dc44f843f79b6a28a21eac465217d0f4e995935284271f64109432b90821b9499742138fb602420b0d22d06f6098c4964091a3fe0cac8ff81610122084c77c86e326d2193c82c421381220df48ff8091108a05842e9821307aa0f4c02082698c9e155434c4213a3fe024442281610ba64db41c183f70b821d8c109864f04d21a2c03490c10a1a1a8c98b868c8d1721142e9936d152e4d9a2e0c09123fe27bc3ee89930d26084c314864f008208fc57a80c106f6305c9d28ec71401084e8ff8161042602421fbd1ff012221140b085d326da1b7454b801d0426193c7dc82698ab64302109c5d3108a433c8604091a3fe05842e980910dc6084c7d2864f2571084e13491ff02c2174c04886e310821fd485a856107ee343c3278fb90b821b8c109890b0f9d0fde4208d0f0c9e194c9b5875902763a9a134d1ff02c2024437188410fba15841348d0f0ca63c1c72083f684d347fc0b085d301221b8c42087f50ac21a4c687864f1f7209a42e0c35901d23a9a134c6e3042601043c387cc812302443ee922f1f6200bc95490dc812302441d4925923fe02443ee93c7147a28fc8a382690ff61c748e342698c522c5210bca0b133a260480a894281231f740488217147d08763149146842f28044c98939193640544bb4091812200ec01f87dd02c247fc10b8269147e326c8a3862921a22a647ea800f043a325465442698ba61ba400d932f06ae3ee434b8fbc842f1f748ff883725f24e3431493c8812347fc0b080910ba64ef4020864f0aaa43bc34d40918fba02440b091ff042e09a40f98a3f1936434434980410c9e2a642e08241043a06b22e0c64f245109a68ff86e9265e41742e04217a0ba4be2048d1ff02c2174c36e927f042e024400e835904d200fc7dc868b153234c2134c09123fe49fc0b086dd0d1e1f740f993bd0082193c54c82688d1f1a3c8ff4091842e058436e87dd15da00ec05f8e970236024402e4e97807600fc74b800f03ce07146b64e9788b64efc9388629228e4b6a576c16123fe49fc36e868f277a01043278a9915da29b65ef8a6c95db4e7c9cc4a6da37e29b2347c6930082193c34746938ca64dfa10bd1ff24fe058436e8217277a1a4c01f8e971a62002c08d8e9d06f60e9c01684eb15d934c6698823b06f6087408993990d9d3a5e01f823f16720a4c74b8af51a6346fc6984e97843a35b2349c6dd0fba49fc9de81f30082193c54c82690d1f1394921426984d21b44366939f2315) (ReplayFast.packedGroup 6 0x118c7be411b8cce1994020811b1f62198408b8f130c4e118c2cc805f06fa1f843ddd0db188231245a48a728237189c08d87e12182045c01684631efa1664854805f0f7621464bc897b184a25fa3ddd29b05c20b1c8eb899a80f701ec2c9c5cf0b25046e31391c507ce045c08d8c5f1d45046e08d81131efa10ec84a4627a59e1d8c31380c9902a03223c0c98f124e3f844c24627822e42fc23185051dea17fa24bc6cf0f9211561418f7088270f7c3c7882482bb3aec93e41178fb228ec22a815d0bf629d47ea85f909be045c3c18b1113a22b443a192b6822f057422a84971faa17ec3c087bb0826092408b841302ba11542fc84df1faa29d42fd86270f1e4adc7478eba8827057422a9300822f41ac08b874f08251eee24b845510a209248d687ba8f03057424b8a7508aa17e426f8565235a2aac01d9231202e20cc3c04aab88aa2144568449788aa05743ec84970f0603745888aab0e8620e46d28c45190641c2588cfd50bf217ec26f810d18764a2a555c49715561154568d1ed036d2aae0ae84550f06274649690dc923b074c6b74851a702057224bc7df092d189e912815c892f1f640ae8455092e2144313891d15a2010409f82491556276c50f8a391402152c5fc8e7f13a22c847fd876f1d261e8c3d38b1112b21cdc23c829d15112c863f08913188a2ada568c7d902ba11544288627049228f4555cc4b13a347b492648518c4e214422a82490f771f843dd491d94ea05723ddca390f7625da489ca39135a47344c9485188aa09240ae8bfb0bf63f542fc891309be1e360868a7710264a2a313c45502ba43741bf815d08aa43741c584970fb221440ae86270f1a4e0a313c15d08aa20941f48e090081125e3ef8627123a11540ae878f06f200ec01f8fd50bf217ec0db84df092e4ada48ec15d08aa00ec1bc824912261e0248dc8771d09244e0db91ed08d246e498e462788aa05741bc8249147225dc31392470fc21eee51e89930ff63db438e8731035e1b3c5154627947205741bc89ad12ee287c5008455049209b401d803f24c227147748b43035e189c31988771d0a28f40db931d23d9189e4e289db1472287c2a5868102f21eea22ac6270fb21944333866508aa037492144978a162ada22ac6270fb2198432886670cca18a40ae857d13b6280450f8a3900822e442a5826d06f21e3c6af89ad147a2fe430d8e7f1cd21a0422a924d0876125c23c8a89028a050c0a085a711b31f541b5445590de236451e897705921fec38e873108aa125c38a8479044a2a240a283688c4f1f643138a3a8f8739d423687170a0e244a313c6271a9a28f40ae87d90cc2194448d82470cce287c4e289d1123a1bd42f28bf90ff61c748cc800f008602042ca85e10f862564196930f138a26b417883ab059e32cc0ee8bcd1c5622e41b449d182ba1f6432886270cca1e0c06e84e7017a2a5438d8be7050620543e6491d82ba19443138d4d0cc2199c3148247123a17944e289db1402287c4bb8a3d135a4b7438e8bf92332003c5a18e691a66010c12b886b112a3abc429491da55602f248dc15d0cca19443ec86610cce493478290ec92270a0c3e446278fb2189c51d47c3810e40a48e781d108d9189e313815d048e1e0651c89ad239a4c3a313c7f70ca21f6433086670cca18a40ae86f50afa20142f287c3249a10ec4e289db1402287c51c804104da152c5c884971c661a0423c817110c623fc48d86270f02391a3e1c15d048e194433386650cc218a43ec891309be1f0c2f085910b2a2474362813d23551f0e0ae86290cc219943338651048e030c3ddc57d138a25dc4d687c308761eea489d2c50bc215f494885990876030c3e1c9c513b6280450f8a3912ee26b493080410a960b241368b911dd20b8409884971be611e46b1424786f22a520aec7df0fb228ec12389131066433c2fc85fb0fb2274406e84ad155605743c4929f202e06dc2af810d07c200c41c787c282bb20cc2fc815d104a389c5e44aab90662b424e8c247219e244c3f088330bf246b433a857d0bca1e544e88aab036e140c55b4aab947a26b44c98aab148225e41888f6d0ff6095c39b8f450ff92aae51e89ad0ffa25dc1888f6d0ff6324c12b872d1c15274641985f90bf60f5c08d928f0b2216642e5837d1f09244e3ec8a3b219e091c2fc84c5235a2744124891316ae20bc59e855f0ab22f24777815d00621dbc9cd8a3d14562aac51b491393a2433c12385f90bf62c844178b3d0ab22f240ae878b12261a742e58e709643433c12391ad13a219d42be85e51b06172c59089ad147a29044bc90d91cfe1fec91e87371e892c865908a3c93a328dc86782471f4a27441c290cf048e46b47d289d125ae28f42fd81130cea15f42f292a700621664277805f0fc2264c86d8c250ff61ff4502893d0e5e382c0978f5c9f4b17ec08c85f9105e2cf42af855909d6469c1f3913c967b20bc2fd91850d3e172c8f549d1946e433c12385fb0fc227448d681130cea15f42f283a70496264c4bb87fb0ffa3094163872d1fea4ac2590cc25147127468678247235a28f2123c7d9048e28ea33cc32f1271104e553800e881b28dc59e8a2a848f1f7c3ec824701ba41fc86785fb0bf2104c33c88310fc244dc4e8928517924a3c5908595081a0afc20885e1004203b24e8d0cf0bf61f6492689d10f8720c46a685fb104a))) (q (q (ReplayFast.packedGroup 6 0x119c21d87d90102353406e85f90bf62f2429681190226155c3ef9137019225349538081022e09ac13181e68193173c0ae84c100be006c51e811b12fa266416380c88237342408d415d8326173c0ae4159979a01ee08b80810cca199c0ac80410f1601ec6b0846322563f04962811100620ac41358ca080f7056420a815900f6199433380410102045c36c878b001600240c8859900fe4a443ac84eb0daa00bc2ae90df03a901ee0ac841501021994333815900821e2c00587d9032201ec41882b701ba3084275805a80f719940ac8667008206443ec8661022e056403d80811a9a166402f823a8323002c0408d4d022e3f04275855d0a0a12d4349415983220564333811708c63ec456841918cce199402081591dde020408b81910eb22ee20c8c1591dde199c08b807d032202042cc823310620adc1ef82eb083d08ce0ac8599022e01f433087d901023534119423b8fc2037e5e780df21b629cc5a48c408467017c3f087bb144a281c4e589990a2e24fa0acc6670cca0104040878b1556358408b846308ce35343ec815910620adc06e87cd0f8e12ac3b5837f25890566555912b01f2045c04084671a9a056411987e1046b4bbc67b4233a2562534040878b022e35340899399074e0ac40f3cca10b290566555912b022e11640078d610b9e4b1408b85cf01021e2c33386650cc235343ec83e7022608ec9cc83a702b2058403482b103da079c3e4835b095e3ef20aecc5506b603c208dc68d255d03264a289ca8103020432881170bf6171c06480590b29032606480810ca217e426f81171d1a46b42fd8fd514ea171c08d81550d3a204c955928a8237010401d878f02ba08d2040c1170236119c2318247046603240408eb5103e1e32119c7d9022e046c2338081048e118c22c80c918b63ad4119891d2462003c84187e1046e071c8d88ab720563a744898a3114de293a48ec081046648ac0644233819200ec1bc8f730bf5020612381170236118c06486610cca199c119808100821e3c3f090a9191201742fb8111006209ac658481f84d61db23c6cba50bf5091e08b811b08ce43e43c68247022e046c23180c90bf6044453b8ba48f1b045c08d846721f2032433282470cce01041bc8661022e4644854881e848f045c08d846721f2045c08d823308c611640648bfb0bf61e3411992470bf6046c08b8463048e044c53c8b670b72207e3f08819940224e44bb8993138a26b404d90548e132bb44ba424780620e2c08e4233822e046c23390f90cc2032408d9191048e08cc376c7e11b6908ce08b80c908b2199c3328a7914ee200c40c914c8237046c06481170fb229d42fc85fb09be08cc7898eef082a398c11a910f0fc22adc75a891301bd08d601d8379023908ce08d8bcc83f3297452c897c823708d433080c9022e046c7898eef082a166494884e709be412459e8031123a032408b87d90dda2a54007823303f10576016802b18ca1db4273914c82372a5411a85992522032426f81170236274403f815d0061155637090d6823703243c782350b324a4426f84e7022e046c33386650aaa01fc018826b24f9189e94d9073124915562c885cf0b3225347be800f00562a949494235848e032208dc6610192045c3ec85910b32173c123929109be3ad48c887e121da037e4d989cb1332281c92b893e8193045c06486510b8e17ec74691ad0bf21d8c08d8bc900d200f42aa852d0d321a6c26088330266063c06f85948237032495f811681931f6451d81170192119c08d8234819308d431380c90e123bbc1248a8f0bf11c2696f8117046a01f416c8627019212442be85fb248e398c2cc85f9082a4174607805f098a1f84569916121b631249138a7314022c8435e8709035e089440f81f72362464c75a4bcf9c82270a11acbe7022e2f3c233823497cf045c5e784670c4e4a1421d80c9248e165481185b90fc24504576916314712f3e0648bcd903a045a5abc35118b920769908d4e8c4f032440e8627022e119c2fc85fb0b320e1452a850524f221460e586d2903b189c08b8be90192189c1c285fb023217e48248599022e398c03e87d914aa135c98b86ed24f201040f381c30f5e06b2313c0c9022e189c23385fb1532044c7be4627819217ec0898a99022e3df421d8c71022e2a6431390be8a2f05e418a8f5c8193145c064881d16ae045c2338ad2903b032408b84670b3237bc2e7881d00be1f844288979179a2652428c85112f6265c5e6d29b19c121464288c2525363fdc4cd481da252032606485178fb228ea064c81d019112c628b84248193199c3328041022e12c406484150237458421d84631d6a4bf2064c7e10236199c56880c90fb2198408b84b11e26046c33385991dde4a440c8904912260f7c59e86ed068a0acc40a841e819303242584b3d886e31f2590d3ad0e3e24f492b89c8903713e4279867c8963046c08b8b2121522cf421d8463250a44ac2ca8111096212cc0188c710cc21f646af87e121b60d748a091e522962bb440d8bcf0d75206e38e93ad1006098c133825d10362e3414b822303b6406c4914aed93221fcc5764b3d822e010c00586650922166494884eb09de2cf48b087e10afa2f4c63887d7084e114446a91d709c228cc882897e967b357c5f64b218236199c5558ad19ee644aa555c11713a3166409e8f7c8ddb1bb47d14627805a) (ReplayFast.packedGroup 6 0x15a477184b1150e12ce3ba8dd114cd12c638f904b1e861e92257c9af07562652221c7f31321105652b86832722152c65389d31c7e25aa1dfc31b12b10d9e1d0904906ce177425c43a59352263c1d589c081bf037c158c7df1401037e03d80df230109b655881cf0061094e31b8eec81bf04441d280df04a648844e242538236094c08883a501be09b48c889c484db15a41df425382220e9406f8383138901f651b8a2b12ee0de403e40df8222037c1248253056209b451c42b1807600fc3c7874b188a49f4878907084db01ec08d80df26e2287c4d68a370ad209b498780c9862e0eac1678be305f61f5c04f80a10d561ab442b88ad14ce078c2a180c884a728e42f2826d00f6046c06f811104924dc43f08a1f02bb0ac42b489ad1456264c666831707560b3c92b8be305f624e40ed80a1013e05742d282530a8611e428f8d230f4e276c4ac829900360d2c11042b187f629645e98569143e26b44c9897707562f8c7818d770f56057415885a4877f26b49a382cf261d0e9e718938e81bf037c08883fb074e204c85d43a7a1760f9c01f8a99071a20041c587af254e4244369800f034e48b40e282c481bf037c08d4379946e28ac5ae83a681bf0de4136807b0bca42fc1c484ef01be0e9e51b8a1f145625dc31b86330f2638fc54440df8b3a037a1d2c82917f50d9e824911284a73b8c11d415d8c6618dc2b483171dc621c45338877113604140ae82cf19660d7c92b825310d50d7e1ff824d06cd094e4388889004e18542c3844300e206645a1423b9f020ffa0aec9b1135633346dd8a8704a62f0a088c6670cca010403d82130fc204441bc866100f605748c8878f04da18a41af89fd134a3204504898b074a08ec50243a5859e2fe43fc8e7f0cfa19fc38e8ca70e2a0efc0a0822506e10d7e08d811102ba46443148a1f07f609b451e81b78c2e2fe45be8e511af619f433f8511036d08ee41882b701ba44e20aec07b230204446bf811b0fc2271411d8a390cc2280403d811106f24dc44d68a1f0c523e1c6bd85690f1e0de41368993062e0eac1678cb3013e02841588977194a28ac8a28ccd0e3a05240ae85430a3e1e8a158cf191a22068478d8d98847718a43308e511401044603d82130cc22804088823b16521e2c41882b701ba4aac3e3429b883e430455b826b02760e9211dc11b047628e451b8a1f1f8628f2123cb5b136108ee08d856902221f841c1922122c21fc2088c07b04261984500807b022246020dbc143018a379a088c07b022206dc414911113de15a411ac977135a0b247079346836f01ec08890b70cc2354408881b700f642dc4f780dd03cf079c50f42338ffa28220f3cfdf147906de08890b722f106465f08e50822301ec109811082b7329c5e041118cc20444500415983a24d141a5801b24b9044651b8a390fc2198408d862902b20444136815b132612442b482d9143e27149a28f8702ba150c3b98d230f4e256414c81d10dc20d2c820415d8ad2169c04f80a1170e3944533887b110a2384038847d1a1616220adc5691ca2169c4e28a1f132602847c389db1a8e11e40a48725151105663308a01146e28ac03d89ef0ad245840ac87e10fe105660888b49071228f20a4c54b08f22dac9248680823b41644d44111947628e43308a01022201ec4f78a1f0c5239444bb8e3f146e18a46bd85e50ad2271493089ad1dd20b24671932905c210b4356806710ae216c4468899014605249074111946e01ec33085e50c5204446128a3d102a42ea08dc07b13dd045e14c8bda8223037c51c8977146e45844f7811113fe319c4d5411197662d649ac89a5137a056c16492a881bf09b451c809d92ee28dc4f78a2b140201f65d981b30e3e2d743c98b5906c639446bd815b143e38fc53e886b013a222c4728d9d045a1dcc03e40c98ee6348a040cd91100501f638384b118f501ee08b808100f619444178f9a80f7032403e808100f61e0c53a8b110081032608b80c90102353403e85fb00f63f543c183790076476497f859501be044400792ab2331032603d8379007606dc03ec7d90102037403d807d152a0204418811725fe1e0c15b80c90f9a04f42cc84ab0b29037e61d80310562328203eca950102045c3ec80dd00f64bfc3c18815019229e43f0807d0cc236d2064cc3b00620ac43e3407d81020a6c03dc0811a9a045c3ec80dd00f6037c03e846708c6046a03ec07b0102037c4188117019201f43ef87d901ba17e455b855d0a0a4c5c3e784bd057e007206fc0c900f61f6408b808101ba17e42fd8f1301be0564942859509662f2401e811708c6119c04087d90fc204741af89211ee504765e4803f007a3a3c018811d039a0aec0048fbe82b3032408b8be901bf032408b8f1300f617ec2fc87d9010203746a68eef0b32398c02f81590f161e2488780de82b303242cc805f022e398c777807b0bf23c4c3ec808101ba35340ac80df8fc22a3c06f415980f603242fc87d9010203740ac84d71f6105662fd8119153e17ec08c81171cc6105478985f9010201040ac8fb1003a157498b84bc82b31ebc15a924f23263ec2064c07b0fb2045c04080dd1a9a056423384630192046e2fc8831253e2f242ab8b1f0f8a0af43b540c98fc2045c03d81590bf603e406484670102353411a40c982b201ec04080c9253e1e2c3c4916a819301ec3f0811702b2)) (q (ReplayFast.packedGroup 6 0x447a0e0c01b06a20814110841901da0acc84d8393156e0bbc0e18299057e101c20d8c1b203a21e405480410b8a1f84060800b038231f479c40a98baa171404980af0152058c3f2800f000e209488f8433086e1dbc23a84a10a1a1c7451e8c230f4a08d42d48a04840b0d4484d820500360d44076830505de070c1b3803b03e908161a882ef040a070c0d78391071e0df455b83932136006c0c681810812107460d83e701e631542e28413007e07ac14987e5000e19ac41244139b5a01042a98413097a14d45488c21143e27bc27086171e65104e21d83a10a16422c3e791a087cf006c06c830503ea00fc1498c210ace16cc247800b01810d9e1a8838f06fa36b41c88393003641a480e80ed10f216bc18285d50fca07d4003803f052619ac54884ad147a308c79941c186a20f9c1c7837d0726426c00d82bf0566106c20c80411836407407688790aa616bc05585d5097a0d9c3f2843b0a16001c84581c107df308c51e43e78152060460a437986520b3481843158d9a31443e784ab1661099641b88028493078c45688b110ae00e42b9863308f61692118c5711df505060a2814305f5049e92f8007147d01ee4fc92d91469001e03d8213000d037618a893e800f28ec06e80070ca2316c06e8141024e001c3288231082628e43c18264846303740a081270fc2001c3288aa1049208c451c8783104a058483583ef06bf4aac8e341618e9231ac3e3412781ba08c400386510fc22a8412485e506be049c9368161156e1e6c4c9897706224b744bb8dfb15990dd60e986ce84cb35940204161954226b20a0c0dd14ea1f84003882f01ba28e4003883310562a842f281278dea28f44c989c5024e0b3c4d64127862e26b41d58e7f17c62d947fc836906d6067c02688b8823705040938dd481bb28ec51b80dd000e19441f3811b049205841bc87891c4e20920b0c0dd000e19441f3811b06be1f843fb8bf31225046e3ef8a0101ba058408d4133925240b44b3411b8fc2046c0208007135a264c167865104922dec8b085f90bf62f241ba40dd946e05841af83e7184a20840208a39000e194406e85590f121f143e682650d3e17e42fd81331fad13ae396872f10dd134e18b8992899f252c198892a89633f6c5f787a287cf0f9c51b44158e6e3bc21f3c007105e0de61f38a38850f0a940ef8dd508050586003865102c20d7c1bc8249082a28e43c582871049105651b83e7984a0d7a1bcca3b02c2001c32883e7104a1e2c3f087df06be01ec1bc90c106fa17e4280914918ae175420a8c2513e6265c4bd88d3127910564f883d9932a25e4469893a86f305841af80070ca20f9c412828f06f604dc3c587f70ff61c748e2939304ce462c0e5927886bf28f4118cf79000d05863f08a3b000e20ac419882f1226204c1af80070ca220ac54c882f02c208c49c9826b233908c6003865124c6099c938416187ce001c328882b153220cc01f823104ce49c400787af039605821afc35f000e20bc8eb423187ce001c328803b007e35b40079271046243821afc007105628f2123c6d90ac5001e03d82130fbe001a11ac9f713e62e844f6420f935a431463041e7936226ac4da9233174105664c783a505f5001e03d8159000e4dc20f0d3790b090576082819b06dd044673f820f0ff9001e03d80072301037e41883d8800f04440038c5b14021f84003811102b2092406f9221194a4c745e98a59035e46f206fc0072322001c0888d7f01be056408d82490ede1bd42f28993138a287c4d682cf0ad2094c18b83ab17c63b8c51c8a2b199a057401b81e1046a079a0aec15d147108d604e84d30e6a347a06fc007022246446bf815900f6037c2f285f904921314020813f1506065c4f7936103cf287c4e289ad1472264c8628a2b062e3b8c2b48ccd03ce1a9c223843107fe11ec7c041e7859e0bec04f885d0192226c082835e82b3001c08880df21d24892064c86f10d6216c275809f19fd01f6082836e800f2804003807d1472037408d81e7212d01f603d80070f3646ba003c07b00fa48843f08383000e2ca48b08246800f280403d80df00fa4884416879b0f2a0e0c020850f0bca27bc50f89ad146e15a4515934716b236dc16b82d5088e215c003885b11be23ac23e84cf1ca21dd431b887a80fb1f8451d8a0100fa032408d8569147220a48888234819301f485b8a3880fb28dc03d811100fa092450089ef143e15a44d689c51326032486282cf062e094c65980370eea0a7c9c881df1dc6147c9a387a70cf625641d3897702b2276a03ec07d1401056e15187250f4901f61c489c514b2044408d8a1f01be4434287807d02b6143c4c98ee30ad2094c04e87230475056e2b4899302b618644bb415b8ad2094c1d98a67013a1c8c683409d8f4a1e8c7728f8080fb044406f807d0236287c886850f0eea25dc4c982c71e0638fc533837902b6256404e841513b5027671f8f0316d602747c091191a8e168c2c0415b999e056a20ac6e1153217ec536811302e90276248809d16d50de637b8b7a813b0a8c1fe8d53082901f603d89ef138a01ec52c85e5143e037c088910d0a1e12c403e8a2b0e3e1e9414f8379013901f6140807c896328ac7718bb316ba12c478b80331af114b60d793928a3f0b2477491b51b4e338c1708047053e1aac3568a6889d721dc429809f0a3912c65d98f1716ba) (ReplayFast.packedGroup 6 0x240f74a83856e44b253ec18d0baa1a8a53cc95d12923f644ad4a758a6210d2539c96f199218d4003898094db20dc9974a5781363d1a507c6cd08be00c24fdc165019927461cd81751ec926ce32d90c692fb14dc066494b8e86345238bc4350a621c5203ac0d301aa011403a44558f8a1f1c2ac843508aa1c5a4a2d0851079248635c82e6923b1aa40f1491b9e7a2812222c857088a2a1a489c7150a621c62475c3e31e21239601e803f07e9234e31f8a108b170b742c548b98b9243ac2ca8de52511221616393b690f318ec48d40638ad63c742c28fe900d6018c792482d931e2eb44d4439f908e0e7a410c4670aa9205636786cd03a62b3a409c9430ee224ea3f9c6991f3a200c28487668fe3380c52647bb82c63ef23d7c89d02fd1eae5048a0b134a281470889fa8f2b1404389478f821a17fa3c6c6e50ba21f7462c476b93ea183450b45df8d3e1a742b085de8e0f18fc50c4489883e04dc24446f7934a0b3c4c545678baa006c2b346e983660b7a349c9cf000e26fa211c8571b66108c2c4467b90120a04406467186a22b52337c6e115dd19ae4ce8f6f1315199e1a488450fe91996592902d1309198679e8a008cab26fc74889528ca3142c2c8463781121652319c5910b2a142c52a4615983227b22eec61f0bb31cb43fc45b38e96390a2d7c5710c823bb22d4c1b31a7e1f5a2d2c5710c7e33042d2842b09a115b61918d94878f21b44058809078e18e443b45678ac21b9c260455d857e1b9c60545578ba61b8c755453b84d63d92294ca97108a25341a487f48a3f1d3c83a44e18ae61aac3eb44bf8a0e1a7a25ec5cb1bc912ee7dc8cad0d3112ae42285d326d912a631a862b133a001c4c644a18b22200c2858ac2891f1b1498a448782c603d2242c5c90b29120e114836888f749ec4e344759382263c49a92571351115e4fe8a090c0e27ea209c941144e266c50c8231141110266d5800707cf0f9c20989e6880f32cc91a82fe87cf104c6064193939a18344dd4155827605540c943a18e6640121b3c1af05cd0c16254802085733734165873f046b1ab43eb420588c6166a0fac1630199079e43188e30ad235ec2d28bc5000611f20e0d34d269502b601881751811015e1c9805681531374389407987b60c1a02bc0ad06a201e402f8c1502d2006c18280570b9e17642e285d501521b9c21b8409038227dc5048a190c062c3a0e0cc230cfe339c508862b174228120d3c731182102a603c805f015102ce37091d280f3015c2e285cf0baa070202bc0ad16ae006c1a880f300f22c74043839300ae02cc0c081e7034e017c0e0cc4d1401069e74585b48167015c05690e300ae02cc0e081a70572432c01841a7815a006c58e835101e6021c8ff843700f202cc1108b4d034e003c0e68483223e00c20e0c393015a2d5c0b4801b06a203cc03c808700be2c740fa820523a60702102c35100360afc2ab8221169a13040d38483001d07d637086e703830e8420481f5040a279c4f485a31ea1015e056801b06a203cc043805f00ae32b429985290dd210dc25d843b038107d6102867f184627da0e0c9ef0b1215ac5084057815a2d5c0c0801b06a203cc03c8b1d019a079c745801b06a202b45ab818103ce2c7405980570381079e0e190ff0081070600d8351015a2e540794057819a00340208edd0fbe1f6c3378057050a447c98940cd8cd6001c33840ad872602b2059c351010602c60c38878815b0d9c05880ad046a0d4400d80b3019a121425d911d156d033600781c321fe010424384bb0aa62ada059c367016202cc05683510036070406b8187019a010455b8457001e070c87f40cd807e4294006845703ea033401841c186ce3c4c0e086e108761ba405884370dce08d41a8801b10f2017c55b845723f6065c0e190ff008227bc1f38a1f06fa16240f387d10ad615b450c8a151e123a121f3c65506810d9e0e086e9086e3c4c1f3805f06ce1074203843b13de104c2c4441d8ab62ada203c01b046a3c4c049841d09750d9e1b38f1303821ba421b80930fc211ea1f3cf1303821ba421b86e70dc208d4049835100360f9c43c43679e26070437484370dce1b8411a809306a2006c1b38fbd07cf05a40c68393074310241d0840907ce101c23a8a090e62346a23ac5a91e7611d450c8c231e6e14ec341447b93de280465a8d7a886f001c02b4367838208d404983510036060443c8367083b11d44f785a914010d9e02f8ab702c61b84373809307260d041b384bb209242ac20482050743279c79d89e8840b104c102858686cf0e4c04983a121560d9a209c56b0ad227ea204ca23144e28746118ba08683156c34d41c1846a0d4400d81c1007a02c4057818106824074204800d2089102611a83510382060443c80af00360bb414241c1815208d41a8801b010e01e40e091fb081212fc24184850082030415993b2838300340e18faf162601040e08487208510268fd8457156d101e50a8a231e7628121f3ca0f143a3cec4ff4235846a001c2e285cf0baa024c1c9836786ce28245138f3b14310d9e61187fc860b499c3708340846b17142e785d5012628044f78a1f1b7228fa102cc230c0628620e0c00f018202ae0e181e9043d02a61a8801b21360e4c1778ab7038608141108299057e0acc203841b0832306c80e80ed10f21714054804103821f94055800f0906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc6b681be904f01cc00088269adf0b2419489e105be214c0d78d6d833a4e4c67e89be818f11dc2148b8f018e1262320c63d0c8221ea52ccfbb0fc629626b4c4610da533e63158cf91e7514f631686050a7a19f26b2c02f0ebe40e26b1c7311455357e309886e9ab300c434c85070b2124964bb89ef1f6a24e218cd31b124a0c644b240638c1a018a6a9c44d2241354639787fe9a9b2ddc4b44d47908217243fa4c4f8ae2190404c85a681e7006c05585610baa313c2618433172a11cc0794d1f859606fa68dc3bb2439345603493149a1f2ebc0794d09908e0afc2b0906c9a0f184c3fe4d05896a1e2c2b086f10f8d33de2ac8cd899cf04bc5914cd990623f423ccc7c718a21e6211ac2d10469333e2ea8f90999b19247f74cc9a27e28f2658c9b31049293e1098a4e8edb28f43ed87dd14721c345158cb111a6451c1bf876d0a164c544078ba099631c341099315194f142c40f47bf809639ba27ac02709fa13d42228d690f7d329622687d10d7e21540dc81bb03663524432886b09fa13dc2c6849d00da0052644cf3102fd31f618882c7079131c61db856c98d719148054c67831a211c3384c618d6e3b4262fcb7d0b0a365c7614c5d8d9e074c0e588b898b717448124c598b923d6477c8021090d128641b85c90941315e3179204840706cc1018dcc91df063419f841e8c43148413a88768a9f114c477854e80d71884035858698ab187c9658b82989b3fac2ee886b06c23bdc4054c498e6a06ec7444bf587762fd2620c7790772202a611c63b1e6219fa610c2cd00ce0b8a101c7d10faa080a222cdbb0d7a1aec0d98444829b05340a99168983720cc53e4483859e216c42b887b2262120a084c0b502122f7260cc5cb0b2a37945d7449389261612143c313050d07ee6bb81fa982b16749a24b9785b2423a3e1c7870f85048e0038b96823f1f9c24d4091800e0242087c0071421003e087800e821304240074115822a003a03bc077001d016602c800e8087010c007400b8016048a004c009023d030600480c0982724bc4998d131281303e4a9860d129d30360c989be981725dc51d89ef127248ec4d64bfb8c06384a5f9c56b0c163f9a5f7c56b0c1613cc2c24a638036298a5f4c64117cf02846bd4be39432289c3158a088947128c5004bdb9f8a27ba5e7c3ef24792f363a690c095eb2bd45294ad395a625925e1c99312b2271448689ac974b14bc21a4af193160edc4de4a4f947a27bc525d1350ff1203e89a89ee8f1f246c50a470d8e964aaa05fc1c5256901fe273846100b5017602e874f0e9a2954242821280bb17ec31487dd00ba001c961405d9d764e5402e8213101e442c242807f1f0901769e08629272a3aec08980070f1e1934329864f008208fc2ff84e70e1a1d94475813d15d2292c528898114162674527800f00ba024c05f8d7b21ce27e2527cd6d035e3db2525d3c11d76044c2ff862914951e3e790878e94971c3c5c4837a901f4f0475d8113101d1e3e9ca874b0e864f0475d81131496289c527878f13ee203e2ff8ebf0e1e0dec09e81650b2a16b4066478f92fe18a4089880f13364cc43c7480f800e294c092880f070227323c7c11311d601041f2837b0e1e1e3a407c323076e0b1c5ce880f1f162bc42008f19033205c46cc4b678ad22b625b2c3670da92d6e31792d29663167433a862b166245ba5abce51170619fc33e8d0b02f6144466c889c836f19ec0db4b3d8d3a1a8c32d8564890f1f6c1aa818d2566121c9744b31800e2852590c08724352c7e73a8c691efe1c4a58ec0ff1511128e0498f46806b00cc01a877e86af2bb437282130b9221043fa821306ae0d342514b15982625da589c6e506a63d6442182bf0b9a1e3401f935a962305dc34044a389461212576ca6d15ca47143fd4ae594da28f256ac935061e263a41ac835124e2594190898495a725a41db89808953263c254898a8947128c98a4a6d94da084a567c8f724e529b6567859114da1fac6ae4ad1827a099c176839c959f29b46ae92850fd61652536ca6d0fd607642c8843b154a4592555c62916092a9623490be94db084c69885d1217e2c546874291852207ca4efc7791c0925d668989ee920f2874510871f144520d6995919b12d1132e2658dd683b320d448381d892e3180c50f40d981b20c1a474cd0514011b068c189f883b32ca40ec43d383be25620ecd37d03b21b941e94665a0c21652180cf3d12dd07660ec830115c220d41cb89071f3e0f4e99d8ae483b30c04570883502762f1c1cb89070eba4cec3ee87d90fb6076404883d3147e3a9c4b843d3860220d43ec89070fba4cec3ae8bc703b21f6c0488ae1072e0f4c5368aa487a70c043a288351f3e1f6448387dd26761d745e381d90fb602445708397024a04cc9a183e717a61b0447483d30cca24aa0ecc5950b9a16643f785d1003e3dfc00681d88d83496c5e9871d13be04cc4ba836926861b040cd824f15562594332892695570dac38e82fb009a3b0435d497592ea277c35289c712762c944f846c18d822aec6ac4133930604cc4d14aa592e228fa4bacdc512e92a861638992953f26dc1648980816b02d40074a99a47e25da4b8c9c51a32287c7ff8a1091a7234c50048e9930224944b8896f12ca18fc5c345198a3208b445d88e9007219146e04a958db24e820f7c2b707be107a047c13d011e) (q (ReplayFast.packedGroup 6 0x3e342d4452d84ae43cc27843f18c0e287a18ccac1143d01a681d82c90e2e01a42e48cd700d20fc442287170fba0c642e483090fea14b44c983c1242a08943fd91d70e3a1c6438a93151a2a29d2296c5c9108a0c243fa87dd1be21b7c010848706190fc618c871700d2172432a82d913921fec398871d138637942968b770dbe1f743678835038a0fc2296c2d9157606bc36786df1a990c6632a89c500d21c5c16487dd0b923d6462c830d05c2017c242430d85b20c644a3830f124501a638b86550cda01a44e085bb143a14b455d830d12aa1b943ee8c5b15a90c3618687dd131d14b60d781b90a5a25522ddc66d0caa01a44e087170dae1f7462d87db131e24d44fe83c1202901a633687170caa1fdc1648bf90ff61ff438e84fd00d21ac42dd81af04ae2f644a588731156005c0fb852d037e36740cd8e6d225516ee33680690ff61c7438b865505920b9402f8df10b3211a44e286d710864ce415f801680d31ff43fd84fd17f219b43cd82c9227e1bd40348f8f1c560f043ee899080d31fec89f86f50ffa13f45fc8ac10cda1c5c32a8dd300d226fc4398861117622242dd81af037214b44a945bb8afa0b2455d82e5104e0c3c70b40698ff644fc38e866d0e2e0b241b180bd14de0b9402f85990b76165403485cd08da39d43e191ed005a00bc57a85ff107a14dc7f882431d2d29be3fd87fd0e2e374c37a84fd17f2195416481af037206cc43988bb041a03e42fd8629175a1f744c2852d128d19b6984866c91ff00cc082466d943e20143fd871d0e2e0b241b18ac11456005c36f87db1422148c2cc846908c223fc36386cf18ea19b49af48ff8e2e2b043ee8a1105921fec38e85230b32490460180f922551c5e10989751421195638b88ff0d6219544f783b114de0b246c786291a5d29be16487fb0e3a0ec490a82250e2e23fc358913f0fba1c5438c8785086a16442cc85d100be4d54170465587f60b242be8dc9164a344c10987f70caa28341958c1291ff1ff43fb88ff0afa084c40748ff8ff61c5c3cd82c9076238ac3fe84fd236a04ac5378873121e1cfc55d92150dfa22ac0cd81bf03ee00a447f8c4b8ffa0ec48da812b0ff613f416480170fae19d42f5862294df29bc3fe87fb0e3a1c5c625832106160b246e7832b0fba26244c8898f0ba22b044c68c958a461652625c32106161fdc2be8a6f1b9e0cac10983ee94df1f7482847178ffa0ec48da812b0ff613f490a82c91c561c5c023887310de21ac45588bb110e225451c8a6f18962aec19080731a2615fc0828033034a1f5a625c19b037e0ec416c836303ee3444906471785c20b9418f819b147221cc53787168a5b3d643728353057e17442e693c28a47017c29682e489e31ad42914427884e3682217c4290bde3944278842f19b92fee6cb85850c323b0259bc99d0636258a2a1c5430c5a19f2597c1dd05f92c5e96384df21811b1e363939295eb20f406685f88ed31b349df8768959f18c45fd4a4b8d52207e16a87d68f1f150c3b9904a8e2f22ac0df46dd84ce377a363c1c5039e1b1a074ca3901d227bc1098a3d14561cc452545d394722e8451540e9947e1b743c7871701d21f6c10985d3196a4b4a2e9c5d30ccd1c5e109878f0e2e1b7438686cd08ca2ada3c7c81f01d31e3c0748213147a28e451b8a1113de183459b47178dba1c3438b4a4f927a27244cb92571409207e971870d0dba1b342328fb1135a1f7475289c48f2f3dc401f84348f1f1b7438682130e2f1b3c366890508ca116c13240e98dba1e3c10980e91b564c743a589050d9a1c5c38c40e98dba20dc74d80e88f1f1b741c4878f189629b23c7c3930fba2cbc36e83890f2e1f6c51f925b159e1e3a3cbd31d0e964c94366843508ca116c01f8f7104c91db60d0885a8ec7018442d46e38b2a16440428baa88e310ec71b42658e2a1c6429884e881d303a413285d30fba1fd43ec8471042612144c98a3f138a28f41758b14897732543cb44718fb228fc3ed87dd06b3284464d866085133dbc50040e981c60d6499980e90ab61f6481d847105121db49094471a17e45fa219cd3104250d6638e80e90ab6174c07183591d6a207c6f88a4e85132bd43b140e98ba61a642e987f50512174c0744289996e0072074ccad0ba61f6c7dc40e38dc621042b08d9101c600bc285828881c7364407184bb0ba61b8c42087f50ac23a9c34c80e9030606246568557008210cc58b875908e1364642085610ba61b8c3fa84bb1d6e32de07486a281c712ec2e986e310821fd42b08cb70b2e038c75b4cb790821b8c3ed84bb0ba61fd42b08cb70aae038c8734cb79d5200fc29a90f48977158442086e30ba600743ed84ba95eb364457a8a3f25c615f436e8a9704261f6c5068cb725a5364651e8df1147236444f84af5947e2d6c2be8a3f147236e457a8d918e42293a57aca3f1b221f7436e8a27152e2bd44054db98fba1b745108a97239536ae50f8a6d142228fc6c88bb68133026404b8a6896c3017c5b04d9d937e181c4e64d91a4aa40ea6c1c98f14520fdc5384d2b8ee234aa6bcce7d1cf5355e1dc8d569adf31ac43b8ef71bf935b64a691f88d2718ac31a8692818f0b242be87fd0ff6309473f871d0e621cdc4e180c70262184c172852d137d031e4e182c910d621bc4458887115235b44138d6f0ae6031c3eb4d6d93860b2417082e5064e) (ReplayFast.packedGroup 6 0xc3c190832513ea26644e5895f057e1b6c2cc859508c211a4233801f276a088c3cc81cf038a211c0188caf0bc2366c05c8bdc85670b2417287fd02622aec03482b30afe012c1f68073065228ea216c861113603e42f58e0b020a285c33a813f017a17ec75f9199019a010405c8edc87db1ff43fd84fd018e0b244418889112a21846e982511c5628d41b783c50bd60412159c2c905ca1ff409887fb09fa2aec03487d705660ca40308a311d964202159c2c90ff644fc37a82e5056628aa15ccd1300e50ace3fe81310ff613f41648dd31b9a2184439889b111222ec413820d0c1a0ae20d2ca3900fb031c03482c90ff61ff46128e7f09fa01f42be81a50bca184c1598abb05ca017c543886110e6222445d88270652294465783ed140e2b5c7148f3c85670694063879b184a39fc3fe87fb09fa184c43988bb085a17ac45582c90fae13c40028a3e834b01f42be80c70ffa1fec27e8e7f05b20acc0d281f7064e37e464983c38cea382a0d2c2b3034a1fec39887fd1cfe30942f442b386c60b643fb8069018e1e6c3fd871d0e621ff403e857d09fa39fc61282c9142e46cc51891c3017a19bc21b86cf0d9a148c0d784691bea0b94363813110c221cc7058889117619d441380c30b5a178203ec0690aa2031c3cd89f50222222c44a8feb14a20acc3fe87fb059200141e182e50afe019c15c87d700fa0daa2a8c2b3018e1e6c3fd87311cfe30943fe81a50aa227e400285e9878604ac32e842d03363c3c45b43c38ff61cc43fe84fd1cfe3094164886110e614b444d88ab11761f5c0df842d00a60f0a2a8c1a50ff61cc43fe84fd1cfe30941648feb022221cc44a888b115610b415c82e1064e06fc00083c383364b9215ccfeb0ffa1fec164857f00ce1f5c082814b0571069606387fd0ff613f473f8c2505922aec172832902622184439889b111222ec413857f00ce1f5c15c8a3f00fb0f0c1e281a500f90ae690a91b511fe0692159c069018e1e6c3fe87fb09fa39fc61282c90bca344c309876b13f22184439886f111222ec00280cb15760b94194882681971ff430987fb09fa0b243368550818f01a43fb82c905b20d8c003865505720acc3fd87fd09fa210c0638abb05c2324c12b886110e6226c44488bb019630342f48c25085a011c41a81051a2638740618c0a906b00cc1d787ff95b648522f4ca150b53344c4f940cb800e195415c82b31086031c3fe8c930ff613f455d82570052244443786750afa382c06589c90b7616a439f40cb85720acc3fe80070caa210c0638c930ff613f455d825710e622ec61280cb085b0b241b5865d04f22b6a065c2b905661fec00386551086031c55d82570ffa324c16484fd0afa19d470585eb0fae067467980070caa0ae41598843018e1fec55d82570ffa324c16484fd10c2222443988bb05c215f4612882713c210b445584f10e622a1c456805f084e21d42f48e3d054a344420283ad019634a22f4c9c3161a26e2216c2b905661fec00386551086031c55d82570ffa324c27e8873115613c42168dec818f1ff43fd871d0fee0b641918cbb06522724606892b0e62172c4e18a590cde26f406389b88aa314b43eb43ed9d7a1daa159c8430caa0ae41f682b30fc21f7c51c8007142239fc3fe8c9305921fec27e886111120b8443988bb1a26209c061886f157619b43eb819d041a17a49a2448993e61cc44f642b390660c241938959091226cc1ef82b3083e06343f0929a89130c44419800705b21f8494d898d1656344c2a843ed8caa20cc15c87f705b20d8c61287ff06120c9c188832912ba265c49e83dd031a122489783ed1366010499e8cb08fff001c15c8c25142a2aec2ddc7fb0ffa184c48042b98caa001c164879b0ff61ff438e84fd106a1ffc37a872f227e210c4a38abb05c2324c27580291222249415c82c90b7627a42bf80671cd61f5a15cc72f09fa0ae42dd857f13d1249632a87fb0e3a20d43ff86f5227e210c4928947905e0c241938959057e1b6c67b87c70f1601041f08f4c924b1fec2be872f0ffa13f433a8abb1926382c480c4eb0b7713f416485bb0cda1f5a41ac069106a28ea421c069147520d64e288350ffa1fec27e879b05920c8c5a187d705c2324c6bc8f8d033a21bc7c786ab0dfa0dbc023885a8b771ab439785ba906b001c41a89bf0ae21f7c4de48358ffa1fec27e86550cea001c03482c9106a1dac1918b4305c2324c12b857f108520d62be87df0caa19d40038069106a1ff43fd84fd06462d0c64982571087382c336886e906b285c2b88a06853744cc14d47ff8caa001c03482c9106a210c89f8a13145a24043ff8abb0c22184c0dd886f0cda4d1a421c655105e001c03482d90f061c4c4a380df1962210c32d84b5056e0c2421a86851a0a16441a88924928f0ea4716921490871e0c41780df196237740f748358caa20bc03482d9108606bc55d8835120320bc52189010652063449d49238f061c52480ca43064e0c441948959132a24ec1ee867090871954417884307c20f7c02089b319ee156448048438caa20bc42184ad104a1e2402086cf105e061486648438caa196c4d9878b0da6001c21a8713146d20d63c18715120a1f0e36d8fb68e2f48548da822901f62c7236bc52f086a1b4a2ddcd3b0dfa16ea336c5eb1a7e066c32e46558632043a2ddccf306dd16a616483231686))) (q (ReplayFast.packedGroup 6 0x22e2025d38d1ab9005e88587588003031c0008a3e800b171c7c84001800a07dc0258feb0001001602980050ffa0b647bd8cbb002e02e408f404b80a601a400287fd0ff61c7403f82c906c607dc000861d0256324c309836b0cba0ca452e8323137e066c49589bb1382172c3f189bd0096325493740018ff61ff427e807f04ae0b24430852d11360002029c069000a1fec3fe84fd00fe095c03e82c913960ec490a91b5033604ac439886110d6243c47e80cb0fae17ac6a4805303ee312a065c2570d6a1bf439f400580fa0414002807f0ff61ff412b84fd0296053490a819b019607dc0dc8f8f0dfa01fc3fd87fd09fa095c43580c705920b642dd87d71bf235241e140cb8ff61ff427e807f04ae21bc164852d0196014c3eb414d80fe1fec3fe84fd04ae0014082814b10c22324444806901860fec16483c1093614b419a82e10fae15fc79f414b80d201f452487f705920b641b181250c3a04ac6498a2506d60c24423818d075246fa082c00507f601fc0d7807d00d20b243fd87fd0e3a095c27e81a5020a1874309812b192602e41b5865d061225641d4819b057e0c941878a0d086e1f8c1118b4d13fa00444eb804b143a06fc36a88ab087623cc79441058ff61ff427e807f04ae0b24430889b029a005c0fb852d00031f5c15e80530002066c1b4836f078a0412029c07f0ff6095c3fe84fd10e622ec43788a910c2226c16481bf1692083402981050066052c3ff414d80fe1fec3fe84fd04ae21ac0d28005059219d4423818d017214b43eb89590ce20ea490a91b5033617ac6a48e0a8097095c5a486b5041a1f5c45d85750ae6217a002c07f00fa01a4164804b149224f400287fb0ffa0af41948e39168e278412b84fd10c221bc0ae8e0a809709440a6801703ee012c15e87f70ffa0fbc2be801703ee1fec27e807f04ae0b244998a0d06522d1c4f0886110de057614d889b11522d240ae404b80d21fec38e807f035e10dc367804a82bb06fc617815c809717940a682510ffa1fec03f913f0dea012c8a886b90566185c57d8934856724bc19489e10535012e12887fb227e1bd42f2814d002e07dc3fe84fd00fe095c164857d05664a6c1708c9310c221cc296888911761f5c413804b05350ace2be806904a21fec38e87fd227e02f437a814d002e10dc2f282bf09fa01fc12b81af05920cf410d81e900860a6c49a893717f206cc35a886f10b61f5c2b987e312610a6e3fd87fd09fa01fc12b807d05920ca45a3886110e6382c7c7889b117606cc1068c2f0209053603487f704a21fec3fe84fd00fe095c38e81af018e0b246578a250bca10dc6e48bf913ea21cc45d829b12be14b415f87d7029a266419e82230436007c0f48df714621c9c0d98b49017a0834021842c829b01fc3fd87fd09fa095c430889b00d20b641b18c0300a604140a68bac85370b640fb8df884a301a451d82b9056619d43fb83630ffa02e4128811f9926047a128c84705b20c2494d825112b1047e164807f0ffa1fec27e852d0fae095c33a82e10afe0af470540b980fe1fec12b87fd09fa01f41648b8d023e0c9c8da82e119263e3c05c857f05350ae633a807f00fa0b2442187fb0ffa13f412b82b9171a047c1938c9316be3e3a15cc06905720af421b8932857b01fc3fd82570ffa13f40658d5e857301fc3fd82570ffa13f416483291c722d1c70580cb10dd0ace4238559056619d415c80690a1e00f403f807d0ff61ff438e84fd04ae10dc50b86131a021c5c5218f8f187e06e43e582bf12bd0ae6287807f00fa01a43fd87fd09fa095c21b82bd0afa0ae449985bb0c263e3c43781b901950ae603f87fb04ae1ff427e82c906522d1c15c8e0a857b01fc3fd82570ffa13f43fb82c918260ca471c8b4713d20ae66808e1885671564423867500fe06bc42187fb0e3a31443e282bf0f0a14dc89f82b3272601fc3fd82570ffa13f43fb82c91826303c1948e39023e2d1c7f98e0a8567156442382b318a21b5415e8469073e00c2159c39f0eb10a6e2f58e0a84a30afc703841f053606146848041003e4ed205ac55918a21f3462987ac80ff0b241728abb00fa1fec3fe84fd02620acc358807f016a21847c7889b1112210c19487d70dfa0da41b7814b008e0ae408240b98ff601a416487d709361bf490a40b585920b943fe81310ff62aec063806904a238ac1b7814b008e02d430693b9020a2264463832114a20f041d880b886430b243fe87fb1c5602d49dc86170afa0ea4397824b0566069455d80c70fee0c9c5a189590db60c9419089351276304c495883926de2514020432187520d8c8aa83211b7a273a192c32712b20c4419240b585920b943fd825106de011c07c8e2b02960ea439782b30ffa04c438e81a500be2aec3fb8843064e2d0c188832912b201cc4418895020a179456080b5064b263c4c28c67253502d605a892f13760fbc190c2bf061f211c47740b58db60d8c36786cd038a11845ee8473016a24d449d892b187e211c22a40b989360cd203fc2b305920b943fe81310ff613f438e81a500be2aec03e80c700d20d8c2bf804b01721cbc1288e2b06de052c07c85eb020a226444a888711f201cc31180c306520c9433a8a4313ea285c4af807f086e37d49c98aef0bf607142f085b117b902e6025857f0d6204c427e871d00be0c244308f8f11121bd403980c30652) (q (ReplayFast.packedGroup 6 0x1f6c04893150426329a05cc7db0122172498a8637069a02e428593131f5502e63ed80910b9218dc00e8f2d090a084c3ec8d15017a048c33391f509be070c7d884bb17a10226025801d0fb63cb404885c9262a12143ec80890c6e3eb405e812323ea137c01881c7097635f2044c04b003a1f6c0489315090a1f6451f897716ee26b409e8fad00bb1f6c7968091277a010411f801d090a084c3ec80bd0246471c58b871509be47e436e84bb00b1014e02587db01224c54242805d08d21b749c9401d8fb602442e49315003a01742478de508d2252c0298c5d120a02e200ec7db0122172400e832b0dca351c134834d1ca900763ed80910b924c5400e8da3057a058c891401d8fb6024498a8f2d1d52172400e85571caa39d431b883d187e323a025c04b0fb64e22025c7db0122012c2e68adf0fb2098c0e587d9147e1f6c048808906a6280450f86350fba0dbc96042638fb6280450f87d9147e18d43ee837d258109668b89146839737e486089ac81131f6c048804b1be24bbc572405b93821a4c4de404b839609ac0e5804b2726072413081d3039e016c3ed80910fb228fc04486c52256118402c91df0b2a26b43f583151bc5072e02d804b0fb602440e582590111072e025805b0fb602440e58259a25611a45eb41cb8096016c0e587db012216642c887ed0ba21b444a685ff0a0a1b720e5c7db0122072c12c85ff2256141496442598fb6024431987ed0fde3ebc12c8eef0b322a3c02c8af5191617e212cc4690d963eaa0e5c7db01224e4c0e580890d8a44ac2308d9b1029022680186cc80b7012c3ed80910e1a4e4c02d80bd1e6a2bd426f803104b202240e582b91b3607d42fd42598fb60244025870d00b63cd457a84df017a4e4c17a80310fb207548d290dd022627ec105405b80961c34133939280971f6c1f6804b00b61e1457a804b00b639d41f6878504b200bc2b187490fb602442c887eb0fda098c3e7425987da012c02d8c3f0fb6024441e84df1bbe0d3a02dc04b07da1f6c048842904b22bd42fc871300b60cd4646425980960fb412c913b0fb6024468c87d9147e10a44d683c11cea0d3c777808515ee353a12cc74904be1c5483382590f961fa43e444298fb60244496913b022617fc09e834e8097012c8bc43ed8fb21f6c5008a1f26ae1f6450f87db140228fc68c8b07138a0dbc58589ac86df1f6c04887d9218200bc26f85ff21ba048c57a8c750a66142c557859914d60162025c7db01220764536804b0fd6164473a81230bfe1d4c319435396263d641a982bf0f0e17343c6434f8b3216542e68e74866b00347bf42f58d8e073c0e281f50bee00c49448bdc8173099438a8c3f01722a9c4a241638fba058c61f42bd86563be407142b38a6e19ca0b1c5d7004221043ed81d90fb21dbc0c182b30d3a1f942eb8021090e060c51f862902ca058c0af80ef23f2496c40842b3830621042eb834f266603d43da81630d410a9e2ea8fa2824f0df409382b30b3a264c19a80c306de20cc15342b39e260e4c1598bce83df20c40f740f1972a31cc07842b386fa001c093859d13260cd406182a7947e26b410ac2cf14e22eb41e08d0d0792148466a804d1805049e1c98993024e08140618491042a001c1fd82a706fa26b2153c36307de0acc3fe8be307de0f9c50c8a0913ee0fb45134215956e156c60d41279e260a9c0938993066a015c06183fb092228fc1c98433057a320410a8bf705ea3b64270842913d627dc5b9863516e2187430d877b1dee379c48144299db22fdc5bd8b670ad21ab4431887b11c610a442d42f599020bd44f59155144d0bd63ea863515d60bd42d342bd87f610b415e82cf06fa1ff44da443387f6124455b837d09be10cc21687fd057a0b3c4da4433a4660b3c1e08bad06d618a407c85fc8853027c2d042bd857a1ff451342bd9db20f246c2887710f6299c46a888f057a25445048b63085215bc6d980a5165d10a62c28ecf084e13ec22942bd9db20f246c2887711aa2dec7b38569170618d42148ee5057a114a216c9e713d627dc5fb8635083b19ec5fc8dfe854f049c4c98205196a0e4c15343ed9b3e094c5ab42a7947e2eb41be82b2840b173c0438205156d049e4c98335031a1754093839306de211c96b834706fa1eac20e83ed012603c402f82a70d823cf44f442a796ce0a9c4d38f1d13690a9e5fb82cf175a3b6431f82a710ee044450a441d9436294c68989f887db34347a389a686831bdc1e44127824e06342ea8341156d049e4c98629064a0fb40938f6314a62eb41be89b487db0c9431489930fce28fc5d688090ede2adc1be87fb209e1c4421b8c44878733345814335866a0c6c4c9436f883a29f219ac05712b10c960c68cce8643172c415853b25ae16446d18eb107390c3e36d81d107222ac2109c2130b9220dc21942699082084c24285c90ac23a9c13481390d163932172c2d127450af66bd809f16ce203433d82f51b0d0ae66cd8bdc8567268c4da8d13134d045653989728217090411c81150216137401842a78e0e282214dc7311439094630f8cca834b16642348eb482bb1e24325414d857e0d4481f414b801e00c2095c5cb21ce0214875411f80da2c8a082c4590b21032e98e874b0d9a4c942818eb4818f3a1c15340b9a2b2321a03fcf270cfd01f63fe86130c2221ca034cadf0061014e36781c5039e) (ReplayFast.packedGroup 6 0x12c217dc0a105f6054c6bd45a18b1239cc038458395b23154544457f86a201dc07645758c52207465a45738e321c5485c85312079155e2c8859508c64a522a9cc231b0a2c0a20ecc23083906960d2858f0da50b563eb82d705a915463ba8a668a7b1a9467e452d8b2a16440428469235514a62349020899f1d842674527876a0504200414587fe051420245238a5a1fea1f0c3e101bd13ee0be840489e30c5c1db8f9516090c7e51581b9063e13c44f78e7b0b0513c673d82e716c21afa1efc01d14750576593818b07be1e2c51e84fb02ba30ec59c84f089f728f43ac838109e30e44256c4fb13590f7e41789b30f5a32c21eec82f056e1ec4658415d905e001c5158eb902ba24e40c6826b0062157c6ec8a7d0b96170c4ed89ef101e354a0aec18b0cea05740038a110fc21f7c4c98ba91401062e1eb83df07c20f7425689ad0082264c0c584110ab20b3c66c8759187645840038a110fbe1382256c3df07c201042ac89b3105e1a7a0aec629095a287c4178cb10f1201040c284f1143e18a451e89ad02ba157c55b84fb800225da0aec4ad105e057465844f1a3c61a7a270ccfd14011336013853d1ad61ccc2a486050f5219f434182750c6205e460344c38b32017c5b244ab947a12866088a1e89371f444f785850b0e109c2248a810d5a28da247c1770cfd121e3bd8a36890b35b42ca44758c36176222ac04505f5060e0c180af01e90a4631f8ad9082e17c444b810283e707c40f98291052632a2189c9930626256221bce5119b62dfa023c0470252040a219d0131efd10b609c8194885335cc50842d58fae1c0c38282d5099a131c1138a7e882f31ac33d8a66881707a488443f59d961afa1f6c79d0d05098e1318a2287d7043c51f436f8c562802104c9c9062e265a0e2c393070625dc8438a3b038a3d8c66f9191210e2ca410489ad1bf2007c375836e87cf0ca449c436f872a106c20b9000841346445948a39147e2ca40d580c31ec60fec50f89db22e228045c88afd025e2b5c40487791e62379a0e2ccdf210e2ca43a5836f0de60e5c2058417158611a471b81af264a071410484dd0b32017c5d78db1060e189c17341ab8b7a0f9c13491911ec6421c8ab91a506a2337c84385910b2a106c561845d08d2140c5d78719264a06ac375821a87cf1abc56143a7810a02c21b7c74b0d9a0d662348ac286af04f41358052864f0c9c764434396b2288a058c351016109861738e7b00be2e6435f422180360d0c130804103d608840344355815e298a130c01b06860d54018852708b208840f484731a1d088610f826104410d56231855309850d4e80887fa81e71b9c079434f967232c21a6d1e323810d263bb8a66866b00fc01d80cc81a703440698877025a1eba195c62110d50c56499862b12690c3631485fd19690c160b2905e85eb0fac85c83f4857b1c7c4e142b982ee05c41d342b3838648da134cda314ed098e5988a0484a733cc1b5421d8eb64bda109c08706960744177416388d2058a077cc7301dd076636d83392135072e56886d2838f2bf49248b6a836b38044c04123824601020b1c7570da904d60da8f6c82470f9412240b7816e2f72074c72f0e5a21aa071ca25140e456c3158007142d02462fa85f31a7e1824437405d9972257c7d08998809705dc0b88de0803b012c50f801d138a364c3ec8d19160e28fa00ec7db1402017451e80910ae21f6400e87db009632d468c8b870fb228fc0258a1f01220fec00e87db196a3464303857104a6107202ecd1900ba0b3c4d68389153101763ec87db003a012c65a8a3f0fba01748a340bd88ea27f205cc2ed05d6088a02ec7db003a23a49ae87d68097017405c8e9b1ec645843ed801d00960f9c3ee838307262f4c3eb40b98172007402e804b0fb628044f78a3d101e25dc59f8939152e02f44ac832b0dbe174a05ec9ef1402203c59f893903ee2a5c1aa880f147a27bc508884507ce3c742c2805f08763a54182802120ae4ddc51c8fdd145502e602e87db003a012c1f387d90fba02e40718021017a03a460a8d9281d31f6400e87db11a628fa05ec05d0fba02f2071c0e30fb2012c02e80b90fb6007499a8a0113b6203c515844d1705038e02589ee817b175c24340b9869212ac7ad80e88113326c79e404b8096346496b89390fb6280404d801d14221f647a38a3e80971f743ec8a3f1a32012c04480b918b2271205cc7d9147e34640258089138a17242ca804b00be3d644bb87dd061a3fdc68c4091803a2842044c1d9162a28f202ec7d9147e1f743ed801d06b1014e328803080971f6c500804b0fb2007451f87dd19363cf4508404b803a34643ec8a3f0fb6012c1aa805280971f6c3ec8a3f003a234c969804b03ee172442287f500ba1bbc89387db0fb2007425088450b92022463290b9056649d42c840898b222e9493a405d809607dc3ec801d0b92346451f87db0fba37c4010848700a728045088a571271012e4ac85c9108a1fd43ec801d094228fc3ed936d0dbe234c9528b1f262900763ed809100964c542e4801d2256014c135863280a71f6c048804b262a007489585c9090a1f6451f87dd1a2a14a402e835700a6038c73a821d0bf1017609a8de521d62a9c02c405395da00763ed809100964c543ec8a3f003a014c04480b912ee02f4091805d1cea26b42558bbb138902f6029804b003a)))) (q (q (ReplayFast.packedGroup 6 0x139e2738a1089bf137c50840c98fa6032221bc603086d07860f082e082970c440a542f581ba1e0214ac29505e9153e1918c48897320ec33240698b8e01a2136c6db04d912d6279854e854f0a9c25c40f3867603ca0e0c6e103810c2e1858ff681570ce4055435f8dc24d32104c20906bd0dd63a78374892f49841ef4387a4720e1a242d0d9070d115e3008a1083f30c7449c401d803a07e202ec01d00b9038e00e80e2886b00742ef4413803a4932208c01d2145103e00e915687e3007486443ef803a212a1f4c01d13950f8600e884e870f0074521435d803a0d721adc01d06b50dce00e899886bf0074524434f803a213218ac01d0bc10ba600e8a06851b00742f14265803a24fa119c01d0fc907c600e86f282bb00743754157803a1bc209fd00d0cf621da08bc5991e2611b2085c10b143d01de08185f2800f35fc03b8a1f000e2844085cac11479030667e89bc80ef1e0c3f080c1021601dc1a7801d105e32c451d8993138a26b418b8116821720bc7fe4077a5ba1e0c03b871d06e61c5203bc0c1138a00740038a110fbe03043f08c9d140215c44d68993059e28ec03b8a2b147a0ea418b835f008204fc3fd8ff90e7a1cec3eb80c98d4e1aa406440df9116214c56d8f4881bb007486d899901ba272a060c18b105e1e0c06f8cb11bba03040ae8712818320bc3c18cb101be37740f7865b0c5201dc3ef87e1000e201421a810b18761d1c387813d09d2278c2cc800d018207c2085c01d056e18a44178805096a1f1c8f785610de21644060c35108124d1203bc783000e1d0c3ba871300ee20bc06087c30216037c658852f096a10d483d8c62821701dc0c580c180ee20bc3c187430e261dd400391250ab210d4060935100820fa47e740c180ee20bc3c187430eea44942ac8713000e157c27487df098a20947fe86290d0a1c1c4028409000e284440785ee80ef0074060828d04661e0c3a1901f0fbe01dc6d286d30db21b6c010925105d20e1c17681570d8e176a03bc0c1051a08cc33e87750f061d0c80f871302161f7c0038a111906140c132807717ba024c18a87fd0ec2289a18ac0c10cfa1f7c0038a110ed6115a146c7830e86407c389800707ae20c43e1837d01be494436b4233818219f43ef87830e861c4c262800714222014119840907de17bc3fe8be2846700743c1874301821c4c33e87df17721b142f088170b2231dc24240c181821e143ef87830e861c4c3ba8007142208cc36c9067051a3dc4369850307c2037c41887e11b120ea40188391140215c460a83150952405408a43e181821f7c376428d803a1e0c3a18713000e1dd411986d901821f7c2f0803f051a1f8414184350ac6104c31187fc84671d0c11940c18f061d0c3898775000e030436c82338d9e1e5c6d240c18f061d0c389877520ce125c3c187430e26419c3c287df0eea1b6c010823301be20c43f084b507c2362420787cb1ee2090c20886d3018203d4908858f01d908ce3c187430e261f7c83384c50eea44944148789000e28441f885ef0ae208ca1f8c00714220fc451e4789800e284418c8be28f0b1f7c3c187430e261dd4003852f066a10d471047758e86248a3b5cf3b143d1d8679d8a08869f20bc1a747539d121e4c4f08e35036629fa3a4c63910f1024667980908e833acc4e1473f82ee4922396c6032751024604886050be508b66b8822c8e4f0b1c6764717937a08c4495470d9376180c4e0452b8a6e14ac34d470794ca1642382c16700811bf65458f068ddf33c451546e5a6f64b4a091c03d0076048a24fca1f093e27ba36fcc57147d076e0ed85948dbb0c8c76d45419a7a1d047638177121e0eec1dc854100711b2e3ba93848d8f1d0c2fb461b86461ff43fd861d0c361cbc6ca8a87201a0ee433646c58e861c545dc871320ce449222ac3231cd2215c3c98f610366399c68142ff90ee0bfc5fc8d3910d50bfe97d827fa01e307a038c27f1106012476380708093012422a427f90fe21dc72f827f05fd15be2c3931f0ade335235cc3b11f26225c543824d1c491ade35384808d430ec47ca8d2e809b3e5c406404b859e0eac5b7836906d610041ff824d009a012a349c7d11da51a2e4378ec1110e1682228c81b08a119f63c18829217e0e345518c8e8ac71e0c41488250f96459c2eb85628ce30b3442d466d8cba18e453346678c7600d4404465d90da2022325cf6b06d118ce33d85528c4716441f7412f859e33ea011c323004635d403782e70faa0b2c16685890b0e113421f812f10a6101445282a5037d13d61918c49089a329475685890b0a019c27a93068c433cc420145ff9ce601bc49045fd9cf2313227ccb7d1ea6162427c844710d6216c1668d748bef3ec42f4c4690da60bb42cc45d98b6e43aa2cdc02d0b9602142cd86e308d9155e5a582c708020b8429380c5008a05f4222889e820b04142ab44e3820a47da08bc3ab022d0d5e7b285c706ae16520edc6e3175d045e1678be519560da40ed811684cb4bcc132414b858e3b62085c23f0472042c02084d909c6052a2ebc5090f29174e7ed888080a700bc02985910a061c622e8c12f1c15173656491f6874f0bb42ca4355831a172c110cdd9156d06062e783a7044206041aa45c9876a299a2ddcf0b10f50b4680c82d105f116c67338d6684af1e9c3d2825709ee2a1a2d6c4470d6e0b943eb44b19ba2) (q (ReplayFast.packedGroup 6 0x1d7c23481cb0b3106562e68030831f137c37740a18b6e16442e68e750e2612ec85c818f0a55002e05087e10015048649a8ac51285002e1c4800b0fc6028205ccc3f214d002e18480a107be048426781a51d6a0bcc28184630b2200b40ca802f106e0ea42948307220607a48fa800b043a10e416184a5094e02e2005c02d09b6135400586010e0914a60168093209a14a437784d703ea17ea41bc837065e016c40689ce906f24d44a18aeb126114a6294832f0f8324a44988f57128514a602d8cbf1379140e00f831508261734328846903d2070c055821902ba1f0440142f385e6087e18a859482433ad40d2802d01420c2459080870712445c10f81c30b32140c22e847317ba05540768207060e1f8485688e5024203342fc421f9d6a021c1ef81a5222e028459081af0a520e2410f91110eb6166421d85030b264a344e1914f264a271a2c9c9cf065a258a242c4630b25087e75a852901422c8404381a5035e16643f0843b07c23e748c341a5a5ae0e2495e8eb507be133c0d281af15a2074449c8599065e140c2859223264a12120d2ceb5005a00bc18480a107be133c03492bd043e1d7c0d290ea843f007c0ae8835043e07ac7bb4835803e057411142f38b32118c75a40e389b647d2050c3df01ba4b5c88b80e30712028441b84d3139e26f465f810e814320e406e911725ae038c1c48f13018620d426989c3139e26f44e089851372267c08791110142027c17980c10ae208246dd8d9f198e2bf241cc0dd222e4b5c1c48837900a496c40680e381c6016c18b84a886270c4c4ea83e8906b03744e28213062520a696b8f1307c2104c401850b1d69209e0c685cb1bb120860a98fec903f05cc7c0481d903625345e585fb0a06440240dc5950b321a1c28185f88e6b1c7439a883f10051cd659488050e3a103c39a8ac3135e28b423484b68e6b288452087f30e661cd4402871d081e26bc55d8ee105922ec471481b31a0222d4094820c8a8327744e3880514420f843cd854086cf0d9c36948178c62299a2e4c3b30b91204649e8b5912750d0e51083431439203e4e182bd0d751ffe72580308feb33bc1b589a48fe72b143f98ac3101a202c31485f909be49523f9c80507c22bdc1f9c80304d617e41f985fa8fdf13942fc421b8432086c373801e8fdb137c38c47eb82261fa464885f28fd3139c38947e789be4bc23f2c7ab0fb61f7626f90c08fb74b1c02085e10bf10d263bc83488fb318a42fc47cd8f9a1c4a3e7c713125a1f3626f80308f871d845ef80ea8f77006c370902e8623264c1ef831112ed1ed62fc84df15851ec601887af822617ea3d6c737150d1eae27285df0bf11e6687580851d790dfe1bf838121d51e5e57b869e818f18ec31c88070f4e38147438c05018d1e56317860708391e3626f85f881eb03d43dd869c8ed30e5c05645559f1218d42a58e3315fa2b5c6bd814319a2277c6f345058ae23dbc33d8ccd1f4e374455e44219d1a45b217aca390e4228f200cc5551042141481b866f02ea4a2421084670dc21b440d78a5f00be39947118e8d03ee1da44bb849105c60b1c16582cd10ae219c00c82f50fc21e5a3b4c50508ce1b8452f8e651d1a48843cb45559c461b842338a5f0aa914167328e230f2a40dc4a6878d1d1a28fc37084670cde1da4282830d25a51e5e51f857525a51e56370846714bd1e360878a3d146e28e43908e8d095515561ef837b87ce25da162c2e9065224c20f6c37b023217cc020855503da0b1414b42b58db60ad43e340eb8be617ea06cc69f0d3243bc07580d88f17207c78447898cf635ba260c4c10a6a3ee2298c8470ab214c41cf91e885270adc14987ca851f0adc14787ca8f0b04642f085fa8f0715642ef869e891b1b6c42382bf09191e0631485fa8df70dac1b480ff01f61bec114886b1022190c43b4775952a2ada2bfc45b015a061c2bf476b8db62f7a116c27904591d8623086cc8e9f17cc5e5470f9ad247d2378cab708d216445dc86f08de7119c378c7e30629178e26285f88ac7178c2b180408ddf17e49418bca8dd735845e491bb0bf51b5e6b085031cea4a7c2fd8eb5194204dc5ea46c78b9e2b7a342c245066a17ea33ecd9f01f62362339c6ef1471023604682b28cd324f40bc8a22857b272415e89c68cbf197c5024665905e32c232fca030e422822048c62b0d4a15c43eb8a4b05ae367c7348b33012117c6501871f13fd154630a89f2875f24d479d8930814714442b8847d11c6224c0518de90be1071e2a58b11038e1dcc5b6436d8c0a197a15cc7250e4605dc15c8a870aa105ae57e81710a962c440878d35100a3d4423c8149271e3ea41408fca828f0ebc07f836d06d60ffc200824d04561f5416b816b028e2ccc2fa46638d9a1b4c37089048cbf18247c0465b8a961a0469a873e8ca74194020464f8a263b945f7888089ef1e9427b87a6886f172c25c40c98fa20322156c62b086d031e06382ac8c9b0b2c374461da57a1fca247c61d091d06de31a81b68c471f4c63045e58bca19ca005c5e5001500262f2800889d3179427444ed8bca13b2090c5e5024118062f286688bf317e450845fb8bf628422f9d1df142117be6cd8a10821b043450841138226284208cc1191421136e26d8a108bc7198c50845e18ca628422efc64f1421176e3268a1089cb139450845638cbe284226bc4d71421) (ReplayFast.packedGroup 6 0x2bf4167814108f2379c6688c331c0902f60058eb5034a02840e5804b2222445c96b8389017a1bd406483a5045605544c583ab13490556087862b02aa0eac0b589868193002c1c48eb5034a0284025911103964b5c05e86f5222e043c27783ff080203244e989ff13fa262c50289a50dee05dc6598c1d05460dac1b4886b020208a2064c00b07be3ad40d280a10396012c88892d708020ffc1c480bd0dea043c27780c902ee05c47a88155147234b414f82a3038e2a2423c89d8838f043c79d85711496264c659809f04910556087862b136205ac4d040c98ae20ffc50e89a91446263c15182cf0a4e1f5c1b580fb019102f60e59117017a110c11584af0e0a2d6205ed11709de0ffc20080bd140627fc4fe8a050f1e1cfa05ec1cb0802043c2778571012218ac05e810f0ae2264c1679346817b05c44d889af135626843c782b9038d024650e89a9131e04bc510404b938a3ad405081cb010e06941c4804b164202443a892cd264902460058eb5034a02840e59117017a012c59081af09de0e240aa80910dbe057e51483b1135102461b88a35136e27945058a47145202443528fcc82ab0284025833b164202f475a91170396021c0d2839b071220a40c785990eb61b5c42185f902aa413419a8beb01da0c1c103802080973ad40509117017a069427783890016496c0258f9d07c2057c1b883ff146a26744db8a0b14520b3c29383690ae21d7c33e87d7049a03220afc75109be17e45e5815f1879012e1c4925b0142445c05e81a500960dc451a899d136e282c1298a4680973ad40509117017a021c0d284ef0712002c414818f0b321d6c36b85f90c52496c41b8bff133a012c4db40bda5ae028605087e1053202f475a82250d5e0e2400589c505860fac1d882d19ca64812161c40125020b0a112c225053302f41c487d8844b27141c48eb5044a002c05e859d09de0a646de83ea85330ffc2008299058743ec4a14299901a202c56e8f3104ea22040bc81770d7224a2112c0bd1d6a0e2400583150b9a063c112883d139d08960cb82250f8220f44db89e5141628a41d6862b1ea23cec7348479013108963e0837121f610020c7c875031e165205ec39b073201a495e80bc82e718fc90240bd82e6089405e4277812e1692113ca4d076226c2112c389242d067e6368a3e82e71f8c05040bd9d6a13bc00580bd01be05b408e8121139e3cf44de412187fe0484200416d92623cf44a1412182da207a08ed0d313ca282c23c863d1851037e48d8a4c817b0b0c92c40a19d6a0694277838907be002c050810f2222048406f86af023a02f41d28f4b045605e420282990952262c5c58571189e2fc41b6411d930a1c5c4e040bd823a02f41ff8401054605e40b881770e82249c49883af0192101c2b882f70fad04768578a2281bf27141c480a12222002c1ef8eb5034a048411280df04563d2c1d2810f02f210144c983b5075626845de8afd0c5a0db206fc6f5021e13bc4c98227023a270c4dc89c1133e152c65982cf06d20dac0cf8277020203ec06f886b074209343d4411d8dea0ffc200829f0546208c4eb8935143a26a408e817316de0b3c435809506d208a60cf80de844f288c85789c8844b04840509111021e3ad40d284ef0712002c11486af017a08944c9822705330eac4264225821e02f41388225044d09c651789b11482265c5028253859e14f2114c10f09de08a41d284431e9608ac4e284af02f2101414c890917662d640d7843b0b320bac4c9883507562522115d047136108a61148985138626e44e389c913820af44cf8b6d059e0b443c7836b1866349467d422987fe100433482250546275c50e898f13520d0c483844105a20b3c12942278e2e2612112c3ff08020a8c14f847b0e821e3c5a84121814244440878eb509de0e6c1c4800b10563d947ce871d0a1226b472689930b6e12ec5ba80b9859e0da41b592ad0456089c11480ff01f633cc265886b0d5621dc3b98702814304847ce80a107c21e6c37a838924b60f7c00580b9044a21fc5144225a4b62b145ff811d1382191413890b0817302840908f9d07c23ad41c4925b07be137c2fc8bcb0c52057c07c80b9044a3bac406887e81430e6c1cc806902420b0c96a8eb50ea206941cd838910ce3af456880a090cf496c330884f939e250c436899c85873ad41c484df0dde213a090c8670712496c0d283df10f20b0c0908ac51eea273a43cc00b07be0e2475a886709de496c50f887910ff273c7ba894290f3451c4e2863b135a0ffc20081770d7121d6375859490cf4af4433486d936e495c505486787124d22427c5991036334a426c92904622692425c9c51472287c4ac8909127121167b788090c5e27f2421cbcb1ac217ea420d25b21a120f69028371213e016a253ca3f094b129c25289bc90731fcc51f46eb8dde1bac2c84837901a28a23ecc52b147d0b0e51482c313811d7e315862f14151c1621d84128a57349c902452993520fdc5da45038a06271c4de8f551391140e2818a03140a3f644d245038c7e3cf469792691eaa26c226ad255051112ee52789b0894f18fc52d44a59406262c5028485876e23da1b8cac51e7a27f2179c7d924090b0e92d82c3143a28844d4898f0d4a0b3c5d68b090fae191432185ed0efa0dc443d822b1a7d0b0e92d8ac4843b18bc8a341cb810e12120d2ceb50712))) (q (ReplayFast.packedGroup 6 0xfc68e800b103a1d2c90286290bf604dc018825d24ee1c52029d2a3007f00ec01f85cb044900fe025803b001605c401f874b071642fc1c6846921d602e42cc403f89aa28fa01dc03b0b96002c8738591010a39d401f86ef02da29dc1ce825d053100fe01d85cb0b2239d421d90e7007e014c13486e30491014e51f92551ede452a01fc03b0b96164475882410c5242fc400845d049a45ca01dc0a100a6002c02580c917da06242cc908d040e003473a8e9714ca097c6d690890486200401f803b0aca179406c4189801602845f6813d202611b40c442078ede28fc0d0cf6f101626f41d889a482e705cc677896f058a0b820c4ca3f001602840c4805302e603220c4ccef12de0b1466240c98016048c1ce8a7704ba200c14c859922020322091c13d026e166473a8bca82371bbc2fc86870b290286005805302e20d8c37a804b014242fc1c684ef147e198408d894d2026022c47580430172164473a8507024641f4020869b0a1e18a433d89c5082e23342d28a00824700f497840b9a71a1a5434886870171046e005805302e2028451f838d0b322eac73a8fb30236128c5ee411b86ee3a5c3b7828881730e3485f894d0b1e36c447593af09b201041f2816681432a4c029c00b00a6028408d8e490245014e02980b902db140c51f40b98016020434382070349014e00580b910061a440b8811b024610ec2cc926100a5048e8cf914b0c7e3dbc7a38c2b0ae219ec34b890b1ba211dc6e680991021014e85f84ef071a002c4a6858f2026022c9d784ed007e143c12283a900a5046e4b7898112f23d544bd40b997fa012c0058171100242fc75884ef0a1216644a6808b024641f434f85e5007e143c12283a924c2014e06f816d045a04844e7404b80960c8402587df00a642d4005881880a7012c1ab804b1eca20ac0298a7715261d4409d8b3d0b9636d2029c04b0642002c02589771eca1c74415810f0622014c85d8bd3135a12ec170899316ea4ab417c804906d602e469d81a101fe120c3b9853f0f45014e025800b12ee3d9429d83110ece142c67089928097012c2e58053023620ec2b086a30312395a08dc0530096046c10b8e5b1cc611645d780850d5e00c40ed8a77046e1c6438a891309d2176c2fd90b923b1085e08d821700a5046e51f80530096002c188811b03b62f4c132411b8096014c061800b062219d44b4897b15a625bc77386c7217e10044d68bd31882046c1b542c38a0621d20edc6c7217d014e0298437009504160808b5280a7012c2e5800b020a396c69b808503b629dc0298bed073a097414c84bd0e32244c27485650bb61a6c97385fa853339d438c41db8096041472d805f00160c440ed8bd31f3221040edc04b020a34dc21d85cb044a28fc8b090d1101e494c84c83b716b22642082ca3f0096172c08281db044a002c5f6874b097a172c87387ff175e08dc38a82858ede30020edc04b00160c440ed8981133a0b1c132c5cb19ad076e0058311020a012c2e580c303b6496c5ff862904823cf44c582151349090673b85f883b7166c029d0bf0b96076c120805284a72b4c180424d89be206c124cfb3175d041602585cb020a28fc11284a510e908965528590820b28fc02585cb094a164473a85f90c52296a025c04b0b8e041441d811d8ac2393409d86a2820b0f7c02585c70016047475e805f020a2f4c18882e112ed085e7328e6308761abc8cf90bf108104760258e8d147e002c08e804b0b8e0c4433a821724b612ec3848c0102da3cf44b789bd131626942a78fcb1c6a155a10bc595020b04f41c5808b0209047602585c7001616544a685fb0c5205c45ff884e81431644044c595129a210a025c08925aa20ec85a811d01420fa41b98a3f00962aac1f9411d8b6e12e2050d25b00162f4c1888217101a2b7431483f31e7a05b4322896f137a262c501814b2232409c69d887b012a1db2044c3df014208940448ebd0b6e164408e874b1bca11a409e803104ba1c6448984e8823b017c00f800b06ba0c4409e808b214205741428977172e0b9c16391f30d19022611280a100160c4412480891302273c4a189e5149a2674505821713c2026c163811d05fa2e3c2e481a110ad02263a5800b01122f4c92d8c011e7a1dbc86a89a481130c4404442498016028433a82491302273c51a8943149a2674505884f042e153c627811d01360ecc85f887716aa13bc43542498622022492d870909763cf4116896f137a262c01380250e66155a044d0bf09de08b40448af0845b05b479e80df15ba04844de42258142002c1888225094e3af42db805f0b2211a485f8bd324b60b848688980844b02840058311044a3af42db805f0b2210ec8a082e1058e1a344ca93ad18f508a65fe8432844b12944c08a35148e267450586a502ab0b1c67e40a18016055405082250e9605c44278bff180218a43b785fb0e2a04dc12e839c844b002c0aa8171109e2ffc31485fb040f17e40e5c94d2599071e09e8137108616620d2c5fb10864402050c00b02aa05c492d884f097623dc0508a0282e342fc40e8aa31d6239c45e541559d7a176c064c94d0bf502f61168aac814325e449d8995148e026c929911880970dcc51f826514ae0ba2005c04b0fc2002c75a80a10396012c888911725ae043c06184ef071202f44cf89bd137227244e0805b130a15c47a8854b1b3e) (q (ReplayFast.packedGroup 6 0x2c93080e512ee05b405c80fa80b7043c044805a8173276c38e8977216e043c51c8a370a962db43658b6b0ee60a8c32d80b90c62131c30284ff10f610ec21e811480b7043c3158f3b1ea2016c51c414392ee03e63a580fa81cb271407280f9147e00ec295411d835e4c7207cca3f02e603944d68dbd236a34bc07c8780819f018404a80ce822b3314086c2cb0ce103960b9803f01ca1d54005926101f742fc234859900be0d9a072c03b007e28fc1f08d1d217603941d888390a5103964d489af13621dc45db880900b318a41f9403f807e0f7a022c3ad19d500fe51589c501ca002c01d926100b200fc4bb810f0afa045437a8007143e047416480fb122e1b7417086a9147204340228f3b21f9047602c89ac822b458450f89ad01f725dc5c682c9021e15f43eb86dd16860b842bc8577036634fc42e8889023a230477482a908020eb443d862d0b6103964e2805900162f4c01d9261007e25dc087857d01f61bd436e8a1f01ca1f5c2bc8577022a26b2072c6a7135a264c10790c501863b1c07240fb80b2002c5e9803b24c200fc4bb810f0afa458407d9347021e15dc2bc857d135a2d0c17081b310ba222408e8eff132504760bb87be81f726a4510898f074a0b847b681b30fae34ec8da857910a6056477f80fb1106031479f410d8d4e3b2c42f888311760434106411596860b840d98d3f10a622dc441820d0bda17ac5c58e1c821b33cc2668e1c81cb46d4080872681732d4434186810c122a1c40b405980b21f7c01f4059940200fc05c80590fc2043c2b8899303b6479a064c2c7261d02e61ef89c5001600ec01f90b724c2016450f8a011472276c08780891e76016c7a8408982ee1824587405b821e34d457e816b08f205240a182b880b300fc087836f02d900fe51f83df138a002c01d8089007e047462b80e4807f00fc02d80890c521f8c5ff403f807e016c73184590b72165404488750d5e17ec8ec805914aa04343f18237050a424a02dc00b0076022401f849100b602e41b8884501920a0408a899f137a0b241e28f510ae237443eb887b11c2393a08ac281100e34bc4d28f510ae23744045850480b7022401d800b240a18a408a805b1ca617ec1d88dbe81b321ec04588e108f9022651f808902da18bc06c8089007600fc2488371108a287c1b18a010502201c2b88c2b10422b6443d88e11f4e022e001842b1981022601f803b001605c40ed808b0b720224731408b807600fc0ab8b8902e2002c85f838d08c61b1c2cc894d01161a120b9c00b12ed05c69c683e102cf1d140b3416d8076287a0b3c0c1217d057e2f983350489055e00590bf08c615d208ed2610c5e2b2c4e08a1d135225cc064836b1b4e100408085ed1f2636ec67140e79cea1bba072cd2f135100fe51f803f0fc6451c01d8d27147e00fc00580810c5203663f19146810309042fd85f90b7a072a01fca3f007e020401d83710dbe03260af89c0807f00fc0648a3e807f020401f803b00163ff43a28123073a2f5412e8267053216642c8831501ca039c54887b304464692064c3df010203242cc8e7505e50326005803b24c221d42c79205022a12dc7294081807e00ec00580810e8a42fc1c680c10c0228fc0608371108a0ea43b78ca9015203242ca8599062a39d42838e97047e0ddc2458bdd0a72194a064cca9175e0c54216894d202636c42c881671cea141c74b823f2185030626f8bcb010b1fac08c8c3e81030f7c51f800b007603244228371100e03642ca8599062a10ec061808505e228ac8b08977090e020435f82dd09c1021601d800b24c20dc4422880704a611ac18186a50d7e021416e8cfd01822c144c540d98076002c93080c906e22114403805f01b2030c04282f1090e020206cc05f0076002c93080c906e221144038281007e3e7c1b187f7062a164421d90bf071a13bc22e808b008628ac8b08977090e1afc35d81bb0a820b8437c87d51981032601d803f00962b8485f80c90b3210ec73a88431756141c2fc8377023217cc314833512fa451c08e918901b1047654681570f9103660f481ac819300ec005805f00a6030c0648e75108617e408c8629066a010428780d905e20206930867b12ee0b843ea82cd1402333404040d9a4c20212064d261143e45c45158a01138a202433d848717ea276c4bb8a67198a28dc1668454810b11ac40688090cf61dec56982e10faa0b1c166898513160eec040cbc50b4d014e18a894d10861642025c113108616642c88085062900fe01f803b07c2012c4018a77027a04dc2cc8e75061a0aba025c00b010100fe01d83e1271a28fc01f9255108900fe01d83e1271a47f41f9403b80961f8401d87e3009500ee01d84370076014c70d803e80a720ec2e3811c807f002c01d90b525aa00fc73a80530192282c51a8a9f0a7a291a064c00b007642d496a80b9240a18fc4de89a51b020ec467185ed0fe902e64b7863f0369014e85a800b179638bc09b875d073900fe01d8599178e38ba01dc04b0fc600ec01f85c70b2211642ca8a3f00a602145d78069017229dc11b8ad10ae606b205cc03b0b8e00fc1618a3e80a7165402f800b02e61654005894d253217ea01fc5c70b22118c85f403b87be00ec025803f0b9612f4873852d0b222ebc04286c907e243ac12e81ac807f00fc0298a3f0143068490288070cc1014e1f5803b00a6) (ReplayFast.packedGroup 6 0x8c07283df21ee49842a882bd0922054c6788a2d0d2e1c943918f6916ce31045448a6710ee35d403788a711da0b9c165854d1a4606fa0a9c569148228bc39587291b9a317c2ff886b260e18fc3c440e586c612441ef8a3f140228e451580e51389016e6e6879300b503960cf80e50ad21e943d18f69053e3b940a940e581ca27c20cfc5c11b8649840b8c54f0ad21de43bb820317ea0d2443d887709f201bc033844482a712c453d414391da050a054cadd188231ac2dd902680771f5c9818ab88047008c1ef4027862e2f92011ca3f138a009c1d889ad015200ec0a980271472002c0ac81710fc60edc1dc83bb0cea002c4c489871012190c4388a6711420e245f9831100462b4a0b8c74b0ede1c4c9088e37035e05c2054c03b02a6009c1d88a39015226b20bbc1f703e102a600583b907620eec33a815901523dbc40489d313ce190c5f9887114ce22841c4896f24c2008e0118f8104ae101494b82e6815305643a583a90dea1dbc3bb83491952233485f84ef0152280402185a482a7009c1d88a39007605dc4d683bb0772054c0b686750712052440481a90c8627644b5887b10c621dc0cf811524c223d42238143021a35d20d4c3890cea1fdc5158977089a008c0cf84f482ef009c1d889ad001600ec51c80270776054c3bb834913de201c51589db119a225c1dc83bb10ee0ec437a844d029215ac08a8cbd1ce6011c1d085f51ab621520a9c3b707720ec41dd800b02a605b44ed8a2b140211342b48176834323ac020419f8ad604544048e730c8621dc7c083a10f4905de56b8e7310ee02761d0809c82db002c4f741578bc201020a9c76f0eee201c1a48877112e23344f7816d02ae26ac4d289a12346054a0abc6f502ae05dc4ec89d3022a079c13b8d7a82ef15ac5498713098a17d45158047197905b64c8898b130e22f40a9c44d197a39cc6f983a102d9009e01d800b004e202c3a5876f0e26484471b86cd035e054c0b889ad03e207448db417187121f8c8be41538e961dbc38a8713242238dc12d81a9101a18a4330874b0fd205ac2f785fa804f009c40540659d3e1e9a013ca390076002c4f78027145601943f1815318d601ec26f8bff02a205dc0b889a11a1a261a0bbceb5062105c6798859d0eee100c0bb88df11ba05c20bbc7a10f3e41e435b885482e32194310844d0f421e7c152849d10aa3c8c83b801480cb1f8c032412d8ad6045411d84010c1e04b42c34143874202fa08ac56b089e3a6205fc54d1f021ea2032c4d30eee1de443b83490b3a19d44ed844d1dfa15ac5f98e73150e0e8478b8d8c804f28ac01d8a39001627bc0cf81150ef21ddc3b786f50cea1fdc1a4887b11ce21a44708143004e0cb4197801513b6113424e84990f3a151c42a8f23184e1a9c6dd80650c4a3cf4240402782e222d443b85691e7a3b8c1d081771342292c11d8027089e08bc2c480bf0d7505de47388a7170a13d442a8d8d0c4a1aa478b8547178206f20a1c14302e70e2424b41438cea050c0b8c17313a5050e79e8156822b1ddc37a867502ee05c408a89ab13b227fc4c882cf1a5e0c5c0a1915c82e3068418b817083432fd44c5417183120d0208ac7790eee0d2443d88af022a26844e98987059e495c18b8be516f63b8c143891c822b05c418b8115131505c643b817302e2045608a898282ef28ac0bb819f97ea28020c4c64917cd05de3bc87770cea0d244ed817707120c420bbc44d11ce21dc3fb81731dc62e0c79e817109ea18944b284ef1f6105ce2268efd0ad62fcc739823a82e315a47718cbd074201240b6cdbb10a905ae53b87cc82af055c2f085df008208fc1f1876482af055c2fc415b83a207c20acc74b0f561f6c0abc4df217d054e63581498bb601ec2fd84df022642f205ec2fb274d00ee01d80bd148e49a486841439dc6168c2c0823a822b113456e8c410ad22fd473985890072299c43b83a11176363442a8adb017f1f4c70a8dba817b28fc01d80bd138a067c47b40bd9392089c8688a4c80f7176c2fc403b87be02f433a800b147200ec52389c713ba27c405f8a2d00f615ac5f98c6b18820e244bc92610046434c438887b1f022284202817d1d5a38e421f810c817f002c01d89f1147227744e38a470cea1fdc1c489790046153c27a8bf318d6434c5438c4114cd00ee01d8a3e80f7176c05f403b947200ec1c4800b13de276c0058b790c5202fc4e28b790c861dc4718807b12ed02fe2fc85fb217e0e341bb92110232135c26d804101d602fc0f88a8e81cb18544f6896d0d4a1af40dd81b300b500fe15290d31012191427b8d23188229ea01dc00b007e28e405e877101ca00ec4dc8b090fc6261a01dcdb70fc600ea072c771001626ec58487e3131102f61ef8a3f00160e244bb89c5140227bc51c90bf09de28dc56b89db00f72de447b81530ee201ea05cc7af02e901ee620802302b62a2202dcb7911ee1dc47ed8153017900fe03d919e8077270c5168a35145e12144c8400b87be27140058977007e02e402d8467007638dc0d78a60807700fc005803b24c203944bb80b900b61ee400c8467135a0b24170805f0b2e173c42540fb800e28e202dc00b01ca00ec9308a1f01f61f7c3cd8a0100b6276a07dc0e5007e1ee451c40b982da00fc07280b91cca119c6f785990b9e017c3f089931402145c49c40b9807e002c9308143007e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc67988530546050c3d485150f49013e004810f007e15ac95e8389135a3d9438e867505b2183c305804f0cae037410483870d4a0b543b98db716b2111c06c40dd8ad6032c06e8995095e280c48683ff17d212c447d40dd8ad6292c3528cfb028e2d6416a82d70dee111c42b84b281b70024087803f0ad64af44158389135a3d9438e867505b218a40278b8501b6037418b89870baa0e6430e40db8ad62e142c38a4b0b0a045422380cb1fb603644ca84af059e2dbc0248edf02a229a206cca4b0d4a2ecc3c588a511da153407240cb948204bc4cb404f8012043c01f856b257a20ac1c489ad1eca0b64307860b1d6a00bc284861d0d3e05a40278209070e0c4c06e8bb301c206bc814404f94961004202822b095e0a94151921f176500fe0048805001627c44c489ed071226b41678cfb0fbe1022004ca3f009e002c004803f0196287c3cd86f513de180c317856b1846416a065c3df138a28fc01f804f02ce31b40b6803f009e059c065926112ee4c444d640cb809e2bdc3c68eb481331f5478f82e4809f013c1ef40478ad6011a027ca3701961f8c0278009250d013e06587e3147e013c0658009138a280417886ab0d5a1f4c0b69171071249844bb8d7b16ce2fd433d809920122f12065ca3f0196013c600870118f1032e51f800902da013c1c492610d5a1f4c50f9147132627144bb8c9b201a18e476c8ec71e323662027ca3f01961f8c06582f102da002400580d9138a45c450f867b10124034500849f12ee1dec5bd8e51009e2f1453382cb00da108a06cc38900124a02065ca3f138a002450f80cb24c2451c31d863902da09642ce8993076e3cac40589770efa0b1c7c58ec71e3233546d781991109032e4e291470012287c0b682590b3a264c31d8639076e0c5c795880b01961f5470f8cd481971f5c1678389135902b65ca82ee814302843c986a5040635243eb82cd1d82162416e914e808f161c0238dca81432d74056403f87be028400483e11a3a27140058009147e032c9308a1f13de25dc51c803f1455032e050800907c23e72050c9c50142002451f925507c22ed485d89ac814327140048a3f24aa28e40658a1f176e02840a990d0814340346208ee114ce233451580a116b1032e004916c817345c440440a1884a34aa01fc54f18824034770820314ce36646d986188013002496a803e80df0b246748b42807f00fc51f4059859a3b0498186be807f002441d8e0f138a01bc02c800b007e27bc51b8497145636f405089ac815b1e4c43540a98ad6183c8ca405980de002441d8059240902862b58c6b022a292c56e880b0d4a1df477b87d710f60b5c42d844707fe39cc63d825510d5027663580959db242c2037d0b5001100fe95e8008804718fc5d6400987be00243f1803e8013002404e9213013a00245e9802300de00fc04a874b0b7e002c3708bdf263a1b345f68ad108b646ac09d80a113de3f4c4bb40a1803603ba04ec02300de002404a80cb0dc22f0c51c4095a692002601f806f004602541c480a9217200243f186fc801302740ac90bf071a11946b280090415025601f87e3245d00fe1ef802300de0254050803f017249843a58309015a133c75a802d0ab61194428850d1e1a13742398307052a3b1205cc3df24c202b42c989c5065a29e2056c6e124ce074409e8c47165902860b9803f807e28fa04ec74b0dc2302485f403f807e028401f806f013a1d2c01180d91d6a05b490280ad01b636a44cf8d4d15761b8408e40ad900e25dc0fd89ac807f01bc04e8023092219d40ac838901521dbc05c8f6f137a00fc1c586e1263202b205ccf6f14090276950809500de008c04e89c7139226f47aa80b8813b008c0b68a3901be12441b1809c807f00fc4a840df804601bc04a80b98f224b4c8688629075202e41c4838b217e156c232850d09b6135c33181ec81b3156c23281a8812b28fc04a925b00de48bc6008bff0ede18a4330874b0e2a1c4c26f825d006204dc2fd4095812a28fa054c74b0e2a0f543314095938a48bc037815906c6008c248800b13de025404eca010ad618fc7288b6717ea203462080d8812b426406f406f87be271404e87e309a6271451f806f013a002c51c87e324b628ac56e8c410b3a19d44d689ef13260b3c1e4812d1df901be51f806f013a05240118a39092219d43f1859d1456002c8a3917b21a63104635887b11c2299c4f7880708fe264c1c48977058e080c0da8d751696409c0548dbb012a0a1a05fc5110a26394204eca3f07be027494e8a2b138a027403780231402002c4f78569092219d45fa92050c7e191c51c87790692229c0b88323092e02fc0928e731d6a29dc21d81ac82e30d2445386470ef221dc4038ee3074205c405fc87711da0e8405f844f0c9e1b0c35d86a901c9019627b8064813b0f7c4e28a2b071205b40cf8a39013a28020dac56b0fae043422384310d7e179c2c5409d8046124433a809c835b156c0d4c4df0a1902767b4856916ce310443b887b11da02740128e730a9a111c3d186b30fae04344bb419f94720e240b68a2b0ef21ddc5008977092e15a45fa817110ee17fc1d0406f80de28fa072c7a917820a8c0de406fa54228fc0378a3901ca28da0a9c7e324a5039647b87e3193501be011867500160e24072815300de291c526871f1469054e2f88a0480df0e243fb800b0cea) (q (ReplayFast.packedGroup 6 0x80c6cc81bb1575047601380dd023a37e48c78f6d12cd047601380dd062200fc0618bd301ca05040fb80679dc23f941e48a6710f622bc08e896700ce268a072c98f135203940a3c59d04290506188802701ba2f4c01f800903560394004802703561fcc0a083c1028712a496041418012009c0d58e532581039641689fd0c7e039209ec1b3173504de2a580c680cf0b1c1018db30fae019c6dd412f8ac60412096c027143d015604b8054825307e44c9411da06a0b3c1e0864a807f01fc01f4115819227ca080cb7907b100fe013803f01ba040408a89ef062226b44bb8849100e07ea08ac0dd25810406080862f258104064f5856b020104163f785fb02320102080c311143a263c49a8973153a0b1c5c986930fad03fe8f88e532401039650e8a23131e01144d440bb8176115a070c5f90bf6371c92540db804e1c4406d84a901c2394a01fc0ff01ba00fc013810106222f4c07281052582454c2548e5301c20112082c5b90b2a4b044a68780820308cc00486af156d03fe06e80271a4e4b02077ca010ae24d1201fc009038a00fa072c997144626c4070c3c10fe5037e6dd86ba8103265c1318bad136100fe040807f004e0c542ca80df007e1baa06fc40f0b2208a42ca4081804e01fc06e871101b618a4317808081bb0e0c00440db9b0626a206ccc3512b101be6aa8964804f01bc01340cb92f6016e4bc89651aaa259a013c0091ec628fc515805b004e002441f8a3913de032c2b58428819728dc3b88bb316b234ac47b8b79155a33ec0cd8279049e0d9428c406780ce0b82064c9f10d8223da02dc0091ec628fc013807f147225dc8b08a2b24aa016c06480470152280a064cf6f0ad202a44f8405b99c6016c51b40a996f234ac31485e280b71c7c02d40a39ec60022023c56b1885011656383c907822eb45388d0d1dfa0d2404f859f150900fe138803f008a1c4431f8a02808b1dc4022402780123a6c02387e3004e00247b1838300fe45844bb89ad05921382044cb77241626ac8298bb2808f002474d80890b6e164421d800907063d8c51c91e5147e011c92a8a7113290226037802700123d8c1c1916100fe2f4c270407f87260022037ce9b0011011e8cf8b590ee2418a022cd550cd500fe4db8983134a48d47a34027801220fc1c18f6310063a6c135934115861bbc84e400b950e21cc2e48a6711560be40ef81be80130f7c4e28009008a043c0b6856b00160bc43f1803e8017009c004897724c20114087816d0ad6180c2c2843b00de002c35880471c6e06bc16f40479a2e019c51b8047132501be0138009019225da022c9c500121f8450f816d0012043c2b5800b105642ec0138bd312ee498471c87d701520b84033800b001220ac01390bb17a625dc93082df033a043c4d6899307560112024c631028219fa023c2c7159e180c6a5856b1a7608d43eb885710b60ab44468899014a415467f8049008d01161b580ff06d210041ff817d04de227444588531a7601ba005c3df00fe009c022800900160224003926112ee043c51589ef138a15ac05140bf98663ea2051cdcd01461f5c163898f132e180c2a78bfa81471f4c08a86dd1b9a1a9c04cca810d260b8a048c2ad143901161ef80090fc2009c0049261021e002c044800701222f4c6a18a2b14721aa435389c5132626b41d5804517c90246415938c811300243ef8027001225dc402800b08124584027caa10fad01263168816804f0f7c00487e1004d00fe4e28a01159e180c2c285870c563d4479d8b7f19f2342c24980a2804f00243ef89c50712013c004810f02da15ac01f802713a21ac416c858500921e6c500862b1ea22dfc5f08d0b017e12d2024c993062e0122027c009004e274450f40498ad6161c2c2808907560b3c5f280490fae024421381a3009e21f2048c263140a064404c4089934a26c431585431702342c044404f859e34ec11a8044807f002401389d1007d009e00487e1004d00fe087897102d9009e01f8009009e1bd4087800b0712009c4e18a1d13da264422189ab0ad6180c18b82cf1a2e1f5c02485851966109c0d1887c804f0e24027800b012227bc4e289930012043c2b580070b0a28e418b84470ad626b401383ab14960112044c2311ea23cec044809f19c902662b589b104c628141678df3085e2dea048c389007e00240278007021e002c38689ef0ad6180c511898f13520e9418b82cf0fae1aa435380ca809f013c03fc7e10011013e02791110011013e004810f0016013c4e18a2f13da28b44c8856b062e08d41c48443135632cc1678d3b0089013e005803f0012043c16c804f02da15ac04c836314960244301854300fe271c1c384af159e04b203fc56b0c06161422385430e3e33ec16782d7130a216c03f409981320e244d7409980160024087803f05b2013c0b6856b17661c7c5ac83890122260c3c785ad133e01fe3658acf10f5013e51189c913e629044cb856b0c061a9468b8b85046a3cac3eb81150b0a026422388f110ba01fc4449372807f00244158f9d00121f8400492bd071226b4087803f0ad6013c4e18a2f145a26442218317059e08d469d80cb804e01161678045121a04141b5404f8012043c01f856b071226b402789c7025e2612027c009021e00fc95e8389135a3d9438e867501b6013c2b58b850b0e032c5258585022a372c22381290202) (ReplayFast.packedGroup 6 0x22c4037c1b91eda06e413e82ab03fa19340f2406d80aa3bdc7b74059908e0cfc0c685cb15061e0c0c1804080ab15c479e8f6f199a3c041408b34802b28ac00a930900d500ee3f18310802b27bc00a803b000628746e48a32807701ac01d83110fc600ec00a8977143e015430b8c7f1401015630b82db263d00ee4f78a2b12ee01ac6e9803b00b2015201dc7d30faa00ea02cc7d10d521a9c1288098802b00541ef403b84061f5c6e98feb00b1005600a89ee804f30b43fe4015802a009c689810e804f000c00a800722c2043c2b589770fae0b1c5df4015802a28aa00dc1131876021200ac79b0cea25dc00d806b13b6113400a87d10d521a9c65e93051ba62a0200acab9037206cc01d87d5194a3524012886511da3ca471c8014803725dc013801b00d628fc2ce90fd132631c419289c4803725dc013806d003601aa036d26111222c6c2b3814d060a319a00dc01b147d0156101806c8037374c02a85d50ac2256450086e7003631545b384c11b1615744e2402792ee01ac1f38dd31fd6080c03687d10fa609447678027127101b66e98feb1c1a21ac6a480590fad01ae0018a3c80cf211c15f833d0032086c61f81eb23aa4702030cf211a1101560dc82031ba63fac7798c2110d63b041fa4053999a160a027c5f909ce03aa013c86b00da3d846a485890c46009a01fc56d133d009e3eb806b05960b3476040098c721dec404400380122ca40014019830a0f6c20f400387be00241c9800300324884004401980061f8400c8003004e028c8b08977100a1f7c204804e804f000c50f8311001225dc08788050fbe10241c18bd313de009c4ff80910fad009e30181e080330c44001800912ee2afc1c18bd31586142c6624011868e061c04180f6800728fc0048393004e000c008806100aa00243a587e315860e541cb84df02d64bc485c897d0fdd004651c802700a6004400c8061007e000c0138009025a019c06e87110c5218d403785c50bf617e460b9049016207043dd406f9316280c6aa89a480cf04b40fb801100120fec06e871113b604dc868404b88921632008c311007e030c01380dd002226c40408147132d0046001806101ba006401f802722fe00241a8806f01ba1d2c401932713b6287c2a5806700220844238849c803328e401f800300c2388c04487e3004e01fc02580191bf2482c7298b788033000c030807f007e009c00483fb03ee006402588750b7a495450f87f3101204dc347408980c2000c03f8027007e036c025c40f044a05d42de804a80ff00240638ac308d2137c2d940619472018406e917e80c3009c05480c9007e000c3a5806100fe04b4317872d13dd01fe004835f0dc2006c5ef86cd0afe116c23940618006002401f806100df0d7c370876880c304b431780030e960324404876f0e26484471b81af014225da01fc009072600fc030406780122b0c1ca841b0fda137c6d69325043100fe03f8067007e000c013806f01ba21d492a8ae30bf62534379859880df04b431792d300cf000c004874b018e01fc037890500ce1fb4561406780061d2c063807f00de241438a876f176e019a037c00906b238da033c00300fe031c06c802712e62ddc07c89a8807f28e40048393007d014e6fc8066807f022401f80271bf20374099403f80fe000c01f806f084201bc01f8027062a02ec0298594817721141fb8771102626541188a0280df00fc0448c9f0006009c92a8e650176287c06e89ad1ef601ba064c03f004e02a65ad8a1e807f000c01380090e9600fc0e284670cc61c543b78c75108a1ed201fc03f0005022603f80270112032406580df015218d42548a73126240b44f340df931e24d44b9902d13d5032e064802701120c440fb800300120fec00c868f24aa463405d8a1f026e2de2064c0270112000c06380dd01fd031e3a580090cde0712044c08901ba032c04480df0622495406381af01ba2f4c0648b93124e29c449440c7811204b406f80a9062249540fb800300120fec06e8bd30192434406385490a9619dc4ed86e101ca1b5421d924481cb00241fd871d02ea1e9409282731872216206fc08924aa04b418881f70006009c00483fb1cca1fcc05d8b791536031a05dc00912f21cd469040a9820227ba044c12d12ee02240d780a186222a8416f4089800600fc3a580271c6e4c74370828d24224bc4389876f0a6e14d45db80bb0b6900fe0048e650389000e51c80090726000c01f802700ab1f8c750400380aa00fc0138009025a000c03380c305e20fec5638c2f1dc21f8c4f79171140215540f34003807e015409680dd01860bc400481ab1dc2019c5638c2f038a12442e78003031e2b0a001c62f14023cec28280031789019e06e89ac80ab0154030c0dd135a27bc4bb923b12710156515802701ba0154030803f25a62d6c31a80a90fc6280a030ca21126a0fdc48389a912e62b2c19483432096109c279875280ab0dec09680270fe603742be803f0012071424887e3135a24e45638ee1185e21dc71480b911ae201c4bb8a01059238d41d08055084e114202ac6bb01be1f440308de900a9016e3778598807f28e4515807f01ba00fc061802706222f4c072811d0e2218bc06d811500b602240fb8067132a260c6bb80a081b7036c2de8874823b009c01f80c301ba0c445e980e5028204744c18965131235dc5638c2f1dc2))) (q (ReplayFast.packedGroup 6 0x4c4673410d85e23a3406185cb183216540cb805f0256072497a850f05c21f541668a01199a276c51b89c51aae299c5e28b8f10ad020e08680599d1a1f8c2db8ebd0bb6038402c85f9025a1e646e38aa7010616d200bc0170266071c3ac41338db61e143e1876b0ec218a42ef85f3101201040d2876f0569005e746801701c20436086823281c31f8c2db85db01c102c601a8133012202c44b4896712de1ff43fd8bf50762100427e8ff9026f1ae41ff4017802e1dac60c4133801e3af402f87e312ee2f4c170412d8eb204e43de40598b6e176c60c80e0806b01ac00780ff025a12b47468021006a08cc099878500820e0402c83d1108e1d64860855f08d20a3c6ed8598826715642ef839f0bf21d6426b8530825b003c092c0ff091a12b2089c0e91f8e21aa084c1b71401003e007810193de040450f410587021f3a080cdc900d501ce4d18073036e269206dc977012326b4000806a801f0f7c51f8091001e37e407f89ad143e02944e2806b12ee186c51b40a5818a1b143b78787101218a43178104812328fc035800f1bf2029406d8a1f01fe0fec4d6879b012246344bb8bf922e2276c5008a3712b219ec6998e790cba21ac543807d1e62053c5b488bf0d0216ac0d8849503fd0246048806681b703fc0078df9025a26b2052ca3f001e37e40358a1f135a1f8c0528bf9146e264c73c8475020221aa05bc62f0c0e18cc56240a580ce287c07f80918c5e00fe404937b0ede24b40ea8381192d003e4bb800f024a03fc36d803f014a28a400087fd0ff626dc303871d0f862f7c3b085f3179614bc06681f502ca036c5ee403f80d600fc007812501fe00041688233018a1b6c048918d143e0ea43fe87fb0c0e1c743e18bdf0ec2057a048c6db0e863694367809117be1d8423481cf187e00c49448108807f003c09280ff00d600041688e2308ce15d440683a901d640da007c97700d628fc07f8125018a1f8c01f8133011239942348461001e02dc38e87591822044a05bce6508d2118400786db26720aec018821d0225003e36d8743012209b45ef8c3f001e4a2405b41338db602248a386290c5e130c3d78758807f496c01f412592ee01ac07f812508d2430408a41138226210a092c0ff0db6049407f86d1035e166402f8af91325049607f8115024a04b654a90c0824b04743f1831506fd047636d828b17be1d842398baf17ba1b34007846904d9045600089ac821b1e1400d87ab0341042e77b8fe310ed040661883c681ff00141ef400380060bd207cc0030cbd03de001810a81d7000c6b640e5800612aa06fc00319910376001819281b7000c8fc40d98006441a06bc0030a89033e00192328197000c8e740c9800631a2063c00307dd0316001834e8183000c4cd40bb80062732058c00312fd02a60018940814b000c529407f80060e8a03bc00312c101ce00189b4800b0014515406f828a13ea028c7dd0bf100d64238072800b000c0028035021e28f450f8607174228e4003840c806b000c9858003000a00d451e8977147e01fc0018a3d138a287c3fe84f11cb9010e3a380c0806b01ac51f8043002a15f4002897700fe287c2ce83fb0f3600d40a58e5c806b374c7e48bf9150e245401a8b490ccd00d66e98fc917f221840008a87122a21ac44a80350af622b445f806f03c6233c44687d50cda42c454483cb05fa01440528ae7018a0b8201ac62f176e401c2bc86070cf61dfc28d803500ed010e002897700fe287c3cd80011f922fe46e989ad150e21ac48a80a901621f5c8b08ecb0036010c31487dd08ad010e404937b0ede010c273871b08ae08fc2b140b1858e3972054c62f200e181c333905a80ff287c8b88a0117f23f246e9867b00fa1f545fc8dd31f9221ac3748b6880fb33348e84005800a25dc0018a3d2612001c8b0810f0fbe1f845008155132500160359309000a01ac51f89770cea00542be80011692374c3fd87fd135a28dc38e873b00fa382c3c28125187e1f3a03ec977138a1e6c00a80a9140216dc6e987fb0e76341c430889b00fa24644378a871f1a2d240008261036615b469f8d1b07721f5c54482cd021a190c03f40a99ba61fec39d8d0710c2226c03e891910de2a1c7c68b49000218fc2b887d7059a043403fc809006a040c20b84c90be9001603f806b12ee000400289ad00cf006c030c7dd179500160358a3f12ee01fc0028015000226b405189391a0e374c37a83fb0f3619d403089db00aa28042db80b1015202ec3fc861110c221ac4508ecb19120de406781af00ce264a05dc73b0d6a21ac1bc8eca815300044d6844b015221ba058c381187502a605180a90fae04f469f40a9858e04344c98f49035e019a051c827218101fe976806a80e716dc2ed8b2b1f361f8c0704005947e01ac4bb80a32612005400289c512b20c7c3fe400587f61e6c6e980010afa25644d681b91de609f403f8785000a30fc4ed8f49186e1fec543886f0e3a22fc443810d203e1fa4155832700863264039407f80fe1fea002c8470f0a3e6c00285df1bba0102051c06b12ee44fc8b08ecd1692256a050c7371f8d026631f8d071cfe1fec56b87ad082d02463e290670e2500fe000803e811327044c783b71b29021638a81610f8e0a0c160408381ae31ba040c5710c7e3dbc56c8ccd0cf62cd2036c57100da208479e407f8e7a341c39d88731186) (q (ReplayFast.packedGroup 6 0x148c683a90c6a48140759037043d019e000926100aa1fec73f917515ae1cdc4e08d8b13d501760009261000a1f8c02e8e23020101960058a231b9227ca02ac00b00aa281202eca3f00d600fc0008e7f00aa2b5c4ed89c5143e45c409f8e8080ab000473f89fd137a2fe4620900d00b1000600083de80a31d3426f87ab0fb5012e2ed878d0f6100ee30f804a806f30443fc860d13d500564c581b71311000e86980a1151100060358003062200043f08a3e80030054001831112ee1f8c50082f1007e0fec01b800115ae26b401d863f0ae23cf433d83c2807700ec71d4037948a00fa001c977095a0d8c002803f002a19d41fd800b0006280402a857100ba28fc41983d70fc2264c163806512b204d43eb80a1004e2a1c03385af006e18f4544805107a60a7424881fd0f4a07c45d340378b5e2184468889b10de2564163857100da00dc1e6911905f2027c0ee81031a8a17d2036ca8712b20b1c544805107a60a7467f8e6903fa027c6f5406790d61dbc6198cb1104a2ce43148a370ee61ab435586ff1512214c07e85f480cb017451f87e113260154001803f03ee0b1c500857101421f5c01380618a463db202ec0550006280431f880900aa000c5008571007e1de40508e7f1a0e01f202ac003021e08cc1f584ad021e000c5008363007e00541fd800b05e20f4402a880915ae202c3248b0304e61e9472c871d146e1eac3ee92f080ab1dbc92a8b3900910146533829d00c9000e01f87e300061f7c4c98a3f058e028486980271cfe3f9463e8a8880071f8c2ce84ad007e005433a800b021e176c4c98a3f1fca31f4028810f147e28dc32c80030ba501263c287ab008100ee5e687e4802f19241e2880c802b01ac50f803b002a005c02e810f132624e411882b08077287c01f803b021e181c4bb8805002a005c3138005132624e407282c70e3a1ce439087371a962fe42a1804913de02fc544866f183a39144ed403b943e28fc00b8bf9007e39fc77089931fca30c402a40178fc225dc00a83e7147e1f8c50f800b07f60004178803b000a28048b889ad16e206dc969876f002e27ba02eca3f143e25dc02e803f132625641638fe5004e04d461880599dc201567418a88802b01ac50f80151582043a00ac06b143e00540058a3f07f6030c51c8bf91cfe3b844c98fe51862379c13f8a88807f002c51c40158fc225dc50f806b022a1f8c1b18015001628fc17880c307f61e5405c876f24aa463400b828113de185c2a94015801628fc17883fb002a287c0358001016e26b43f18a010c6a2dc496986e50ede018408c85f309ce032421c85f90a66033201dc0b7143d005e860874d08d2137c2eb850c801f27bc0848a1e8017003c00587e10621003e1ef8977001e002c194889124c224e442382bf00160c44633818d1c0e02d42ac86db002a172c351400f87be25dc00583291272003c005889124c20c4400b8100805701cc4d44017823a0242007c00b11220ca40079261062200540158017127100ae51f806b25de1bd43cd8001135a28044ed805500cd005e3738180801f00ec005c06b001e043c4ba800f021e25dc036803f01fe005c00387e1146e1ac468389c50ffa1fec308872f1402264c07785711e060b1c5ce863d046a002a00bc05901fe3a3401f800f105e01b44bb8007021e201400b84ad06c604ac125802f005609b451b85cb00420d6c6838113116627143fd84eb1832165407a819700be05a469f830b080210144c5882104e60f3a047c60713d5020e07b810e80db01ac02c803f002e003c4bb810f00da011c04189ef167624e2041c10f000e28dc4f789930c1a0b1c19289db156a126c3978fc480db016401f8017001e25dc003810f01fe3a340368a37010628044c989db12722564163809b002633f435686ab19fe03bc06887630c81020e02c897701460452036c12500b301ac32a800e807f1f7c00740178fc2003e1ef8017001e020c0358a3f0f3628044ed87fd0ff6184c040806d01d1003e51f897700b228fc4bb80db002e003c041808f00d6024c4ba806b01fe341c3cd80b1091a0614423803f23c62d02049c01700d625d400b8083011e01ac06d800f01fe123407f879b1a0e024c058ca0113b628dc0368e790225024e3a18c3f007e02c4389862909b214c2047c06b01b6005c007808f012624e479789ee816330fc02082b707021d641a640938b8606346ec90c0811f003c07f85b706fd020e035800f01fe005c7468974806b13f4705402996ce362a00bc3df147e25dc00b8029006a020c0358a37138a27bc5008c550ff61cbc5b383610ad9020e0148059938a01ac6388e5c806b036c00780ff0e861eac76b8785008100a606d8363002e003c33a80ff0d620fec058848d00d628dc4ac89ef006a28042b48c5516ce3fac73c8ccd150e21ac0148583113e225477b810b11b605fc083880b132609e402c802113b6047c13e89390362023c0498b8f1e2a214a02cc491064a24e45a28ab308a61aac385403580d627bc0588a3707f619d401a805913b624e47f585dd1cf2020a047c847031a0cfc6428a83011e03b2058c743020a1e1461f4083823e2a1c44f8c8880b3176c423818d0b861a7201ac8470bb63d7a00bca3f006a003c07f80b100b201ac119897701063a3400b80590f0a15f433a810d13b628dc49c89591cf21ff43fd84fd1c16) (ReplayFast.packedGroup 6 0x183404740538e62035a00bc9f9002e268a019ca3f158226a47088a22802f38444f94015933a00544c7400f80d6014c0198017001e043c3f08063147202844d68e7f0fbe24e44c98a0101de0b3c627809b0c7a33fc6838a8880c74b5c00040619e26000201ac29b1445008e5158a39034e287a00bc06b002e003c01a80230dd9014e032800e806b00040078035021e013696b8974808f16642308472808b446c00040338106003a00bc001002e0c3c1fd800f000e043c4d68a3712b200cc49c80350cea1f844c982cf008e276c009804d13de01145008f8301de026c62783bd0c7a034a026c60d0ad608d46a88062808f00043f08993006624e4187810f0db23a342b089ef0fbe011c3068a0101362e0c21d8b4f054d00d632a800e8067000441883470caa06340c581ef083e2adc4d9866507ba12fc3db86cc804f344c49740238fbe003a00bc00f000e28dc51589ad021e1f844c982cf0fbe14f4500400f80d628fc0078061002d003e51f8017001e008c92d89ad138a264c1678027146e1ff43fd8e790c221bea013c79b0dea0272011c017001e26b44e28f5721f9005e51f8017001e008c4e289ad132638f451c4023802e003c4d689c51b7a28e40118e7f0fc6280401389ef0ad23fe456c805300663502013c6751cfe15f43fe87fb1ff21cdc705401da3d61a7a00bca3f003a003c00b89ad138a27bc4c9804d146e00d4500917b18aa06243bd877d004e465a01ac017006a19d42ce8066809b26b400b8993059e00744f7800f24b600d433a879b0dea019c6008add0179005e00e800f135a27146de89ef0fc6280462a8401004e005c09b4035803a0134903401d947e000400780b525ae007474680e10afa00d40ec8db4806b003c33a89ad138a36f44ac87fd0ff6009c1508034816b28fc026c00f004727146de804d143d003e0358a3f0046003c030c061135900f6016803c80fb005c5b38d411471008e0008391000200744d68023001e02d405f8ab709de033401ec09509be00f475d92f0807b00f42ef807c819b28e44f792d321a239fc7f58d0116ce032607c8fda817f00047468099156e11a479080b7800220540ad86d2816b008c4d6918d0782050c18c80010046003c00e833701322adc7508ebb012a137c38990e5217231d48ec8456801f003c4ba801d016300041c887590bd22ada020cac1131d003e01182330002008c00e800f108e41ec05880990eb2028c20886290bbe17844048e0700821dbc15b8293051e0a5a058c00120f60e443ac8ab708d2214428680e30b31003e011801d01260fec00740a38eea0002049c00107221d6455b84691772104a011c093004625d2049c59d012619d43f18066812726b400e80930fc6027e00092190722022475d809081330e440004095805e3aec26f908a8127008c4d6879b0fc6287c4f792c313262fe46178b630c720b3c5388ed910ee03a459a409189be4b1c2b185f881132adc000407d9fe2115a011c01d0046011418c40619c2228e2022c0010b6e18dc1c790ea8047007400589ad1cca038449c89db143e008c51c8e7f158e3b843a4816e804726b400e800b1cca038450f8c2f17f21e6c01192c3132618e416783c114e23b647158b3508ea2a22011c00100160e443ac86f0803b01ac51f8a2b004600744d689c51b7a28043fe8061004e1a846e987fb1e7a1cec705402787623fe2011c06b145628fc03e801d0046009c03e83fb003a26b44c98a0113de062416783c1036e2dec02286a50129008e4d6899300462802013c00100fa007401392d72575009e013807d945600744d68a3f00fa28047088b49010101f65a48a37261201b6000833700530e4461d8ab70002137c377932505dd00760358a3f003a19d43f180290b3a27bc6898067935a264c1e082cf25863b6456e806680bb000442382bf20f6080402e401d945628fc3f18029135a287c4c989ef1ba6185c5fc8c311f923614167801c80cf0f2444040618ffa3fe430f8dd31a5e2ed468d832b07fd0066000907b108e0cdc00c805d8e3a44fc61f87ca805301ac51f87e30051015600081cd0386065201fc001057e0d541a285b7156e2bfc2af8651074e061458c91c1207a086a014c029135a00fc7088a2b1326015416783c11692027202ac0010b6e18dc4e292c31472211c314838f1ab100fe01489ad147e16dc2c8843b0cea1674935803f1a5e346c5da83b107fe148413a8880807f00042ed878d174500a63f1806b004f26b451f8a2b1ba6287c4c992c31f922fe461782cf0c72007676c8a888017445c000400585b200061ef806b00ce01ac014897700aa264c163803f00ba000400e8005021e002c05087fd1eda4aa40138607035e017c50f87fb1d7a2c3438e8a0119fa1b3c0bb806080cf00a4032c975021d01563f0802987be28fc014806b12ee01746388992805328fc0358001092e01543f1803f000239fc4e289ef14021054014405580d625dc2be80550cea000493087e300ca017401f8e7f0ffa1fec27e8a01194602642e840658fc6000493080050d62002c0fb805d0ffa1fec68d84fd1b2a0ee451c8e7f14022b5c5338a89114e009c68f8c3680bb00044e2405587be01ac0058a3f0002498402a8a391cfe451c0448bf90c7601647f28c411309015651f87e300d60154033806480ab1f8c51f806b00ba287c02a800124c2)))) (q (q (ReplayFast.packedGroup 6 0x1ac0088065001900460008011001e00541098128802b00440078129002a00340878063004601aa00ac011001a003c003801525de01b200ac06b001a001c89f80630942043a008c7e1001b003c0088029001e0044013800f0022011c00a800d005e26b200ac0010022084c96b806b063200fa008c0110066005c007801f0056008400a8055001a015c00c802d1cfe3fac20a8e11011200f486892d31a022b5c064402b929e0cc44974021801e24a41988948802f003c00f80110fc6327a008c001003e003400b81270042003c0398b3700aa00cc184807903e2005402d8001031a0dd47d785c3002203c475d8a0e802b007c0068017001e01cc59b89ad00aa00cc1fd80bd002a010404f401780d60154044802b00661f8c00b402b8002015401983fb001a28fc04c8ab709de1f8c034807700563a8475d8e110fcd01de2878a3f006646343fd87fd0e72033c1e28d011a822fe44f5406993e6288c0db8a0480af24f4198895c80ab00cc00f800d001e26b403b8a010fc62b340394033803e003c047806b0002003400f800f061201540108057006607c404c8f211029015e000818d173d00ce035800b001a007c0198a3f143e26b4500808d266d01561028000803f003c00f806b0252007c02a8057147e016e00689ad147228044f7899302222b1c5fb8ad710ed015e0078057003e016c1848069147e01e6006925521a21fc46128aa880d300042e181d1031a02243a686d30a0e117c34d80ad014e08f47a0405b801a2b340354055803e015c00780630251007e03580010fc6015400f8ab700ae005e277800d002e00f451f80cd13590156000801f156e0e4402b800d1d1a11a405b871d0ff601aa00fc00d135a007c017c9ef0fc6016c500401f80d628fc000800d156e015c1c8802f00d205744d68079003e02ac2e685b71402475c37a80551c22020202ac001156e137c2fc811b00aa1a24897407980021f8c96b8a0100ef27bc02dca3f00fa01aa020c795063a010202bc00f00ae04a40008057001a28fc007830900b601dc04c8ab70fc60c5403c9033017201ac92a8033012901e62348651016d01de000805700b6003400f8a3f07f6287c0ae80ab0fc6280418a806b036e27bc2e68ab680b700040068a3f07f6287c03b87e3140218d4969806b036e27bc55b846309be016a03bcac100d5015e02b92d10002015c0068a3f00ee477403c83911d7501e6000800d00ae28fc035803323ba024455b4077801a002c06c40578002015c109810080af1f8c51f8a1f00ae01aa00ac0bd166e01cc00a831b235101ce03b831b018101b6060831d0151006603b83310151003600c800d001e011e26989c4801b0064006800f0053256419689c4801b01ac00c800f004e00043f18029001a00640078309018603cc0228005135a28fc51589db13de28044e28dbd176a374c982856916ce3fac5fa8a8914961a2c13d8f4e805300040078019001a4b5c013400d8032003c014800d01760cb403b400d801e006401485930fc60034023405d8e261c5404284df09ca091c8924047801e42cc94689c1036e26ea006c001001e133c18480871642099c03f813b001a388c8728021008e03b2006c001001e133c06580870612247c0068116805301ac07b91770002006400781d9005200fc4e2832f128624a449a8cf5126100fe0008f131642032c0e68123006100a6007800b004f19e44e2401980d600644ba8029007e009c007802d00321e6c0588083169202045004029800200a400c835512e90066000803f004e00a4423800f0612006464f8b37024e063402e841f156e0ea42af879680bb00041aa82b700aa41ec2084019800200fc0138029001e0c2483d809900ba00b4039806d00f200643ac91c10ede2b8c208406d816201b49774073801e0c240148027014601cc03c80188107255c198893680f3017442382b700aa106421a4073a61a000202ec00120f6211c0c68a830d3e01562ef8156807f003c01f8129000200fc0138029024e0d5463383a9156e157c8e48410807f00a4000830f057e006600c87fa804f0004014800f004e1f8c02e8c9e805b258c1988942804f00a400783090fc600b4039803f013a009a01fc00100e60afc42385b70c6e015401f821b07f22ba40c2822080e7000402ec5c3031a0882016c001061e00a42ed805d0ff500a6016802925a100b650f8ac1147e01cc01483fb001e00b404980b5010601e405740b5805200b404983fb0186287c057c0af0c6a4b843fe40af99861072016c073001e00b4047c93900f30cc44ac402d943e01cc046800f0612023c044802d005e1d1c26f8c8f0fda30fc6d680af00f102360008b21156e075c3fd871d0fda037a039ca1f147e00041878029001e0c2402b8073011e0224016802f0e8e137c046908a811f44fc0474073800201cc18a841301ce1652039c001156e0afc231859905da086c0f491f509b61bba02bc00503ee0bc41fd800f01860ccc46288cb1146015c0398c2f17f205ec13f8a871ba628aa02bc00100ae2c841c781c30ff6104c38e913f1cea422a014c00f0fc600a405a80bd92aa0c6c4c740b580521f8c0078c9f001645d2047cb6313dd00a63f1800f025200a4689800b147e1b04047409d863a264a014c001061e003c18492ef00520002047cac513d5020e4aa83311269005e689801680cf) (q (ReplayFast.packedGroup 5 0x543f189c5132628fc1db8fff1016287c3b785b7203e1c1c03a4011a27e28e4005c01b0019000e03587fb004225d40068011008e002c0018019021e014401792028043008400880030032388c0f8802b0e4228dc034812a8057006451c402180221c740058019001a01cc01d8079008e0134369805f0876117c908805b1f6627bc904858880230064008400b8ff6003400a80190006002c3f1802b004200d43fe801513aa000c33a801901861834308861301ba27cc4a78739054a2184450806e806b003400a80190006002c38e802b004200ec03c8047009a16a4369872108be484402d8fb31a2627c2015c10f018e176c015400b806e00d40058bda806f002c01a80191a26122201ac0190006043c00a80c70bb60034015c5c300f61a642808046803f19cc021804a8017018c001400580a64542001d177000600540028319021e096451f4005800a0034023804500c21664234801e800b0034023805d008a006401d87fb00da19cc01a87fd0c0e166426f845d0e9d000e00580050fbe019c00c8015147e287c4e2862f101a123c2d48c23006e0ee439c8002800b002c2ce8015021e28fc4f78a1f138a185c6118d851cba030c18b83b7101600142b7401980d60064015806300c900067a0800080e32c040004005800a01c203ec5cd000101e6059800080ef138c0004075a3ee0002039c213000101b6159800080d30dd4000405d9642000202dcb950001015e002807480ab4e74000404da0520002023cfb100010116043800080870e14000404186fa000201fc2ed000100f60e980008077074400040338672000200cc06b003228fa010c00108de445200cc021003200040068fb10eae17dc4ba402180320084015802f8002018c00a800d1f6201444e289ef005b28040168569199900b650089ef146e15a456c85fc8057000400680191f621d5c8bb80298bee0002010c005001a008400c8029002a030c3f189d50056018c64d8add10161dbc01689ef138a25644ed8feb0542264c51b8ed50bba3134437886b0792221c6a482d305ca10fc2d0402d925a012a015c005002a006401487e313aa167401086b10f36030c062800b19362b74405876f005627bc4e28a1f12b2276c7f58b63201a0a846268f8f132a01c401d402b8e860172014c00106960112011c0151389008600c800d00022a547d8401f8002021c59081d70ff61c7489f82990b310066035801f00320134000401f8632006600c806a8037000400d8bcb09be3ec200cc001001a3ec402192ee802f00040e1840a802b00041be800c8023358c51c400f8e1e0002003c00725dd0036008800d001e1f841df89928023) (ReplayFast.packedGroup 4 0x2a2200dc00f002a000400687e313de010c00e801b147d00762db8e4b0bb1006e0068001002e000c8a389c5143e403431c89391936256451b81790542355c17f401780761b6c0b18046801f007c01189ef00021d0c0388015001a1f8c0f98055001e005c51f400f8b6e392c0078594802f003406280a50d8a263c3b78b08801f003c01e85d8802303a43fd400b800624e2000c00100d5001e063801c80031fec5159143000e00049774005989e15c400683630cc23d1c31f8c2b15b20ee404b84170116330446684d1004a18441484001959a002c3cd800d0dea00140068001002e16dc7258c3b0fc607cc75e8591002200fc8844017801a0c6400d401180fa01dc018823905310006000802b021d000697780150022000c00080211272280401389ef0ad21ff4306861f002e264c04d851d138a1fec001893927760edc0908a38802f003400b80330c2e013c50f8629009235ec1f181eb15e50086000801f8dea0062002c0210035000600889ef1a261f8c00a802f002227bc00680050ff2185c0978a1f047e176c000804e800b264c0018939001a4eec00f89c5076e287c002880b02f20fb451c400b92ea002a017c00b005700444ba40198f36008400540118ff6358c89f80fb002244fc37a8019004328040408a3e803344fc00680110e3a))) (q (q (ReplayFast.packedGroup 3 0x3a342fd85f90a4a001a002ca3f00021f8c00a86f50012000c00689c51272280451c800517ea310473f800b143e2fe402c400b80a2011a004c00f0012002c00a8a3f0afa00b44e2400f8dea0064005c009002a00040078a3f0b3a344c3f189c5001628dc6ab8c9b15ba00446ab8b63201a05e439782fe8023346c77e400f801a344c3a18ed7025d00264f7801b046628fc178800d0002005c00d800f002a000c0048e8d138a24e44ac8a371402276c6ab8bf5002600443bd86471011004601c887110ee22c44448d29003e3fe4008401f87fa1ff406a813100ad00264e2800b146e287c0048d5708ea40340bc8bf906a6) (ReplayFast.packedGroup 2 0x451c32186450c5e0004005800f814227146838c41193641bc544400b801a4264511880b003a1dbc28f400780020034003823f008e1d343f64007825e0032002c0090fc6001451f80151402271451c8feb16ce31545fa8c411cc1001651f80090fc6001450089ef0002000c00692d324aa18a47b7804122e2)) (q (ReplayFast.packedGroup 1 0x1ac0028003002a009a002ca3f0012001400390d1002a326a003ca3f000a08cc0028009000e00548a386450c86002c00785a88017001c0048005002a) (ReplayFast.packedGroup 0 0x3df00d6000c032800d00021fec38e80288007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h94 h105 h110 h115 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u94 Z3199 94),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z4126 u51 51) u115 115),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,(R u7 Z1130 7),(R (R Z1772 u3 3) u51 51),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3752,Z599,Z599⟩,(R u123 Z1355 123),(R u70 Z1935 70),Z2713⟩,⟨⟨Z771,Z4062,Z771,Z771⟩,(R u94 Z1510 94),Z2126,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u123 Z3256 123),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4142,Z1002,Z1002⟩,Z1640,Z2348⟩,⟨⟨Z493,Z3472,Z493,Z493⟩,Z1174,Z1830,Z2486⟩,⟨⟨(R Z630 u69 69),Z3868,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u1 Z806 1),Z4078,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u94 Z1530 94),Z2185,Z2869⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3307,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1048,Z4158,Z1048,Z1048⟩,Z1696,Z2395⟩,⟨⟨(R Z526 u67 67),Z3547,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1210 u72 72),Z1850,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z4030,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1408,Z2016,Z2777⟩,⟨⟨Z872,Z4094,Z872,Z872⟩,Z1547,Z2255,Z2903⟩⟩,⟨⟨⟨Z424,Z3327,Z424,Z424⟩,(R u70 Z1095 70),Z1727,Z2420⟩,⟨⟨Z566,Z3645,Z566,Z566⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),Z1889,Z2689⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,Z2054,Z2797⟩,⟨⟨Z909,Z4110,Z909,Z909⟩,Z1570,Z2274,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4130,Z981,Z981⟩,(R u94 Z1616 94),Z2333⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,(R u71 Z1146 71),(R (R Z1795 u67 67) u115 115),Z2468⟩,⟨⟨Z607,Z3767,Z607,Z607⟩,Z1375,(R u70 Z1947 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,(R u94 Z1514 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2840⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3292,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1019,Z4146,Z1019,Z1019⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,(R Z1186 u8 8),Z1835,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z4018,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R u71 Z1993 71),Z2759⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3311,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4162,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1704,Z2401⟩,⟨⟨Z532,Z3585,Z532,Z532⟩,(R u57 Z1223 57),Z1863,Z2583⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,Z2025,Z2783⟩,⟨⟨Z878,Z4098,Z878,Z878⟩,Z1553,Z2261,Z2908⟩⟩,⟨⟨⟨Z433,Z3353,Z433,Z433⟩,(R u70 Z1102 70),Z1736,Z2429⟩,⟨⟨Z570,Z3668,Z570,Z570⟩,(R u94 Z1306 94),(R Z1900 u69 69),Z2693⟩,⟨⟨Z739,Z4050,Z739,Z739⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u57 Z2067 57),Z2803⟩,⟨⟨Z926,Z4114,Z926,Z926⟩,Z1576,Z2280,(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3237 u59 59) u61 61) u191 191),Z141,Z141⟩,⟨Z993,(R (R Z4134 u51 51) u115 115),Z993,Z993⟩,Z1621,Z2337⟩,⟨⟨(R Z473 u66 66),Z3427,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1153 71),Z1799,Z2478⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1379,(R u7 Z1965 7),Z2742⟩,⟨⟨(R Z787 u72 72),Z4070,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u94 Z1519 94),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3299,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1032,Z4150,Z1032,Z1032⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨Z507,Z3505,Z507,Z507⟩,Z1193,Z1839,Z2541⟩,⟨⟨(R u6 Z651 6),Z4022,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u71 Z2000 71),Z2764⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,Z1538,(R u123 Z2215 123),Z2889⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3316,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4166,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1715 u2 2),Z2411⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3610,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1231 57),(R Z1875 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z4038,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R Z2035 u8 8),Z2787⟩,⟨⟨Z886,Z4102,Z886,Z886⟩,Z1561,Z2265,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3376,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1116 7),(R Z1744 u66 66),Z2433⟩,⟨⟨Z576,Z3691,Z576,Z576⟩,Z1322,(R u6 Z1912 6),(R Z2697 u115 115)⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2076 57),Z2808⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4118,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1582,(R (R Z2299 u61 61) u173 173),Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3245,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4138,Z998,Z998⟩,(R u94 Z1627 94),Z2342⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,Z1163,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2482 u110 110)⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,Z1383,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4074,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 Z1525 94),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3303,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1039,(R (R Z4154 u51 51) u115 115),Z1039,Z1039⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨Z516,Z3522,Z516,Z516⟩,Z1200,Z1846,Z2560⟩,⟨⟨(R u70 Z670 70),(R (R Z4026 u51 51) u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2005,Z2768⟩,⟨⟨Z860,Z4090,Z860,Z860⟩,Z1543,Z2251,Z2896⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1721,Z2415⟩,⟨⟨Z560,Z3635,Z560,Z560⟩,Z1269,Z1881,Z2685⟩,⟨⟨(R u71 Z721 71),(R (R Z4042 u51 51) u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,Z2045,Z2792⟩,⟨⟨(R Z896 u66 66),Z4106,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1565,Z2269,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z450,Z3384,Z450,Z450⟩,(R u7 Z1124 7),Z1751,Z2439⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1923 6),Z2703⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,Z1468,(R u57 Z2083 57),Z2815⟩,⟨⟨Z963,Z4122,Z963,Z963⟩,Z1586,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z977 u52 52) u148 148),Z4127,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2330⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,(R u71 Z1139 71),Z1773,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3754,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1357 123),(R u70 Z1938 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z772,Z4063,Z772,Z772⟩,(R u94 Z1511 94),Z2135,Z2834⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3257,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4143,Z1003,Z1003⟩,(R u1 Z1644 1),Z2351⟩,⟨⟨(R Z495 u3 3),Z3473,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1178,Z1831,(R Z2487 u110 110)⟩,⟨⟨(R Z631 u69 69),Z4015,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,(R Z1979 u167 167),Z2756⟩,⟨⟨(R u1 Z808 1),Z4079,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u94 Z1531 94),Z2188,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z368,Z3308,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4159,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,Z2396⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,(R Z1213 u72 72),Z1851,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z4031,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,Z2019,Z2780⟩,⟨⟨Z873,Z4095,Z873,Z873⟩,Z1549,Z2256,Z2904⟩⟩,⟨⟨⟨Z425,Z3328,Z425,Z425⟩,(R u94 (R u70 Z1097 70) 94),Z1730,Z2421⟩,⟨⟨Z567,Z3651,Z567,Z567⟩,(R (R Z1293 u58 58) u154 154),Z1890,Z2690⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R Z2059 u72 72),Z2800⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4111,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1571,Z2275,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4131,Z984,Z984⟩,(R u94 Z1617 94),Z2334⟩,⟨⟨(R Z468 u66 66),Z3422,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1148 71),(R (R Z1796 u67 67) u115 115),Z2469⟩,⟨⟨Z609,Z3773,Z609,Z609⟩,Z1376,(R u70 Z1950 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z781,Z4067,Z781,Z781⟩,(R u94 Z1516 94),(R (R Z2142 u58 58) u170 170),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3293,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,(R (R Z4147 u51 51) u115 115),Z1022,Z1022⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,(R Z1187 u8 8),Z1836,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z642 6),Z4019,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R u71 Z1994 71),Z2760⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2886⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3312,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4163,Z1057,Z1057⟩,Z1705,Z2404⟩,⟨⟨Z538,Z3586,Z538,Z538⟩,(R u57 Z1225 57),Z1866,Z2586⟩,⟨⟨(R u7 Z700 7),Z4035,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2028,Z2784⟩,⟨⟨Z880,Z4099,Z880,Z880⟩,Z1555,Z2262,Z2909⟩⟩,⟨⟨⟨Z434,Z3372,Z434,Z434⟩,(R u94 (R u70 Z1103 70) 94),(R Z1741 u66 66),Z2430⟩,⟨⟨Z572,Z3670,Z572,Z572⟩,(R u94 Z1307 94),(R Z1901 u69 69),(R Z2694 u115 115)⟩,⟨⟨Z742,Z4051,Z742,Z742⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u57 Z2070 57),Z2804⟩,⟨⟨Z929,Z4115,Z929,Z929⟩,Z1578,Z2283,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u123 Z3242 123),Z161,Z161⟩,⟨Z994,Z4135,Z994,Z994⟩,Z1623,Z2339⟩,⟨⟨Z474,Z3430,Z474,Z474⟩,(R u71 Z1155 71),Z1800,Z2479⟩,⟨⟨Z616,Z3818,Z616,Z616⟩,Z1380,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z789 u72 72),(R (R Z4071 u51 51) u115 115),(R Z789 u72 72),(R Z789 u72 72)⟩,(R u94 Z1520 94),(R (R Z2165 u105 105) u110 110),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4151,Z1034,Z1034⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z510,Z3517,Z510,Z510⟩,Z1194,Z1840,Z2547⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1396,(R u71 Z2002 71),Z2765⟩,⟨⟨Z854,Z4087,Z854,Z854⟩,Z1539,(R u123 Z2216 123),Z2890⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3317,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1716 u2 2),Z2412⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1232 57),(R Z1876 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z4039,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,Z2038,Z2788⟩,⟨⟨Z889,Z4103,Z889,Z889⟩,Z1562,Z2266,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3378,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1118 7),(R Z1745 u66 66),Z2434⟩,⟨⟨Z577,Z3694,Z577,Z577⟩,Z1325,(R u6 Z1918 6),(R Z2698 u115 115)⟩,⟨⟨Z751,Z4055,Z751,Z751⟩,(R u94 Z1456 94),(R u57 Z2078 57),Z2809⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4119,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1583,(R (R Z2300 u61 61) u173 173),Z3098⟩⟩⟩,⟨⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨Z999,Z4139,Z999,Z999⟩,(R u94 Z1628 94),Z2343⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,Z1168,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2483 u110 110)⟩,⟨⟨Z625,Z3825,Z625,Z625⟩,Z1384,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4075,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u94 Z1526 94),(R (R Z2169 u110 110) u122 122),Z2859⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3304,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,(R (R Z4155 u51 51) u115 115),Z1041,Z1041⟩,Z1693,Z2392⟩,⟨⟨(R Z521 u67 67),Z3524,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1202,Z1847,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4027,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1404,Z2011,Z2770⟩,⟨⟨Z863,Z4091,Z863,Z863⟩,Z1544,Z2252,Z2897⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),Z1722,Z2416⟩,⟨⟨Z562,Z3641,Z562,Z562⟩,Z1272,Z1883,Z2686⟩,⟨⟨(R u71 Z723 71),Z4043,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,Z2048,Z2793⟩,⟨⟨Z898,(R (R Z4107 u51 51) u115 115),Z898,Z898⟩,Z1566,Z2270,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z451,Z3385,Z451,Z451⟩,(R u7 Z1126 7),Z1757,Z2444⟩,⟨⟨Z590,Z3743,Z590,Z590⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1924 6),Z2704⟩,⟨⟨(R Z760 u8 8),Z4059,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1480 u89 89) u125 125),Z2086,Z2820⟩,⟨⟨(R Z972 u148 148),Z4123,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1587,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z4128,Z978,Z978⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),Z2331⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,(R u71 Z1142 71),Z1774,Z2466⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1368 123),(R u70 Z1941 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z775,Z4064,Z775,Z775⟩,(R u94 Z1512 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3261 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4144,Z1004,Z1004⟩,(R u1 Z1647 1),Z2353⟩,⟨⟨(R Z496 u3 3),Z3488,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1181,Z1833,(R u57 Z2493 57)⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1389,(R u71 Z1988 71),Z2757⟩,⟨⟨(R u1 Z811 1),Z4080,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u94 Z1532 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3309,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4160,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,Z2398⟩,⟨⟨Z528,Z3582,Z528,Z528⟩,(R Z1215 u72 72),Z1852,Z2579⟩,⟨⟨(R u7 Z694 7),Z4032,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2022,Z2781⟩,⟨⟨Z875,(R (R Z4096 u51 51) u115 115),Z875,Z875⟩,Z1550,Z2258,Z2906⟩⟩,⟨⟨⟨Z428,Z3351,Z428,Z428⟩,(R u70 Z1099 70),Z1731,Z2422⟩,⟨⟨Z568,Z3661,Z568,Z568⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),Z1892,Z2691⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1439,(R Z2060 u72 72),Z2801⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4112,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1572,Z2276,(R u123 (R Z3050 u115 115) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4132,Z986,Z986⟩,Z1618,Z2335⟩,⟨⟨(R Z469 u66 66),Z3424,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1150 71),(R (R Z1797 u67 67) u115 115),Z2470⟩,⟨⟨Z610,Z3774,Z610,Z610⟩,Z1377,(R Z1952 u110 110),Z2729⟩,⟨⟨Z784,Z4068,Z784,Z784⟩,(R u94 Z1517 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3294,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4148,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨Z504,Z3500,Z504,Z504⟩,(R Z1189 u8 8),Z1837,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z644 6),Z4020,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,(R u71 Z1997 71),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4084 u51 51) u115 115),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,(R u123 Z2202 123),Z2887⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3313,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4164,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2409⟩,⟨⟨Z544,Z3606,Z544,Z544⟩,(R u57 Z1226 57),Z1869,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z4036,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R Z2033 u8 8),Z2785⟩,⟨⟨Z882,Z4100,Z882,Z882⟩,Z1558,Z2263,Z2910⟩⟩,⟨⟨⟨Z437,Z3373,Z437,Z437⟩,Z1110,(R Z1742 u66 66),Z2431⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,(R u94 Z1312 94),(R Z1904 u69 69),(R Z2695 u115 115)⟩,⟨⟨Z745,Z4052,Z745,Z745⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R u57 Z2072 57),Z2805⟩,⟨⟨Z935,Z4116,Z935,Z935⟩,Z1579,Z2289,(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u123 Z3243 123),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z995,Z4136,Z995,Z995⟩,(R u94 Z1625 94),Z2340⟩,⟨⟨Z477,Z3441,Z477,Z477⟩,(R u71 Z1156 71),Z1806,Z2480⟩,⟨⟨Z618,Z3820,Z618,Z618⟩,Z1381,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z791 u72 72),Z4072,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u94 Z1522 94),(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z512,Z3519,Z512,Z512⟩,Z1196,Z1841,Z2548⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1400,(R u71 Z2003 71),Z2766⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,Z1540,(R Z2218 u105 105),Z2891⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3318,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1073 6),(R Z1718 u2 2),Z2413⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1879,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2042,Z2790⟩,⟨⟨(R Z892 u66 66),Z4104,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1563,Z2267,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3380,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1120 7),Z1746,Z2435⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,Z1334,(R u6 Z1920 6),Z2700⟩,⟨⟨Z752,Z4056,Z752,Z752⟩,(R u94 Z1457 94),(R u57 Z2080 57),Z2810⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4120,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1584,(R (R Z2302 u61 61) u173 173),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u123 Z3254 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4140,Z1000,Z1000⟩,(R u94 Z1629 94),Z2345⟩,⟨⟨Z487,Z3469,Z487,Z487⟩,Z1170,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2484 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3854,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u1 Z802 1),Z4076,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 Z1528 94),Z2170,Z2862⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3305,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,(R (R Z4156 u51 51) u115 115),Z1043,Z1043⟩,Z1694,Z2393⟩,⟨⟨(R Z522 u67 67),Z3545,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1204,Z1848,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4028,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1406,Z2013,Z2771⟩,⟨⟨(R Z866 u2 2),Z4092,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1545,Z2253,Z2899⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3323,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u94 (R u70 Z1091 70) 94),Z1724,Z2418⟩,⟨⟨Z563,Z3642,Z563,Z563⟩,Z1277,Z1884,Z2687⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1424,Z2049,Z2794⟩,⟨⟨Z900,Z4108,Z900,Z900⟩,Z1567,Z2272,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z453,Z3386,Z453,Z453⟩,(R u7 Z1127 7),(R (R Z1769 u3 3) u51 51),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z593,Z3746,Z593,Z593⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1925 6),Z2707⟩,⟨⟨(R Z761 u8 8),Z4060,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u94 Z1508 94),Z2117,Z2821⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4124,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1595,(R (R Z2326 u110 110) u125 125),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3231,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z4129,Z980,Z980⟩,(R u94 Z1615 94),Z2332⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,(R u71 Z1144 71),Z1777,Z2467⟩,⟨⟨(R Z604 u5 5),Z3757,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1369 u89 89),(R u70 Z1944 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z777,Z4065,Z777,Z777⟩,(R u94 Z1513 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3291,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4145,Z1013,Z1013⟩,(R u1 Z1649 1),Z2354⟩,⟨⟨(R Z500 u3 3),Z3489,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1184 u8 8),Z1834,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z4017,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R u71 Z1991 71),Z2758⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u94 Z1533 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3310,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4161,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2399⟩,⟨⟨Z529,Z3583,Z529,Z529⟩,(R u57 Z1220 57),Z1860,Z2580⟩,⟨⟨(R u7 Z695 7),Z4033,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2023,Z2782⟩,⟨⟨Z876,Z4097,Z876,Z876⟩,Z1552,Z2260,Z2907⟩⟩,⟨⟨⟨Z431,Z3352,Z431,Z431⟩,(R u94 (R u70 Z1100 70) 94),Z1733,Z2424⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),Z1895,Z2692⟩,⟨⟨Z735,Z4049,Z735,Z735⟩,(R (R Z1449 u30 30) u157 157),(R Z2061 u72 72),Z2802⟩,⟨⟨Z925,Z4113,Z925,Z925⟩,Z1575,Z2278,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z990,Z4133,Z990,Z990⟩,Z1620,Z2336⟩,⟨⟨(R Z472 u66 66),Z3425,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1152 71),(R (R Z1798 u67 67) u115 115),Z2471⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,Z1378,Z1958,Z2736⟩,⟨⟨(R Z786 u72 72),Z4069,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u94 Z1518 94),Z2158,Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3298,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4149,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z506,Z3501,Z506,Z506⟩,Z1190,Z1838,(R Z2511 u51 51)⟩,⟨⟨(R u6 Z648 6),Z4021,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R u71 Z1999 71),Z2762⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1537,(R u123 Z2206 123),Z2888⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3315,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z4165,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2410⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3608,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1229 57),(R Z1874 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z4037,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R Z2034 u8 8),Z2786⟩,⟨⟨Z884,Z4101,Z884,Z884⟩,Z1560,Z2264,Z2911⟩⟩,⟨⟨⟨Z440,Z3375,Z440,Z440⟩,(R u7 Z1113 7),(R Z1743 u66 66),Z2432⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,(R (R Z1319 u89 89) u122 122),Z1905,(R Z2696 u115 115)⟩,⟨⟨Z746,Z4053,Z746,Z746⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),(R u57 Z2074 57),Z2806⟩,⟨⟨(R (R Z947 u67 67) u115 115),(R (R Z4117 u51 51) u115 115),(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1581,(R (R Z2297 u61 61) u173 173),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u123 Z3244 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z996,Z4137,Z996,Z996⟩,(R u94 Z1626 94),Z2341⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,Z1158,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2481⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,Z1382,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z792,Z4073,Z792,Z792⟩,(R u94 Z1523 94),(R (R Z2167 u105 105) u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3302,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,(R (R Z4153 u51 51) u115 115),Z1037,Z1037⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z513,Z3521,Z513,Z513⟩,Z1198,Z1842,Z2551⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4025,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1402,(R u71 Z2004 71),Z2767⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,Z1541,Z2250,Z2892⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),Z1720,Z2414⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,(R u57 Z1235 57),Z1880,Z2684⟩,⟨⟨(R u71 Z717 71),Z4041,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2043,Z2791⟩,⟨⟨(R Z894 u66 66),Z4105,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1564,Z2268,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z448,Z3382,Z448,Z448⟩,(R u7 Z1122 7),Z1748,Z2437⟩,⟨⟨Z579,Z3703,Z579,Z579⟩,Z1336,(R u6 Z1921 6),Z2701⟩,⟨⟨Z755,(R (R Z4057 u51 51) u115 115),Z755,Z755⟩,(R u94 Z1462 94),(R u57 Z2081 57),Z2814⟩,⟨⟨Z951,Z4121,Z951,Z951⟩,Z1585,Z2317,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u123 Z3255 123),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,(R (R Z4141 u51 51) u115 115),Z1001,Z1001⟩,Z1638,Z2346⟩,⟨⟨Z490,Z3470,Z490,Z490⟩,Z1172,Z1828,(R Z2485 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R u7 Z1977 7),Z2754⟩,⟨⟨(R u1 Z804 1),Z4077,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 Z1529 94),Z2183,Z2863⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3306,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,(R (R Z4157 u51 51) u115 115),Z1045,Z1045⟩,Z1695,Z2394⟩,⟨⟨(R Z525 u67 67),Z3546,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1207,Z1849,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z686,Z4029,Z686,Z686⟩,Z1407,Z2014,Z2776⟩,⟨⟨(R Z868 u2 2),Z4093,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1546,Z2254,Z2902⟩⟩,⟨⟨⟨Z421,Z3325,Z421,Z421⟩,(R u70 Z1093 70),Z1725,Z2419⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),Z1886,Z2688⟩,⟨⟨(R u71 Z727 71),Z4045,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1426,Z2051,Z2796⟩,⟨⟨Z903,Z4109,Z903,Z903⟩,Z1569,Z2273,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z454,Z3388,Z454,Z454⟩,(R u7 Z1129 7),(R (R Z1771 u3 3) u51 51),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R (R Z1347 u59 59) u155 155),(R Z1926 u166 166),Z2712⟩,⟨⟨(R Z763 u8 8),Z4061,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u94 Z1509 94),Z2124,(R Z2829 u51 51)⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4125,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
