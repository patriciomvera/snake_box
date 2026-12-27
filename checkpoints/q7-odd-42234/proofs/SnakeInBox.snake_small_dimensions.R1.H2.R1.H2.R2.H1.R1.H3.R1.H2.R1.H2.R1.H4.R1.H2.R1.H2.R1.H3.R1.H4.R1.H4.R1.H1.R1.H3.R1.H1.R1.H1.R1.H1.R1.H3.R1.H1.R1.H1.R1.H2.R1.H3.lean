import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16912621692) (lf 548883) (lf 548883)) (lf 26941189365801) (lf 12617996332616565440534) (lf 25636487230)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3457325)) (node (lf 6241361947) (lf 1613893) (lf 1603340847750594596) (lf 3391851)) (node (lf 99517413499043) (lf 15906611405) (lf 1135039063399170220) (lf 16644087928))) (node (node (node (lf 565253) (lf 12080021544) (lf 565253) (lf 565253)) (lf 33538661834789) (lf 136354476007636) (lf 1157563658807279808)) (node (node (lf 83418980732527781374738436) (lf 15301640264) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9298023808194401697948) (lf 123710025195735) (lf 3178821)) (node (lf 14832607389) (lf 1026932878448541828) (lf 1612349146651181094) (lf 3449251)) (node (lf 100617059360931) (lf 13893198023) (lf 132507192107217) (lf 1105992))) (node (node (node (lf 1286289) (lf 12886376500) (lf 1286289) (lf 1286289)) (lf 104465886920854) (lf 53332555816989) (lf 3260685)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 105015911309471) (lf 1585320401323032608) (lf 3391829)) (node (lf 12819095707) (lf 127008023109831) (lf 131957033582820) (lf 3473791)) (node (lf 102266259734699) (lf 1008921229322190992) (lf 9445818464106941382832) (lf 16912539772))) (node (node (node (lf 1695879) (lf 119858981978166) (lf 1695879) (lf 1695879)) (lf 34638576115739) (lf 123709890977997) (lf 3408153)) (node (node (lf 50031738707987) (lf 16107995236) (lf 50031738707987) (lf 50031738707987)) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3375457)) (node (lf 2885984291) (lf 120410416439491) (lf 7315693645) (lf 589829)) (node (lf 1433647) (lf 1531274456545771540) (lf 16913219770) (lf 14228267092)))) (node (node (node (node (lf 1597573) (lf 12482723864) (lf 1597573) (lf 1597573)) (lf 1080961229026328720) (lf 122609976533143) (lf 141304224751857)) (node (node (lf 10403094675) (lf 14362869846) (lf 10403094675) (lf 10403094675)) (lf 103916399665325) (lf 53332690034775) (lf 3391797)) (node (lf 6241361941) (lf 55531042021443) (lf 130307766132933) (lf 3285391)) (node (lf 810742502000967812) (lf 5436465223) (lf 7449927727) (lf 196615))) (node (node (node (lf 188423) (lf 589864) (lf 188423) (lf 188423)) (lf 12617949348) (lf 12765570287955625000986) (lf 3219847)) (node (node (lf 117110136283283) (lf 16912449608) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 123710025162911) (lf 3342663)) (node (lf 4228128799) (lf 1630279) (lf 131407277777063) (lf 3219847)) (node (lf 819750800901554310) (lf 16040714439) (lf 141303419347177) (lf 14362402902))) (node (node (node (lf 1679517) (lf 119858847760436) (lf 1679517) (lf 1679517)) (lf 8120623157) (lf 68725718605901) (lf 3244303)) (node (node (lf 819742003734659206) (lf 123159932829786) (lf 819742003734659206) (lf 819742003734659206)) (lf 864796144030826654) (lf 123710025179345) (lf 3359063)) (node (lf 14966841503) (lf 44535120437257) (lf 7449976931) (lf 1187845)) (node (lf 4094009381) (lf 5839167571) (lf 679987) (lf 1187880))) (node (node (node (lf 927837191354318982) (lf 16107618358) (lf 927837191354318982) (lf 927837191354318982)) (lf 11584834534455803985946) (lf 139103053766869) (lf 3244315)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 1597507) (lf 827491) (lf 3514795)) (node (lf 11208532131) (lf 7315497035) (lf 68726792429645) (lf 14362001413)) (node (lf 91277957943850287122169894) (lf 121510599237781) (lf 208915598639164) (lf 14630920282)))) (node (node (node (node (lf 1335443) (lf 14362001432) (lf 1335443) (lf 1335443)) (lf 3557187619) (lf 122060220711062) (lf 141304224686273)) (node (node (lf 15944596496403) (lf 15436611686) (lf 15944596496403) (lf 15944596496403)) (lf 106115557138605) (lf 6510338079) (lf 3359035)) (node (lf 10537361557) (lf 55531042086981) (lf 129757943210180) (lf 3424627)) (node (lf 1368103) (lf 7449731147) (lf 7449927727) (lf 12080021511))) (node (node (node (lf 1368199) (lf 15033172008) (lf 1368199) (lf 1368199)) (lf 103366241058964) (lf 14967087323) (lf 3416479)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 4228309023) (lf 1008928926708973726) (lf 3457353)) (node (lf 4228112407) (lf 56630151028807) (lf 130857454854310) (lf 3441021)) (node (lf 1400875) (lf 53331750412361) (lf 132507057660081) (lf 15301640199))) (node (node (node (lf 385041) (lf 16107601972) (lf 385041) (lf 385041)) (lf 3557105689) (lf 53332555767837) (lf 3522835)) (node (node (lf 1677910025) (lf 136354072559706) (lf 1677910025) (lf 1677910025)) (lf 141300197744829) (lf 123709890961617) (lf 3490135)) (node (lf 53328528777241) (lf 1663051) (lf 7315480619) (lf 1089576)) (node (lf 11611234469) (lf 6107619411) (lf 141303956185305) (lf 12215001142))) (node (node (node (lf 663569) (lf 12482838586) (lf 663569) (lf 663569)) (lf 33539064504365) (lf 123709890928797) (lf 3178785)) (node (node (lf 102815008776339) (lf 138555109113976) (lf 102815008776339) (lf 102815008776339)) (lf 5033746499) (lf 6913024067) (lf 3457381)) (node (lf 1351717) (lf 7315497029) (lf 132507057823949) (lf 15033171973)) (node (lf 16040468655) (lf 120960776315028) (lf 16980484317) (lf 15302008932)))) (node (node (node (node (lf 1089541) (lf 15435874328) (lf 1089541) (lf 1089541)) (lf 3691405331) (lf 136904298930389) (lf 141303956119745)) (node (node (lf 46731190542357) (lf 14227767368) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472861) (lf 6376087583) (lf 3277117)) (node (lf 12684894365) (lf 125907840311491) (lf 1062977070777794724) (lf 3252619)) (node (lf 56628540153895) (lf 14027448523) (lf 131957436235950) (lf 12482723847))) (node (node (node (lf 368657) (lf 16643981352) (lf 368657) (lf 368657)) (lf 105015642742935) (lf 1810525) (lf 3383707)) (node (node (lf 47832447049751) (lf 138552693194836) (lf 47832447049751) (lf 47832447049751)) (lf 106115691405471) (lf 1843297) (lf 3178833)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3359103)) (node (lf 3959775267) (lf 123709085573325) (lf 9445818464107210014928) (lf 1966087))) (node (node (node (lf 1433745) (lf 12886392886) (lf 1433745) (lf 1433745)) (lf 1405189058061467672) (lf 68725718556701) (lf 3162391)) (node (node (lf 32437539397651) (lf 16107962464) (lf 32437539397651) (lf 32437539397651)) (lf 106115557105825) (lf 123709622460577) (lf 3490139)) (node (lf 123708011454621) (lf 12175256455500821782594) (lf 1630362445313294378) (lf 12214902838)) (node (lf 12684992677) (lf 6107586579) (lf 16712007896) (lf 1573009))) (node (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 139103053717661) (lf 3424547)) (node (lf 1286173) (lf 13356277955) (lf 1876069) (lf 3424615)) (node (lf 29140078370853) (lf 14027432133) (lf 139104127590605) (lf 15436128358)) (node (lf 12819226791) (lf 1540282755446358086) (lf 139104127525053) (lf 1966225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 327704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607919) (lf 122610110881991) (lf 25636356158)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 106115557187757) (lf 9298154428528259072156) (lf 3522861)) (node (lf 2214830101) (lf 46734143692867) (lf 1603336999258325028) (lf 3441003)) (node (lf 125905692565667) (lf 8707854109071898132676) (lf 1135037413527748780) (lf 16912449541))) (node (node (node (lf 1220741) (lf 12214255656) (lf 1220741) (lf 1220741)) (lf 33538661834773) (lf 1794139) (lf 3162371)) (node (node (lf 83418980840616371454885892) (lf 15435874376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9298023808194401632412) (lf 123710025195727) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1026937276495052932) (lf 1612345298024710182) (lf 3473785)) (node (lf 127005338427555) (lf 14966972619) (lf 132507192107185) (lf 14227767303))) (node (node (node (lf 1417361) (lf 12080185396) (lf 1417361) (lf 1417361)) (lf 104465886920854) (lf 51133398294605) (lf 3326221)) (node (node (lf 118208171532435) (lf 16107880534) (lf 118208171532435) (lf 118208171532435)) (lf 864796144299327662) (lf 123710025212121) (lf 3424597)) (node (lf 14966579355) (lf 963883583311200390) (lf 136355080093924) (lf 3506559)) (node (lf 102266259726498) (lf 1080978823360118928) (lf 9445818463007429755056) (lf 196625))) (node (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 34638576050203) (lf 139103322218715) (lf 3424537)) (node (node (lf 10404224882845128286226) (lf 136354743648356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3408225)) (node (lf 2886000675) (lf 113263389532354) (lf 7315693613) (lf 1089608)) (node (lf 7449468971) (lf 1531270608053633044) (lf 2072701) (lf 14362001425)))) (node (node (node (node (lf 1204359) (lf 1572888) (lf 1204359) (lf 1204359)) (lf 1080969475564880016) (lf 122060287959238) (lf 141304224751841)) (node (node (lf 10403111059) (lf 14631305306) (lf 10403111059) (lf 10403111059)) (lf 103916399665309) (lf 6510338139) (lf 3424565)) (node (lf 6241624093) (lf 46734412161093) (lf 130307766132901) (lf 3482023)) (node (lf 1026915284114751620) (lf 6376005711) (lf 909391) (lf 1105944))) (node (node (node (lf 319495) (lf 14227767336) (lf 319495) (lf 319495)) (lf 12617949332) (lf 12765570287955624935450) (lf 3227907)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 4228341815) (lf 122610245099727) (lf 3375433)) (node (lf 6375612447) (lf 47833655337027) (lf 128108608413863) (lf 3375485)) (node (lf 1035923583015338118) (lf 16040845519) (lf 132507057856721) (lf 14630469639))) (node (node (node (lf 1679533) (lf 123157382692916) (lf 1679533) (lf 1679533)) (lf 3691323417) (lf 68725718605853) (lf 3260687)) (node (node (lf 963857191810515078) (lf 125358956118106) (lf 963857191810515078) (lf 963857191810515078)) (lf 860289795624386718) (lf 141302345490649) (lf 3408215)) (node (lf 8191210140627843104918) (lf 1477220814650114056) (lf 7449976907) (lf 196613)) (node (lf 7315234853) (lf 6107603027) (lf 203416228479026) (lf 12080021521))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 11584825526706189451290) (lf 121510733455517) (lf 3277083)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 5033730115) (lf 6778806339) (lf 3375461)) (node (lf 11476967587) (lf 5436448837) (lf 68726792429613) (lf 14362386518)) (node (lf 11879702699) (lf 119311307415701) (lf 1711436585126035516) (lf 15033171985)))) (node (node (node (node (lf 1597587) (lf 14630469656) (lf 1597587) (lf 1597587)) (lf 3557187603) (lf 123709622509781) (lf 141304224555201)) (node (node (lf 29138736029715) (lf 1966272) (lf 29138736029715) (lf 29138736029715)) (lf 106115557138589) (lf 52232909938767) (lf 3391803)) (node (lf 12684861595) (lf 97926090784102505085681668) (lf 129757943210148) (lf 3473779)) (node (lf 30239321546787) (lf 6375989319) (lf 132507192058063) (lf 12080701492))) (node (node (node (lf 1630343) (lf 15301640232) (lf 1630343) (lf 1630343)) (lf 1499191) (lf 14967070923) (lf 3449251)) (node (node (lf 47830836387863) (lf 126458065109076) (lf 47830836387863) (lf 47830836387863)) (lf 11732412989545260630046) (lf 1008928926708908190) (lf 3490121)) (node (lf 6375858207) (lf 56630687899719) (lf 127558852591782) (lf 3473789)) (node (lf 32438613270563) (lf 53331750395977) (lf 141303419314385) (lf 15301927012))) (node (node (node (lf 647185) (lf 136351522422836) (lf 647185) (lf 647185)) (lf 8120606761) (lf 68725987057741) (lf 3195157)) (node (node (lf 2214797333) (lf 138553095848026) (lf 2214797333) (lf 2214797333)) (lf 106115691323553) (lf 141302345474265) (lf 3359067)) (node (lf 10625473221738958618640) (lf 6107537483) (lf 7449894987) (lf 12080021509)) (node (lf 12684992683) (lf 5839151171) (lf 140754200363224) (lf 12482723857))) (node (node (node (lf 1319057) (lf 116560715481146) (lf 1319057) (lf 1319057)) (lf 33539064504349) (lf 139103322218701) (lf 3211553)) (node (lf 120407194820755) (lf 5570617411) (lf 6913024035) (lf 3506533)) (node (lf 29139809902627) (lf 7315628109) (lf 132507057823917) (lf 15301640197)) (node (lf 11745452199) (lf 118761551593620) (lf 16980484285) (lf 15435874321)))) (node (node (node (node (lf 73733) (lf 1966104) (lf 73733) (lf 73733)) (lf 3959840803) (lf 123159866687700) (lf 141303419248833)) (node (node (lf 46732801155093) (lf 14362001480) (lf 46732801155093) (lf 46732801155093)) (lf 139100905971885) (lf 6376054863) (lf 3277119)) (node (lf 14832378013) (lf 125908377182403) (lf 1892455) (lf 3375481)) (node (lf 56628540137507) (lf 14027448519) (lf 131957436039342) (lf 12483354682))) (node (node (node (lf 630801) (lf 16912449576) (lf 630801) (lf 630801)) (lf 12752183462) (lf 53332555817045) (lf 3178765)) (node (node (lf 84022336846697872777953286) (lf 119861129461846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115691372719) (lf 1585320401457348688) (lf 3211601)) (node (lf 12819112095) (lf 118211393151171) (lf 136905372803303) (lf 3383707)) (node (lf 102816082665643) (lf 132505178595533) (lf 9445818464107210014896) (lf 1966215))) (node (node (node (lf 1695889) (lf 12214403126) (lf 1695889) (lf 1695889)) (lf 1531963) (lf 105180088500219139439820828) (lf 3227927)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 141300197728433) (lf 9445746397716005191888) (lf 3277149)) (node (lf 864779649745649808) (lf 113813212455107) (lf 1630363544824922154) (lf 12482723845)) (node (lf 15906218149) (lf 1744981) (lf 2072795) (lf 589841))) (node (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 9298167940976811344076) (lf 3457315)) (node (lf 2214830107) (lf 13624713411) (lf 59930162520133) (lf 3457383)) (node (lf 55528357437477) (lf 15906513101) (lf 139104127590573) (lf 1966085)) (node (lf 16040452263) (lf 1540282755446358038) (lf 1153060608667254972) (lf 16643981329))))) (node (node (node (node (node (lf 1204357) (lf 12080021528) (lf 1204357) (lf 1204357)) (lf 132504104607917) (lf 122610110881943) (lf 210014103650366)) (node (node (lf 82814444134824463330082835) (lf 1572936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115557187741) (lf 9298167940976408625308) (lf 3457327)) (node (lf 4093911069) (lf 55530236715075) (lf 13134568224772871192612) (lf 3457387)) (node (lf 125906229436579) (lf 1695823) (lf 1957999) (lf 16912523388))) (node (node (node (lf 1351813) (lf 12482723880) (lf 1351813) (lf 1351813)) (lf 11363464594523139899412) (lf 50033349713947) (lf 3187075)) (node (node (lf 99516339626131) (lf 1966152) (lf 99516339626131) (lf 99516339626131)) (lf 9298010295745849426076) (lf 123710025195679) (lf 3342661)) (node (lf 1302559) (lf 8412670172895966150788) (lf 13208364209366475784230) (lf 3506553)) (node (lf 127005875298467) (lf 16040714443) (lf 132507192074449) (lf 14228185172))) (node (node (node (lf 1679505) (lf 116560312827956) (lf 1679505) (lf 1679505)) (lf 3691421737) (lf 68725718605909) (lf 3162383)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 864796144299327646) (lf 141302345490653) (lf 3473749)) (node (lf 12819095703) (lf 1035941177349128326) (lf 136355549880550) (lf 3539327)) (node (lf 4094009387) (lf 1080987069898670224) (lf 811091) (lf 1187864))) (node (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (lf 11584834534455804051498) (lf 123709890977949) (lf 3162395)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3440993)) (node (lf 3422904355) (lf 5436448843) (lf 8389501005) (lf 14227767301)) (node (lf 4228243495) (lf 1531274456545656852) (lf 208915598770268) (lf 14362484822)))) (node (node (node (node (lf 1335431) (lf 589848) (lf 1335431) (lf 1335431)) (lf 3691421747) (lf 122060287959190) (lf 141304224751809)) (node (node (lf 84672462880915) (lf 15033958496) (lf 84672462880915) (lf 84672462880915)) (lf 139100906021037) (lf 6510338135) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 55530505183301) (lf 128108474179749) (lf 3359091)) (node (lf 1026919682161262724) (lf 7449747535) (lf 909359) (lf 327687))) (node (node (node (lf 581639) (lf 14362001448) (lf 581639) (lf 581639)) (lf 12148048020) (lf 12765561280206010400794) (lf 3326211)) (node (node (lf 810733704834072708) (lf 119860995244116) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228341807) (lf 122610245099679) (lf 3408201)) (node (lf 2080595991) (lf 56629748359235) (lf 131407143297191) (lf 3391869)) (node (lf 2751782921) (lf 8781650092566125297862) (lf 132507057856689) (lf 14630838362))) (node (node (node (lf 918828892453732484) (lf 125356405981236) (lf 918828892453732484) (lf 918828892453732484)) (lf 8120623145) (lf 53332555767885) (lf 3326223)) (node (node (lf 18143619768341) (lf 126458467762266) (lf 18143619768341) (lf 18143619768341)) (lf 106115691421873) (lf 123710025179297) (lf 3424599)) (node (lf 1318945) (lf 1477224663142154248) (lf 7449976875) (lf 1089560)) (node (lf 7315365933) (lf 5704933443) (lf 2039929) (lf 12080783412))) (node (node (node (lf 139273) (lf 138550679928886) (lf 139273) (lf 139273)) (lf 855787295844155546) (lf 123709890928845) (lf 3522845)) (node (node (lf 102814874558611) (lf 16644964472) (lf 102814874558611) (lf 102814874558611)) (lf 5570601027) (lf 6778806307) (lf 3391845)) (node (lf 11476983971) (lf 7315529805) (lf 13429788191944442740780) (lf 14630469637)) (node (lf 11879702695) (lf 121510330671253) (lf 1711436585126035516) (lf 15033573472)))) (node (node (node (node (lf 1597603) (lf 15033171992) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 136903762043093) (lf 141303956250849)) (node (node (lf 46730922074131) (lf 16644571256) (lf 46730922074131) (lf 46730922074131)) (lf 139101174472885) (lf 6376087639) (lf 3440955)) (node (lf 14832345243) (lf 97926681079912863791333380) (lf 127558718357668) (lf 3506547)) (node (lf 56627600613411) (lf 7449731143) (lf 132507192058031) (lf 12214255623))) (node (node (node (lf 40134926082057) (lf 15435874344) (lf 40134926082057) (lf 40134926082057)) (lf 34638307680279) (lf 14967070875) (lf 3482023)) (node (node (lf 47832447000599) (lf 16107864148) (lf 47832447000599) (lf 47832447000599)) (lf 106115691405495) (lf 1008928926440472734) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 56630687883331) (lf 130857387475110) (lf 3506557)) (node (lf 3959791659) (lf 12396576851988690042896) (lf 141303419314353) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 138550545711156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8120606745) (lf 68725987057693) (lf 3227925)) (node (node (lf 10330320810210796666888) (lf 125359358771296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 141300197744817) (lf 123709890961569) (lf 3391835)) (node (lf 106113677910173) (lf 6107553867) (lf 1630363545496207434) (lf 12080685108)) (node (lf 11879686309) (lf 5839151123) (lf 17181909224) (lf 12483436602))) (node (node (node (lf 1450129) (lf 117660227125306) (lf 1450129) (lf 1450129)) (lf 68723570860085) (lf 139103322218653) (lf 3277089)) (node (lf 837756402579759250) (lf 6644359235) (lf 811075) (lf 3359079)) (node (lf 55528088969251) (lf 13758980293) (lf 139104396091597) (lf 15301910628)) (node (lf 12819226795) (lf 120960574849172) (lf 16980353213) (lf 15436226662)))) (node (node (node (node (lf 172037) (lf 16643981336) (lf 172037) (lf 172037)) (lf 3959840787) (lf 136354006221012) (lf 1157563659344281824)) (node (node (lf 46732801187861) (lf 14630469704) (lf 46732801187861) (lf 46732801187861)) (lf 139100905971869) (lf 6376054815) (lf 3350935)) (node (lf 12684861589) (lf 125908377247941) (lf 61029808365639) (lf 3408249)) (node (lf 56628540203047) (lf 14966989007) (lf 131407076245678) (lf 1572871))) (node (node (node (lf 630813) (lf 100067638165556) (lf 630813) (lf 630813)) (lf 12752183446) (lf 53332555817037) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115691372703) (lf 1585320401457348640) (lf 3342673)) (node (lf 14966595743) (lf 127007486173379) (lf 136905372803301) (lf 3408255)) (node (lf 102816082649251) (lf 132506252353743) (lf 8892402629997261095088) (lf 16643981319))) (node (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 34638710399019) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 869299194305052832) (lf 8302034753247350751392) (lf 3342685)) (node (lf 1008894837821505680) (lf 120410416455883) (lf 1941613) (lf 12483338298)) (node (lf 15906349229) (lf 46734814781461) (lf 2072763) (lf 1187912))) (node (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3522851)) (node (lf 1946378261) (lf 13624729795) (lf 59930162274341) (lf 3506535)) (node (lf 55528894308389) (lf 14832738501) (lf 1135039063399366860) (lf 1966213)) (node (lf 16040583343) (lf 1540278906820018198) (lf 7449862207) (lf 16644186232))))) (node (node (node (node (node (lf 1335429) (lf 12214255640) (lf 1335429) (lf 1335429)) (lf 864788446912544912) (lf 119311441649815) (lf 210014103650366)) (node (node (lf 10134659219) (lf 14228652116) (lf 10134659219) (lf 10134659219)) (lf 139101174472891) (lf 1826911) (lf 3375413)) (node (lf 4093878293) (lf 46734412128323) (lf 1603340847750348836) (lf 3342701)) (node (lf 125906229502117) (lf 5436465227) (lf 909415) (lf 1187847))) (node (node (node (lf 1613957) (lf 1572904) (lf 1613957) (lf 1613957)) (lf 103915996881045) (lf 12765570287955625001034) (lf 3195139)) (node (node (lf 117108525670547) (lf 16643981384) (lf 117108525670547) (lf 117108525670547)) (lf 9298023808193998979228) (lf 123710025162959) (lf 3162439)) (node (lf 2214846487) (lf 1026937276964839556) (lf 131407277777095) (lf 3187075)) (node (lf 127005875364007) (lf 14966972615) (lf 132507192074417) (lf 14362001415))) (node (node (node (lf 1417373) (lf 117659824472116) (lf 1417373) (lf 1417373)) (lf 3691421721) (lf 51133398294557) (lf 3211535)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 864796144299262110) (lf 123710025212065) (lf 3490133)) (node (lf 14966579351) (lf 44535120453701) (lf 136355549880548) (lf 1105925)) (node (lf 7315234859) (lf 1080987069898653840) (lf 811059) (lf 327697))) (node (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 11584834534455804051482) (lf 121510733455565) (lf 3195163)) (node (node (lf 87421711769747) (lf 16108011622) (lf 87421711769747) (lf 87421711769747)) (lf 1153027620096835744) (lf 6913040483) (lf 3490145)) (node (lf 87650737709102135901454371) (lf 5167996997) (lf 8389500973) (lf 14228168788)) (node (lf 7449600047) (lf 121510599237829) (lf 208915598770236) (lf 14630469649)))) (node (node (node (node (lf 1597575) (lf 14227767320) (lf 1597575) (lf 1597575)) (lf 3959857203) (lf 118761685827734) (lf 141304224686305)) (node (node (lf 1220629) (lf 15302393956) (lf 1220629) (lf 1220629)) (lf 139100906021021) (lf 6510338127) (lf 3178809)) (node (lf 10805813403) (lf 55531042054213) (lf 130307497435301) (lf 3391859)) (node (lf 1026919682631049348) (lf 5302214727) (lf 7449927759) (lf 1105960))) (node (node (node (lf 1237127) (lf 14630469672) (lf 1237127) (lf 1237127)) (lf 103366241058964) (lf 12765570287405265141786) (lf 3350935)) (node (node (lf 954848892909928580) (lf 123159530176596) (lf 954848892909928580) (lf 954848892909928580)) (lf 4228341791) (lf 1008928926708973774) (lf 3424585)) (node (lf 4228112411) (lf 47834058006599) (lf 130857454854342) (lf 3416479)) (node (lf 2751766537) (lf 1712209) (lf 141303419347121) (lf 15033171975))) (node (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (lf 8120623129) (lf 68725987057749) (lf 3424531)) (node (node (lf 2214797335) (lf 16107913306) (lf 2214797335) (lf 2214797335)) (lf 106115691421857) (lf 123710025113761) (lf 3473751)) (node (lf 53328528793625) (lf 1477224663142137864) (lf 7315677259) (lf 327685)) (node (lf 90673421238059478307651620) (lf 5704933395) (lf 3080313) (lf 12214255633))) (node (node (node (lf 270353) (lf 12886425658) (lf 270353) (lf 270353)) (lf 1548349) (lf 139103322218709) (lf 3522847)) (node (node (lf 120407060603027) (lf 16913399932) (lf 120407060603027) (lf 120407060603027)) (lf 6644342851) (lf 843875) (lf 3424613)) (node (lf 93469629776035) (lf 6241755205) (lf 139104396091621) (lf 14630821978)) (node (lf 12819243183) (lf 120960776315076) (lf 17249050845) (lf 15301640209)))) (node (node (node (node (lf 873787397950718084) (lf 15301640216) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405347) (lf 136904298930391) (lf 141303956250817)) (node (node (lf 46732801122323) (lf 16913006716) (lf 46732801122323) (lf 46732801122323)) (lf 139101174472877) (lf 6376087631) (lf 3506491)) (node (lf 10805813397) (lf 117111747289283) (lf 129757741613220) (lf 3539315)) (node (lf 56628003282983) (lf 7449862223) (lf 131957436235982) (lf 12214919222))) (node (node (node (lf 237585) (lf 1966120) (lf 237585) (lf 237585)) (lf 11437260579116744491030) (lf 999920078253801626) (lf 3514795)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 106115691405487) (lf 1004422578034032798) (lf 3195211)) (node (lf 10805829787) (lf 56630687948871) (lf 132506789404901) (lf 3539325)) (node (lf 3959808043) (lf 12396644407632502292496) (lf 132506789224625) (lf 15436144742))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 8120508441) (lf 68725718556749) (lf 3277077)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 141300197744801) (lf 123709890896033) (lf 3440987)) (node (lf 123708011454623) (lf 6107521091) (lf 1630363545496207402) (lf 12214255621)) (node (lf 12685025453) (lf 6107586627) (lf 17181909208) (lf 1572881))) (node (node (node (lf 1712273) (lf 119859250413626) (lf 1712273) (lf 1712273)) (lf 68723570860077) (lf 139103053717709) (lf 3391779)) (node (lf 981871590655615122) (lf 6644392003) (lf 811043) (lf 3408231)) (node (lf 55528894275619) (lf 15906480331) (lf 139104396091565) (lf 15435874309)) (node (lf 16040452267) (lf 1761367) (lf 141304224653533) (lf 1966097)))) (node (node (node (node (lf 303109) (lf 16912449560) (lf 303109) (lf 303109)) (lf 1482805) (lf 136354476007638) (lf 1157563659344150720)) (node (node (lf 83417800140907063963435012) (lf 15033172040) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9298023808194401697964) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 14832345237) (lf 954875284410613892) (lf 1612349146651181126) (lf 3424633)) (node (lf 88859811120685952419553286) (lf 16040730831) (lf 141303419363565) (lf 589831))) (node (node (node (lf 9887797121271134814212) (lf 102266661453876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282282134) (lf 68725987057755) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 125358687682646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911309487) (lf 1585320401457250336) (lf 3375445)) (node (lf 10671579287) (lf 127008023044291) (lf 1117024664621465828) (lf 3441023)) (node (lf 95669055742114) (lf 132506252353741) (lf 9445818464107209818288) (lf 16644104312))) (node (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 34638576115755) (lf 123709890978005) (lf 3375385)) (node (node (lf 50031738740763) (lf 126459138850916) (lf 50031738740763) (lf 50031738740763)) (lf 1153027620231151792) (lf 9445746397716005191840) (lf 3277151)) (node (lf 1008911880453062800) (lf 120410282221763) (lf 8389501029) (lf 1572869)) (node (lf 8707709976289488486564) (lf 1531274456545771588) (lf 1794235) (lf 14227767313))) (node (node (node (lf 3422724115) (lf 16107651130) (lf 3422724115) (lf 3422724115)) (lf 11658617006051033448476) (lf 9298167940976811344028) (lf 3227943)) (node (lf 4093878299) (lf 111063963566275) (lf 1603340847750594628) (lf 3359083)) (node (lf 55528894341157) (lf 15906480325) (lf 1135039063399366828) (lf 16643981317)) (node (lf 1450033) (lf 1540282755446259734) (lf 25636487262) (lf 16912449553))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120a4ffc6cb0e5e1c3a4f3c3c906660c3c1fc890b07bd261602d8057086212da2fcc5f905c51bc61e485390fba1fd41998639930a28d231ac0b507f508d64ff863109d2279c3f684190fba1f841e4830f12421bac37886390c6a1b2438687390d8a172c1ef8439046a1fe2520c3fb0c0e02c405a82a9148108d603b807500e618542e084e10b0a121c30383fb055208d40588a41847a1f424f3c9ff0c6213a427c807700ea12343fc89e70a021bac31c8739148217042c28a22948301dc03a8045008618242ff85830b0a16f251fc5850bfd27fe31884e90ff227fc3ee8501128228a251ec3c907bd28ee11e82a90c0527fe03b807500b601642ae89e70ba227fa4f3c55f13ce18244004a398ff228de30b87d8946b0f241f049c7938e1402514c53b14521fd2519c5cf0ff928c60d28534945f06942994a2d8c1e1fe24a8c9ed061e2542515c6eb0a0128a61998a278b0e147a512c6090ff1288e24685fe8c6318c43ec4a1d82e208b2318c6310ffa28742ea8a218c2e1fe250ec6310ffa1f240be87cd09f201d403980450086174417382950b06287450fc53b0ff1287631887fd0ba201dc03a805b00b21fe4505c59d0b7d23d647a86ee8c63282c31889c49437161c2904a19861a13fa50bc30506560d2a50ac44f0bc9284e30785fa9423157c2f34a0f8332148a505c7c902fa1f343968171141620042af89fb0bcd28361e683cf1209282e3e4817d0f9a05c411482950fb128262748561062213fa503c53b140b18242ea4a03811e08b24f3c07700ea279a500c7870e9201ac04a8099120927fe2df853b0b3927f610a85ca93f709bc11449f98bfe161429746278e52189a483c90700a927de05a83fc93eb156c2ab836906b125d604d89748c7718ec01f48f791ee1c7a4f9c3c913e3026c1f049ef84ae1f224f6c30f09fd27ae3ec861b0ff118964a884fe8c47189431149e986660fe24f3c55d0b861fe24f2c30f13c713fc4f0c94f07bd1ad60da81b90852109c06d80e106ae0d4c48243258e4e1ad2150c2fb06ea0c9214fc2a1008e0a7a4efc169045926661df899892ab0a644aa437b86f60de428849dd8b2a068c29849bd868226f24edc37d063d276619f89d70a5e10442ca8593018e01a24ebc015067e14bc29985950351275646a8417117d274e44f8417113527461be8324939f01cc03b87e50fda105c27149cd8bb6122c46849cb852a08aa4e4c4a709b5271e05c85ce938b1c742e749c38e7e270631985ce8d631c2c35849bf9262173a4dec5930a5d26ee2ae85109373253438e493f927e147a4dbc5e5136b252439546f58c721bd4291401980321d2a4d9c48d132226c649d83f8933b1c84366498592160fe24b8c73b0d91250649186ea8d371a6c3bb40198032263c3bf469b933a1dca159c0550566192c384869a926b0ccc28f46598cb21c9c338438b87162612326c021003a25c2317c2810451006e02a862f0c9900660588019016a1d5c4a089350c72175c39c89b10ee210643b285d512f21b0431886ad003526c611e82a9132126be13a826692ff1bd439d86aa80331da4058894112fe17543af877b0a761d3c00c824b0ead26b6360872f0dc526ae106875293530be41a249a78b1e17fa4d2c5710099268e30189a192921baa4cfc95112412676010801f1289266e0c88242933315c42e149838aea260a49fc93f0df9265e47a86c2932b139c28f498d89ce148a4bfc98d0ea524d635585d5003725fc010801b1269264e15a823c93231234301498f84ae1d3a4c6c2510e9d262e2ff89490dc126260fc80689213242439c49878a76174a4c2c38d0bfd1a2639786888ddb1cbc37649838aee0132292c5870a4918ce319871e8ccb1c9c33243978c060e5c3004981882e1032333c7290ccd25fe3bb853b0ef525f61ad82fe92f70a541704979804200744ba4977863a01324bac3c907c525ce18b83ee8af715ec0264971889e0f924b7c16b037d25b624385fe92d71c744b4c72f0e59259e30c85d28e8f10542ec40198e8e006411f823d03f206ac0088169045208b414982d1015e259620a85d692c710542e94961882a257e29c85d8928325043af495d8c621bda4adc48b0c052566256841092af105c4924955852e0132363c3e30c6f18dc36349538c1a175a4a8c3e3129f1bc438586c4929b1cbc360494b8ade144a4a4c73b0e71251e491871a928b139c281467f8e3219fa4a1c60d0ba91a4631c86909283185c3bd493f86961ace31b86b2927b0cdc1fc83970a3d24ee36687210e7d24e630b85d4926f13bc2e549358ec20ccc1a5449387a2124c19b83f892670ca428f49318e3624be31c87390c0124b631c87390c0524ae14a82e69253105c493c53b124b18542e949238e761bd2490c30f0a05247e2738500923b0a44026491b8796172a48cc4150819245e28a851306fe15cc02649158a2a144c1bf831e83370ea40cd491389d2157c2aa46ff8e761bfa0cdc1fd00d102e6376872f0e3902de05c80b70335067638586fa8337066c0ce88fb91f6000a488c08f07c1243e31a86f0921b0c3c1ef490b8d92242631c86be920f191c314c03f0c5218f2311c62300052416001803f0c461c9c31d49038d6a1c9c35c49018556180247fc30f113d23f61b082fe91f7015431387290c8d23e6323805491ef179447ac6330e6123ce42c824d104d) (q (ReplayFast.packedGroup 6 0x276600789d893af003c4eb40b7805202da540c033150114962778524817b00a405e415380de054a050c01d0141028e00e80a2817f00a405f40bb805202ea0cfc02b033d0ce60168338862b008418a43b780e20eda1dac0710769027e00e809e93b7183452149a9806626a2013c02713b5274601389d0878b01dc1e2434380660d0a1a2c03306890c8e0138322878f01dc1e343c180ee0f021e1c077078502b601180ac815f008c057420980ea0822103c075040d082e03a820a82b701cc0ad415f80e6057a0aec07302b9066e019819a819300bc06440cb805e032a0d4c03103510c7e013831e831f00940c741ab806206aa190c02706410c9e0138326831700940c5418d804a06320c4c02503112a360398a8c8e5b0dd439642a1804e0a8249bc41d09b51c3e397870f126d2aae0ac82e6873f16ec1cf85c28e0b1c2c382468b8e421a2a550c49511591c0639787008c8f043c170463d954a162c02a86470e5218f455085670aca00fa554c3d111552a9e1df84e08c8b191402a4a5586662952552c455154709f42f44aa18bce179413e827b08a600fa158c2b1153f12443014a9d892a0f441fc4a9b8b8a13fa54cc43f11592a5e0ac82e28d47139c45846278c4e000a189c03f062618fc38c86a2952b0ca42974a93887e1792548c48b151f161c2ff4a8d826e043c0ae4a8b84de179a4d2c33b08151c9e1e888ac8aff15cc4d2457d8afa012c2bf46a78e4e1a9a544c61711692a1e4808858950b069412142c5828a052448c42c3858a018c161471f8e621b9422a871f0bd12a0e2e385f10c011be637c87210e7e1802540c34307360ea42de4a7f88f211dc0264a7d88e611d40264a7982920b1a52bc22d045204740574915922a2906013851493cb139c4f249e38796278a51bc70f0b9528a61a384ba927f00d449f49898062262250fc87310e221dc500c3cb121927fe107820d10ad27f620a83f092370c3c48d84ff121e1c4a4e7c9fd13fe18d2322c7270c891cb617d83628d83147c4a084fe8cbb172c4ff83f8808b015405d864b0e121972021c3df129e140a020c7f90906010423487e114821fc44e784630fda287c3fa8439091a279c3ee40418ff210e424189cf143e010422f87ed008614f43fa880100ee01d40228a370b8501162ae8587136e288a021c7dd10021fd403b807500b2010c02d80450fe2139c2c1859d0abe16f452b8a2882cb157c2f240419002273c50f8041008a10e43f0848514d61f143ee87f90fea0f241998a790fe201dc03a853d0b8617042ae858509de059439786f70a3d0596360872d0e021c3c1ef83e10bda155c2e5830b060605940e28a0094f30c3c1ef86c10e5e1ab453c834a8d871c843614a1f943e28e42ea46ef8e421bba4e7c4830bb6273a331c7210cc517c62f8874094b7185c2eb49cf93de1ff42618a5b097229ac4e74a5b8fca27bc3fe8041008a296c2424a5794ae1792357c7210d5d27be4f787c494e316f429b855f0fe11c7e08284bc8bf313bc2c389848bef161c30045f1833a147a241c4c300ee01cc02080450bee17c423e8483145a138a2f8c5f10ffa29c423787ed0fd2122c2e7871f0e4217e2512c33314170fe428f8987833a1b3a2f8ca2514e217dc2f887f900ee01d402c805b130e282a512ca2514e129ee52585fe8d9b179439887210d9a0fe2538c4c30bee01040228a7094f300d43e44a778b0a180253ac2a9047529ce29c853094e301dc039848113d6138a535c6150ff1293e52087f89373173c4dc83de948315bc03b80750c1228fe29e85c293f3122c364c9c30bfd17de2618041008a17dc25c84d30d921f944e784130ffa120c39cca3f0f891bee18083de8de3167429b85c28d9317dc3f48041008a10e41e88a6b0ffa10643f084830f8a1f7437887f1061e0f7c35f873b0d921ce424a89e70fea1bec52787f88df7161452046f194d61ff402280410bee106424187dd0f8a1f843f483d109a610e424a86fb013628d437886bf0e761b2439c83f906520ccc4fc87f494d71fa424a8a6a8c93192402a48f791ee173a537c33307f925ae4b585ce94db14dc2884a6b8bee134c03a807314d61c8439f860305520b943ec4a3f84aa1bee3ec8a430f9917de3f48041008a11f424087ed00ee01d453687fd082a1f743f283d109121fe430485f70a7617c42e145f78fea0ccc1fc86cf0da21c2c37486fb0e8628fc2fb853d0fe2139c5144a6d8f8a09543e6892b80ea01cc3fc87d90c2224aa2fcc07700ea01cc39f85ff0c061fe42c282a90fb218442fc4a6b8e3e173a534c0550c961c2433a81528bf317e42df46e78dd21b9a293c31b0a22149c17f4a6394c612f2533c26f0bd1299613a85e894c725c43704a5792461caa261c4c31002121c21c805b00ae1f6452b807500e60b9417382a904de180c530c9b50bd1297e2f28a5d936a17fa52bc4c514ad296e20a8a599472175a52bc4310965130e261805b00ae11a423784b294ab13bc28f4a53815208ba528c17d123d130e0228041098610c423e45f780ee01d42e085f70b79293e03b80750c1214ec2e04a4d8aba13fa4c2c1990a41130e26184c5130a175c3fe495d8332172c290895d0e1d1a36390868c94971cfc524c7210df1291e3a1863707bd26164c287cd148b09543e24985898a26143ec8a4380ea01cc4954985930a011402084850942) (ReplayFast.packedGroup 6 0x1aa607089048ceb0f44107867509d219e4349867b159119d610783d10cea0d9c4c8467582fa083c1e883db09d219bc33c86930cba1b84343867b0cfa1cf41fd8019067304c417a802d055a17fc1ca80550c8a195c33a86a9085212f406d83388d53083c220843d0c7609c4112807b04a2028219cc25102a50bd6038806f097d03ee425820f09d2197446c85d5113e0ccc29d88d68007000c15480fa80d31fa4007800b001a01a2081c4bb05ea0e241f083df012e0d1c1b5833881f7040c07d46a7841e1a4a07dc7c101f5040e3e08103116222b445588450d43180c1e886a882071f0408188bf117622f430183cb08762afc39e41038792040c46588490d52180a1b3c73f09d219da081c3c902061dcc3d888d5109a10ec10786030e7e1cf43a186c3133a19dc34286e707be28d41fc82f5084e12ec1b38347012e1a82081c3c9143e208442587530f221f2c301843b0e7e1cf43a186c3133a1a1437383df146a0fe41fd8427097a0c3c1888309020601ec3534a1f8c060f24354cac70e79000e3e0800301f721e4439887b10ee21d421d80fb129a287a177cab101c503ee439887910ee0f2c21d87d30f321b2c371873d07f20fec25d84bd0c0617fc1c4812703ce015433580fb08521b5c3618a1e81f7049c04080fb01c5000e3e08003108a2084425884d0ea61e443e58849108e10ec1e582ef129a1a141ef8429084e0c3c188830901be036c07086a707f219ec3a186030bfe0ab4130839111f21a4c27686268d4f1bb43538693043618ac354863f0ac61c52353c4e709da1aa2177c845108e0f2c365873d07f61d8c022c0b1047a20f2001c20f0f82000c45888ab115a0f4456288ad07a21b2c39e83fb0ec602c411e885c8007083c3e080030ee620cc3d887ef11aa22fc465843b07a22b044a686850d260f7c51a8429084e0bbc04d809701be0d9c56683f9008a1a861c78339862a1a84353862309e60ce2566c67b12e21d0c3708603055a2aca022c3f907f60e3c1a384bb0dc225243018763055a0112560c3d108761fbc3d886cb0dc61cf41fd84bd0c06049c56040038f822af41e58003106210ec566894d07be0c3c4144acd905a0f2c3658ac98e7a0fec3b180b1047a208a561c7630cb31a4c39e400387961f045618003158e1b2c39e83fb0ec602c411e886280070f2c107843b15921b2c37183f907f612ec25e83890032091412880bb08521b5c36180030ced02ee09380db01c2054c32c80ba800713b427584e7005a0f7c51a830f012e000a565c1530c5a19d2564c3cb158f083c562c4e90d251aa6016838f00070ce400186a895870f2c3f187a7117a10ec55f86e30e7a180c1578ac1855a09445594abf929a0f7c187889a957b20bc55dc25110252ae6226831107bd2ade3c487c3102a2acc4094ab5885212f403e80fd0136188c06f867102a52ace1e5843b097612f41c580550cea054c07d810308520f8436186d69563199c47c4aaf8f1a1d3c3e38603055e0ab42e7843b0e3a1c944a686850d261b9c1f08429084e13ac27684bb00fa0e1c47d4a418aa6109a51bc3d107f5286e41382531081273650d824d1399286e410824910452736129883c8f831f04464849511791f06245848d11751efe4e688da8f77236c21f88d08f6f02ac3d9c29304551eb605a83fe849f093c41187a984ae201a127c24f049a200a3d2c55f10c904f609e815c8f4315fc026831d0a2d1e6e0fb81fb02dd1e5e0d185348f2721ac3b188808f1f0e9c1d182fe8f1700cc017840e8f0b13bc50d477d8efa21ba3c0c2ab10b11df63b188588eeb1d8c434476f89d2157c27f476b89d213fa3b3c55f11c100960128a408ec70aac30144b180c612d2011c025004608b2257c4b100ca12ba3aec06100ba12d23acc14701951d361f9811f07dd1cee062823c8e430044390472f809203d2394c033006214d238bc16b0e2d1c860548719845a08ac0ec818a8e2f07440c4471582f6247a00bc77d002d1c4e3b587148e231d9c389470d8eb21c42385c7850e191c263c0870a8dd31d8c38446d98eaa1ba236ac74d0db11b4e3bc86d48da31dd436946b78ea21b4234ec75d0d6d01a63b7869c801f003c034400d801a01a2005c00b00d1005e3dd80168e2b1ea400b47138f4a005a388c797002d1c363e080168e171efc00b47098f42005a374c793002d1b663c580168dab1edc00b46d38f66005a368c78f002d1ade3cd80168d3b1eb400b405f80be005a02ec05d002d00ce0198016806300c400b406180c2005a017c02f002d00fe34e803e80071a7400140558e120152316c7090c5918ae38c862a8cb71c6432d46558e32195234fc7290d6d194e39486528cef1c8433b464b8e42192a042c72101091a4e3978a368c9f1cbc32746858e5e1b52341c72f0d2519be39d866e8d031cec36941cf8d3e073a321c69f0c8504d634f8134821b1a7c08646418d3e190233ec6e90db119ee37486d083d31c2c0f446518e1619420b3c70b02cd172e38b85ca8cf31c542e546778e22172a337c70d0b9519b638985ca83d31a140f441cf8d06073a328c681039d059e33d81668c9f19dc0b3464b8cf2059a321c67d02cd04d63378134821b19b408640858c9e0212320c651010901563258054807f190c01f463f8c7e00fa316c641007d000e31680028c5718ac0014aad89d2246a360c4e70d81))) (q (ReplayFast.packedGroup 6 0x19fe128880e8c9f14ec45942f1841e20ec415882f0796122c1788839138617fc2c2864f10662b7441a88370a6e26f45598ab48c9f122c1e58aae85e320bc245882b0796083c56e883503d220da012c003004a20c44258965158d0096001802510422594429827384ae20120bbc3d90c550096012800305e220cc4178177033f259441c41778f1a1d3c3e38273139a08cc4fc85cf15a2163433f819f0e3a13a4107869315de0f6431581770372193a568c48b13f2173c2c6858b0e3619244a482af0c050bc61788002872b1fcc3da890685e3094c1288965103900961ca82f1004a0e54245882f15a22122577c4f515cb0f5c3494ae382a613023aac197032a23ea012c395004a0bc641888db04a6212a012c39500062b54012875484e7161c4fc4025804a2a3c39f873d0e86292431986830dce173c41c88d10ff61ef43bf820f15ba229c1eb83d909de161c10787850a3e065c0ca83310c560bc43118649055e099c13982710c762ac621e8a2f876612ea012cab1145e2b4c3fe889511da00942b789bd0a222acc18e85c312aa081453f85fa95a709541298802959b14542888ac983b6062255ac56f0b712ace1bd83c0956328bc29b8837159a26b639f86330f27173c476439592ca000a178c3d907ae037c47d4103864a18ea05dc5ff0033161c47340038f82000c178801911a6237442a88c7107602ec12988f081772b8c2ea401995620e5455887c10206006442288211096214c42483c908761e4c39f873d0e86267434286e707f610a425e8257049a02ea3c9c7630bfe20f42c2858710a22104559884e80331f04558810315a62b2410784f907a2006456e83d104b61d8c2ff8585145e2ad421d879315ca15bc2dc8511075e0c0425d89ad07bd2b9612988368f271e4c44a8ab311d92ad642e8887116a2ace2b785bb0a62144c10281a5031128be47482531069040e081884b10a628bc4244103841e2acc1e8810311b6173c38e871b0d2625c44a483f90bfe147446b853711b12ace45688d10792173c38e871b0d2625c44a483f90bfe14744668537119d040e10784f907a2006456e8ab280330f4439f87430d86267431986770dce0fe41fd85cf005a006445b843b02052ace1078603055e0ab455a8537116a23b43fb87b915652ad64748af30fe61ed4559c5cf0e4a09543738ab295631f0457288ab0ed21e9c45d8847117a0f2c107843b15621cfc39e87430d8619dc34286e707c213d427b8ab495cb1f045728aee95e722b445983d115b92bc618081710a292bbe20d85d295db06a400a816912292b9629e88510a7a2b944674aeb927617fa572c53d11b22b8e1e8853d15c62b9457383f895cb1b2c4a68ae5116a2ba604d843b07c12b9e19988a495cb19ec4b887430dc2180c17a82af055a22d43dc8ab295c714e419cc53d11cd0bc600182f10672175429e88ee86730ce4570c5d515bf14f442843398f82083c19c88c9117a0f4456e8ad711ad0ce63e083390baa14f44614339841e0ce433a873f14922b842e28adf0b0e147c199889c95c32b7456fcad711990ce610783d106722b7456b883495bb13bc2c386930e7a17fa19cc33915af14e42ea477987520d0a19cc33909de1de43fa889111ce15bc29e8511063a174c4aa83e70bf50ce61e8820f07b61974349866f0cf20ca436586e30e7a1a1c33e83fb0c0617fc00c83390b0a05c456c858715ae239a56cc5390a5d2b5e2b7853d0a250bc600182f115ab2154478825310750bc6178884b0eab214c424884110a21d543e68a2f0ade144c288831d12aa17ec4fc8a7f0b0a07542dd4a2f93f2161c4288537109d0bc617888c504a620b2178c7c115aa28bc41c89c30bfe1614277883505e220da517c7c115aa2b3412985c509de23a444a873f133a0fe456b832911d22b64517824510d52b6619488e90a5e2b644764adb86360bfa56cc56f0b26144c2888189063a08141e085c295af14dc4764ad5841e2b5441c882f07a21a4c4e24ad5841e2b5434983d115a12b5639e8acd84a617fc2c2858711da23a4178c56f0a6e14442dc852f063a01161cd83c080071f04001884d117e232c10783d1008a238c178873f0cee13bc46f85d50a762382178c5ff0baa161c470853b11bd011612988328007096c001804505e20e56462882d04a6211a178c7c1159a212c3a987910f96214c42483d109d2173c4fc871d0e361a1434989711292086c10e83f907f6180c1ca8131055a0984324842f05e218aa566c7c1159213a45668ad3905e2b4612988d0959f0abc1568906959b083c1e8866f0e362b342e78838959b0f6c0be82530efe083c1e886930e7a180c33c867d0cf619bc34386e10cba0ce41fd4ac990622b1e12988da808b1f040228ac5905a2afc4234ac1819a12f255fc25110212ac62ff8587118607a44604045808a1a864178abb109119d62ff8587119e23340f4c53b0ba903ee10a8658808b0f4407d804505520f4433a8821132213a439f873d0e821d0c4ce86770d0a1b9c1fc83fb0436085410e883d0d42109c25d842906ca036c0f446a1888210f40f4c0b10f961e443a9823f100a0644059884306560cbc31586490c7e08042c681b703d119d615486a0808b0f4433a84e91562264439f899d0cee0fec10a804495630aac41e85d50fd21cfc4ce83fb143f02c411e47e98bfe161c428853b109d) (q (ReplayFast.packedGroup 6 0x5340cf862911f2123c25e86e11292162c2ff419f8ad205e6570884c82a71634096c0250c8a1a3c338836d15c5039657c830f0ad205d450683de81270abc15688f90aca18a203dc09304b6000c2f1807b10621f1c3c6882f087e122c0968a6505520abc15687310e561cd441386c3133a252437380e51056054c41c88030bae105425e882d019e28da0a9c827106220bc245878d0f8e09541c640e589160f2c4f8838c80f7024c001825100f62054096881280f7094440a82510126000c072815307b601ea0a9c25304a2000c04980e502a60ab415782a904b6178c3dd87bd0ff62254532872b0e6a2524373838c81cb0ab415782a904b6178c0b98a650e621cac39a868112921b9c409848b0bfe03943ef87a3071a221a072c48b041e0f2c0724173889e2a62096c43f091629944da860281cb109c2a9867681a30ec4197834c8127024c0e7409d88b618b436d4093813a108c107800304ea024c068882b0f8e1d3c0b986030e7e1cf44ce863312d21a0c5328aa50bce099c1328453038e18b433585cf107217542eb8415105a20a404080e5025a0ffc199817882ff003435b4173891a20b4580819e81a3083c13a867f04a609440a986030e7e1cf43a1868b133a1a0c373826704ca25a4211820f04ea299455285e708a6071c40e87890bae26c417a874b01a1054e246881d1362175a068c63b0c5a18fc3328657010202840728225025a05cc1ff83fb05e618aa049c09d0846000c15782ad02a620ac58088390baa175c20a8803105a20a4246809308aa2a940a887350dce12f2049c78d0f8e034402a866b11f212343a7820f04ea2b1c398872b0e6a1a2c34886e70ca618a4049822502fe262a049c20f012603940da826a8ca7114c51740d1891a0cbc1d886530bfe1cfc357899d069a03441ff4ac78e9e1f1c13a8a650bce114c314856b131720dc29e88328ca7163c0bcc8370a7620d20a9c09d00062bd433f825100f71e2415682af0552083c13a85e304b6175c2ea89b10f86202c3a5880d091a262c398872b0e6a1a2c4ce89490dce0e3422984550d1e054c0bc8653044a01ec050498b891a1d2c3e182ad055e09d45328aa50bce114c56386290c7a262c0a94ac78ad62b1a03dc07b07aa0fea347c6290d1e23e2339c53d0ba912fe2c388e882a719cc47c8153076212fa55ac58b0c8926c620a88108d1f123c012838b08a62b2c25f41e3869e1f6a040c3d501020fea05fc31b07dd027600180bf013a073a0b0c2650a9a180204ec44f14ca1cac4a48603091e12443008275041e1a4413281e304ce1cc434586c30846193404b868f0f8e1e3402a88f90cd6039404e822507c20584584468f8d86025c301848f092218040f1868b0846083c12887c30f12015447c866b01ca027411283e102e62c2204bc3cf012e0f8205fc003161a02fc0e74349833a19b212cc49b1362269a05fc2ad05560abc2118275089e2994398872b0e6a1b0c331868b0d2225243738ab50f1a1d3c3e385cd041e009432288f90c921a3c333865b04b2026c4f8822507ca28d41e78b09017e058413580e502a220a4260834901a92ad6128844f14ca1cd4373872b12921cc434586c30dde0ab4157820f04ea193401287c30f1223e455a881702fa089404b8b0e956b2ad42ea4b0f89d6080433b4b0d95ea2c0441c4af584a609c21c6c4bd0bfe12ec0a6838d05c20b9432281d70ce20a9407c8152804b123c57a4003800600942ed885496170c3c1a543078132025431d83070c4d13ae27684eb0c4d2c261e683cf0c4d2c1e04080be960b161c4754b0395b20cfc48a4a2b8cde28aa580c25510052bfe57e81a5082212ac5574afd834a0d045574afb861e0f8a57cc30f07be17144904af78b1a23e217bc64511f218ec17b831107c90c1e1e6830707bd2bd61c584ba95e7026c564c30f07c92aee0c88784956f0f241fd4aaf801e002c0184a418aae0da42ad47e98a2a14440b48ac88ceb00d41a7464f8a6e144a178c17d0a0d009600185db1076094440f4003804a000c42a82f110a6173c422884b109210ec1e5848b0e3a1c6c34289490852109c30185ff04c2154c34942f1908a212c424843b07960bc4426864f1096212424583dc8c9f1cfc36183df06022b7c288856f10a10bc621d83cb09160bc41f086bf12920f763f485d485e310ec1e5848b0f221d4c17883dd0c06098421486d70d860f7c187884287bb087410d843b07961cfc39e87430d861a1437383df084e12ec1848311061e0e1c31183678d720ed2178c43b0796122c3e587910ea60bc430185ff055e0ab44028843012a0c3c1ef86bf0d0219bc21384eb09da0e4447d42f187960d9a001c003039f20c412888148007009400182f104a6073a17bc451089a18a2100c5c507ba140a0e7c1cf05ee08021d9c03506160ecc1a742f789162aea100c2010cea2342100c20104e3094440e42018bfe180c15682af041e08041e5843b04a22adc37286e30cee1a1452042018bfe17542c3864f1169073e39e86850e7e083c55788b70efe1ef43fd88d1079610ec24586770852109c06d80e101be0bdc39e86850e8a1ad427b835306aa153c31386230c7623e413881790402073a557caaf15752b461e683cf0c452abe5578ad095df14f445a4ad184a21754563c817156b14f440d490d879610ec4864aaf8e7a083c27486930796) (ReplayFast.packedGroup 6 0x1402f475d800a1d7202ec00500b900be002802e80c300140304031800a00c23c5c0050f1500ce00280328e5300143944a7d800a29fa2bfc0050afd295e0028a7c9307001452b4955800a260a48bc00512a90c4e0028916809b001402642ed92d21a4c2f28aa505da114c227831296e30dfc1904b6f892a17fa5b6c11301e92dae0e181de96cf0a545b34b69823605725b3c11704552d860c5822e923f123425d4715923e1c545b04b65816612741fd4b6382f62d860ba890496bf18643384b5d827e032a5adc33307a212241fc4b5986660c3c040499b933614823a8c0350ea12d5e22585e896ab031c121449b8936269a5a9c1ed05c92d4622289b8969b0f445a64b4f89d2140a5a6c49507f52d2e1de85b88ea30cb41a546d981620022011c4950c050026154823c800f0f4424483fa800b0024003800500461b6436a82510ea12d262278a3c968f0f241fe412b825204ac3014b4583f206aa5a1c4390bc92d060ab84dc879f08641e78692967f0e241db4b3d8606241259dc0b5156d2ce622285e8966f0f2c22283e0966b113c5324b338726147a598c3090c552c560cc8b14965f06a429a469985d60d6213fc62d0d3209fa54fc2af153d13ee4b485e5129a1a4c27d83de965b105c35b4b2b8a5e14cc2ca81a8965313842e884dc93ef19e433d89f6964f148c0598754964b0c441848904964719bc395490b879218d448589f0964313bc50545838092011c2c14b1f87fa261c2914b1d866600d42918b1b92fe0d3258cc335066e23ea58bc29b053a0132574c3cb15d12c5637b85208af715ec27f4b13842219da588c60114eb064453a427b84f615ac2f34b0f827e0322586c6170ce525de1f883f3024225da48ec7b71239142e285850d07052c1e006800f005d125e24b89a68a9315242ff49c9877a272257dc72d086d2b8e20783a713512b8630a867295bf0c041f74acb8c2a175a563c30114d92b0618e8a6c83c701c403681e287bb0c041ee4a99892a22fa51bc3bf09c928be10282e2941b0f2c21449c1810e02b24d8c2050b7d2656179883682c31a5439f816093171adc449494b8e561eee34084268143038406d80a08ea718dc33c473785f20c8236dc45f07e11aee04d8afa8d6f18642eb4691848a21a2335ca49133a19aa347c4170bad19c620c85d68af7243c33645798af215ea261c67100e601dc26184e48ce301cc03b84e28ca300b401483fc821b00fc35e4003800607fc08686510c2e2102335c3330ccb147c2e283f88cc714ec2ec465183fe2142325c45504f217a22f8c6e50e3e194c31d44f38e7e1d0c361899d0dce28d45608ab6821b07fc08644eb84ee179a0cac4f3032a148222dc2fb06ea0c82195c3cb07bd0bde19582f687bb023c1fa41ff961a07fc00188270c2e20da1d9c31f0a2d0cbe22788b483ff07fc128880a860f163c19885f1134d0bde1e983f885e7094440d427193520fca0ffcb0d0006094430b881a835f0f241fc41ad84e220e20cfc537129504b6220812c82a713a4471412d81b610a2040c035069501ee0d38534807b068411d400380f6000c01e884510962084096819f0e7e1cf43a187450cc61abc4ce8a4912d21b9c0d6845308aa054c040413584962012040c8450f961e443a988050baa175c20a8847108600d406881af0c5218fc32a81b303fe23e4059814f026a035404080a283ff214429e853b109a213c1998591132906ce15782ad11f106be13b85e70ad62b7c42641ad92d21f2c3a985e90bca09dc13c8153100a259442384bd0976053c1b686290f961e442ea88430762214447c853d0a76213442784e70666065c291419f80f6000c096803d108a212c0a983dc82f315ac38a4153891a2594423412d80f6043642982731041039630182ad055e17a42f284bb004a09dc1b68906807b212c2278821025a214c402824b107a00f439f873d0e861bbc36189690dce17a42f282f3033e09bc13b827901c900f6096885310422014425844f0f961e440a987310e661cd439b86ef0d861abc3738025021a18043018ae10922116c42683070c8a0ecc35c803d013205441f284c1061e0ed2086c44f004a1b0c42087cb0f221d4c15482af055a23e4086832f15c212f413b884d029a034c0bd856b05ca0f840ff8b0903661942086c791055e1f2c15686490cb623e433186c30dde092c2278753091a05e417b8279013205441f0810d0b8a17245848263160e03540d781ad0c95054e410884b025a214c179819f0c0504b6425882104ae04b44e1884b089e1f2c3c887530c02180c24885cf0e3a1c944b486e70bd2179413b827902a504b64b582ad055e113c3e587910ea617a42f2827704f22704372873f02590ece425849110421f2c3c8875308b623e431483b31085116e2c8884f03d22142072c7530f96113c25d836d0c521aec25e814d10821e4417082bb057a0e341c28ae1109a03941da438d8f9a002c007800d0db1067e425848f0922113c2f285e904f209dc3e587910ea6067c31488f90b1a180439f86ef0d862b843e587910ea621340728842865f113c25e81510f221f2c01288f90ea618a4329884282f3113c0bc830782f62be442142f78f221f2c47c844f0ea618a40cf817911f218a432282f70622025418384eb02ea1412179c841055a0abc154844f0f961e443a985e90bca09bc13b827905c2)))) (q (q (ReplayFast.packedGroup 6 0x255248bc041122d0c4e0208312833701040cd404d8082013213fc1cd04fd2f0e020846b08ce01325d5c4e917552f061d383ab14611f562af87d4977f218c0cc88d6971301045c44bbd83b22a9609082a284ab173c39286e70e36252438e8969091a113c5118aa5097a095401286030256079c3a44bbb889e05920bfc041001e05fa3f8c041047e14cc3f88530977310345dbc08701910ec619883b106992ed60fd81a897430c841fa4b9f808211b4238804c96c7004411f80870e3118163028a4b175d1a76020800d0016003c34e4987930e0ffa5aec0c504852c8e00980ca900304fc40042ef86820ef41774b198a6e14c2587c4450bc90e360a4838c960708141734af7808216ec2dc8205077e295c48b85fa95bf030c02e42378556085411b4ac1800620fa557c41708152a6e18786c094ef069c2984a6985562966349873d0c0d291652e816494870e9c0394a3f866628e62c386c0871b128c1c64a2d834e08ea513c3330d81288641f82151079276e59185e4931321ec0be88249257011c2424801811603d23fec04100162bfa0b9c173115e111446447f991b222d43e488a48e170104006800f00161c2a3f8c14503351fb60fd806a8fb3031c206406b808201aa0ffc21f03fd166629c8b028b2f0104088804c88ff165c033859888f711ec024847e8fab139c5cf47cd803e2d8a3c3c02d16311d5601587548e9301bc53443958eee0e5239cc57115811bc62778a26846b022c587407781162d7203ac0410016003c006872880e701044c4406b801a2aba034c26f00b7023c1154059802206144c1404180821f6202bc08f07c9010649580411442010411a87f100ee01d451f87f880831bc43e687f90082184452140418ff21ff402087ed0f0e01ac02c80570e92016c40080730b9e1c7438d8969129215942b387390c0217fc247848b00d2177c3ea87f58c962b3a39cc0730b0a161c39c87f48de3276c49587f9100208d43f8807700ea016402d86110de216fa4edc7f900821fb43fe821f00b2015c02d81ff0faa28b410f87fd008207fc3ea80730aba08d43f8807700ea16f429b87f50b0e01043f6805900ae016c4ed4a2d8b0a276e4fc8a2c925724ac3fc49c7891a0ffc49d8990925708d43f8855d0ade24aa4e2c983175a00445c8492b80e6200247bca4f14451f9624789a68fc309d42f340738fc201043f687fd0f0e01d4039806b0e921f943ea85cf0e3a1c6c4b489490bce17943258a9f04de09dc22987d90c520b741548601072e2bda3f2c0410fda016402b805b0bbe01a421f88f68fc31fe411a8a770fe11f262738ba08f8b05ac0c54631802205a44c1423580b6016402b8631071a08d452287fc8c6308d43fe89c5125620042af84e90f8a1f843e484390dda08d43fe89c709fe18c456f47c992d224ac0b288008f8b010449588010f921fb211ac7c50fc228e44b287e5046a29623eec01301591f1602087ed0f8a20043e4c55f089e179439886ef0d861f741878a9b07bd1f163e287f50fb218340f487f88f8b016c02c80570fb22ed440089db071a1f2412887c4976b161c3ec80410fda113c3fc861700ea01cc17282e705522ece1378a610c012ec60658b908d9b12341e4844f0d992ebe27385209517157c2748a110a0229c61378171045127ae0b4818a8e7301dc03a855d14e1130e1e8849513d101064f580408907004407a4041890601043f08739100201dc03a80730986138420c84870ffa1fe43ec85cf0e3a1c6c4b489490bfe180c2c282a90b7e0b8c2ae8a8a890701043f0845f09052e6e301813182620fea519c2a90c0127be1e489b888af11642f4430b88ae0c2c1ef44fb89f60c52020c9eb098627bc1fb83db00ee01d403987f9008213842438a330bfe16142e0841d13de1f143c3806b0e9214f429d87dd0fe21f243fa8b5906662c9c3554a3393de27ac3fc84c30e7e18cc5198baf14ef2c343ec404187b627ac26189ef07ee010420e4a6b855229da4f7c7e513de1ff45358b9a949f1cfc39e86c312d226ec1ef4997932e2cda516c5df00d11ce65168a4f0e721ff2527c4c3082e1f945278baf846a1fc25d6c22d010e260a0a7c14f097902e62e780b90a052eae2af85009753109c2a585fe974f034c25e4ba5833a1d045114ba3879228925d0c44f173f0c3c27f8b9d921e1ccc2f24b9b882e130a5ccc21506912e5e1a1852e93770c044dd85e4972b19ec39285ce92df0ad4023822b0222045c13682dd03d625bc1144b938bf2215a5c8c23f168a08f25c7c11f004e2e3600980ae970b08b4114811d17092e2e1148b8985120a2c0264b87845a08a42898515023a0dfc5c2c1dd00992c9e49189710cca0fe41ff858f0b8a0f4c1ea8b268ccb248c4b88664970707f416580650b352e0620a83ee96ff0e04090804c82ef0f5c0bb410f886e177c09b810f01e90bbe2c984a7075904062178427025e04041774b7d8bf60fd4287822e96f706dc2ad4b798826102a50cc5691431055630b8b7705c205540264b778c2e1f4610282de820b194c25d84bd07620414483470d8fa20034005800f0e192dd6010801f0a0d2dce0a280c8962f02a405580f68dab1f14006800f00161b5248ec14501950016002891c960f001458b4aff800a2c1a2bcc0050af125de002897695fb001457e4aaf800a2aba53fc00515fd1e8600287a080bf) (q (ReplayFast.packedGroup 6 0x317c1f881ef03f207f403382a90602323420c8413187a0be461d4c3d80ce0d0c61dc5351876173c38e871b0dda252461e8c3e99170be46454c8d98d216fc2e8861e98d30de41e042a18bbe0a82626c4a3189906360c681de980b128c6024c4d801e3012150c5db0542050439742f1991a08fa150cc69054210dc0a482c704aa32542438c8f05520c041918327001e012c25584a30756313447786030e7e1cf40c586ef12d20bc43b3826f04522b02626c2a90c2e14ec2df818b059a08a46264c9786662f5264ac149055232540078322992b121c25186030e7e1cf431989690b9e22dc47188f11776236a649c6110b7d317e0448c5e991b022c0654c69991a31a23b3c7670bcd31a663481f903fa14d42a04c7f80c6019c63f84050969323664685db03fa07bc64782550b7e0c9c30b8615009632140c582291923000c4374c75938631d2397c323064e004c3974c8f86f20c9a646cc6903f207f4645c5350a8532260f781fd179a0b441bc85be990f043c26e4c858092012c1514c6985f20c8a12ac5df04aa2bec00681f500e631a4286816e8d231a444284c8388060d0a57dc14902822bea63fc2bb18e318842eb4c6998fe09543968063002a0044180832100920de407a843718d2150c0f781fd0552121c0b885410b7e185c4478c2718e131fe12a872d03fa018c00a801105520c04190804906f231a407a8171086e176c24387970686128463f853b18fa32064d185078a0e238263fc5db0a8e05c40f781fd055216fc30f82bb0c06093c39f88e311e21bbc5d54c7d8ece23ba63dc83311be21942fb8c79949617e263bc003139a220263acc2d0c0531ce30d85be98e3268c2814c6998d231be0a48141086d31a6006807303ea05ba62fc11101e9095603285df00ce0b2c16382550552317c286831d18b22f0463484a318c631b629e8c6a98d3019403382cb17820b1c0088c690a8a2d7c635c00310fd31a60338065058e0aa429e8c63077a186c270810f05a6319e1d285be98cb000c4414c6398c6000c4404c638b9e000c38d887d18c325242fb4bc180ce019400881a502de2f040e0804701ea10dc1d083a51461317e03285df00ce0b2c1638255002a0044180832100920dd41bc80f5086e176c24384ab09460eac5e0854314720aa418086170b7e175c16683eb18bb08ac626c003107e262462649af841e26ba178c7670fc22094178887a8d231a4441b4255802a09541ae831e85af136c16b84dc98af13bc2904c53916a313e1e488c2977f2efc4184255989e14342ef806700ca00541658c5304aa0ecc0258c57090e07040b781910a7a30a262dca7b116509562ef8c4f00ca019c165850d04aa2f22612cc250006314262ccbcd0451314643a83c910e52f2600a831f1792314262bc06518ab0054008843701ea012418f4c538a1a019c00a81a5063e31460b7804b038109562ef8c4f0a1a005429b831f00ca004402480f50096019c2ed84370382121c25584a302de0644628822914f60952628c0590549313e00a8322983330644584c4d9892312e61386ef1492140c6234c498e7e180a623c8bf11be2284622c3330de1310e6108c3a9883173c471876f11e130fe2fb88ea987b18043b78c389877238c47488f10bee26843b74c339872180205ccc27186630e405c84be9873161c46f4c37889e0f7a61ac5cf11d130ce300873f0dde18cc28185cf11c5095647587b511ae23a4459884f04aa230251cc8ef0ece239c47088c315ce28e2618c8c7091a237260dcc1b117d30be46b848d118130b6461848d11b130ae4618b2191ce2b9c2c38b20985329ec4734ae795ce239a613c4e909de237a4d6c9ad0c05309647788b511da236422789b89847231424688da9843270c3014c1f91c213a430189a109fd307622788d89837123446a4c19889e235260bc4e9017130561bc831e982723ac22288cc854b012402582a48b13065c2c48520946f186c51b4c1185760b92607ca3d07be0f2c45d4c0d86fa2f32605c21d0cdd302606184108d53036c3544b5d8016069c5ae4c07847214d2602c00b002d02b61f9874d0159300e19f8032980314d42c9859500192ffe06382bd04852fce1a082bd05762fca5fec1ef0b7d2fee06b808c97f303142084bf7857a01cc15d8bf58ffa08fa5f9c00d17d92fc611c85350b2616543fe4bef8afe16f25f6c33f0682002c0194beb8232056a5f4c00f001600343894be7834e2bf42084be586b60eb41bc82fe967f047c057434f86962cfc1a74bdf97be047c5cf80ae97bf2f7c0578be3809a0c741f74bdf8092045c5ef4be18546012408c812117bf0f0c26e4bdd930602bc023818a97b725a45494bd983aa08225ebc41f07e12e160c38b850a2d2f561e4865c97a707b41044ab58b1a2ad25e8c58709de2892216c44508592f3e2da85a903bd2f36149829100992f2e20a840a94f7161c53d87848ef314c43bc8532979306942a2428f8b66137a141c28505060132146c28f051a01325e3c353120d2f1615a823a82ab12545124041808205525bfc04116fd2e160208b84971701045c54b8780822e1a002c04100092c1e0208b0695ff010457f4579808215e24bbc04112ed2bf60208afc94ff010453f47a180821e82006c0410019002e020800a801f01040074a7d808229f22bfc0410afd295e0208a5693b301044ec49558082) (ReplayFast.packedGroup 6 0xe941d08c06927f0a84124831d063610d457d850d04aa14dc49f82cb00ce07f40f7805f068a30945298c77094231cc1d789cd1639294e5e68a52984b2bec16580670e5a0aa4385843707d6022c1168411126124fe1508537086a0aa449f84870c061cfc3198ca90552173c6524005800a08a25ebc2d103bd24fe1508537086a2bec28682a9195a2f5c178438d914e23a441c88c5103a13bc2c38333127d0bc665285cf0e3a1c6c31989691292180462085f711d605862fb887d041e09d40b087e084930a8428682f1049214f429c838d0d22121c154822904de0cbc2508bf598a630aa197c6030e7e1cf4524896911b20cbc5c9c86d11d617e441d432f865e17a21c6cafb0596019c396843718be08b4348424985e20a84154838d17262fd442888ed049221a25fac53718ee12844e68c9497270a84178838d1726151457d82f1059610d4150850d191208a25e8c3c917a12c7645388e9107221ac462881d09de2c725c9c487055214dc4d6438d95f60b2c033872d0a1a0aa421b8c5f045a32e4396843713520e34498c9cd19490f1e43e8b9310490e3611a841085e310d415d8afb0542143412a838d0a7a14e465982f1138a313463642f18a7206ac29e847f086e0bc421b8c210676105c5c88801080e01241e383ac871b10d415d82a10a1a0c044988ca9196a2fd46128995071901d62cd807497eb0a8428684351262095465a82bb0a6e06ac57d82bb0552318c2518bf4996b121c1548bf704520eac1ce82cd05a216fc4d64931886a0aec57d82a10a1a0aa45eb8931196a32e4631861b126e0de41de800f063d32e629b8cb4996f10dc06b89ae92630a842868afb086a09545eb82bb055224c46568cb5935e035c21b8cb386ea0bec18f49af91de1e4e4d787928677103419d840a935f1c743418851135e21fa658c0c5005e108417c840a995b0a842868afb086a09545eb82bb0552308463183bd0c361384169815918e62e441d28c7f900210da610c7fd135210425ebcc5906ea08b462f843692632bec28682a90a6e2fb420882390a6a30ec2c2893085e720ec1798854926324c42e78b21932a214a264cbcd045d10d62ed8bd715f60b1c033825503de07d40fc81fd05421434590831b063a017c14f83f1190610d404684050a6a12d426484190a890a7e05480a7053e077c0264b2197ae121c57d82c7054214341548301184214f429c8c7f195a22d465783c9164132be4ca8846995b08b404788b50c061cfc3618c5307c531fe0fc82c3094231fc11f4c2197ae121c57d82c703f207f403382a9195a32bc64e853518423252657ccad17ae12846484cad85422bec16381f90586143461d4cab814a023261dcbad047d2f5e57d82c700ce1cb412a81f905860a8421b8bd7063630ec02f4ca5914e231447485f70666327e52586f09937314443a863510112f5e16182a104aa0b1c03381f90e5a10dc5eb8c3b811608fa5ebc2c700ce1cb421b8c5f03f207f4286805f021e03d417c8319022614d41178c3b17ae14f463683c316512f5e1548c9505522f5a64ac8b7110223144748853041e0f2432cc4ef0cb217da61dc5350552102c61d853d18bb105c6354c43932a214261dcbd7183f2074429825110712f5e2e7871b129217dc44842a18bbe0a8258ec19916391b4630f85bf0a7d0a862ed82a115f609541548c9f0da22f5c1658c3b090e31f41808c1e98070fc45db80a91806103a5ebcafb05762f5c6268bd7090e0aa41808c5d07d631f4301873f0dde141c0b8822d188531765eb848705520c045f885d705a231f415486030e7e1bbc28381710452310e0018989931220fa5ebcbd716be151a16bcafb0e161cb41cc82d697af0aec57d830117ae28e465384150a7d2f5e15d8afb0a8e116c21b8c5f193601ac2958529075a0de41e3470b994a10da368cc9f15f62f5c30d86d1059607f40f78c3b0992175c3854c418b0e213a385cafb0da20b2c03381fd03f230ec5eb84a11946121c3854a3f91c623c445388c511d2268e2af8a3e8e170aa41808c428da32f5c64f8afb04aa0aa418082bb1882121c251800f00161c2c4d186d098830a8464f8bd716be0aec57d845b0a86186c62084e1021e0b4c005859318e531062d283bd00e92f5e64f82a115f609545eb82cb00ce07f40f78c690b7e185c62083eb1929310657d82cb03f207f42a183f10a6a0be401980a9187d2f5e64f82a115f60954154830117ae121c62083eb195212d41d5839d17e214ec30b85bf059a3172654c4ab17ed31062438c4114b6310a620c4870a762fc6301873f0dde18cc6204bd795f62f5c29d861708b62d142eb843707d6326a5ebcafb17e22f5c62f845b086d2fc615d8bf10a85329e206840b0ffa0cee062833b00652fc65f68bf10821329662f83f09943161c4484c9f95f60b1c61d82a9193d132626484cb0b7d327e2438301112e223c4d1c9a30edd2bee0328afa98770a84033806303fa07e40f7872d086e317c1f88c3b193e328420c84130a7e328e64e853499431cb421b8c5f07e20c042a389fd0ba22a34173811301ea004c1a185351471327e62f82c31936151a64ec2f90685326e4fe82f099331c8c645c5cf112930ee150806318be0fc40f781f903fa019c61d8c95083231cc1bc8c8b0641325663485bf0ba20b441158c3f8006220461ec82504a620fa61dc2a100c6))) (q (q (ReplayFast.packedGroup 6 0x32ec5e48bc1192a08b46214bc98a8a28b403a420b8a520194396829f041614dc1a28959197a093c5e44cbf985e31a265ec0650e5a0a7c65dc0b904792d064418879089e21ca3bac61b196d0a7e0a38b40841702e42948775063a1434105829f1933093c47648f390c61ca6246885e853f1514002829f17fe12b4063852b08210a7e2a2806500c6166c3968c9d0e5203cc21b84a518d5082e29480b90eea1514032831d00c6166c286820b11e6019414f83430a562d5214fc06314621ca40e180f301820a7c0464bf1944621e25e4c88117e232925a0c13f086d1dd65e480650e5a018c286831f00960de40e088f3168232ec24384ad11da173c38d894912e21dd464c4cbb886e1874031804b041204dc1724b418a8a12945a0843701e604fc02e816f0a56104420e48f391e623b265bc4a5196e10da5e4c0630a1a2f2402e8cb9818208f265bc13709c12d062528b40996b230431a88188ccb199438d46478226191a658c85b13d2219a657c8ed0b9e1c744a688ef118623645a488b4995b085432e4ca9916622ac4f48898994722f422788aa993708544354c999936215a64ac087005d324e43482ab10fd322622788d698ef21ec480886498eb21a43b1887e98d321f43b1886698c703cc02e4c5d879215ea626c191185114a62948546986706040b74c25874a1cb2610c18102de074c117472994621ca23cbc7290f2e321c25284a30019301620780870f1530064448a231119288662f822e93ff27fc510475d891a29ea0d0c23d047600bc0d087fc8a53176c294473b85562172294c5290eba02e439d8b7297fb22a447588c716ba24d4525860697f716541018c728e77128425184a50a861cec57fc00b15fe01ac121473b8b2a069c651403d895612b4207873b0ffa00f43c5475d8a5202e42a1875d16e52fc6155886a96e7093c5fe4b5d91060aac4364a85968a0aac5b9475d86461d7420f84ab095a10145ae8243150a00c23aec43107e22fc461f80a90eb22a143ae4bf1895612b45ae878b034a2a142048c008a5324fc29441f9987e07e40c084c88a5302e4180852917f62fc448787230b9e2ff641c886b049620725fdc24f11e12fc6127876f11c52ec644188eb10da2e0e2c3890096e71dbc43d4b45968a21925a7c24f1102231446d886b091a0aac5f84b458f4a1daa590c22b05a92c7643d8989169d2bee21b84dd026e1c2a529c83515ea213a294c45b064210dc02483791002090c2a18a850a5614a40d38031075a03cc00549d182fa2152498c45f13a120fe008818a8dd3243c64c44d182ca223a05cc5df01710bce5e582f3081d121629e832083eb07d40f781de85e712ac3fe42498006215c41f8247101102e6124843101710b2e232804c82c31b4424240b981721434124843905520c04529801305f20c6c2ed84d1059614e44988afb05e61ba46578a3d0d7e1b0c4a4873102c12bee62e840a926310e415486d1125e08b4137808f126217a447749318e621cac361894907ca2c72165c50d12620b2c2a249bf94ca2142165c43906022bec2088145137e2e0c16580730a6926fe1808439137e2bee5908caf132a27bc42249bf8552104411c89bf0b0a14d24dfc9bf183d26b6658841092631b445d8492f815e08ba268ca530492004c2ed80b906360be4286837d05520c0429b853d15f611942688bb112622dcc20844d185522bec232804d002a004c21c8bb1168a135426884d3125e26b25ebc8b7110223144748853079228f45b5c4ef041e1d4a497c18d055210440a282c7040a26c4173858504de24bc2f48ad4925f24bc3954b45802a102c4d6c2a9194a25ac4d68b450bd209bc29f820505762daa5d8c0af04592d1645c89ef118d2c762fb88b295f7121463186d1823e1b42529c0b90492294c57d8b1c859701941654b1d88be0fb4286822d18d52bee1248a5307da02e422f850d055214dc29e822d18c51e4e21c822f04de1e4a529c027049126be00189ad90e631444dc46e9932a2112369c85114ca21fa368c121045d14fe13a884085ab286c44a40b9849210c405c418d83fa2ff205cc53f017209241be86e907ce11a45e183ed08be0c8400a86d118e2070c2eb871905aa0b440c646d18a762d1452d82c70586051411f42d7800621ec441855f05ad14fe124837d0dd2117c1f68321002a07e638c8c3e817309241be87370dd20f9c20584691786117c21c82a90602019c03181fd03f207d40f78c69135a004c00a8535017214fc3698617136114fe5d882c281730aa429f86d1017226c40b88bd6935b092449fc37d06410b2e03382ca8f27173c38e89690bd2225a389c20519251ba6124837d064d1b4e4778c7d05af309c16b44359172231c4f788f085af1794398872b0dde252427f8c328493177c12442a1949617da12ac7110e261ba45e886d28493176c21a82a10a1a092418e8255000a2d7c6364255855224fc12a848713590956150850d086a092418e825506362bec49f82d70596017c52980670e5a0aa465b42d7863a0c6c57d850d05520aec00282d70f2632a46528c0518e91e4e15d8075094631aa16bc50d063a001415d831b15f60aa416b8793194a23bc2e7871d0e3618cc4b4894902c305844284793994e308447783eb00c21e4c0628bfa85af143418e800505760c6c57d82a900ea018463582d707d626bc06b8437011a) (ReplayFast.packedGroup 6 0xb5403180eb053e070c0d5804d04860bc40f18a1b14a609bc2e7871d0e461c6c4b48683033a25242f383c70f0209a42a68a8694a7077c5e78a529437286c53842d596da317c538822f05a929c630d82e314a716dc2704a1b979a273203dc5db041201ec2a381e58a1a0c644498c59188501ee10485df03ca02e403d46c9911e225c274855f0dd213fa03dc2f90026150c36484ab095a01ea364cb730ccb1d6411e41e5890e02e4180850d06360c6429b86c90cca225450d89c503c91996332888118b2000a332cc590cc91b2624386c90f161c6c645478b929227ba364c78b094a003c25084870026080c52984cf18e6032c3f682430d92078a529c61b0f161294007820305c901ee007859500f62dca4f7cca10bfd2746422817d1055251e59d880a926f22e44558899134622ca3cdc3c913d10e761ce83ab0b7d1e5e39f84ef149224d2364cc730b0a1b223c5c4870956128c5e8470b982e1dac2af89d11075141e30d893688b7161c51242098bbe00f20e9c55f111d01d647888eb118e22a42e784ef128d01563b788f5142100f62ed801700aa02e438581d3007a14ec635845b064201241be804b0a760c0403a83eb0ba208b4390879702e227ac11d8c7d0412121c6408c750a0e2d72104c437021e03d41728063041101d61f880a918fa1e6c4f784ad09561e2c2438075034608ec63a850711dd1e6e1f88c7d01521df411e88ef185a31d4283c73f0e7a1bbc4b4876714e2141a3bec29f019500f60e980550e16005c05c830114a6121422d804906fa00f4152877d0ba210543ae879b05c11d761d98003047621e443e887503221d723beca5b192112c603384b0807b12140258301007a185c2eb83eb082a08ac116826f02e227ac11d877d159720ec546c86d1263092c40f477d98961cfc3988a11187231da01ec37d0096012422d8301190a00f41f5822a807b0fc4054877d13de12b42558345081e00f4064477d845227ac11d83b3876630043be8587185d1e6e09e8a8d086d1e5e642862104560fac2eb43b385e21cfc3778a49078e1dbc26441d380aa1c2c00b80b9060224c420c8acb0a76116c190837915f6074c24384a3094a327403a83b316be1e5a36dc6db18e91e5e29d8c7d145a1df436dc73f0dde1dac4ca884c8767106436d8afb0946129403a848718fa0ecc05486b70f2e017c3cd81710efa1cfc37785069597015438584191596294e00b85408e17005c19144c990ca0aac63d43b3809608ec35b83a393d6326200bc5db002d0cbe4738a490de22b9c461401780aa14f4286832f063a005c1f6839908be31b21ccc4c91125074e2508afa802f005c4cd8054802f0cbc18e850d18b20cbc02a850d07322f2429e831d03a6005c63841d3878601941ce870a802f0c741f880ab009a02a429c853d0a1a321c243822903a6005c626816e87330154286853d065e1cb403283a307322f241f880ab02b61374638432f80aa14341d9832f133714f4621472994f62242197c379009232cc01385390a7a143464c8229045a09bc4e2899b0ba202bc0448437090e1ca4596832e8e53106c65b8c5f0e5210da4f7cc7f0819266e35b826f015e022421b8487065f324c1974793855621a2394c48717e914a629488b28dbf328c463453f916a30744774529991223aa02ac5db00aa0df4294850d004e0fb422f853f1102000c26488948a7f117c29f84c90ccb000c61e453f88721e4c00185cf11061c744b48392893f221c4f78888872717a429f886e80ab176c2948bc10a6e0154105c24f04150bc65c98a4b176109562e787230e3606744a483c7197e161c3c289010bfe1ca45df420b910220e4474886b0b0e07ae2fc8a4b120107960f28867049a20d20f2c5870d91078e440883911d222dc43588c5042a17e427783c9069101562948bc10a6e082c28680b900aa078c65d8c3f0a52082c02a80b90a1a2f0429b81e3063a316444a8529178214dc02a80b90a1a082c0f18cbb0b9e0c742868c590a6e1c8c38d819d1292224418e850d18b2161c37887850bfe0ca40c88487081610445fc83eb005e30840b781c103ee019c0f58c8c83c7078c25089c5187d078e18f80491966315421b88010822090c1a28067035501562948bc10a6e143412a831d00aa078c62c8003110221c443c887d10ea173c199848d0b0e19920f1c8950b9e1c6c4a48ca11801015621183010a1a14dc18e899b183e0c0429b84230a1a0c744cd84b90b9e1c8c38d86b1033a25240f182f114a6161c27786f10f0a17fc01681e5072604cc02a86df093e24d44148af51085266e25c8c59133622524a3c587128e24d24cdc5cf0e461c6c358819d1292078c44886f10f0a161c2fb802d03ca221419885ff0266015419986df093d09562948bc10a6e02e41808cb3063e012412a8bd1090e308c61784370b9e2004391819d13352f466628c350b9e229c45b8bd11189331638e871b129a25242ff858711d623044598b4911ad09562948bc1063e0de465985370416143405c8cc5054a0b5430d8937090e128c30d8255198f080c16f4255801a002c12a499b8b0e13bc4cd4cc5845a317c21b84a319322bfc1018c730fda1e6c64a8240993332141144bc197823262661c40d19830e9c1a24cbd9926180265dc4a108261c2c39683a108152f261f5822c8117022c0174bc18a5202e4286820b0a8a)) (q (ReplayFast.packedGroup 6 0x2314157833307920964192410f8462128402c84e117220564062804d0e120d7c0874327864e0e621e3c61b077e16dc1de8bcd17ee0b7a193c5cf0b0e0c9a1e1cbf704790ece0258b84864f177c193871b12921804391819d05520e341ccc83504ae20621c6cabb04750d2e2c3887c84e702a41fa42498156092200dc01b0d7a0d2a129c25304e50d2e1a5834d06d60eda192c4b90846229c4748587118a295437e86b30dee1c0419984ef10721fec3de881d071a00d41a6836b076e1ae419286450d322dea12ec27704f209745208ace864f173c391871b033a25241e383270732093443343998bf21ea2197c509002d0c9e41a8b8310450bee44c844f113d0b5e4548333118d0afe16082bf00190b2e4a4892d0bee30ba147c9b70c0109265e183f48463118416541f9883e0fba0efc58703871e5c51141618b22191209ec587141502e6025892a80f720c42fc886280eb1bc4474403d80f60df400b803d0a7214ec12a832107da117c00a85df0e3231aa01ec5db002e01ec1be83010bbe00f403a832707da2f0c22f81f90d9101d629b8c43063614dc286837d171e0e6200bc07500f60df419380b900f60df403a82490bbe005c009850d027a224c4cd8bcd125d04f6232811f024208c463540b98bb6151403a85df002e143409e807b01720c0421c82fb051e00541be816108ca01340e1826f179a0b5c39886330b9e2f5a0e1c2050c360b8c0ef84d7038607dc4d842fb86fa004c17c840b05f610e40b0832f04de2f3456a85e912d6307a0b0c37d02c21ba2197c46509aa134c517804c85f70cbc17d8896865f1cc43198c8a85f710e41c98a670da224ba179c82d1182217c0cc8c5685af17a421a428f893e2252104c4d705c5078e415819910b901d603a807b08d204f41be830103c6082439b8bcb1471078e03a807b08be11a41f683e7027a0df421c83010a7a121439b80151796177c52d8719051e078c2fe82d6853f139c49a428f98ca0e4c4da8c0080eb01ec1f3813d06fa01d41048737081501d603d846908720c041048a3f00ea173c38e872312d206742f2855f188d082618d820884ab14e419342498a7a0c9a0f2c83711ce21a40cc8c2883af29541998986827b10c403dc0b90412004c00a82fb05f201ec2ed813d086e177c0eb81e504aa0924397806500c60a7c2cd828f0a81092617c82fb0026143429c8c6b08fe1c2c031829f12b230b412442558bbe10dc0878b2906f20f0c647806504a907960eb82fb002a177c00982f906360792178c0f518be2db40238b6083cb15040f2806500c60a7c2cd828f847a2cba0f2c43718be2db44d041d785f600542ef84370026043c180853d0a76075c3978327191e018c075829f009606ac0c5824303ca0a3c642892f19210a3e29e853b0c2e0a3c497826f05e2137402a84c8851f0a9417041e58c2a32da0ebc53b0a7a0bec00a85df086e004c08782f906022f2c18b81e503ae0a3c031829f0356090c1d9428f8a7614f421b80f518be2db40238b610eb9075e30b864705c20b940eb804c83cb1064147413d8bbe04f4104807b01720cbc1798487002a004c0f283010a6a0c9a2a3cc270ee914d60258541031628b44c18664865f0bcc0318067090e0be400a830106360cbc25a841500c6150436d81a70a6a16142a385fe8db7300c332cc7d0db50cbe338861911250bce2438937135a0bcc3328249865e0054009830111de31f41938c6b0092012c0c5892f04de179c12487308ccb12ac256800e865f005429c81ab04760cba179c2f9002a004c18d82f3135a15043328b2e85e712b420a82f2935b0eac2cd49a18456310a49bc4a3094a003a197c2f9002a2cbc05d832f0e7d1dd63778a4909fe311a2a3cc7d0e7e0926377876b11c104f62ed813c83c727bc001873f0dde2c7209ec07b01720824009801503c6177c09e853b0a7a121c18089ef13421dd209ec53d0c2e0924193804b0316260c09e44dd80aa21ea09ec049054a04f417042498bae10541f587590e3208f412441e38bb6082405c807b0bbe0054009853b094214f4243830105aa0c9c025818b0eb2260c11e82f113fe078a16ac6150ce1078e61381e30ede1bac491866f126e0f2441688c10bf2217a0f1c8a1116222fc64b88de80f7082403d81e30a8e0b5417d85db0bbe10dc00982f90602143418d8caf08220a7c3858c6a85ab151c17d85df086e004c08782f906360c6412a8065053e0f0c4ac841d09b90956286870b1885078e104807b01720b5417d85db002a177c21b801305f20c040f18255053e256411e8b4e84ab03d4023818b0e1630fa0f1c2fb0bb600542ef843705f2004c286831b0a6e1ba43858063053e06ac4ac824304aa078a385cb6d14411ba617c80150602000c4408b41139a26b44d742d580f6082400982fb021e0a3c2ed82d5086e00542ef82f90172286c03180eb053e070c4ac870b083a0c0418b804d0dd209bc52988f100aa238a529c5cf0e3a1bb43bac88f0ede225a374ca5302e21dd447888e30dd22eaa3bacc17111d1c2e180877514e20ebc1bc8bcd183e173c38e87230dda1ac43858833114219d440b428f851e137250dc4370bbe043c5b68c5f14e22c8216ac20905f601ec2ef84370026043c17c80b90a1a286c208829f05a9286e05c82090026005417d807b0bbe143418d83190a6e176c21b80d7021e) (ReplayFast.packedGroup 6 0xe1429a80f500e2127a07ac58700ea14f408480dd070a309c29a829f0dbd00160028467086e1df407a814104790a7e2c38003064a1b7437b829f05e51b7e43a8935033a1d045f846dd864a1bdc39e87850b5729d42fb453597960ca42af85870de21b0437b830112d22d0c5c043858bae105460d8c4714962a3a06ec10900ea14f406e88df11ae22cc45188eb0abe0c3c0b1cbbb11ea1daa0b0c0750a7a221c613888f02c6221206ec10900ea14f4613816111062c1406e43659746231a06ec83b151a239445488b9000627140b889210dd6252449180dc82c301d429e8109070a0d943b987b10fde21ec41988d5183230e42648003021f043c50a85e904de08ac0478565142a159c325863b02c21cfc3618a4907c20654568416182c22a3a1b2c0750a7a04241c2836510521d843cf87db113e21c42af8a15064e000c398885b0dde27140b88baa86cb01d429e8109070a309c0b1c30f0abe161c3b78a9b0dd61bcc487802d06620cb449186ff0d661ccc3c289130aae28540b188310ee221e41b28814870b21cc458882b0b0e000c19286f70e7a17e43c28b1110b90bee1a6838511420bec2c3807114890e166138385117e30e460d8ba2870b0c3c2af85870a8e289c39886df0bc90d3661388af115621cc3b287df0f4622644588587091a288c183873d069a1b72084c0750212117c20c84db07de16ac01e4109870a224403a853d070a108c0848aaf0652221c44b8c270a6a223c38588848a6b1bac4918ca10a3d042625c8c27110e14d446387830ffe22a447283c906662c1418786c10a3e15842b186f7129a042451e4535910a14d444746db95061a4a29ac88711120c3c4d1438580ea14d41c2868f11810e1629a807516be12e429e83850e12175c11d841713a627540c888c71156161c18786db175d1c2629a80750a7a2d7c34787088e170c3c3b747099136231c45588bf0b0e0c3c17986db92821dba1c2c53500ea14f45af84b9184e175c20b89d313aa21d441688c70ed21e9c45585870e122044187855f070a1dbc36085470dd61bcc196870312461acc489819506cb19d42b583650d720eda368c013019114d603a853d16be309c1fb86d10a6a1c2443e88df1166228c47583bd061e157c1e4876f0af61894379820f011e18dc427822b147a0b3c21c8b288a6b0fdc03a853d0da21b6c3848535117222a4472883b103e2c1452a897f16b114d603a8385055214f461385870e5e20a43b0879f0fb6226443888a1101a157c1e485350e161c0c39f821d0436244c2ab8607036e127432487870c560bac360472f8a7a1b7237cc87b0d4e2132368cc270df221f446f88b3114623ac368830f0abe0f242bd8625041e023c11d884f13be1c6237ccc270db61be445c88a907920ccc37446f9984e1be4414889910e222841e4870b041e08f411d8843175a27ac1488b768e17157c337870f0dd61bdc5d58a510f0a05c4421819118751be661383330b0e24d437b86fd0dda19ec37c83c9143e0ff237cc8b1175605c44e289d08dd3287c2348b1e8db7309c36d85870df22d7449a86f7033a1bb4542870b07920c3c374866c8e171cec439410982120f8a384cc270e12230444d88c7115622fc2c3855f061e13fc375892305e60aec15e8be88e130aa41fb8bf70da21b6e61385870db61be6414889910e2216c1e48b990bf11ba6432821510f51b7661386db8df224d2368cc2710fa1b44475445d83aa0764171410982121172368c8df1166230445188670abe0c3c10a8c5c8d9302dc4c646bd83b2044c026437386de0dca34cc4e711c119966298869042a1a4a323c3f50e3208b40c08bc28c83134460c8887177622322fec15909c10bb64728921117109260238248844325a42f3822105d9117601f86dd08b9166e08b8119045515ae5688c0b0c451516107866e8a6b0f2427386ef133a292433b876b127a2d943c2821d06121d5228ec3c910b90a5e2bb82970bf513ae00880ae89bb2a3c45144c190f2083c42540719136123444f406f80e201bc26041038ed21f8c081449f8ec21f6c081c5870bfe040c64f434d8dda25a450c847e80db01c403687e306660d32242c3330f5911fe22c87f482c3123c248864b0fea18ec0b0860088b315ac27543278abe139c2fc86f70dda25a41e7876f064e059418484590e290ed61da84ba88d3064411d417f801605fa22bc51d07f110d60cb8591175d0dce1b984fe886311841c1441f805a00ac29143c784fa115a03ac0750a850e6622985690bc9005e1808a4d002d0e3e0e887c4864f0c442b484fe820717fc39e870112d21cfc3778a4517561dbc508891306de0724085838f02061a62192c6ed12d22a2a12ec2870bf509660be8baa8463104c1f74075864e01d4476420b8b0e043e398872b1492252406ecb1118ad01d62ef8327065e082c60f8895076601d43db8bc304e601343d0818517221c24400835f15b610dc204877c80eb176c19385df1102082c60f8839114e23a42c384ef11e21fec3de877f116e043c46d844f04621cfc39e8745149225a40ca858900ea315c2f48a150c960cb4198819104de09dc2b2863f047e08ac314863b0c5602c404788f915a2087406e86408463161c27785ff0c02123c154838d0dee25a4380825d0bd1043e19388b7065e177c440820b183e22541d988a711d2186c1e3810f194a))))) (q (q (q (ReplayFast.packedGroup 6 0x2264455848710ba0ccc27387650fbe1d8c1a683070e7e0f4c4ce8a49131a02dc1ff409390de024c57088928127224442085db1112137444380dd090e108c04989c502e2223c44b878b0a6a127a049c3c9069a216202ac055116e231447488db079201d4611809309ce238c2ed88f1089e0bec52786cb08ae17fa049c055118a024c42988db0bb622dc1e488e911e2113c374873d07990d3610a8ac285f7113c4a6896913762d2202ac34d012613f434382fb109e239c2ed88eb116623041e48b0d11be228c14f830f04de015207dc87d10ce03ec63442fb85f60d3646185db09e50bee2ed80dd090e0d3458682fb11522c141b2434d8bb622e4586834c89fb2244277886f012613f444346e9929a25a4497869289fb03742588a79108213f411e823b175a1a760b481aa89fb121c40588890792273c42c409381260f1c45b88e9110213bc46288e9090e0f2435386cb0f36229a1e3c3c709fa13bc4738687961a309a27ec4ef11211376273888e878f0f1c24dc81904a220d21e3c093078e128c2528487093621bc439869d18a221d410f887106662f544ff82bb0dd1126e2ed820f0126121c10f83850936231c1e486790cf61e6c454449b890e265410f849b070a083c27e84dd161a22fa26ec3c90d26197439e833309b913f6343820f0792197427e833310191a1e34388108937221c44483c9041e19e433d879b11090f1e04985db090e07fc43a8c5110e621e45a0880913e2242c35f8857129225c44c886d9156d0886005800f001a1c42049c0dd11d213bc2ed80dd11e2037445b8881041e23141e486770e7e19bc39588e90f7a1fec3bf82750bce0f1c2fb849b0ace024a00fc01f044118f62c6863c8e8300443a0442d879610b217ac28b12dd039617a80e4820b0bd4082471596ea1c522c4c4ef0b1123de30d8af68f0f069c53f47138aee1c4a36dc1a715f90a5e30882968da70e9c641469f87da2e3a0eec1dd16fd0f362468a8e878332d4433410f8b860e7c1e040dd8bb6001406e810f082e176219dc86f0d3e2242087c0050baa043c30b88ef000a1754087861711ce00142ea810f0c2e0f3400c86db0baa185c19d410f912e22344378891079a221c34f844f0b0e1d7c3eb879d021e209a34fc78109de161c2fb873f10b2209c5248984879b00142ea83cd0c2e23bc3c380050baa0f3430b869f11b221fc22788510da609d410787310d861a2c40d809b044a2bc41f2469f800a0f3454485d4879b108c44388971122223422783930e621ccc39587350d861c144a486e70c9a00944f7849109de161c420886f129218042a282ad0fae1e741e688f90d3e2c240dc89f481bb001406e88f7126f18642ea492b901e2174125882a91ef24ac477892b118600143c3892b116a006447b88d889e722d400c84f291ef0f2422788f6925f299c3ba44f391b214fc61684f3103524b60c28b869257001449c80dc92230df42884807848e20423f9c80704a2208a06ec0dd0fe6224a41fc8591016092c41347f98b0e0c9a3fac1d50b85037644b80dd11211f860c2891481bb00143c38887111a113c44483c9149e03723c3c7870fc2186400285d48fc31fd4449468784a220b227ec09b04ea083c1e4866f0d7e1cac34389750fc213f411247f58f0e1fce00287a88f8b091c40547a98c2a17523c3c78711ce1e1c12444f389e6288a3c3c787111a1e1c4488787112e223c443844f0faa221235ec777045608b464286bc8f2f07640264787800a24e23bbc089022202ba3bac5c90ec32444115475d907e02ba3a2c88515e6202a002c5db00091d060628b908ccb2b9c5ea43498ea60f7a002c009000a239a193c349126909ce01e83ee800b00240028c42849331f447787f911c10016004833b064e01d4332832f04920ecc5e1804d170209cc00282a3045206145c8802f06be1df2002c3b3178609cc5c08249009a1d040c2851706ee00123a0cb910e76032a332c0090cc91cee03182bd0e5f06ac11d46658cca23ba385c45f08320fba332c6dd11c10c9e193800911dd0c9e00483270677006441b886918f232f2193c0750cca0c9c00489c500b2061c5c880c50e162cb420b833b17c22f7c115470b8012006436d47099636147a36dc87f0ef61ee43fb88b5106e14fc08788d88ccb002436d801910fe13bc33246db8032230c62988a515ce295427786e90dee0aa436d4327801223bc004832711c11bfe64a8718864f002436e877b0f721fdc45a8837064e21a2332c83710d2199458a46df82e2280a2acc67b0cf114d63758920870b20ac33f8844853f0c3c1158229011e05c44cf41a182d200c20b0c333136504265258a0e80e32fdc0d0400980ea002430b889100ea002430b8897001216a401e80750c2a185c2e8853d02c20fbc21c807109a21cac4a480dd8b0e3002038cbcb065213443988a490de1002603a853d184e108c08480dd001221f441a88df0f6a1fcc46b88a311d6259461788c1000601c44338c69042a1cfc39e86770dde25a41e983d51756286432587cc80e3157c4b288c10fe61ed43bb8819064a00d435686cb0dc61cf450b80d10ca6264415481b308fe08f434f873301620d6438283fb0ab20f540dc86268013037408480750a7a309c03888a9160a259461888c717fa24d40eb819d01621d04004860681eb0c9437b4071884601d4084853d01ba) (q (ReplayFast.packedGroup 6 0x12c420284ad0f0e08fa1d1c53b080610e42968a071366177c49c86bd018610dc1d08781047e06943b98013135e012c1d14781818614ec3a2851d034a051411d47458e32021c3b944b1896229e411d823d034a1bfc00987588e4f005417c8b2a8b3f18242fd857712aa15d405583f516c20054190452d8a7624e441f4527915e0e241ef44cd933a1cfc50144038a761ea20a5c14b133e22aa1bac78110dd0c7e3d2886c8587232c2af88d283db2cdc1f181dd91520c3c4724113815e047c2fd40c3818614ec49640c38a76030c0f48615022617640ee8ad9067e106a0eec1e90c2a030c2cf85268297267c3934113818614ec1e987390636013428880ab01e70fd40ee822a81cf225c2228886818714ec2ea80c30a7600cc089806500c603cc07380c103520d0c29940f38226018c0328609018614ec01983d30afe01342888375068614cc0d484cd01e61782089c0c30a760f4c49c8141022615fc2888c9d1502019c103414192de164c09341138a7600cc06180a50092182429d83d31272257c1158b8902262a941a186d3074210dc2f040c38a7600cc4de8141018610cc00587ed03da052c2bf80a50cc6101c11581130119052e2de85bb0c2a2aca061c53b137a0f4c49c80630186081c296815f01ce2acc5f741418a7600cc49c85310a6616142ca8bed018608fc0af80e70afe14440a583010281039e0738caa82bf12a44c0414b8a7614444de83d312722acc3a286090cc6030c20a8403063e01240af814b01e21af20a0c0c305520b0c1628149028217742ef840d011a105c4d9808f0c021cfc36183e5110d14b6061852d0352282460445278a76144461285950b260be400785330352176429389d9018e28260a4823c8a4f149c20d40f3818203cc11e808d18de02941be804c94071cc436b87630ebe1f5c21f83d10852109c4fac5e50bd20da407f827e93bf218c245886088ef103c205814708ed274e20a89d293bb10e45c049d5882a27524e9c0ad13a62756571891893a7105423b8065028e26a64d48bca88ef2edc06483f1002611dc19040ad87e602b4043801313a32464660840e939f061c02649cd802a26de0b48778865b0cb419888fa81f7110407d49b59162232c21d88d4936705cc46988dd087622e227bc21109ee1a4a36fc6df07c526be1d083629347051c25a49a192fa003a4cdc99f13360f824cfc3cb079222ea4cdc1730876234a482c07f020e24120f8c98700ce07c455985b8930f0e7c55985c291ff23fc45b4985904e095c405497f834a08ea4bac5730b7925be29b852e83a307440df494f9572253c504496b805a00a45a387a691ff229c18788e2871322bc47f88d4824f14e421940cd889e0f2438e871b0e4a18cc4a689710dce1c7c51a81af156e194425d84bd0712049c066874892b3113c1c9494789d2273a3cdc8d7115e227c3cd88bc86df061428b436b86de0dac25d493d89d22392497c985106d242e0c1851280e30e84396851108a201c2284c50900792426471855f11e123f617e852e8ffb0d0c21947ef922a2b340c4804b063d1f561d082fd086507de04981f700791dce5ee8718816f02dc44347538aba144463e4529867a14ba28ec9dd0019132653085fe84ab0e9c1d5852e83ef0dfc12a41ed83e207b4298419b83e607dc2984073886601cc0cd8530806700c40198532893f0cf447e44338a661fb429743a1874a0e8429743c78a620ea429940dd8b0e228a049c055012612842ef80dc84430d7c1c140b79112251c42c409380aa173411085df078e03740498487161a02dc43a887d10e621c443d84e706962e8a204c0151599088602a85cd0bbe0f1c06e80930946129411080dd090e24ac46183c918550cbe115804d022f045c17342ed864a2382038c0710a220ddc02642498a3a217a038c51503b61442035c187045d01562ef80dd090e108c2ed824900aa2b2c0f1806b0a52113c5df8a7a80d701ac0388c69136a0592038c06b0faa127a035c4c910f50156176807100aa185c2ef80dd095a12ac2eb8119080a01aa124c2ed161a01c603885db049101c62ef80dd090e079417680550bbe037425684ab0e8201c4332840508121764219832f05fd046610182bb023119062c388b283c7078c45945818ee61ec43f7890686770e042c042ed8bbe0cec44987530bb601542ef80dd090e1ff461389c502e227bc39f873d0dde25a432082ed11091ff629e892d0bb210145c847538bbe32423a2c5c30b7207c41034711818e1ff234cc5e90bce157c60c46878e8a223a332c23f00e608f2124c24911cd0a8615086f080d701ac11f4639805e00c411f411985ca0b7c08c815c8a6b1d4c4f841e383c629ea27ec44f091a180c4848a3489e71b0c33b83df0432085c59844dd864a1cf2266c2c11971115e1e4863888a30124023858087a7011c0c3831280ab17342ef80548207114407dc151097902de06e84a50946088424380b711ce230c4348215116a1a6433240b781ba12942518221090e02dc45988c10792309c07d40b781ba12942518221020602da110c6190d6e2fdc11d84cd16a62bfa081c0dd0bb6121c2118221118e040c45f422181ba176c243822086cb2f3417342218442139c45088650f3624ec3b1422187920d34436886510b61e6c18786cb0dda2d1205bc6190442080c05b86b717ee133417240b79162) (ReplayFast.packedGroup 6 0x1bcc0c6881510621acc1d78674923b0f8c51a85dd140a14ec51f83db0b3e281429d8207138a309c14f829b13d62d8c48e4a3f90b22244444886f042a139c24a8c96946b081c44743e3840e223c502853b07c6126e24d884e87c7167c18784e7146a2084401809b07c61afc33785dd1471167e2cf83cb147e176c5264a7f852a08a22cfc59f0bb628fc42e8a85049629fa51fca050a76176c2cf8a99151a081c543814b15362a9451f89c50e821dcc0b8816904760aa444385c5124231843754aa58bb6167c53f825115092a6e2ed859f0c12052c53f8a05150a14ec3a0811304a228fa15cc2b911592a6646683cb11652a3644e83cb11312a1e46583cb11612a1641783cb105529fe40783cb1025260e025804708fa0a5a089c9cb022e044c4c1459f840e182453f85d70b3e176c30485d7082a2b141e886a094ff29fc20a86090bad2a0e53d88c094ff176c44483d1111529e6059875488ef102c2078477028e2edc1f94a758bae167e14a822b07d2167a538c41514b5299e42f83d110c1091e502853b040e177461382470ff12986613869294a720a441689e910692946103884d10ca081c12288328fe71fcc41e494787a2251a526c82f1026092c4304a4188760d2251fc849079621123fcc8091022203440c82150ff128e6412820f104128d64058251108128be4148c4510590236046805c9443232444f8aad115d287e107825110110306060802e930f2a6446541f1930e07c4289411980c604624bdc23d12f604e43c342db8b7a0b6c2dc4a1d8abe20ca50dcb0110410e762fd82cd0739284e1018c10942317d45818a56899b1334407491d8476247411f4a0b97ee282611e8a2d0e21281e2378a12812f025c2974a03852a267e30985fa8e0f0ca4383499b8bb2175420b86208fc300543f04113844e044a383c58515b1045e14a89550b5a045c11542078c1219ca0f8c1f103aa081a043cb3f0026021c6618c048adb1c1c2b640a5814a01724cbc777045526062d682e6874f0e9c0a3800a929710644924409878e14cc3bc8c9d0811244e09d8139048523f61a0825517951fb60328067058d07b637286e30d8625a40f6806916711ea64528a0111c11e6e57488508e77122c52f472f822a0132053c0a700b917464ce86c302961e6c4cd8ca88a1b265c587432f9722018c0a2872e85cb105402c8539012617443a089c50e762e4402e81870a1a101c17f8787065e08ec5e982e48f0f166c0ae432f856a2fdc15d835b17b21784583832e8f030f2c59b83df0616026404a8b3c8efb10fc4a58a928bfb186c2fe44f189e22b923a4c2cf17d51c865cf8be28e1b144c2888187063a013236ac0ab08e20fc21a6c3cb06991b4e0ed818a8d7b095421942b9891622ba030c8d50916232a02fc2b90015017602e806100be002a338c28305720b8a331c5950b26002a323c41d09bd18e626488f08c5702ac026410583ce0412080c217043218ac1ab81008c6b05a40d4459983b2193a282c6810e5513ee21f85c512d21a142f2854f084d079e2ff81e70c0513de29d899489eb0f4419344d18c16176c43084d10ce22172268c85b09ea2194433858709ce055442f841709a105561e5815489eb182c339886889c714f443444d18c16175a09ec49502790dfe1bf83ee899b0c3c406436b8aca17920bfc36b07bd003e0128749097900365a6849515d5002e0bf800b0e1a092c36a400b801e0034005863889631abc4ce80d105ee23ea216c3f306fa27f21b8c3290f59088e1bc837d09c1056e04c83e0823708ec11e81a50e89027e56c8097976a14ca03fc4db09c6046c0ad400192d225341e58b390bca0f7c0e6810706e218ec316803f0cae1a942168001013e088c04b84f50d250006000807f09f510b64a683cb07be1a141818097013e01fc03e86930a9e10b204bc94d012e13dc31143a393fa0fcc18e8480874314243854351974a24d2178cad9067e14e42cc81690fdd06860238480806714ec49c8a07112e14ec49c80310066030c44384d10e621bbc361888f110a0c3c56484e90abe023c50e8504819f06943f8823a806714ec2018939111a14ec49c8663082a222429d821f1272100c0188663140e105401981a10f821f5c3ce875f112e202c44582f107a212f407d82fd133a033c5a642fd8dae1cc439f8427085203944fa42f18dca1b844ce89490c060aa411e80b1169a222a0d0c88d111622243e083d1112e202c42c84cd0c6900ce331853b140e00c420180c312720bf40d085850b2616540198015001e1c8420a871907d2177c3be8375111e180439e896902ca225a019c4150e4200cc3bc81a5139a177c44b822906ea2eca0d0c721082a0bc4298852f03421b4c1a1822900ca08b42ef8b6d07d210da178c415002a14bc29882f9067a0d4425a87210c8e0fa42ef82f1086d0d46390841500c606a43be83e90c8d0bf633184150a760bf447e83a1172d0bf606186630a76281c20189390b0a0d4417e40318806030c29d8939087214b42ec8a070746105439084b10d7a1df41a880310b0a0bf620a8780806314c429781a505fa00c23c0cc010e7a1c0444b8913111d1df63be8c6f04791af629d8a07080624e4445888d0a5310fc44b44b18a5a030c1d187210a76176420a80cb0cca08fc2c981a50a5200c21d1c4030a5a281c4d985df0a76176406189390746))) (q (q (ReplayFast.packedGroup 6 0x1c7c2f889910c7e191415481290caa0494059823d01aa094459180cb00f2028a041c99d14920fe41ff898d010629e217ec103082a21ec43f802f110621f4273834b0abe0bf45c0830109fe1b0437589490652102c2438a8e85fb157c27384390bca29143988487149224cc5e54103812621dc17e887910e610ec081885710fa0f2c43d84e710e20c3c0218171138a262217ec09310fa21dc43982fd10f5040e43e809310ee21ec439880902060bf64378b2d10ea0d1c43841078d7e0f82081c23310f210ec245886f10fa0f2c273875b0fa61e6408182b1092e079c63a8649005e13cc44186e50e621c7c08382fd13fe14d2081c48b08760f2c39f873d0e8613cc34283cf0dce19a45068103029e038a1a3c49513ce11141a388828ee71bcc31b8a3c8e8314f41e0c93910dd041e22283cb043e1d6c3e985e90bca15a413f810701fe0f8435f8681141a12542458875165a21e2095c491025612f20a7c491029d00064a68001166d0d1e017887e85cb0d1c1ef41c18382213a07bcb2d05c902a61fb83c0803b0074482405d81520172076c0ed00b903c6078805c818b031402e40898112017203cc07900b9004e00980f68023004407b40c980220322065c01101951cee41784451055039e073888a87830f0465883fb13d202d440646f9982622ca0f7c1ef05cd03be077805c8d7b24b4052822a8d7723b433cc83704ae206a0f7c2e103de2f62066c71b019a25240f346758452214232ec333027b0f44277813c8c1310fc39d429d853a08aa2f9c3d109d2167a2d6c5db09d22904467459f841a05f451545478bbe21fa290c015067e027a1e3c073078e0954290452f97e60af429986bd0a4308e45f3450985260b72268c14900e5127e21d830f13c50e8604985d90742127c2ef8c6c8983177c002449f8126176428483ef1786176c2eb849f0a7a188414881870451127e04983a10c2a150213dc58711ad007e2af8c2714460d4439f873d0fb6210c377854712d209ec00f8baa878b2a3c378848706522f2a110cbc301560fac026849f078a0882163c2c710b1126e17382df02762da223bc33f0a5d0ebe1d7881e880b202c4208251104d0ebe42a825110750e7644389f110150dd621d87a8858f1f1442042a1805e224a103c897110e2564446406186aa2f1a017ca050a760184017849a831b0944427402f8bb618242eb802f082a10643e08a050bba081c030859f031a20a440682511085063629d8c270382063415088748383211c6208a24831b14ec123867b13d22afc529402f805e01841c241138cfe20aa030c061031a18242eb85db140a081c0e08295022e17ec11486f9130627ac5b18112831b00bc304818d0bae105444342a1869628920c6c5db1116281429d818d1121091e1078678831b081c502853b0b3e22144448333184e04f209ac19114f502be24a888a80c300bc502853b00c202bc45981c1112102be03085dd0b3e176c502853b040e02bc61381c106ea04d442d84d113be161c51282a111120ca420a8476826b018405781c1110a1774502853b040e167c2ed813503190706304820714e90636613818d184e092c3fc418d905e20b44128333092a32b209ac207015e177420a8a7108ee0dd419482a0815f00bc495407b8496203a030c5dd005e167c502853b040e018442788671166274c1234061805e0e1452884e713fe167c2ed8a050a76081c4e9806110b6218442f8333092a1972030ca050a76081c4e98a5109ce27fc2cf8061105220b4401833313ed018609a8a050a76081c4e9859f048d00be2cf8a050a76081c0c6802f00c201ec2ee89ff14c21bdc057841712a5063e35d8802815f126c51785f90fe501ee0308a050a7600bc2cf85db040e17744ff8c270d2619e437b8637149a126c03d843b14a20ebc1a44061940a06341ed85db040e182414a81170bf608ac11485d70df2260c0c58011167d00be0c683db0bb6081c1ce8983005e018414a89cb0452166c3ae4061805e0e74502853b040e309c2ee818d0c120f6c2cf85db058e064411d891305520b3c5b480610bf626d4260855d0cf215ec5108637075d00be2ed83db031a0e744c18a05040e02bc14a818f122e17743048a13038214ec61385d70b3e106c3a082c7032208ec11f816f17fe0aa42028407005e002c0308be50b0a1304349873d0c010b1e24d8c27058e130434986f70f09130651c84c1087619d2163cc2707b617cc29086f7129a298429383df075e0b1a057c609140a06342d6839d0bae0f6c29d85fb0ee6047c20d8741015d1dce0c6860905c20aa450285ad0bf610e41ce85dd0b3e176c29d82071396018661383db00c217ce61380dd18820d2c61c830f041e0d222d6c5f313010e760c68a050c120e744aa85f30b5a2aaa1cec609031a175c37c84170bb6281429d85fb122e0efc41f8a1316521d6415e839d096d1d6611e823b0ee61d6241fc2d9059e055c639823d0476032c0fd8773802206aa37cc4d514210f8e239891680c30f8c03086f90cf20d2431b83af07111be651c84c1091619d650f884887c7296430384c10e7e1cf436183df0df20ebe1ed830f099a22745748842858f2134107887a831b22142ed888b07b60f8c51a830f0bba167c502853b040e182448e883f0bae27143a0841702e21dcc0b4823f0476031c1638c27053e010c28185f30876) (ReplayFast.packedGroup 6 0x21440b8862e810b206c45283f7003220dc01a81050fee1dec3dc858b0b1a14e447088ef09d231f42be825b18860c2c3d288d9185a18945d58a1902ea05ec54587310e5625244c88a9f18ea28ec56784b101620f54048821d01b20212312c6eb0de6243c4a486e70e662644329847e86170fdc3fb87b909d222d4629830f0c4a1dac2bd86f3121e086c31b86b30e660c2c50b85e708b20072082c8ef1126006429c8c7d11c213a42c6858b1036229441b88cf020a1e0448787330bca111438447818ed60c3c384c6b7083222d2082c7f70ef61ee44708c7d11b210fc549848b020a1c2439a86ef02f61b9c50c814f01f6241a294c52911151d6624985e08ceb13a4280825902e219d236ec8e10bb615f436e85d90bae00f431083ef0872119c62c81710e1331f44778b9d17551b7620c87a50bb1148629c852089ff161400c833f15b11376018838709ba1cc436184fe870f00c423c841509ba1cc4377841700aa178c45a88a51886224c1c380b90676142418f88e10d8f0c3c3b545098a72144227fc5e3060222d462183e51126023c1c38c0d0455137620a85df0146105c2f185e90bca09bc2ae8893137e31f41c3822b01ee1a7c2884479919e206c20a803108f2229445a848b020a1b0c59b8351011e08ac1378b390e6a1b9c5d341058dca1cc439f85e90bca07340a7848b0f721dec0824479882e2362018c5e3082a105c018853e870f0e1c22dc065076f031c1e1438780aa1e1c1c3838d97ee28b400543878bbe019c255834108222eb45ec8387180e0e9421b87770f6620021c3c5df0236142429c807118fd00c620a841702e60154018859086f309bc11541ef852a07bc1144359845a061c4bb822a853729f414d8a7d030e08bc53e818708f215e41f6851686a3233c3cd881a86432edc368832107e50c3620b898a860b01345cf84db06f20fba123c805049620820d1c4e7061e1b1c123412788120c14033806303461ff409382f915990c16576840883a711143c0418d8e621cfc158863c800f2d7c49c8a5b0a761054613801f000e20c441a88290f8a20b200fcc2711be30e445081d311a9001e22a89390a76296c20a861716be046400f881911ae2304617818d064a1b2c39e8603055208ec11e8759035605a4058862f000e0014466401f984e0c7c00f83050dba211c001825901461bac15a892307190c162c38333144e0d4452a830d060a205437b86fd006a1c0433d87090aaa130c1c3835912060eda00fc587113e226c51184dd003d115618f886510b2115420c8a5a88ab185c0f4882310ce218c22d886708aa216a22dc73d0dee0f141e6885e88ab218c27487950f9e1bb44b487d309fe28642f2885f11e60c1422a871507aa116a00dc03500351f4e376896909fe179418089dc80371bdc00d47c58b0e0d423d4c4a90fb11e9601e870a8897112c55147998bbe028a3b7c3cb061e2d423adc6db04751d0625384a900151b26160823c8cd303c4136465f8b760e7c2ce4001888a000232ac54b084d17c604980330b23177c2c7c003014514d61028b9e893b186c3318b4b093913ce0788c630bc11276331800b040616ea18fc5e300810b0e24e8b9a83a70d4445f40418be2074c2c8831f0be2163c50e82510cd2095c4848c7d0aba197c020855f05850106025829100821952161c5f1143a163c12b890918fa09442c8831f0c2e175445081e911be19a42ae865f047a02c411d8191184e296c29a84f313d6046414089c5082a1d6416188be8cd3157c426465f85760af400582b50c2e07a432f8a5a8be3164418f8c7d0aba20ec40f825104ae215444b89090066185c2eb85f117ee0af415a865f8caa197c114822d18b2271416683bb07d20fac63383828cbf062c4f5823f0196105404985e08cab185c019804b0522081462c82e703021e1c5c88b5f0e8917c640f883b112e31f412b89090c2e094442a85f105221f422f8c591063e20ec40f82571212094442a823d016208ec0c88c7d112e185c2ea88a90bae00cc475893d0a6a13cc4f5811905022eb420a88c70eb20b0e1998009163e0f4416145918b2224c441d4591943a092c2c7453596be08ec4f589c489e714d450e858f049613cc3d2458f8abe205a29ac83b103e092c18f84f3847627ac11444978c362f3417082df02b20814026449385020bd415a8993047604fc13681f302da0744317413f892604fc0084493811604fc009448988260d0420543f9934e163c59942f185e229ca1e7c419124d0f0620c89668697185c0f44145847608fc0a28b22868f069417ec23b047e051406540a390fe028c29d83c085ef05a40c4401b8b12006a094c53d1249028e43f87410145040e4ea83f2816712245318b5a80370ccc1e886ad0d960ff424980b30035028e0948879104a21f443d81030146215c17e887510fe00bc44184e710e20ccc50786f70dfa1bb433d84c310ee1c2c180876e825321c417e8875091a028c42b887d10f6139c3ad87d306660c1c094899d14920ffc17b86c8825321f443f802f110621ec17e887509ce0d442c8848d060e0ccc05188570eb61f4c3cc86e50e7e1c7c32982b111f220943148a0f128205e2051c2fd10ea21ec43f802f110621f408183db09ce1d6c3e9879910de2d7c43c8825101221c4246803506660d441838b270b221bac32f86ab143205e450b80830e7e)) (q (ReplayFast.packedGroup 6 0x21a4017886c80eb326c440406f971a3252007c01703ce1c7c007406d92d200b618f85e4802f005c3de802d0f1901460c383590a2d013e25384888057043c2fd820514f900a64e1895a802f1e2400b87b50f1a09443c880330f71005e277805100561e4420f804f0f621bdc3768029002e1e9c28d878d00da1e54029896502e21e8c490879e80db092c3c4404f80a2013c3c8405392ca2712027c029002e1e9c01587890f1a092c2ea85d70f3a1e5429e80f6805b095c3c44029805200ae3de802b005a173c029872280531e7430b87b8802f005c3d583d1005600a4016849500da100200bc0170f7a1e7c0158029005a173c391871b033a25c429185c514dd005e00b851b009e1ee44a58092809f00ac016804f00db1b3c029c19d0a49013e3d7848d005200b41ff40178a3600ac014802d009e1ef403687b109ce263437b86fd0dda19ec02987a300de1eac00b870b0f5e12341ff406f805a00ac03687b1131a1bf433d802907a21254200406d809e1ef429e87b880a70fdc4b540518f1a09443c4404f8a36173403a87ab07a22e54328403b919e00bc46840398a2a0be448a400980121f1a01bc56f122e281a018c46d146d00260d684510fee12c43eb8b0d009e014401c8053006e00ec1f683950b02139c00487cf03321f5c30b87db099600c42eb40098fae185c2f1804f00a200e4029803700760fb41ca85d5161a296c2c087db09ce0c2c15a80310fc601b426583330d5606444b8823f153a02c43f383ff090e0022018c5e3165a29c401887eb0fbe024c03787e703db0f2c0f6430b809e014401c8053006e00ec1f68395161a160427387db047608f40c884cb14e20c2a265c7e300da0ccc37a86aa83e708a4115823b047a05a40d5832f192a07cc13685df0222004a0d6c1ad0ff5117622e818888a311443ff43ed87da12c63e582510f85114601787f687db06b43fd80330fed06b612b87c281cf2b4c07381ac87ab1ef43bf88fa870f095426840e783fe0e1c44981ff05aa039a1c3cb5f01cd081e20c812884032c3444540e792d2080410380e7070e2cd446c8b0d11a90e1e4b484f9040e09d434c40e7840e0804073896904ea0e1c27c8698870f024c4588a8915ad081e10080e70126186427b85d48403039c4b485e3043e096c10380930806224a073c9690bc608040738a64840325a41ea8201157a186456b83a703d225a413a88b5088a0e1a100c20115790f562f189b314c9080610083d5110e22c458688b487ab25a413a8b38874f20cc1288816840325a413a85e304021be41c3c55f0bd9080613a820f09ce1a4c1c388ad150a1a24376817d040208921c3c96914ca0f2c33f873a80af0c0402b435987da0f9c1ac43798bf62df40558578823b13b410d866e816f076408e804c815f222405780b686a3261c40b8865167622fa0aec60d02ba0a540f782290f0e018c5ec434397ee046a19dc2a902350c8e1a888d886432a84455430b8c621d12168c53d054715fc3864221882a2f2c207814706410576306829505be0b9c09d8b6702b9021604888ef010a250c449409198860244082c8691036092c41b40918122178c04285d9020a31f4151822106460e1a110c019068e024462981050bc631f447084e9044222d2151c8e109d2021445a80190b0a005423b8c530443229438c808f12a1041604280910bc600642c28ad9170e061c19481051336230c11082f90ea614442288b8d045609bc15185e70bbe1cc4467899d1539088604880850bc604144cd8c53118617642ea862109a6132c00c858515b20ca44968071116a0d0c168823d192a0de411042d1812222d404282a90fda177c4678445149e008a110c0b101160ff421b86cb119e25a459c41058032021449685d90baa024445a893711b20414110822b05a208f4062841a8443023c64a823d055214bc27e88c2820b13fc20d40918bc60064042858511260f0408288c3185a310c185899d074e21a41a387b701222b645c3870d030e0ca4287833b07fe0fd4058805d067a0f0a048cc4300320414042889307820c2c4ce83a710d20d1c41b86ef0bb2178c2be8c7d11c21c6433a805d01220a4411085e0874f206c4618c2d003202142c28a950f590c2e0428893188617641e088d9020a30b42f187310e7e0c2c63a82810456177c1f588cf0ea62a4a185c5e3010a006444983c1020a30b439f86030552236462188a50dca194c398858b0b1a1fdc3bd87b9046608f41a38077145a0c2c47086ff08fe2c8c09282b286171edc00c80850b0a2b640388b870e1a0e9c0c3833b086e1d62082c747010b206c04283d5020a224c41b8b5f0c1a0c2c06c84b086170c2c41b44b184a221421eac0850bb6233c1e588b507a2230c20a89531125041645a8105010a265442885c7003214e447088a5053e0a54449410d8dda253436f8502820b22d400c853911c202142ed84e90ef61fdc40d88cf106e2294349891b006a0c3c35685630ac216b41a4834f088e043206cc97b03de0af43c34085803214e408288e111de31f44528837010a230c06c82590ed6214418788b5082a1b72185c24b10d1036604288c3003214e408288ef0afa00f463e86f3121e1acc39980d90bca10e45c0853e81b3041404288c3003220dc452881b006a14e4470857d0f4a128455788b506522c2a042c105010a151a048c2591756) (ReplayFast.packedGroup 6 0x1d0c373873f149201b427c807d01c60084175803f0d4a0c5451486f111cd038e01c873f0d86010c1e58c3680fb00e439f86c30e7a0f2c0368043089e0f7c29e844f12d226ea01cc043091601b401c80bb161a27ba01cc04300da073c24583cb07b6113c29c85ff0b0a2b642988329007205a403e855d0df6142203ec48b03ce17fc30183cb089e2a4c3be86cd0e621cac1c88681085204bc269866705ae1d8c1f0807d01fa038a16bc58507961d5c42d885f08ee0f7c4348079060600cc2a984f7162620f20e7c48b0796113c35f86c30d021cc406ecba90bc901b60e7803b05ae010c227806d0086113c06e83678d860d3e398802c81bb010c24585ff089e03745008c3885af010c0e7803b09160f2c22782d7005a1cc439586c312921a04213831f069e0ac43b186090c06079c1c8855309a219dc4d58100869f216c500886485af087c019848b0796113c1ba877b10d21b0c2b541ef810a297401641cf87b6024c2ef81cf0b2200cc0428cbc839f073c02141dd8066000a0e7c44f00db01b439e404391b222340e7884b07b6205444f8771161a00cc46a83890126235c418803b02e6139c01a83cb0a4e010c4f286bf0d8a05c40ba85690d6218bc1a787510146151c35c41b792be137423c41b584f213f20c7c18f1051056e2ee8082820b020c305868f0106176c01d802f020a0f44461410581060a8408285db0c1600bc2ea85ad118614e401d8495185504160ad8105165a24dc35b84f90c1600bc53f854103de0d1c26a86d314050416017810482b700bc621410f8aaa155c1aa835706a606dc0dc81b5021e19bc35f81dd08ae111c0ad41dd8366134c24c8a58821f087412f84f70c0e1264269410d89ee06cc3034083875e0b5c1b3803b1152020c45c88eb1596160447281dd0796139c08686cb0986231c4e28171021e26cc20b85d70c2a23ba1b3c3af0106024c16bc03311dd020e565808311ba2d7c44b40838106231c20a838a81071604472836711d6139c40f878307ee123445482d7060e20ec01a85250d56285c041873f13220aa411e80b107fe1b3c0ce846913190e2e4778a5b112d0d9e477853b0a590c5e1c58366818b0c3420a8699018e1e1c314840b018a0aec4d68c06818b1054063862908161edc516897f001603143c7831718b22f3402681d505b918a65f9875a8983102c20781470981173637286e1133a252454e870716dd1606477853d0a5b24e444b44c181921b4437f42bf8ae22442100c04d179a047c11540f5985a03d42f887c081eb0e5415f8c2d06962c341008c2f000e306c07a85f887cb14e426042bf8b221f02100c831091a20b201dc8cf0402232c01d88c911161a845af88ad113a0c3c596814b1176204c4178403119a139c5ac810d0d5907ce20182d5138900ee25c81f30146000c409888b0402232c2e6803b11a6233c01988cd105e139c0f980a300d222b425c876d14e2227445d87c1006a0ccc18385250b021cac35581791432192c50b84fd010631220f9c8cf00d222b44458abd109200cc538828111760afc43082b503e501a62e6803b119e01a446982011196227429688cd063e1f22034c4b907b61b7c469881313660804465882f1116233c1a5889d119a0c3c1288849138a05c44a286f3121e18dc39983e500d217a2160c47918e10afe1fb84b90402232c3e08628828314f42f081410dba069447e863d057e2d520a0c0c30c9e1c5c0c481d903aa05041608668828314f40a0863d15011bd6276862a8dbf173401d42018402233a14ec11f05391b764db8512806f245c4cf402b8ade184439c8537122e00dc01546b5836e06d403046b39646017206cc02f0c1a0362354c20710d11a8e01788a48d33103411f823d081e05245214693818a2e42197c05d065e2c8a110c73704411a2625989a886cf132c1b341a18096068233fc05d07e119d603380630ff9194e11383f48a7f06e429f465192aa19262fd8a7d040a126a322c04712ea0754189463f939e316231ec9bd0cc629dc005463b863a0e0a0edc1db002a062a302c23f047a0644302462d8bca192c315c5670aca1142244c12d00c110be217842b02ee1104244400f8dca003a314c8cd09ce227419988130f5a1b3c0ce8a0f105d189e42383d11091189635188b28c0b0aa4302456b8dae1cc439f8429084e1d8c2b5462389da114203dc07b10551766452802f115116b6470802f11c90f562658450802f211c42484c31085002600483d48003005c00480008b03002400b86248037005c004801a831b005c004818c80c3002400b80608107002404142b3802e002415941018012005c080432d802e002419641d3802e00240e9401d802e002400e4579802e0024592456b801227d22a3c0170ad511fe004801708fd14fe00b80090d5114be00b8009156909fe004827e82ef005c0bb45258012005c5934523802e00243e645158012005c38a450f802e2c2227fc01715a106ce00b8009036513f60048017159d0276004809c81cb005c07244f7802e189a276c0170c45134e00b800911f1134600b80090c91132e00480170c8912c6004862c807f002401f4489801218fa22bc0090c511146004863a883f00243aa44018012005c31e43ed802e002435a4395911a123444443598666115a185c345081506b65cf862b1741043e46988e511720f2c0ee804281ef)))) (q (q (ReplayFast.packedGroup 6 0x22d20f6c083008622d20f4c32915ce2f2c46141e1814622020efc35706a6188a0eec23f0c622e42061c1e70185073e11e82dd018e1e1a0a4c5a10b46186c2ba8955122e11d40ac82e309c207f40a483ab001506de30d8aa7006d066e4a481978b1213bc1fc85f90bee2a3c09982b2831f186c0c7891708e60efc2ba84e105b216fa0c7c61b0272063c4aa85b1152d063e1df861b11ee00dc2db82088273186c06985fb0bfa255202fc2b700bd04be5fb82dd0f0e04e41e1412b92e619fa01dc03b11a220bc12b8812825309b40cd81be824f24b402e80f281ef08e43f840c38e4a1b9c07e80250565003e31980fd001d02061808080808b03dc022812b10d10116022886710b6030c42f812703be218a093c6a9024d030e2718747024d01164348045005e14ec43680430e8e2172022c12910be218c47980c300c621a4017853b10da00cc021885d0006028c2ef8861087e04bc4af80450b9a10242c284bd0fd206a40b484c9029a0f9c1f5831304de03a4091412f90d200bc436812b8086115442e40c390d200bc331886d0086217422a8045805e21b4021885d079e14ec061873915b22c64022864505ee193c2ae802f10da010c42e895f082a0f3c47980c310c6000c05185df10c2299c21f8a9300fa1caa094c105008621741e78868824f217402180f681cb1b94398873f0e3e12ec2f285e901ca0db413f411b80ee09b207fc3530886109a07ec7250dce1c6c4a4812a81c70efc1de8bf7092d034e3898a5681970b742d782e08167114c1b540af83ce0aca01cc0910bc62214057803b111a14a4048888d09162244413875f0e522a442778587032e1cf43a18307099225a4373827d152618ac01c880a815f02440ff879881531bdc39e83c48123224c16a807f8086221a02dc1291169010e03f804307b602bc30c8b2d01222b5c049803b0296016c398872b133a25244618495169a008c36c80a880b70f6c05780430c32024456b809300762cb403f8b39118609bc1ed80b3008602bc30c809115ae024c01d849501a61b0c02d8b36812301fc4708043015e2cb403f80910076021422283db02962294461830f148e2dba048c0af00fe02441ed85df0166010c049893703ee01fc2f1831f0afa032c3778bab02e208a41378bcd0bce1cac4a48cbd06860d741dc843081970f6c2ef80a30166010c0498b2d00fe1cc439f8767120209bc065885b049213a414f40cb9466046a057c89300ff010c30a867307b602cc0218403012600ec03f80af165a032c18f80e28197100c0f9869d047e0bf43a240af8086100c05786ef063e309c44789ed110902be021840307b6024c01d8445069d01fe021861508060f6c049803b088a018c057858503f607f4016823b0e621cac52489490bfe2dbc24382f3082e255c59685a500fd02be031806707b602cc0218403012600ec30a80af14b62cb410180fd0b7e157407181f30786032c36940fd89b20efc1b240af80861854347806300ce02cc1ed80af0cca032c3a240af8086100c1ed8093007611144478885061e303c35f8971015d038e22283cb07b62c3c28687310dde1b0c4ce83df06a213341848311061e025404c88290a2a228a06ec11f09c902ce05980fd074e03f406e803b088a0f2c02180b301c61cc437786c3031e03fc40689f3158a2cb434340ff82fa2be207ec0dd007611141e580b3109a210c187836707bd037662180430c2a0f6c06e40e38076111401640dd83d2024a069c44507961b5c398873f01b902ce059853d10a202cc29e89948167010c49b840480d314e409340578066224a029cc070821010e02b80210466010c1ed844f00d224e4586853b012600ec1e5848b00a6000c03e872b0059014e02183db00ae008403489390a76024c01d848b0796185c58685e3089e07b425e814d1426014c34e823b0552180c39e84fb0dd1014e02183db00ae008449c853b012600ec24586170bc608a4116805304de023c59c85d10e61027e62085fe80d3015c02183db013e17c4034409f8086113c1e5848b013e096c05989490d02180c2ff8427085209842a9866e8167010c22786bf0e5617a41c9826f0ec1027e021848b07960084119844f00fa1afc39585e904de027c3b08840813f010c22783db0d7e0f2c1ce407d92921a0430185ff03ce109c214812f07220aca02bc057188501b600688c280af015c021844f00da1cfc39e86c312d217a4137822b011e313c1f0406d80ae0f6c036802101ea180c1a3841b0552257c038c745047901b602b80f500860f6c227809300762294473881b118602cc069835880af00841ed8c4300ae024c2f184790bae1d64310405780420f6c62181b7063e02140108043089e0f6c19d828e8073053c265402187b6010c01080690bbe028c04981dd07b601b4021802100d2177c05180930a72113c2f1808500721d4c3c9828e8073010c01080690bbe028c0018043007203d424383db00da00840348085012614e42f180710bbe028c3f08521013e009c1a0843718c6002c0f08cbd0922123c265844f0e7e1cf436189690c9a18b201cc3db00da010c0108069010a024c29c85df0146178c2278c7509921cfc39e826f04ea1b0c4b488510bca1d4c02b822a804301b4021844f079600e40108539149d0086021844f00721cf44b485e509160f2c342842706d217a40e6842901fe) (q (ReplayFast.packedGroup 6 0x14f41928c468103005c07a808080f701ec01d805711221cfc4ce888916b62212064c00d0146011410a81b1071e27ec13240b7885e10f421540a98bb600ea053c5570d6a155203fc539028a1de2010c02f010601fc010853d0e8d008601780830086221c448802f004202a2048c48f060d0086010808280f7005c446407381be09a2010c31f184e1f4c447401781220412006c00d008a005c010807b0bba020c07a8073118220b40cc8a8280e7029c010807b0bba020c07a8073001a011400b80c9106a1d3c4148803090a267405b40c980e600341228044816f1cfc0c68a22814f01ec00680451062092c40a407b8bbe005c0828073001a0084022803b014e230441a83d100f6309c18f859f11bd01ee00b80a7020a024403d83390781029e01d80730042003402280a707a2201a053c01700e60034022820d0042029c613866d033a17e451740a7820a01cc048807b07820034022820d0a7a021441b84ef12b901ee0828043001a01ec022407380e6005c44880211112003402288270332177c01d84950e5101ce0398105008600340228b5f00f501ce039800d008a029c1238617005e020c01080170c5e0a045868171184e0c7c1c7801f0a021bac16582a905c209b409b8786814f0084039802f010603d400b800d010301144448891110a2a3c405873f133a1212039c5dd001a005c010808301ea0792034c16b03a1016e05582d080430084034888f00e6008402d802f01060c7c00b8c27041201a400b889080d301a4039c02100b600bc041831f0086005c2ef8641115a18244438b2d115d01a6538805b82b6008447080170042309c039831f0fa61bdc042800d008a309c49788e6804301a42ef8017001a016c040802f0041020604080691169016e0348105082e010c02d40218106008415c81e280e717740f64069882a01a405f843906360fcc3a6800d0fba177416880830bbe02140398b171772121c3c784b300162e7c0dd8289030e09b40fa855d14bd01ce034831b082a1d341f987dd0bbe177405f801500c60b14039891902be050c053407380c6177c3a685dd07e6003411a8073014f12040d0807d037e145c113826c80e70ecc5cf4069802e00340348073019201940a38345179501ce20a89d080d301a420a8017001a01cc64a8adf07e60fc4053804708d60484238868900ce06fc13682c90f6e1d1c006853d0d21029e0398c950bbe10542ee808307460244046c61912c901ce20a801713a101a620a801700d20224045810280d302342ef813f0022050c48c4017801a01a407b80a70aba005c05b85390a12144c18e831b0e2e044420a807304da045448585970e5e0fc208ac01701ee029c2ae80b700d214e42898717001a142418d811100e609b42ee89630bbe03b408a407391fa0b140394115882a04fc0448919074613141f841118dba102433a81a8816f02dc0534017814e005c05bc31f02b5005e053855d01ee01a429c85090a260c7418d80b703b20624141828d0dba005c4fe40a7822a177c01d80a7010a17740888082814f03dc1a580a6822b01a420c895f0bbe00ec03483cf01ee003402281f7118620dc42885f311c1044e5b788c281ef01a40fe85dd010601a402b87b7069602142ef803b01ee044630488d881ef157418f85390e1900e620a803904420fca056c5df0075029e00682c680d301a4040c04302b501a603488b5005e020c05385df13660ae4006853b115e203c019884513ae011444c882b0eca00ec05688b105e21fbc48a858502d218242ff85330aba1cfc19485090d5e0202056ca4504b21bbc0c640a780d224a445a406980d2027e01988b480d3003402285df029620ac4228069116213a42cf88b5063e00bc041407d87020dfa036c3d10ab20fea01cc415085900362ef800c802f0484153400d82b6044c116806d002e0ad45e289930926064401c8b0d001a05b403e8415018e02b418e828304da0044046c111022a27f203ec0f51851003600b8113007201b4586822d13262f140428191092606ac03380630076003420a86890159003605880f5001a2a0a01cc017022608cc0038238802f005c116806d0076044c12d803900fa122c01d831f17b61cf42ff8c39007610fc0b2878b0e5501f6613831f11aa082446b403980760e5418f823304c21cac4a485ff00fa09ea00bc22d00da044c00b88e70bc6075c01d88d9091602ec39f8a490de212bc0f44017845a2234089853d0e8e044c29e806d002e24b45c8832f04560a2c168401780da00ec2458039109e027c49d801680db08b42f1803b022607bc29c806d112600cc1248409034a1fa418d81410aba15cc2bf80a701da2234046843f016203dc094826f0bd61cc44ce8b4d111101b6089834b132602144b080b100d907be116803b04ea0d2c0f74275807608b418f82610e5608e4119825b04920e54446807d887e22241e8807c84c32a4c44642498a761d1c0894239845a00ec0f7c8d9087e122c0f7422d82262d7c04842098fa602a20fecb5f079e224a0fbc3cf0619075e16080828227177404181130086177c4438b2d178a0ae40c888b50696316a089c25b0bbe17740fb8083008622ac1908113108a075c45a41138bba020c021811283af226420181dd1166190405881d683ef020c0218321029600ec4d988b5008608cc03e88870e562c3401641f38646) (ReplayFast.packedGroup 6 0x5cc025875c80c313e40068083007202ec308855d0c9200e42ee81e10152027c2b18561011a021413785f5052a00cc10780610b16153405086970cfa01cc04940a184d6099406d84fc80e705f42c5820f0ac6158427481990882114427e807301421a52030c20f0072158c2b084e9010a069c15682af012605f405080610d2a1b5c05b40a18dde1a2c28183dd0449018610780db04c612c403086570ab61c0c345822504a2028205bc26b0aa206e405b41a78c0e296439e83d70d06099c29f8264834b01d453441a18bba07820ccc58b0b1a152c21580df01b60f52039c54d00e614ba080c2150201033624680cc831b108c25b4179884617820b9c42308f9004621180108027108c0094171884611ea01dcc63007503be077803a82df0d8401d416d88ce00ea075c0eb007505a61af803a82cb12b401d4163894a00ea0b0c4a30075057e250803a82bb119401d415b88c600ea0a9c4610075052e22f803a828b12ac01d414386ba00ea00ac015067e025a080c5c90201045e2d481168283005436e413f873211fa09dc2770369049e2af816281ff0f2c07f411585f23052088c13b0e91042650d8092820b10dc01d41038b7a16e4101807a800b001425f40f7800a308a03ac00500e90026002800881eb00140a940f3800a1aea06cc0050c8d03260028638818b001447f40bb800a242205ac00503f1028e0028506813f00143df4093800a20e2046c00511b50216002877e8107001444a4081800a21aa03fc0050c3901ee002861e80b700144784057800a229a022c0051189010e002841c807b00142104039800a22da019c00510a500be002881c80430014474401f800a238a00dc0050a85005e02e867f127e0fca006c00511d9001e1ef83e1013215e2002c01b008a007c0068021000e005c01d80050146206c461894711c1007e00b800d016a178200dc017001a00bc2f04017800e0084461881b0036010c00f801716be001404285ff0e7e2674019853900ae24b404b8371008900ce00280070bb6006c04285ff0e7a0bb4041401f803e001c4734021803e001c4738017008610544a9800d0bc2010c00d8415002e25840068007018a00e405584c1067e01743a3852b0146011415580050ec61cf434180c902de0604026807d178609ca002c0070086005c00d800d0146121c04f8021082a1d1c5e5891912a6122c02d803b000a0cfc29580c50dfe0114042857d0556240401e873d17021a0c5e180c91865008600b804316be03d401087c0803f001c00b804316be146c0198541003e016c46c401f800e0214003801f00fe146c0198541016a020c021808d00f600ec00b8b5f11b210fc3bd8081006a17fc304873f0e861abc52486e7076203ec0a78589099618aa046c0071186005c0218b5f07ee001c28d80330a8202d404180f50126007c003851b0066150405a8083002e010c5af83f701ea023205ac0430036005c306829505360de204fc01700862d7c00388d88067005c0218b5f1286020c3a380f50a36001c01980938e7e02ea019c01f0066005c0218b5f1286020c3a380f5000e0236042866a8067010c3a380328103001c40d407f800e20da019c007118500be00b801b00862d7c06c4007802e010c5af801f001a028c5388007055600cc03f8081005e20b40b08830810300cc03f8043003e003405180070556005c5388b5f102a05844084033800e006c0198819049620d203fc043003e003405180070556005c5388b5f00fe20b44018831066602d44e3407f8b8a010c00f800d0146001c155801714e22d7c017881510220ccc0848990805f092c003c02f0106005c5868007008701fc00b801b0102010c041802f02b9020600f807f002e006c10f800d01461d94457880f116a00bc586803301061894458882b012622cc0b9803b05720c1c07286ef149228640bc843501021cac39a89490dce180c07d84fc81030034051864b08fe115c30184d30e861b9c0a7407f820a010c407882b00fe092c022407f820a010c00d809f00fe006c0828043002e24dc0ee8aef0e8901fe00d8017165a18c417e401b9886006c017808300860e1200dc01b001a028c62183cf0005015624d85fa80370034051801b0126310c02a82070005015662180170c2e015403f85d280ab006c049800d014601fc02a845f000501fe00d8093001a028c20c800280ab006c04985db07e20fbc01e8b710b061f7200dc01b0972015200dc07f003602044578415002e296c46c4081810201fc1c24081811a005a00dc03b003e006c0408847109e189c24a84ef0381006e01d884b11ae22f440a801f001a028c46c802f1062020c073801a810301fc00b808116be22ca040c03b00fe020400680a3020a039c36584c3003d020600b8b5f115501fe0218083005e04141ed803b0796003405188e703e62dac428401f803e226402185d880f710541d0405b890e122c1f2803a803f1a8c00f4057802e1edc1a5853900fe18fc5c3870d034e0c745ec80f306ee049c1138adb067a04ba00fc083002e007c1198057000e229202bc017161a229200fc0451052092c4064017802e007c02ac00d0b1d00862ed8082803f015c15080831126008400b8081001a03d44f7873d0e7e292407b88910b0e01ec02a8c57064a064400f823f0476051402d8b8700ee1fb411589a3177a32141b1843681ef))) (q (q (ReplayFast.packedGroup 6 0x4d4005865d02c104d632e8162820700942ae80030c36053c08181350016080c2e184cf1425053e1de83ab0b7104d6010816309520496022865d00ad040e24e838701f7051c11e40af8a6e02ba078c0f117ee0ef42fe863f01f3022401940f18c3603c400583bd0bfa1f4402640f18c3603ae0ab82e081d3080c0fd85be815f008427780ae816f14dc24e408b8026022a052c003004a157406d80a5017502be5128056814b01ec04fc033012300bc044c251012501ee15a861b05020bd431782e105be08ac0c3818502ae080c0df826d015a004c0444069877a05842704063801a000c30d831f010a15742c280050a6e12742dd85b9024a08141df852f009a03e4315406181d60412015c0810496024a012c08100c6024a001c061003e157401580af0066000c0c28024807714dc3938510804b193c0064003801a01840128003007200ac03480a50aba007c29b85110602024401d80f7016d00ee29b8511137a1cb40bc80a100f6027c08a80270206059401d8104813f025c1db843280f714dc03d81f08123007c2ae85370a220c04052809f01520f2c04883de816f01141e48a3d016e1afa052c08d089e10ec054805a80d3000c01c808d00d203a422780a481d3018400f802b0aba003429b85110602000c01c83df0d7e000c01c8025011a02b424583cb016d02be0068025000607fc0f0803900d202ba050c01501422762057c08d015e00e404680b70d7e03a401c89f1005d03a62ae8439089e016c06d8082816f25242a4866e81230d2435f854f0f7500ae01581e10042000c01c8025011a01a40578adc80d30f2c0564063849600ba015c09300420014015803f83d60202015c08d004a000c01c8021000a024c01f80a9005500fe27780850796122c21d86770b96296405b86d7055e0ab40e581c7141a109c070835706aa107c32180088057024c002800300720094046805b0aca0084277808500ae0244105844f0c5a17a409d85f70cb21cfc27f8a490329000e030801f011a1574041802b001a00fc0f080630042001402b80690126000c02281eb010205e43db80c98c7e0c740b6836f07ea06a4349406983860082031c53703c2000c3db870c807f00ac006808300c2007c2ae80c90e7214dc3278283007e03ec4de805f156603a403480630c7903a63278537121605ac28e804d01d209b2034c0970206018e03180f100d209b2081c66302062fb207dc7390a6e00fc07d85370a22193c09a8c9d139a025a09ac0670b2618d429840fb8506193c29b82b50cea0504034826d01e203b433187fd009a25bc1cd8644819300ac0128005015a008402d808d010a122c548873f0e7a1d0c52486e70e1e13c41ec8093032a13b431580fb005d00fe18d8510805717740418061003e00ac05481e100c20094046802f0916161c27785e3010a2a4456e873d0e861a0c38086e701f6015c558803f039a071c2ad842504d502e632e804480570084015800c815f122c05640a58bba016a012c0250105026610781a0807f00fc2b64025804a01d40568025010201d42ee800d00c2007c04c809300b6023421f85650ace08340198219042e08542e480850aba122c0728a49014a1c3407c81df04fe109c28285e8814b14dc0be4099804a0204106821700ea00bc04680850072177402d8567089e02b424580e50d86074c02b405189160392012c19900b6159c119802f0b920234042809908720144019820f0422084c0f080ad091603240ef84270d0a1b8c39e814f004a02bc3014051813206640068061003e02342ae8093014a01443db870d040214dc0b6802102f2122c09a8bc4814b10e402d802f0b92171c046808502e200e405c80ad0402078415f86e9043a086c02b85370dc61bdc0108005029e147c2c4832c8133066402d800d005e1724030801f011a02140d38033014a09bc1408291179a0a4c0f0821d0436015c0d88039089e17a439886c307c20f7c04c83030de906c618e86530f41069e02d8567005e17240468085041e084410981e1015a10fc24580c903be109c342867d0dc61cf439a85ff029e1002064c05b0b92112c13e872b01921a0432a40a58332016c0068061003e08ac1148185034e046405281b1192a06d417a8178836b18fc18c8b8d017e02d40638407134106c64c98178814b157404280ad03c2087410d80a50c7e06a464a805d078607741dd85930a6e16e20d4c319171a05a405f80b50e720bfc2038b90834f018400f8229030a08ac0cc805b001a02142ae81a702f2078410e821b0352029607c80a50c560ba427641a984520614115821f011a021431f81a900722e342278775192a1b0c11e81dd01ca0af429b83c701ed06a60c2805d0e1a05a42d9850a834f08ac15a899305ea325431f8319171a144405a85b5039d0666030801f0aba17740f0820f00660a5402a85fb0c22003202aca7f030e06144e582950bde0a6c14e820100aa2e341be8c950a22077411f853717a5018627c80bb00c206820bec5f9004105ce297860081b7184412e40a182e6165453b406189f202ec04f855d09f202ec00680610142036a0b9c165028a002a06dc56309d2023406d854b023e19dc36b80a90876109a08fc3cb0151036e0468085015202de1e5843b0cee296436b82ad055e122421340a189f2020c107803307b601ce3088295045629fc2fd80a9023e) (ReplayFast.packedGroup 6 0x295c2bb846f0c1e02640cf853714da060c03d8115012d02662ee807502b611bc01c83cb00ce007c07a80918cde1bac3638056810f146c019c033010501ae28b869f045d00ce30780210b0e019c2778085005e015c019843902b611bc2398a5707c600e410283cb13ca007c2ee81e100d6043c0aa8703008a19dc10780868067183c14b8091017625542ba829902b2026401985dd00ea0b9c07182030bfa1edc3a080428177280c06d8033041e0782048c02f012215bc0a740918176024408f8038812302ec02b801f0b0e019c27780850bba02a40f0809109ea0f641eb83ef008a0c04360876b06520cc4375840b1292248c24387850c0e024c157841e8177015c00f858700ce13bc193857b008a0c0411880c48173019c02b801f007203143b986c680230a0413680110159010e026822b00860372057c59b0afd02961cc88f51431026e38d8949091610fc007406780ce0032044c04516de292c49a407b8a6e1fd4327406b80721cfc39e86c30d4e0f84019808f160e01aa033c0030105018e29b863c80070094001855d01f601ec01c806708de02ec02d8089014a018c04d40a588e211b431f8413081a2de43d489c1016e09c204dc00300f600e40338b9f040a009423780bb08e2052c2ae804507a2125405780eb03b20c4a044c00300f600e40338b9f00ae052c07d861b0aba0ef40ca89b100420ea45bc80b880cf01ec01c80fb000600942ae802f0112019c15d8bf7059e0b4c1de8a0718e602ec1d2863b01e1019e001808902ae056430d807b007203ec02b8067052e063c0548663060a0084048c4130171019e001808902ae186c03d803901f6157405d80b700ce104c20584db017e0ef41a240678122000c04481570c36019c663800a80cf0114048855d000602ec0448157016e0084277807b007202940f0802500ce05ac019822904561a740c286b3048102462ae8003017602240ab805b016e0084277815900f600e407d861b014a078402b82d90122136c63984130b0a011449a86f701ce00cc5e68291036102462ae8003017602240ab80b7004213bc03d803901f60ef426c8103017e0c2a044c07b007203ec001861b004a157427084df036e038c1de841301762fdc044810309de008429b864f02821172044c61b09c20ef45fb83bf005e0b8c10180f080f703ec001861b004a03e403d808909c20ef45fb82e0811303e42ae80030c3601ec2fd80bb004a05640ab802f016e024415d8bf705a6197c1de8c73074a022401982290a1618fa03dc0f901f6000c30d8025087201ec0ad8a5708e611d4102811109ae04e416f81570cc60084277802f07b60ad415d81e1013600cc4e58a7f0c7e13ac34e8745047d026e1e5809b020d0446001807b14ae081407c861b05cd041e2a2810681d7186c2e1839f09ae04d203dc0f90006186c012855d017601ec0ca8537093a2fdc075407b80b602ec07c8003004a157402b8111005e04841028165011200cc03d81788243024c01783db0c360944043c03305ce08a40c2822b09aa021a088c02109de0114090811102fa16142d389350dee063415a81e10cba039c0a9815d0c7e00ca0c6c61b05bd05f630d89b10cba05960a9815d0099048630d83bf077a135c5fb82e3040a048402641118042011419983c909de10e430d85c30b72080c2c289350dee1bf44a6867b147a0ff418080b10a321a7408881a1024319740ae411197ee090a07cc003004a15740888165005e048414880f8824304841f1804d02a6024415a817882cb000c1f180bb0aba05f2088c02502ca04440c6819988b618f20c6c1110006186c012855d031a0aec166865e831b1574001802501230f6c0488198822306341ed80fb000600942ae8537012600bc052811117ee09440ccc61b0066038c4e2823b01d21a72088c02f0126186c1de85fd09c2044416c823d18e620041d2810504a200cc14a8178831b03ec001855d0176007c1438295036e07840198157022200bc0c7809b0cc6015c010811f034505961ed80fb000605941de80a30aba000c0b28065031a01140ca8021000a06620d0c61b073e08140268153092a2e8c02b41998792015c49a81550dee054c1418bcd03c21a9c019419580060ef430d855d0b26034c2dc85370175063607a84ef016e00820b2c3db01f6000c2ae810301ea13bc010816502fb048429b864f057e1e5a0b2c5370c3612740ab80d8820701140b283c902050596001803902ca0a545e68293052202ec23681b082cb00e40be81e10aba000c022803302ca11bc5cf80bb0b3205aa0b2c033007205f40f0855d0006009407d804502ca00dc05d816b0a6e193c0a081d9031105965fb861b077e0a94270818f02ca055c331417d80060a0c23680a482cb2fdc30d818f122e05942ce416b800a008402d80e700ae1bdc49a410387b6011407d8025000615740488033052a038c5e680bb00b6018c051861b02a60df424a8a6d015e26642dc82030b3903ee00180250aba040c07d80ba826b2fdc17140fb8c3603ec3a082bb040604d401b83bf0b862fec00d40fb815205ac5fb80fb031905ae01783bd0756034c0a7c0931406053a0b2c3bf01d208ea09ac4c70bea0b8a081c003020614dc0108093026a0094017861b0aba059407480e3029d059601281030a6e008409a82bb0475053e1288032826b015c0018741008a)) (q (ReplayFast.packedGroup 6 0x2d42e7871d0e3625a44a48115007602cc0078257012e20d2007c71d129a03a438d894912d2192c54f800f091a123c6518090801f1c6c4a4800f0bfe113c32040998b9e1c74391819d0e36252404f403d807a093a048c0df0bd100f604380270122045404c80a700b21a4c01e85cf0e3a1c8c4b4819d01fe2fdc07e823b04060644097826f0bd2113c3c288b281ff05144d240998b9e1c74391871b033a252404c40fd8e220f0a077c9970209030618f864b005a179c227845304ee2a7c3b280c0812321f441280910b9d030622884fd02e5018629b815f002a03f4030810501de15fa029c05301fd0036013853701f2003401385370a2232cc3f08199018208ac3bb810504aa12d4084c1470785030601385370a222f341bd831905b6164c060866280c314dc28880f90c3602dc0b1815700c2088c02641078e8a08fc11e8411057a1b6a07fc02701c6028c0b18161071903f630d8015135e0efc1bb84e102ae1272029c02702be186c07184e102ae198c0298a09092e050c177405397e6014a07dc87110e61dbc43d40f987a6009a030c16502c60182075c61b02ae058c06c40c181820f0a064c4390059029e0538049819202d2023c06502c2120c0824043804e012402381590526010a074c0eb0ec900ce013861b01c61edc2bf863f063a11b41b783f5070601741ad851717ee089c17082df02ae00ca070c2a3004d01a6013861b009205640ae849700d22fda053c02701c61edc0a5857f0c7e0c741b78383014e0fd205ac0270f6e18fc18e816d0169037e13b8451027605ca06ec02702be038c0ee89c500b21a4c0c381650bfa18fc40080db82d20412069c229004d014606680508193009c3db857f0191025624380a2800f0f2c2228b37023a0254003407d8c36009c20986d50f5201f45fb82bb094e2724653830508da060462c407d804e038c20986d50476125c025807d060a03a43a04051887e014204fc09f01331bb434d8969063e309c01680cf0bce237c46a827904ee0fe42298098819f0c9401340cd843e009a063c4450bca1cac34084288187037444f40bf84f22d5a054c0c70d9100c625481570c36104c01884df0a6a19c204fc87d032e209204ec62b08a211242f2403b90e600ec0668874813313f42fb4097879a20b2035c71b1292122c21f806a81231c8c0ce819b0e35002600484f2810f00240bc407f801205c2020c009008101ee004807e80b7002402d40738012207a036c009107500ee0048882804725c44a483d100760264011406b8186256a01dc9490a5e2dba01bc10b0a020dcc0e4809c8067080c00540298b9e000438e400d857e0802004c0f3017e00a414a8009001a15bc5018a57030e01aa014c0f3001202fc0068109006601ec0cf8537052e00a44e681888053002405f800d0ade00dc1df86130bf614dc5fd85c30e820b640db400d807600340048027015200ec07a8067003e17740368029007201d41e5809080770024013867900da00ec02ac073102d00a6014805480e7095c4194055817e280c0a4829714fe015436989eb05f901b605f829508de281c14b80da8077002401386790076093c05f802900aa05245014055817e0a5408380e305761d0409c403b804e002433c80bf0bba02a414a803b049e095c114802910121d2c4088a0309d201b43698117019e206201dc0270152043441584e9022220a2014c475017e041c4e580e317ee13ac5c686ff01a6164c5c840278212027a004c027001a044c0398008804f002408980730cf10026054803b001a00ec01485dd00ea0784046848b012e002405f8113052a18442b780270bf5002601d80f5003e00ec01c808d012600a404080850152177421d83cb091601d40f080870cee19b42c6858b0dae03fc09683ed084e10a41ab80e101be0024291819302cd00ee33c85dd015200a402a856f007620c4411882b104a122c1e5821505562b7407d8ac7106900ee02a80290226093407c40278076009c53640f9817e19e430882950ade17ec21c80a910c621741e589f91372161c1808a6d10cd015601485dd015201544198831104620ac412848b09d20d3202ac24d10c6219442e848b08760f2c2e789f9129e03f42c5852f0d7203e2014c0bf01e61844089829500e600a401c808d00aa02fc054800301ea007c24f8056820f02fc53f82950c2208ec16f820513d500a60798113017e01cc14a8611005201562b780550bf501ce05f82950c221edc3284029817e03cc089861114fe02a4039811502321a7411d82a9005101ce05f8a7f00e6045c08341159062095c40a4097804200142778096822717745608ad3013d044605f8295053d043e5c686928213094c084410d87962aa2083c0cf0da5040e226817e81f70f2c4ad843b148d03c6274856301e103e639286e70e3a253421d890d076903c60bd850081d725e43b4406d8b0e125409e8337066a18140588b4d00da267410d821d0e7e0432073c1630015037626188bc803300644e1811281b725542ba80ab035a076c11740bf930a020a05dc12b00ba0fac203897c814f05a402e4099826604c204bc0390796019c042866d0cee296438286d7055e155c053844707d9021e04081a503c101ee033843902b611bc01c83cb00f6007c02b80c513c21b1a03dc07b010e008452b8577033e14dc0ea81d901d6020a03dc0870042) (ReplayFast.packedGroup 6 0xf30002020c00080250012000c30d8005001a14dc0058097000d00260018005001a14dc07c800b137a00b400a8071001e021c01e805f0011003e0058005001a14dc0018071005a03e40b280608007000400c8013001600e4046844f000a003429b8003008a03dc1e482fb0136293c36586e30d86079c16181af123e040c172831680070004009800b007202342278005001a003c1e5807f0916000c2868a15018e2f6c047873101ae1b8c36184bd065605341808a6d0afe021c142812280070004001400f8002004c002800d0a6e0fdc0058039089e024c05080ad0332078403380810556285414787310e5616142c5858d0d1a252458c82b100e206442688079046e196c12580bc801b004c0008041001600e400684450bca1cc436180130002002c01c800d088a0314195400d8002020c00080250002002c002800d005a011405c843900a50036009800100160314046801f024e00e2005c001010600140058537001a1ce403180428017000404180010036003c017861b001600ac01e8005056a034c1a382df040a062a005c01b000a003c016804f082600c402f800b00e6007400b81bd0021007619f86d1081d006e00c80130002003c00d8081011a007c03380f5015a122c549860917b61cc4395858b0b1a1cf437786810562180c26881010cee05dc04981751755006e000800f010600f415a899301a602b41c7808b0235003e00080830002024c0178023001e0014016834700da01740438097000a052c00d82bb17ee01442c9833d02de0eb200dc005005a08f403e80771646051c06d400f8002020c0008093005e008c0008093011a07840178005001e01141a3806d011e015c00080130032007c01a80f5019e029433086ad0e7a03444c882a9027e08f439880b10dde0354078815109f9003e0028a0b00ca164c1a08a3100da317c02e8087028a03fc0b783e90209001600080830002009c01081250002004c0138067000a0084277801b012600cc01c8445079600a4007808112ba17e410b86f7129a25a438085ed0aae15540e2835306ae007459b400f807a015400740338002009c010800509de015c04480130002006c0138067000a182404680290076012a014c087004f02b40008083000200cc022802700720f2401084ef000a019c0f08029011a00dc04080750556196201bc0010066011401c83c90036008403480970122015c0a98095144900ce0008083015a0004013801b012600840f08067000a00a404680dd007d00a60008019002613bc01c844f142a0a3c399872b0e0a25242ab87e50372097c0d9850f13b5009e000802f0036029c000802a8047092c040401b8002009400080130042007c00280cf0dee1cf42d58bae8033000404240138002016a006c04701c1000600d80290002093c0138984800300a40008033004600341278013130900364c2802300660f6c0148001049e0ad40068018806700a4000825b049e261411980550066024408a8739009201ac2e74027800200f402a804300b201bc4c9400982520024076857f016d004e01e82b500aa010c069803b132628b401b8bd9192a06fc16e826d026e004a007c04300b2043a006c001007a0154021823d0476034c007803b012200345e980370132009c03d849a8097104c039800c8077012c01d804c811700f402a80d3056a264c054838f04da004404540278176009a008c011004d005e00b8026813703340724099825e009a04bc0e3004d024631f802680fb125c013405d80ba009a039c6d5004d01c63f0802680db1c640134063979a009a02cc059004d015617a8026809b2e2c01340478156009a021c22b004d00f614080268077061c0134037830a009a011c0ad0003000433c400f9056095c407400d88261c82000c24f130a009c007800d0c36038c0168037000214dc003c0f9008601342bf82bf0b72028c2c981090cc5000601b800f001a00b400d80550b9e1c7438d894d12d203a4011800101f6095c22c80071055008e0648052800303ec2e7871d0e3625344b480e9017e000445588b10046116404e402d804e01f450580650b260d0425380631462041a006c00f006e00b404380270a6e03e4006857f0ae202bc14982010d7a08ac0658777057a0e1c3ea8104805b006c01b800f005a0d1c08a85cf0e3a1c6c01d8969129200f41cb80c0807b009c1548070806f009c00787b700521ce431f402d801e066429b80298036009c2e7802d0e39003e4c2800f003701cc12b806c801f093c00d80470b9e1c6c4b8800f021a00a412b882d092a294a007c0270b9e1c740078033005b0c9402a40298b9e1c7438d894d12e203a401488b31156130c44c401b849e009c023800f01c601a42e7871d0e361bb44b48949005a024400d857f0c7e31cc0a9858512da028a00dc02701c6186c00d831f007900b6019805500661a6c1ed84b90082309c01680370bcd024601380690c36080c102805102ca013406c80eb05b2002c0a180ee80a30584073403d8e3a1c6c4b489490bce09bc01e4047849e003c043802700fa037418f801b02be01a4071861b0b9e1c7438d8969129217942f3843904de138401e8203040a0b4c07e804d0476050c02381aa807b170453582de801f00f400785cf0e3625c402880c311ad0146319809b131e0142007c03d0132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h53 h56 h58 h59 h63 h64 h76 h84 h100 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1164,(R Z2196 u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4087,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1508,Z2379,Z3531⟩,⟨(R u6 Z642 6),Z1693,(R (R Z2563 u52 52) u58 58),Z3803⟩,⟨Z876,(R u70 Z1951 70),(R Z2803 u117 117),Z3934⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4032 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1274,(R (R Z2275 u76 76) u100 100),(R Z3314 u127 127)⟩,⟨⟨Z443,(R Z4106 u100 100),Z443,Z443⟩,Z1530,Z2409,Z3632⟩,⟨(R u70 Z679 70),(R Z1742 u100 100),(R (R Z2616 u52 52) u59 59),Z3861⟩,⟨Z935,(R u71 Z1997 71),Z2888,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4050 u32 32),(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1373 u92 92) u123 123),Z2333,Z3376⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1572,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u71 Z726 71),Z1789,(R (R Z2696 u84 84) u100 100),Z3884⟩,⟨(R (R Z1054 u69 69) u117 117),(R Z2059 u100 100),Z2910,Z3976⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4068,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1440,Z2357,Z3433⟩,⟨⟨Z599,(R Z4149 u56 56),Z599,Z599⟩,(R Z1636 u92 92),Z2485,Z3758⟩,⟨(R u1 Z798 1),Z1889,(R u53 Z2759 53),(R Z3915 u100 100)⟩,⟨Z1110,(R (R Z2140 u44 44) u58 58),(R (R u125 (R Z3155 u117 117) 125) u127 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1212 u84 84),Z2214,Z3301⟩,⟨⟨(R u65 Z399 65),(R Z4092 u32 32),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1512,Z2383,Z3564⟩,⟨(R u6 Z651 6),Z1701,Z2579,Z3823⟩,⟨(R Z892 u84 84),(R u7 Z1965 7),(R u53 Z2819 53),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4036 u84 84) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2299 u61 61),Z3320⟩,⟨⟨Z457,(R Z4111 u100 100),Z457,Z457⟩,Z1534,Z2415,Z3651⟩,⟨(R u7 Z694 7),Z1746,Z2627,Z3868⟩,⟨(R Z945 u84 84),(R u71 Z2003 71),Z2896,Z3960⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4054,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 Z1379 28),Z2337,Z3385⟩,⟨⟨(R Z521 u76 76),Z4132,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1585 u127 127),Z2466,Z3716⟩,⟨(R u71 Z732 71),Z1812,(R u53 Z2701 53),Z3900⟩,⟨(R u6 Z1074 6),(R u57 Z2067 57),(R u57 Z2928 57),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4073 u56 56),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1452 u61 61),Z2361,Z3445⟩,⟨⟨Z609,Z4155,Z609,Z609⟩,Z1640,(R u57 (R u53 Z2493 53) 57),Z3763⟩,⟨(R u65 Z821 65),(R u6 Z1915 6),Z2770,Z3919⟩,⟨Z1132,Z2156,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1225 57),(R (R Z2222 u105 105) u123 123),Z3305⟩,⟨⟨Z422,(R Z4096 u32 32),Z422,Z422⟩,Z1518,(R u63 Z2392 63),Z3589⟩,⟨(R u70 Z664 70),Z1710,(R (R Z2588 u113 113) u122 122),Z3837⟩,⟨Z898,(R u7 Z1974 7),(R u63 Z2824 63),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4040 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1321 u92 92) u122 122),(R u125 Z2305 125),Z3331⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,(R u63 Z1553 63),(R Z2431 u127 127),Z3656⟩,⟨(R u7 Z703 7),Z1752,(R (R Z2642 u113 113) u123 123),Z3876⟩,⟨Z1004,Z2016,Z2901,Z3965⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4059 u56 56),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u28 Z1389 28),Z2342,Z3410⟩,⟨⟨(R u28 Z535 28),Z4137,(R u28 Z535 28),(R u28 Z535 28)⟩,Z1617,Z2472,Z3722⟩,⟨Z752,Z1852,(R u53 Z2710 53),(R Z3906 u84 84)⟩,⟨(R u70 Z1089 70),(R u57 Z2076 57),Z3095,Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4078 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1486,Z2368,Z3469⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3780⟩,⟨Z845,(R u6 Z1924 6),Z2791,Z3923⟩,⟨(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),(R u125 Z3192 125),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4026 u76 76),Z35,Z35⟩,(R u57 Z1232 57),Z2261,Z3309⟩,⟨⟨Z434,(R Z4102 u100 100),Z434,Z434⟩,Z1523,(R u63 Z2398 63),Z3602⟩,⟨(R u70 Z673 70),Z1725,(R Z2593 u122 122),Z3854⟩,⟨Z907,(R u71 Z1988 71),(R (R Z2854 u117 117) u127 127),Z3951⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4045 u84 84),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1365,Z2329,Z3341⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,Z1563,Z2435,Z3689⟩,⟨(R u71 Z717 71),Z1769,Z2675,Z3880⟩,⟨(R u53 Z1022 53),Z2039,Z2906,(R Z3971 u56 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4064 u32 32),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u28 Z1400 28) u32 32),Z2348,Z3422⟩,⟨⟨Z586,(R Z4143 u56 56),Z586,Z586⟩,Z1627,Z2479,Z3739⟩,⟨Z781,(R Z1874 u5 5),(R (R u53 Z2725 53) u61 61),Z3910⟩,⟨(R u70 Z1100 70),(R u57 Z2083 57),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3990 u32 32)⟩⟩,⟨⟨⟨Z368,Z4082,Z368,Z368⟩,Z1491,Z2374,Z3481⟩,⟨Z633,(R u65 Z1670 65),Z2541,Z3787⟩,⟨Z856,(R u70 Z1944 70),Z2796,Z3928⟩,⟨(R u71 Z1153 71),(R (R Z2191 u44 44) u59 59),Z3204,(R Z4008 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4015 u76 76) u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2201,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4088,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1509,Z2380,Z3534⟩,⟨(R u6 Z644 6),Z1695,(R (R Z2565 u52 52) u58 58),Z3805⟩,⟨Z878,Z1952,(R Z2804 u117 117),Z3935⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4033 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1275,Z2276,Z3317⟩,⟨⟨Z446,(R Z4107 u100 100),Z446,Z446⟩,Z1531,Z2410,Z3635⟩,⟨Z682,(R Z1743 u100 100),(R (R Z2618 u52 52) u59 59),Z3862⟩,⟨Z937,(R u71 Z1999 71),Z2889,Z3957⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4051 u100 100),(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1374 u89 89) u123 123),Z2334,Z3380⟩,⟨⟨Z513,(R Z4128 u56 56),Z513,Z513⟩,(R Z1582 u127 127),Z2462,Z3710⟩,⟨(R u71 Z727 71),(R Z1794 u100 100),(R (R Z2697 u84 84) u100 100),Z3885⟩,⟨(R (R Z1056 u69 69) u117 117),(R Z2060 u100 100),Z2911,(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4069,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1442,Z2358,Z3434⟩,⟨⟨(R Z601 u5 5),Z4150,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1637,Z2486,Z3759⟩,⟨(R u1 Z804 1),(R (R Z1901 u69 69) u117 117),(R u53 Z2760 53),(R Z3916 u100 100)⟩,⟨(R u7 Z1126 7),(R (R Z2141 u44 44) u58 58),Z3158,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4019 u32 32) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1214 u84 84),(R (R Z2217 u105 105) u123 123),Z3302⟩,⟨⟨(R u65 Z405 65),(R Z4093 u32 32),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1513,(R u63 Z2385 63),Z3566⟩,⟨(R u6 Z653 6),Z1704,Z2580,Z3830⟩,⟨(R Z894 u84 84),(R u7 Z1967 7),(R u63 (R u53 Z2820 53) 63),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4037 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2300 u61 61),Z3321⟩,⟨⟨Z466,Z4113,Z466,Z466⟩,(R u63 Z1547 63),Z2419,Z3652⟩,⟨(R u7 Z695 7),Z1748,Z2630,Z3873⟩,⟨(R Z947 u84 84),(R u71 Z2004 71),Z2897,Z3961⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4055,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1383 28),Z2339,Z3386⟩,⟨⟨(R Z522 u76 76),Z4133,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1586 u127 127),Z2467,Z3718⟩,⟨Z735,(R (R Z1823 u44 44) u52 52),(R u53 Z2703 53),(R Z3903 u76 76)⟩,⟨(R u6 Z1076 6),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z315,Z4074,Z315,Z315⟩,(R Z1453 u61 61),Z2362,Z3446⟩,⟨⟨Z610,Z4156,Z610,Z610⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3775⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),Z2771,Z3920⟩,⟨(R u71 Z1139 71),Z2158,(R (R Z3182 u61 61) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4023 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1226 57),Z2250,Z3306⟩,⟨⟨Z424,(R (R Z4098 u32 32) u56 56),Z424,Z424⟩,Z1519,Z2393,Z3591⟩,⟨(R u70 Z667 70),Z1715,(R (R Z2589 u113 113) u122 122),Z3839⟩,⟨Z900,(R u7 Z1976 7),Z2838,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4041 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1322,(R u125 Z2316 125),Z3333⟩,⟨⟨Z481,Z4117,Z481,Z481⟩,(R Z1555 u32 32),(R Z2432 u127 127),Z3658⟩,⟨(R u7 Z706 7),Z1754,(R (R Z2644 u113 113) u123 123),Z3877⟩,⟨Z1009,Z2022,Z2902,Z3966⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4060,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1390 28),Z2343,Z3413⟩,⟨⟨(R u28 Z539 28),Z4138,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1621,Z2473,Z3733⟩,⟨(R Z760 u32 32),(R u53 Z1860 53),(R u53 Z2712 53),Z3907⟩,⟨(R u70 Z1091 70),(R u57 Z2078 57),(R (R Z3099 u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4079,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1487,Z2369,Z3470⟩,⟨Z619,(R u1 Z1655 1),(R u57 Z2503 57),Z3782⟩,⟨Z847,(R u6 Z1925 6),Z2792,Z3925⟩,⟨(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),(R u125 Z3193 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4028 u56 56) u76 76),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1234 57),(R (R Z2271 u76 76) u100 100),Z3310⟩,⟨⟨Z437,(R Z4103 u100 100),Z437,Z437⟩,Z1525,(R u63 Z2399 63),Z3610⟩,⟨(R u70 Z674 70),Z1727,Z2594,Z3858⟩,⟨Z913,(R u71 Z1991 71),(R (R Z2856 u117 117) u127 127),Z3952⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4046 u84 84),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2330,Z3372⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,Z1565,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨(R u71 Z720 71),Z1783,Z2678,Z3881⟩,⟨Z1032,Z2040,Z2907,(R Z3972 u56 56)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4065 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1428,Z2351,Z3425⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,Z1628,Z2482,Z3746⟩,⟨(R Z786 u76 76),Z1879,(R (R u53 Z2726 53) u61 61),Z3911⟩,⟨(R u70 Z1102 70),Z2117,(R u125 (R u121 Z3137 121) 125),(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4083,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1499,Z2376,Z3483⟩,⟨(R u6 Z635 6),(R u65 Z1673 65),Z2547,Z3789⟩,⟨Z858,(R u70 Z1947 70),Z2797,(R Z3931 u56 56)⟩,⟨(R u71 Z1155 71),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1204,Z2203,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z391,(R (R Z4090 u32 32) u100 100),Z391,Z391⟩,Z1510,Z2381,Z3540⟩,⟨(R u6 Z647 6),Z1696,(R Z2566 u58 58),Z3806⟩,⟨Z880,Z1958,Z2806,Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4034 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1294 u58 58),Z2294,Z3318⟩,⟨⟨Z453,(R (R Z4109 u56 56) u100 100),Z453,Z453⟩,Z1532,Z2412,Z3641⟩,⟨Z686,Z1744,(R Z2620 u59 59),Z3863⟩,⟨Z939,(R u71 Z2000 71),Z2891,Z3958⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4052,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u28 Z1377 28),Z2335,Z3382⟩,⟨⟨Z516,Z4129,Z516,Z516⟩,(R Z1583 u127 127),Z2464,Z3712⟩,⟨(R u71 Z729 71),(R Z1795 u100 100),(R (R Z2698 u84 84) u100 100),Z3886⟩,⟨(R u6 Z1065 6),(R Z2062 u100 100),(R u57 Z2926 57),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4070,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1450 u61 61),Z2359,Z3441⟩,⟨⟨(R Z602 u5 5),Z4151,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1638 u92 92),Z2487,Z3760⟩,⟨(R u1 Z809 1),(R u6 Z1909 6),(R u53 Z2761 53),Z3917⟩,⟨(R u7 Z1127 7),(R (R Z2143 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1220 57),(R (R Z2219 u105 105) u123 123),Z3303⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4094 u32 32),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1516,(R u63 Z2388 63),Z3575⟩,⟨Z656,Z1705,Z2583,Z3833⟩,⟨(R Z895 u84 84),(R u7 Z1968 7),(R u63 (R u53 Z2821 53) 63),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4038 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2301 u61 61),Z3327⟩,⟨⟨(R Z468 u76 76),Z4114,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u63 Z1549 63),Z2421,Z3653⟩,⟨(R u7 Z697 7),Z1749,Z2639,Z3874⟩,⟨(R u28 Z959 28),Z2005,Z2898,Z3962⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4056,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u28 Z1384 28),Z2340,Z3390⟩,⟨⟨Z528,Z4134,Z528,Z528⟩,Z1615,Z2468,Z3719⟩,⟨Z739,(R (R Z1824 u44 44) u52 52),(R u53 Z2704 53),(R Z3904 u76 76)⟩,⟨(R u6 Z1077 6),(R u57 Z2072 57),Z3052,Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4075,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1475 u89 89),Z2366,Z3458⟩,⟨⟨Z612,(R Z4162 u56 56),Z612,Z612⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3776⟩,⟨(R u65 Z830 65),(R u6 Z1921 6),(R Z2779 u56 56),Z3921⟩,⟨(R u71 Z1142 71),Z2161,(R (R Z3183 u58 58) u61 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4024 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1229 57),Z2252,Z3307⟩,⟨⟨Z425,(R Z4099 u32 32),Z425,Z425⟩,Z1520,(R u63 Z2394 63),Z3593⟩,⟨(R u70 Z668 70),Z1716,(R (R Z2591 u113 113) u122 122),Z3840⟩,⟨Z902,(R u7 Z1977 7),Z2839,Z3949⟩⟩,⟨⟨⟨Z161,(R Z4042 u84 84),Z161,Z161⟩,Z1334,(R u125 Z2318 125),Z3335⟩,⟨⟨Z484,(R Z4119 u56 56),Z484,Z484⟩,Z1561,(R Z2433 u127 127),Z3661⟩,⟨Z709,Z1760,(R (R Z2646 u113 113) u123 123),Z3878⟩,⟨(R u53 Z1013 53),(R Z2034 u56 56),Z2903,Z3967⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4061,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1391 28),Z2345,Z3415⟩,⟨⟨(R Z549 u44 44),Z4140,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1622,Z2474,Z3735⟩,⟨Z768,(R u53 Z1866 53),(R (R u53 Z2721 53) u61 61),Z3908⟩,⟨(R u70 Z1095 70),(R u57 Z2080 57),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3988⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4080,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1488,Z2371,Z3472⟩,⟨(R Z627 u69 69),(R u1 Z1656 1),(R u57 (R u53 Z2505 53) 57),Z3784⟩,⟨Z849,(R u70 Z1938 70),Z2793,Z3926⟩,⟨(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),(R u125 Z3194 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4029 u76 76),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1235 57),(R (R Z2273 u76 76) u100 100),(R Z3311 u127 127)⟩,⟨⟨Z440,(R Z4104 u100 100),Z440,Z440⟩,Z1526,(R u63 Z2401 63),Z3613⟩,⟨(R u70 Z676 70),Z1736,Z2606,Z3859⟩,⟨Z916,(R u71 Z1993 71),(R (R Z2858 u117 117) u127 127),(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4048,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2331,Z3373⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,Z1566,(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨(R u71 Z721 71),Z1784,Z2684,Z3882⟩,⟨Z1041,Z2045,Z2908,Z3973⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4066,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1430,Z2353,Z3427⟩,⟨⟨Z592,Z4145,Z592,Z592⟩,(R Z1634 u92 92),Z2483,Z3749⟩,⟨(R Z787 u76 76),Z1880,Z2753,Z3912⟩,⟨(R u70 Z1103 70),Z2126,(R u125 (R u121 Z3138 121) 125),(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4084,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1500,Z2377,Z3486⟩,⟨(R u6 Z638 6),(R u65 Z1679 65),Z2560,Z3791⟩,⟨Z860,(R u70 Z1949 70),(R Z2800 u117 117),(R Z3932 u56 56)⟩,⟨(R u71 Z1156 71),(R (R Z2194 u44 44) u59 59),(R u63 Z3231 63),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1210 u84 84),Z2205,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z396 65),(R Z4091 u32 32),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1511,Z2382,Z3563⟩,⟨(R u6 Z650 6),Z1698,(R (R Z2567 u52 52) u58 58),Z3817⟩,⟨Z889,(R u7 Z1962 7),(R u63 (R u53 Z2817 53) 63),Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4035 u32 32) u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1312,(R Z2297 u61 61),Z3319⟩,⟨⟨Z454,(R Z4110 u100 100),Z454,Z454⟩,Z1533,Z2413,Z3642⟩,⟨(R u7 Z691 7),(R Z1745 u100 100),Z2626,Z3866⟩,⟨Z942,(R u71 Z2002 71),Z2892,Z3959⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4053,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 Z1378 28),Z2336,Z3384⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,(R Z1584 u127 127),Z2465,Z3713⟩,⟨(R u71 Z730 71),Z1800,(R (R Z2699 u84 84) u100 100),Z3896⟩,⟨(R u6 Z1067 6),(R Z2063 u100 100),(R u57 Z2927 57),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4071,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1451 u61 61),Z2360,Z3443⟩,⟨⟨Z607,(R Z4154 u56 56),Z607,Z607⟩,(R Z1639 u92 92),(R u57 Z2490 57),Z3762⟩,⟨Z814,(R u6 Z1912 6),(R u53 Z2762 53),Z3918⟩,⟨(R u7 Z1130 7),Z2154,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4021 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1223 57),(R (R Z2220 u105 105) u123 123),Z3304⟩,⟨⟨Z421,(R Z4095 u32 32),Z421,Z421⟩,Z1517,(R u63 Z2390 63),Z3581⟩,⟨(R u70 Z661 70),Z1707,Z2586,Z3835⟩,⟨(R Z897 u84 84),(R u7 Z1971 7),(R u63 Z2823 63),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4039 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1320 u89 89) u122 122),(R Z2302 u61 61),Z3328⟩,⟨⟨(R Z469 u76 76),Z4115,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u63 Z1550 63),(R Z2429 u127 127),Z3654⟩,⟨(R u7 Z700 7),Z1751,(R (R Z2641 u113 113) u123 123),Z3875⟩,⟨(R u28 Z965 28),Z2011,Z2900,Z3963⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4057,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u28 Z1385 28),Z2341,Z3405⟩,⟨⟨(R u28 Z533 28),(R Z4136 u56 56),(R u28 Z533 28),(R u28 Z533 28)⟩,Z1616,Z2470,Z3721⟩,⟨Z746,(R (R Z1825 u44 44) u52 52),(R u53 Z2706 53),(R Z3905 u84 84)⟩,⟨Z1079,(R u57 Z2074 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4077 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1481,Z2367,Z3467⟩,⟨⟨Z613,(R Z4163 u56 56),Z613,Z613⟩,(R u1 Z1650 1),(R u57 (R u53 Z2499 53) 57),Z3778⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1923 6),Z2790,Z3922⟩,⟨(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),(R u125 Z3187 125),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4025 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1231 57),Z2255,Z3308⟩,⟨⟨Z431,(R Z4100 u32 32),Z431,Z431⟩,Z1522,(R u63 Z2396 63),Z3595⟩,⟨(R u70 Z670 70),Z1724,(R (R Z2592 u113 113) u122 122),Z3841⟩,⟨Z905,(R u7 Z1978 7),(R (R Z2853 u117 117) u127 127),Z3950⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z4044 u56 56) u84 84),(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1348 u59 59),(R Z2324 u105 105),Z3337⟩,⟨⟨Z490,Z4120,Z490,Z490⟩,Z1562,(R Z2434 u127 127),Z3663⟩,⟨(R u71 Z714 71),Z1763,Z2674,Z3879⟩,⟨(R u53 Z1019 53),(R Z2035 u56 56),Z2904,Z3968⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4063,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1395 28),Z2346,Z3417⟩,⟨⟨Z580,Z4141,Z580,Z580⟩,Z1623,Z2476,Z3737⟩,⟨Z775,(R u53 Z1869 53),(R (R u53 Z2722 53) u61 61),Z3909⟩,⟨(R u70 Z1097 70),(R u57 Z2081 57),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3989 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4081,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1490,Z2372,Z3479⟩,⟨(R Z628 u69 69),(R u1 Z1659 1),(R u57 (R u53 Z2506 53) 57),Z3786⟩,⟨Z854,(R u70 Z1941 70),Z2794,Z3927⟩,⟨(R u71 Z1152 71),Z2170,Z3198,(R Z4007 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4030 u76 76),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1269,(R (R Z2274 u76 76) u100 100),(R Z3313 u127 127)⟩,⟨⟨Z442,(R Z4105 u100 100),Z442,Z442⟩,Z1529,Z2404,Z3620⟩,⟨(R u70 Z677 70),(R Z1741 u100 100),(R (R Z2615 u52 52) u59 59),Z3860⟩,⟨Z923,(R u71 Z1994 71),Z2887,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4049,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2332,Z3375⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,Z1571,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u71 Z723 71),Z1786,(R Z2694 u100 100),Z3883⟩,⟨(R (R Z1053 u69 69) u117 117),Z2051,Z2909,Z3974⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4067,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1439,Z2356,Z3432⟩,⟨⟨Z596,Z4147,Z596,Z596⟩,(R Z1635 u92 92),Z2484,Z3754⟩,⟨(R Z791 u76 76),Z1883,(R u53 Z2758 53),(R Z3913 u32 32)⟩,⟨Z1105,(R (R Z2138 u44 44) u58 58),(R u125 (R u121 Z3150 121) 125),Z3993⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z4086 u56 56),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1502 u32 32),Z2378,Z3501⟩,⟨(R u6 Z641 6),(R (R Z1687 u105 105) u113 113),(R (R Z2562 u52 52) u58 58),Z3801⟩,⟨Z863,(R u70 Z1950 70),(R Z2801 u117 117),Z3933⟩,⟨Z1163,(R (R Z2195 u44 44) u59 59),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
