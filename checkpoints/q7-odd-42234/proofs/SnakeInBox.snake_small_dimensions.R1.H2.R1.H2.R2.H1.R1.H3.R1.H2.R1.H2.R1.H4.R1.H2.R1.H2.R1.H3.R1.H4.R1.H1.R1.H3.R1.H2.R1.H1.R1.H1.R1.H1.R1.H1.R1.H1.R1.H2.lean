import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68726792478765) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 3440993) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299327662) (lf 999917878962077846)) (node (node (lf 954848893111279762) (lf 13577312605488510992432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 68725987057693)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 126456722931776) (lf 34638441930775) (lf 34638441930775)) (lf 58829979607107) (lf 12986944727638820388896)) (node (node (lf 1318945) (lf 3473719) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 62127843434569) (lf 56631493189671))) (node (node (node (lf 1679533) (lf 139104127639757) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 3424615) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 119311441764505)) (node (node (lf 100615582834835) (lf 1085498367919390896) (lf 100615582834835) (lf 100615582834835)) (node (lf 131954281685166) (lf 1835104) (lf 131954281685166) (lf 131954281685166)) (lf 12027736550504854511682) (lf 123709890928797)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530086) (lf 125358553464916) (lf 855785096552530086) (lf 855785096552530086)) (lf 1053962173263995074) (lf 1859683)) (node (node (lf 123705863938201) (lf 3440961) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 132506252353741) (lf 1908841))) (node (node (node (lf 5570224147) (lf 62129856929895) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 3482023) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 52233044189211)) (node (node (lf 13745439023113) (lf 2072701) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (lf 1646665) (lf 53332690001999)) (node (node (lf 12684861595) (lf 3162395) (lf 12684861595) (lf 12684861595)) (node (lf 12416639129) (lf 131956025983066) (lf 12416639129) (lf 12416639129)) (lf 15906480331) (lf 15504007363)) (node (node (lf 6644129827) (lf 3490121) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 51133264076883) (lf 1925227))) (node (node (node (lf 46731190542357) (lf 132507192090855) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 3506557) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 120960977551514)) (node (node (lf 101715094462601) (lf 25636487230) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464594523139899412) (lf 109963645616186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128106595147913) (lf 122610245099727)) (node (node (lf 6375596059) (lf 3244331) (lf 6375596059) (lf 6375596059)) (node (lf 11584825526706189451290) (lf 138554572243056) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6375989319) (lf 130307497681093)) (node (node (lf 99517413499043) (lf 3359063) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 990910679573102740) (lf 131407411765419)))) (node (node (node (node (lf 1597587) (lf 68727060930637) (lf 1597587) (lf 1597587)) (node (lf 126456052375714) (lf 3539297) (lf 126456052375714) (lf 126456052375714)) (lf 860289795624386718) (lf 48934106603593)) (node (node (lf 1237015) (lf 132507192107241) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 126454038577176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964839618) (lf 105181121531399715726917660)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947558) (lf 116561655005256) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416455883) (lf 123710025179297)) (node (node (lf 53328528777241) (lf 3227961) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 62128917192781) (lf 13208364209916567142438))) (node (node (node (lf 148439304618014) (lf 132507057823917) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361715875) (lf 3391851) (lf 129204361715875) (lf 129204361715875)) (lf 106115288670369) (lf 14564384921)) (node (node (lf 118209782161559) (lf 811059) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959857203) (lf 1966192) (lf 3959857203) (lf 3959857203)) (lf 118211393167559) (lf 139103053717661)) (node (node (lf 1946378261) (lf 3178773) (lf 1946378261) (lf 1946378261)) (node (lf 855784546461073558) (lf 138552693194836) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241755211) (lf 6778806307)) (node (node (lf 1008894837821505688) (lf 3490115) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 1080987069898670284) (lf 62129454227529))) (node (node (node (lf 10403094675) (lf 62129856897103) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 3473779) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 52232909905947)) (node (node (lf 18143619751945) (lf 208915598639164) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 105565330604086) (lf 12550824099) (lf 12550824099)) (lf 48933703852101) (lf 6510338079)) (node (node (lf 14832378013) (lf 3490077) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 128657893703776) (lf 12953526425) (lf 12953526425)) (lf 14832738501) (lf 8634112179769926238370)) (node (node (lf 15235063971) (lf 3260747) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697964) (lf 12544200349672429731860) (lf 59930565173291))) (node (node (node (lf 10182981046451145187346) (lf 132507192058031) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 3408255) (lf 7449485359) (lf 7449485359)) (lf 11953868503918762827842) (lf 53332555817037)) (node (node (lf 101715094446217) (lf 210014103650366) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996995733) (lf 123157785346106) (lf 103915996995733) (lf 103915996995733)) (lf 128106595131529) (lf 1008928926708908190)) (node (node (lf 86441664369572614550798358) (lf 3260721) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 14027448519) (lf 128108474179749)) (node (node (lf 98967590576290) (lf 3490135) (lf 98967590576290) (lf 98967590576290)) (lf 4228341807) (lf 12617996333166656897094) (lf 1071986469458493610)))) (node (node (node (node (lf 17717329929) (lf 110016382146554406048989228) (lf 17717329929) (lf 17717329929)) (node (lf 58827831877675) (lf 3375461) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 48934106505241)) (node (node (lf 47830836387863) (lf 132507192074417) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369129474381430828) (lf 1474612) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 56629748359235) (lf 123709890977949)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 125357748158536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314784459) (lf 123709890896033)) (node (node (lf 10625756950164884652056) (lf 3522875) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860085) (lf 12396716473473078771788) (lf 131407277777095))) (node (node (node (lf 13825851550) (lf 139104127590573) (lf 13825851550) (lf 13825851550)) (node (lf 1053937981860438178) (lf 3342701) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194305052832) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 1851570) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 105565196386356) (lf 3691405347) (lf 3691405347)) (lf 127007486173379) (lf 9298167940976811278492)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 126458199326806) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 7181459523)) (node (node (lf 1335331) (lf 3162439) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 5704933443) (lf 16175145191))) (node (node (node (lf 12013756563) (lf 7449960551) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 3449251) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 12765570287405265141786)) (node (node (lf 84628054252200188107210772) (lf 16980476124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538661834789) (lf 119858981978166) (lf 33538661834789) (lf 33538661834789)) (lf 99135164195684672269221896) (lf 6376054863)) (node (node (lf 8117414157133615939732) (lf 3178789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399003) (lf 128658162139236) (lf 34638710399003) (lf 34638710399003)) (lf 1695823) (lf 13134568226422340206660)) (node (node (lf 12013887651) (lf 3178833) (lf 12013887651) (lf 12013887651)) (lf 9298023808193998979228) (lf 121510599237829) (lf 13355938164705535475754))) (node (node (node (lf 99516339626131) (lf 1080995317913796782) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 3539327) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 68725718605909)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (lf 8560226109437932765320) (lf 53332690051161)) (node (node (lf 14966595743) (lf 3391797) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 14966972619) (lf 1044961022799544484)) (node (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 12617996332616565440534) (lf 62129722712165)))) (node (node (node (node (lf 630813) (lf 132507057873069) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 3506533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 53332287234073)) (node (node (lf 10256632915856673923090) (lf 132506789224625) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132504104607919) (lf 1638472) (lf 132504104607919) (lf 132504104607919)) (lf 56630687883331) (lf 139103053766861)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 138551887888456) (lf 105015777091735) (lf 105015777091735)) (lf 129207314768067) (lf 1013431976714764448)) (node (node (lf 106113677910169) (lf 3277119) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 132505178595529) (lf 1071984270166999206))) (node (node (node (lf 3422724115) (lf 9298240007368015970476) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 3375473) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 15101272217)) (node (node (lf 963870386419859607) (lf 1769656) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 92484965266054652776169490) (lf 119858847760436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1035941177416278210) (lf 53332690034775)) (node (node (lf 6241624093) (lf 3408153) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (lf 100344827939109294114947140) (lf 15772459235)) (node (node (lf 2886000675) (lf 3375433) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 5839151123) (lf 132506789388489))) (node (node (node (lf 46730922074131) (lf 7449960495) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 3391869) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 122610245001371)) (node (node (lf 101715094462613) (lf 139104060407996) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638464533) (lf 128655075131446) (lf 31339638464533) (lf 31339638464533)) (lf 119310502125765) (lf 123710025195727)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 131956831289446) (lf 34638576115739) (lf 34638576115739)) (lf 7449747535) (lf 13134568226422339960868)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 120960776315076) (lf 131407546245291))) (node (node (node (lf 117108525703317) (lf 1974385) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 102264782405656) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 53332555767885)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 117660629778496) (lf 828761849185206420) (lf 828761849185206420)) (lf 1663051) (lf 12986944728738600517712)) (node (node (lf 12819095703) (lf 3522869) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 16040845519) (lf 57731273482279)) (node (node (lf 1324087980348203042) (lf 3318163) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115691372719) (lf 122609976533143) (lf 68726792478821))))) (node (node (node (node (node (lf 548883) (lf 68727060930661) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 3473761) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327646) (lf 122060220711062)) (node (node (lf 954862087250813074) (lf 13577312605488510795824) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (lf 954875284611965122) (lf 68725718556749)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 128655746220096) (lf 31339772698647) (lf 31339772698647)) (lf 12175256455500821782594) (lf 123710025212121)) (node (node (lf 35736342749209) (lf 3506487) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 62128917192783) (lf 13208364209916567371846))) (node (node (node (lf 13691617436) (lf 139104127639725) (lf 13691617436) (lf 13691617436)) (node (lf 129204227498147) (lf 3457383) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 15101272279)) (node (node (lf 118207768879251) (lf 1085498367650955440) (lf 118207768879251) (lf 118207768879251)) (node (lf 131954281685164) (lf 1867876) (lf 131954281685164) (lf 131954281685164)) (lf 113812943986883) (lf 139103322218701)) (node (node (lf 981886983818403986) (lf 3326223) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530070) (lf 126458065109076) (lf 855785096552530070) (lf 855785096552530070)) (lf 1679437) (lf 6913040483)) (node (node (lf 123708011454621) (lf 3522881) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 132506252353737) (lf 62129454243941))) (node (node (node (lf 3422773267) (lf 7584211051) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 3359091) (lf 4094042157) (lf 4094042157)) (lf 6644359235) (lf 51133398278219)) (node (node (lf 31337759301653) (lf 68726792364093) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (lf 44535120453701) (lf 6510338135)) (node (node (lf 14832345243) (lf 3195163) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703129) (lf 138553095848026) (lf 106115288703129) (lf 106115288703129)) (lf 14027432133) (lf 15504007331)) (node (node (lf 11208532131) (lf 3162443) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 51132995624981) (lf 61030211084387))) (node (node (node (lf 46732801155093) (lf 132507192090831) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 3539325) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 122060489179290)) (node (node (lf 119309428007063) (lf 25636356158) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608667668) (lf 116560715481146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013061) (lf 122610245099679)) (node (node (lf 4228112407) (lf 3260715) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 7449731143) (lf 125909316706469)) (node (node (lf 125905692565667) (lf 3408215) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 1761367) (lf 129207851638955)))) (node (node (node (node (lf 1597603) (lf 68727060930605) (lf 1597603) (lf 1597603)) (node (lf 126456052433063) (lf 3228003) (lf 126456052433063) (lf 126456052433063)) (lf 1581121) (lf 48934106603545)) (node (node (lf 30238247673875) (lf 132507192107217) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 128653061865496) (lf 1450033) (lf 1450033)) (lf 1026937276964864197) (lf 123709890978005)) (node (node (lf 10404369013426501156891) (lf 3326217) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11437260579666835947542) (lf 117661166649416) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 53330676293661) (lf 3359035) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 62128917192777) (lf 13208364209366475784230))) (node (node (node (lf 1433759) (lf 139104396091597) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 3441003) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 15101272277)) (node (node (lf 100615985488019) (lf 679987) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 2064508) (lf 3557187619) (lf 3557187619)) (lf 127007486189767) (lf 9298167940976811344076)) (node (node (lf 4093878299) (lf 3227925) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (lf 7315497035) (lf 7181492323)) (node (node (lf 1008911880453079196) (lf 3178821) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 1080987069898653896) (lf 132506789404901))) (node (node (node (lf 12013707411) (lf 62129856897071) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 3506547) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 12765570287955625001034)) (node (node (lf 31338296188949) (lf 1711436585126035516) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824083) (lf 109963377180726) (lf 12550824083) (lf 12550824083)) (lf 57729796874309) (lf 6376087639)) (node (node (lf 12684861589) (lf 3490079) (lf 12684861589) (lf 12684861589)) (node (lf 864792845495992472) (lf 131956428636256) (lf 864792845495992472) (lf 864792845495992472)) (lf 15906480325) (lf 1876069)) (node (node (lf 11476983971) (lf 3293515) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 12544182333624451366932) (lf 59930564976683))) (node (node (node (lf 86321931657363) (lf 131407411994831) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 3441023) (lf 3154468903) (lf 3154468903)) (lf 11953940561512800755778) (lf 68725987057755)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (lf 128107668971721) (lf 1008928926440472734)) (node (node (lf 10805829787) (lf 3227955) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 14966989007) (lf 130307497435301)) (node (node (lf 125355869642914) (lf 3539287) (lf 125355869642914) (lf 125355869642914)) (lf 4228341791) (lf 12617996333166656897046) (lf 1062978719843958954)))) (node (node (node (node (lf 1245321) (lf 132507057873125) (lf 1245321) (lf 1245321)) (node (lf 32438747488291) (lf 3391845) (lf 32438747488291) (lf 32438747488291)) (lf 11806208975238779502624) (lf 53332287332425)) (node (node (lf 47832447000599) (lf 132507057856721) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369155862660497452) (lf 1490998) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 47834058006599) (lf 121510733455565)) (node (node (lf 120407060603027) (lf 3260685) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 126457259802696) (lf 101717107957927) (lf 101717107957927)) (lf 120410416439491) (lf 123709622460577)) (node (node (lf 88521357631641) (lf 3277117) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 123709085573325) (lf 128108608413863))) (node (node (node (lf 1204243) (lf 9298240007368016167116) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 3285391) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869299194036617376) (lf 14564368537)) (node (node (lf 819742003801809042) (lf 15638143161) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3691405331) (lf 109963242962996) (lf 3691405331) (lf 3691405331)) (lf 127008023044291) (lf 9298154428528259072156)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 128657222615126) (lf 35737953542169) (lf 35737953542169)) (lf 6241755205) (lf 7181459491)) (node (node (lf 2617548835) (lf 3211591) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 5704933395) (lf 132506789404873))) (node (node (node (lf 801725406134829203) (lf 61030076833871) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 3187075) (lf 11879686309) (lf 11879686309)) (lf 15235375299) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 16980476092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834773) (lf 123157516910646) (lf 33538661834773) (lf 33538661834773)) (lf 99135754527527676485877768) (lf 6376054815)) (node (node (lf 1302559) (lf 3227941) (lf 1302559) (lf 1302559)) (node (lf 33539064487979) (lf 131956697071716) (lf 33539064487979) (lf 33539064487979)) (lf 5436465227) (lf 13134568226422340206628)) (node (node (lf 15235113123) (lf 3211601) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 121510599237781) (lf 13355938164155175485482))) (node (node (node (lf 117108525670547) (lf 1080995317913600174) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 1245208) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 51133398294557)) (node (node (lf 7969822190145161576596) (lf 3227907) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 53332690051153)) (node (node (lf 10671579287) (lf 3424565) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 16040714443) (lf 1062975421309026468)) (node (node (lf 56628003266595) (lf 3490139) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 122610110881991) (lf 68727060930667)))) (node (node (node (node (lf 147339658756124) (lf 139104127639781) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736874783114616866) (lf 3539301) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421873) (lf 123709622509781)) (node (node (lf 10256777031044749778962) (lf 1085498367919587536) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 132504104607917) (lf 1736788) (lf 132504104607917) (lf 132504104607917)) (lf 56630687948871) (lf 139103053766813)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (lf 981897982156300482) (lf 1013431976714698912)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 132506252353743) (lf 1044962122311188646))) (node (node (node (lf 5570207763) (lf 9298226494919463764140) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 3408241) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 14564270233)) (node (node (lf 963870386419851410) (lf 15571026104) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (lf 1035945575462789314) (lf 53332690034767)) (node (node (lf 85837127663781805736280084) (lf 3424537) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416639157) (lf 125358956118106) (lf 12416639157) (lf 12416639157)) (lf 14027432139) (lf 15369789635)) (node (node (lf 3422871587) (lf 3408201) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 6107586627) (lf 15638241481))) (node (node (node (lf 46731190509587) (lf 7449927759) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 3416479) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 122060556427466)) (node (node (lf 119307280507029) (lf 139104060407996) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 131953610063926) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595147973) (lf 123710025195679)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051498) (lf 138553901154406) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5302214727) (lf 130307766132963)) (node (node (lf 55528894341157) (lf 3424597) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 120960776315028) (lf 130307900334251))) (node (node (node (lf 117110136316053) (lf 62129856946257) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 105563317338136) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 68725987057749)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 119859653066816) (lf 846776247694688404) (lf 846776247694688404)) (lf 43435877294147) (lf 12986944728738600517664)) (node (node (lf 14966579351) (lf 3359031) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 8781650092566125297862) (lf 61029942616135)) (node (node (lf 1324114368627269666) (lf 3342687) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691372703) (lf 122060287959238) (lf 59930565189709))))) (node (node (node (node (node (lf 141841429446674) (lf 62129722662989) (lf 141841429446674) (lf 141841429446674)) (node (lf 100067236438178) (lf 3490145) (lf 100067236438178) (lf 100067236438178)) (lf 864796144299262110) (lf 1777753)) (node (node (lf 954862087519248530) (lf 13577312605488242360368) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (lf 1026932878649893058) (lf 68725718556701)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 131954281152576) (lf 34638307680295) (lf 34638307680295)) (lf 12175328513094859710530) (lf 123710025212065)) (node (node (lf 53328528793625) (lf 3522871) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 53331750395977) (lf 13208364209916567371814))) (node (node (node (lf 385055) (lf 139104396091621) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 3506535) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171377) (lf 14564384969)) (node (node (lf 100615985504407) (lf 1085497268139327664) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 1884262) (lf 1466419) (lf 1466419)) (lf 118210990497987) (lf 139103322218653)) (node (node (lf 1286173) (lf 3490067) (lf 1286173) (lf 1286173)) (node (lf 828762948696850582) (lf 128657088397396) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436448843) (lf 7181475939)) (node (node (lf 123708011454617) (lf 3547567) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 1008921229322191048) (lf 57731273498697))) (node (node (node (lf 82814444134824463330082835) (lf 62129856929839) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 3391859) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 51133398278171)) (node (node (lf 31338296188951) (lf 208915598770268) (lf 31338296188951) (lf 31338296188951)) (node (lf 12282388643) (lf 138550545711156) (lf 12282388643) (lf 12282388643)) (lf 48933166964805) (lf 53332690001951)) (node (node (lf 10805813397) (lf 3244315) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 125359358771296) (lf 12953526453) (lf 12953526453)) (lf 14832771277) (lf 15772442819)) (node (node (lf 11476967587) (lf 3195211) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 51132995510293) (lf 61030211084331))) (node (node (node (lf 46732801187861) (lf 132507192090799) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 3359103) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 1810525)) (node (node (lf 101715631349909) (lf 210014103650366) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973740197) (lf 117660227125306) (lf 101716973740197) (lf 101716973740197)) (lf 128107132035269) (lf 1008928926708973774)) (node (node (lf 6375596055) (lf 3309867) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 7449862223) (lf 130307766132933)) (node (node (lf 125906229436579) (lf 3424599) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 52232775720983) (lf 1071986469458690250)))) (node (node (node (node (lf 13020446866) (lf 68726792429645) (lf 13020446866) (lf 13020446866)) (node (lf 1400875) (lf 3309923) (lf 1400875) (lf 1400875)) (lf 35738356260897) (lf 53332287348809)) (node (node (lf 47830433718291) (lf 132507192107185) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 131951596797976) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 123709890977997)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 119860189937736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 12396644407632502292552) (lf 128108608643271))) (node (node (node (lf 1695903) (lf 139104396091565) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 3457387) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118384) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 203416228479026) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 100067638165556) (lf 3557187603) (lf 3557187603)) (lf 127008023060679) (lf 8265136760400524181660)) (node (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (lf 5436448837) (lf 6913024067)) (node (node (lf 1008911880453079192) (lf 3227973) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472891) (lf 5839167571) (lf 15638257893))) (node (node (node (lf 10403111059) (lf 7584211023) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 3539315) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 12765570287955625000986)) (node (node (lf 48932092846101) (lf 1711436585126035516) (lf 48932092846101) (lf 48932092846101)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120437257) (lf 6376087631)) (node (node (lf 14832345237) (lf 3178785) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (lf 15906611405) (lf 59930162520133)) (node (node (lf 12013854883) (lf 3342667) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401632412) (lf 12544200348022960848916) (lf 61030076801099))) (node (node (node (lf 99516071190675) (lf 131407411994799) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 3473791) (lf 7449468971) (lf 7449468971)) (lf 11953940565911115702338) (lf 53332555816989)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443769540) (lf 1004422578034032798)) (node (node (lf 10805829783) (lf 3277107) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 16040730831) (lf 1062977070778040516)) (node (node (lf 125356406513826) (lf 3359067) (lf 125356406513826) (lf 125356406513826)) (lf 4228309039) (lf 12617969311018801217558) (lf 1071985919098699946)))) (node (node (node (node (lf 1638537) (lf 139104396091627) (lf 1638537) (lf 1638537)) (node (lf 58827831894059) (lf 3424613) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 53332287332377)) (node (node (lf 47832446984211) (lf 132507057856689) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 1523770) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 139103053766869)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957911) (lf 128656283091016) (lf 101717107957911) (lf 101717107957911)) (lf 129206509461699) (lf 1013431976714764496)) (node (node (lf 106113677910173) (lf 3309885) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 132505178595533) (lf 127008828350631))) (node (node (node (lf 1543675923) (lf 9298240007368016167084) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 3309935) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 869298094524989600) (lf 15101272265)) (node (node (lf 963857191877664914) (lf 1900760) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3959840803) (lf 116560312827956) (lf 3959840803) (lf 3959840803)) (lf 127008023109831) (lf 9298167940976408625308)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 1405158271937331224) (lf 131955757547606) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 7315497029) (lf 106993846205060452603936802)) (node (node (lf 2885984291) (lf 3227975) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 6107619411) (lf 15638257865))) (node (node (node (lf 1220629) (lf 61030076833839) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 3219847) (lf 12685025453) (lf 12685025453)) (lf 1017924579749298371) (lf 122610379350171)) (node (node (lf 84628054252200188107194376) (lf 16980345020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 29140480991253) (lf 125356540198966) (lf 29140480991253) (lf 29140480991253)) (lf 99135754527527676485861384) (lf 105784551419033653416149022)) (node (node (lf 2214846491) (lf 3309861) (lf 2214846491) (lf 2214846491)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (lf 5436465223) (lf 13134550210374361710628)) (node (node (lf 8338730055520019054755) (lf 3342673) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 119311307415701) (lf 131407546245347))) (node (node (node (lf 117110136283283) (lf 1080995317645164718) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 98966247473176) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 3260675) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 109964048269376) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560262142083443769480) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3473717) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 14966972615) (lf 1062977070777794724)) (node (node (lf 56628540137507) (lf 3277149) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 122610110881943) (lf 62129722712141)))) (node (node (node (node (lf 1417373) (lf 130307900350669) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 3359079) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 119311441764553)) (node (node (lf 10256777044239291965458) (lf 1085498367919587504) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105564995961004) (lf 1753174) (lf 105564995961004) (lf 105564995961004)) (lf 12027664488512367419458) (lf 123709890928845)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (lf 1053955576194228418) (lf 1013431976446263456)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 123709085556937) (lf 1071984270166769830))) (node (node (node (lf 1812127763) (lf 9298240007367613317292) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3441009) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 15571026104) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 125356405981236) (lf 12550840499) (lf 12550840499)) (lf 1035945575865450695) (lf 6510338139)) (node (node (lf 10805813403) (lf 3490073) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 126458467762266) (lf 106115288719513) (lf 106115288719513)) (lf 13758980293) (lf 15369789603)) (node (node (lf 6644097059) (lf 3424585) (lf 6644097059) (lf 6644097059)) (lf 139101174472885) (lf 6107586579) (lf 16175145161))) (node (node (node (lf 46732801122323) (lf 7449927727) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 3441021) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 122060556427418)) (node (node (lf 101715631349911) (lf 7449862207) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782356) (lf 138550679928886) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 119311039013063) (lf 123710025162959)) (node (node (lf 2080595991) (lf 3162411) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051482) (lf 131957099724906) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6375989323) (lf 128108474425541)) (node (node (lf 1315079681447600162) (lf 3473749) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 4362592311) (lf 118761551593620) (lf 130307900137643))) (node (node (node (lf 117110136348821) (lf 62129722695729) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 109961363914776) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 53332555767837)) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 123158187999296) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979623499) (lf 12986944728738600452128)) (node (node (lf 14966841503) (lf 3408183) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 1712209) (lf 61029808365639)) (node (node (lf 100617059360931) (lf 3375457) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 122060287959190) (lf 59930565189677))))) (node (node (node (node (node (lf 1335443) (lf 62129722662957) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 3514795) (lf 126455515504802) (lf 126455515504802)) (lf 864796144030826654) (lf 53332287348821)) (node (node (lf 954862087519273109) (lf 13577312604388730732592) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 125354526933016) (lf 16040583343) (lf 16040583343)) (lf 1026937276696404162) (lf 105180088500219139439820828)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680279) (lf 138551351017536) (lf 34638307680279) (lf 34638307680279)) (lf 113813212455107) (lf 123710025179345)) (node (node (lf 53330676293663) (lf 3178809) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 62127843418185) (lf 13208337187768711561254))) (node (node (node (lf 647215) (lf 132507057823949) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 3359083) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 811091) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421747) (lf 1917034) (lf 3691421747) (lf 3691421747)) (lf 127007083520195) (lf 139103053717709)) (node (node (lf 2214830107) (lf 3522835) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 6778806339)) (node (node (lf 864779649745649816) (lf 3391811) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 1080978823360118984) (lf 62129454243913))) (node (node (node (lf 10134659219) (lf 7584211047) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 3424627) (lf 4094009381) (lf 4094009381)) (lf 97322144410151951708749891) (lf 52232909905995)) (node (node (lf 31337759301641) (lf 208915598770236) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (lf 40136939708425) (lf 6510338127)) (node (node (lf 12684894365) (lf 3277083) (lf 12684894365) (lf 12684894365)) (node (lf 12416622745) (lf 126458870415456) (lf 12416622745) (lf 12416622745)) (lf 15906513101) (lf 15772442787)) (node (node (lf 12013838499) (lf 3244363) (lf 12013838499) (lf 12013838499)) (lf 7084401006900703232156) (lf 12544200349672429731908) (lf 59930565173323))) (node (node (node (lf 10182836931263069331474) (lf 132507192058063) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 3383707) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 53332555817045)) (node (node (lf 119307817394325) (lf 210014103650366) (lf 119307817394325) (lf 119307817394325)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (lf 128107668906181) (lf 1008928926708973726)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 14027448523) (lf 130307766132901)) (node (node (lf 125906229502117) (lf 3473751) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 48934106488855) (lf 1071986469458690218)))) (node (node (node (node (lf 17716936713) (lf 68726792429613) (lf 17716936713) (lf 17716936713)) (node (lf 32438747504683) (lf 3342691) (lf 32438747504683) (lf 32438747504683)) (lf 11806208975238779568176) (lf 53332287348761)) (node (node (lf 30238650343447) (lf 132507192074449) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446957) (lf 138548666662936) (lf 62126769446957) (lf 62126769446957)) (lf 47833655337027) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 123158724870216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206375243971) (lf 123709890961569)) (node (node (lf 10625612834976808796184) (lf 3440955) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064504349) (lf 12396716465226540220488) (lf 128108608643239))) (node (node (node (lf 1695919) (lf 139104127590605) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 3195245) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305118368) (lf 14564368585)) (node (node (lf 118209782145171) (lf 1859763) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (lf 118211393151171) (lf 9298167940976811344028)) (node (node (lf 2214830101) (lf 3326229) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 125358687682646) (lf 31339772813337) (lf 31339772813337)) (lf 6241787981) (lf 6913024035)) (node (node (lf 1008911880453062808) (lf 3342661) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665325) (lf 6107603027) (lf 128108608659657))) (node (node (node (lf 12013723795) (lf 7584210991) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 3252619) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 12765561280206010400794)) (node (node (lf 84628054144109948558278664) (lf 139104127525053) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877828) (lf 6376087583)) (node (node (lf 14832607389) (lf 3277089) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399019) (lf 126459138850916) (lf 34638710399019) (lf 34638710399019)) (lf 8707854109071898132676) (lf 55531981545509)) (node (node (lf 15235080355) (lf 3391821) (lf 15235080355) (lf 15235080355)) (lf 9298010295745849426076) (lf 12544200349672429617172) (lf 13355938164705535475786))) (node (node (node (lf 117108257235091) (lf 1080995317913796814) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 3506559) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 3195139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 12819112095) (lf 3375413) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 13893198023) (lf 1062977070778040484)) (node (node (lf 125356406571173) (lf 3391835) (lf 125356406571173) (lf 125356406571173)) (lf 4228309023) (lf 12617996333166656798742) (lf 1941613)))) (node (node (node (node (lf 368669) (lf 132507057873101) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 3457381) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 48933972287513)) (node (node (lf 47832447049751) (lf 132507057660081) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 1572928) (lf 132503030849709) (lf 132503030849709)) (lf 56630687899719) (lf 121510733455517)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 123705863954589) (lf 3162431) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 123709085573321) (lf 1071984270166999238))) (node (node (node (lf 1812111379) (lf 8855504637150434525356) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 3342703) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 123709622395033)) (node (node (lf 963870386017198226) (lf 1900728) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3959840787) (lf 117659824472116) (lf 3959840787) (lf 3959840787)) (lf 963883583378350274) (lf 1826911)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (lf 7315628109) (lf 15504023779)) (node (node (lf 6644080675) (lf 3342663) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 5839151171) (lf 16175145189))) (node (node (node (lf 29138736029715) (lf 7449960527) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 3375485) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 121510733373595)) (node (node (lf 88520954929301) (lf 139104060407996) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286629) (lf 126456051843126) (lf 33538930286629) (lf 33538930286629)) (lf 114912455614661) (lf 123710025195735)) (node (node (lf 2214846487) (lf 3162407) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (lf 6376005711) (lf 13134568224772871192612)) (node (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (lf 4362592315) (lf 121510330671253) (lf 131407546245323))) (node (node (node (lf 99516339658901) (lf 1076488969238724782) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 100065759117336) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571348) (lf 116561118134336) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443753096) (lf 53332555800609)) (node (node (lf 14966579355) (lf 3506485) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 16040714439) (lf 1892455)) (node (node (lf 56628540203047) (lf 3342685) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 119311441649815) (lf 62129722712109)))) (node (node (node (node (lf 1679517) (lf 130307900350637) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 3408231) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 14564384981)) (node (node (lf 87421443301523) (lf 8892402629997261095088) (lf 87421443301523) (lf 87421443301523)) (node (lf 131953275027628) (lf 1785946) (lf 131953275027628) (lf 131953275027628)) (lf 12027736546106405347394) (lf 139103322218709)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173398221003) (lf 1013430876934635680)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 132505178579145) (lf 1071983720075411622))) (node (node (node (lf 3422740499) (lf 1957999) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 3457393) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 1794139)) (node (node (lf 18143619768341) (lf 15571026104) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (lf 1035945575865442498) (lf 53332690034719)) (node (node (lf 10537361557) (lf 3522841) (lf 10537361557) (lf 10537361557)) (node (lf 12953526455) (lf 128657491050586) (lf 12953526455) (lf 12953526455)) (lf 14832738507) (lf 15772475619)) (node (node (lf 3422904355) (lf 3457353) (lf 3422904355) (lf 3422904355)) (lf 139101174472877) (lf 1744981) (lf 1080992019110461640))) (node (node (node (lf 29139004497941) (lf 110620845065368920025317422) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 3473789) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 25636487262) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107668906183) (lf 123710025162911)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 7449731147) (lf 128108474425509)) (node (node (lf 1315106069726666786) (lf 3490133) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 4362592303) (lf 120960574849172) (lf 131407411962027))) (node (node (node (lf 810733705035423890) (lf 13577312605488510992464) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 68725987057741)) (node (node (lf 50029859676187) (lf 3514795) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 12986944728738332016672)) (node (node (lf 8191210140627843104918) (lf 3424567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 53331750412361) (lf 61029808365607)) (node (node (lf 127005338427555) (lf 3408225) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 118761685827734) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35561c182f497671234278863c898f17b426380d291df29544774417831a105a478c8f108be2eca5cecb9d0051354e24b858b170b21fc51c8a6717093546153830a9a9f1f4c3e8852b0a0531560318c549a9b07c43c2490d921a006a6a5c6b70e3535262d68d4780c617226a2c4650ea12e56616875091db23b45ca4d43892e17a26a0ca6111fe172269fc06305b934f62328751142e171a69dc02910be24844fc8a349a73084410b864d0c9604040828d378a0213f45c54d3587ae23924e1ca5313850f2e225853d09110f261e5801d079134ce0e1831b05f131266988c3110563122698c8d511a61aa464b4d2f9192295c4818a6516fd32662d08c989a5b013c0594c31878230c2695c5470a861db2694c86903fe1e62693cd270d4620bc4684d279896234446986a5186134965eb851a99e312d46784d238a9a008c352883a9a4315242414d1f896634743cb860310d2219c05880309a3b002c2598d1b8f2e34663cd88690409345e5a28623165d345631286351659344e2a484889a232aa454c87a91545343e43488a29a1b2cbc3d18b309a0f340c41788311a0d342e39b87709a13340c416882b1a0f2eb40118d0587822352681c8d111a60efc5d64d01954a33fe3d28a98975b1a6c5d64cfd8ae6159c45146378c6e1c7267dc3bd05ed33e6255879699ef18842ff4c6f829215346374cf5914a33ce13d889a937f29044df4cf190ce1e5a677c7ef0ed933b6246879e99d70f9c6454ce984b2008a673c3dd11c1339639081f10f31338e46a88d30d362e0a670c3471171337e1a388b699bb1cfc3cb4cdb9422211c4818a6511d133660f8832499af231466acc2314ad334e4818a65191533463618ccf87ba238a666c6c31916332e60685e8999329444f24cc7976e17a2662ca6713c1330e6018a10933300a41f8891f1466266265dc3c5078632ea660c4970f0532fe39c88b0997b04740294c778aae31da65dc82b004527ee15e83a705e9248e4fd88f9805223e44914cb987220d7265bc58b0dfd32d665088de996722bc3f34cb1823a198a657c3d318a527664ec8a5b13fd32b622484b89957216c46f4ca9867622ea653c11d07013296413802299470ef446a4ca19846284264fcc95119132766168bfe993711fc3b64c99904e229264bc82b18dd32565b6897299272db44ed4c91908e323e3918782991b1c8c3c34c5987e63162645c6c311c532262bb88a2990f12b43cb4c8591be320e61189fc99030a0c0184bb19762299263fc66b0df531f63d888b498f70cec45c4c7992e2267a63bc55911bd31d61a288b892e3296c4b84c738dae17f2638cc2311c1284e52d8a1298df20b4011493d940e24f2636c84711c131ae3de88b498d321443c5497b92f6299c4ce494194a62502633c383082131960be840698c7238c2b288e098c300a4084891b128729544a14c5f8a32198262ec5e90ac6237a62dc3bd066e10ba62cc2c30645315e240802298ab16b42e54c5385760cec1914c5187162322627c8ad12de299c5214c4d8dc2145c3314c4b9062008a624c6a711a1311e52d8a58988b188c45a4c43984625ba620c61f117530fe30f88b8987b189445a4b87970e25ba61dc6b70bf930e615d8337064530de41f8798986b14643314c338d1619724bcc90112f130c61df802291ff23fc4ef4c2f891a17fa616c5cb142f285c52089dc98570b7c614c9df184f281c4bb4c2594b62762611ca6714c9308645782f4983f19ac464495b949e256a60ec33f116d262e481898a98370cfc45c4c19868a10d260bc7ad1169270647f89c0982b206c4694c138c5e22d2608c5e9181f23a4606c9e514a229aa4dac345116d128601484a1123a293c4da4c0b8c3a17fa604c2bb06760c92603c4ad0c4a17fa4b1ca3312c53016154839105b5300e5338a1c980315240114bff88ca1d525fec7230ea52fee0a786b10a7e15343f54bf98c7222e25fbc3b900452fd62d788ac97af14fc5eb4bf38c3e17f247dc2a714ca29ac48188fb12de26744bf82dd082202fc1854bf184c608625f7c7710ede152c414802297db1dc43b7854b09052fae2bb8bdc97d315dc0184be7845a1fb25f2c7250fe21f425f1c8610fd92f8639287f90f9d2f7e39287f916f61f3c52b8a2794ce289a5eec28700612f6e2a0825100452f662a0866097af15044684bd586da19725e9c11b00612f4610e837c979f1cf44584bcd812e02545e34bcb950a018c55d4bc986121e144c0c981144729045114bc783ea07dc5b8cb7100092f1602a85c8978706bc0bf4bc1829e0dea5dfc37b02fa19725dec11d0cb92eee2b8803091fb23f450b4bb981260c2a5dbcbb113c12ed639f88b0976723bc0024bb19206275a5d7c1e90ee52e2600281db17112eb634c802297570edc5c14ba9876e0ed40114ba785922e96165800c97471f9c3f6825d174315040114b9f8a22008a5cec91b1737006c5ccc8f1121d2e5e4208784972b23ac0024b938e8a14643f54b918e8e00325c7c05d171b01945c5c0051713006c4758a5312192e1e533897a970b28743c14b83904620840114b81857a0e9c1bd4b7f87ce23825bec80316f70e6c4634b79895a17ea5bbc465161d2dd62518b738a2611525b8c02911de295448d4b6f923600a25b6c8fb14b92dae226844b0fc92da605485fe96cf11e42ee4b6580f617725b1c13f0045) (ReplayFast.packedGroup 6 0x36b2790c34513f52fc611d8bf09ca714f472948eb8e461cb4397800503be23ac52989509e3f063419984109e3b053c35a8f1b80420f4278cc5170cb53c5e28b87ea9e2b0eb4637cc6f08693c4e2bc856b11453c4644e856d11493c3e261887e9e1b145c39f886b0fc9290628b857a945b29045164f0b9846360a784c7dd0cc125ce52889729def1b2c58e4a2994b628a248dc13d085d243e77c88570052246c52a890f1dee20043ff801a9e0f20743f2853d0ed93c160bb837a9e07168438d4c6f91a631bc46a4f01902e20640114eff844a0de277ec4b50af5246648c80289df709441184dc1892e370277cc6810746232277bc8c7118a0e8c1d0867f003509c6139827106113bd61f78ef38d92238a02fc05f07460b72778c1c506f1245600d89f912293bbe36585b50bd13bb645387509dd71fcc4634ee98cd62c72773c71311493b9644e85471145374e2c58dd31add28fe51f8a4114053b8e62389e29d4f3a9c43f4ee19b063b7e66a8de69dbb068c2184edb8e462c82477c8ef00092e66148801b1732259a659ccb306f126b652789ac9db3099c13283089daf22ac4f04ed5875a234a4f2ca5113ca17aa769c7f116493b46024813f01093b3e0e681cb06f13b3645787390e7a08c41bc4ecb907e12343cb4ec994ca2202763c66b11893b160498a7e9d8730344f04ec18706296652d8a59118d3afe12683789d7b07d439787849d77214446f4eb9845a0de275bc4a50bfd38761658e1c9d6b12942fd4eb382d604f40d44eb1833a046c0bf4eab9d561e0a6e8c4570afa13ba50ecdd114393abe28a84549d5b16d458e4eab914e17b2754c8811d4f231c752cc4714753a8e23e876c994b0e041bc8141174520d64148ca4906720cc01088349363294c4d84ea18e46211c3c24e9f855e0f9c1ae4e9d96fe238474dc3d715913a6610083289d2f007c00e88369d2b1a5446a8e938cba196c12e814117ae008a201c17902fa2fca200c40300561002748ca5d14021a0446481310df53a3e1f78e8d8da6238a745cdd316fd35ee3a18d7a9d13024c30885ec9d0f22a471488e09d0b0ffc5f54e838d521a9c0114e818d461a940114e7f803e00841e34e7d82fa101273dc58b10821e9c3f9887e9cf3181c6c34e7785f20bd40a580809ceb0fec05283229ce72bbc1c58b029ce3151c2d24d3d8e4634f2522ca45115939be3db8aa297931cac5e44e6d9c8a39ae2328a989cd32b8c5708ae915ce399e30985af1b1139963128c6a9cc71edc3ba4e618282008a72fc2a9054e2b1a5fac46517ea1d4447e8a489cbb15144504e5b80c629ca72cc1790c05395e004800b1c2d3956391872516ad363e0a086609aaf355c6c789e09233294c48c4e5388961472728c78319861d42727c14b192d39364568d8f0bd1392e30f85da9c9300a404c891f146624da723c2a905b539162e38a170ea9390e1538bb89c831fe44624e3f9006119471ec8c51926171a4edca5113b538ee3078da89c730b0c4584a1594a2285249dca51127538a67148a6c9c6b0f7471a4e378fc6198a71ac2a71c0a0cb47164e338f6e22ea718c8031922375446249bd94a226f2717c61d16f138b652e897f061538ae03a82f6930b26944c24e2994461e0a6bac009009a35d2713c7e307013896028811e9c471cdc710c2bb1161387e39188031a89381e52d8e069c3b01341bd4e1b8bd21e0c70cca2313cd385e16688b09c2b186437d4e138f4632446cd88e29b4718346d14e119b36237a707c8470f05383641f88e09c170af465f4e098f5a1e62703ca59118938161cd88c89c07210c6e98d829c0329b44428dff948228fa6fec60d092e37ee2c584ce984f0b0445849df93be309c16e4df987ae23826fbc847092e37d666588de9be7024c19889e107ba36541854df18e4a1d4a6f7c30b179a0c2248ec91d005137b664186fa9bd7238c6f4cd9d061528165038a049bcf1fcc4624de5801204746ba4de38a322e4c1bb86629bc306344f08dd90df5377e1c188c89bbb0e444644ddb8fca22bc1bd4dd9998a27f26ebc84711bd37566018a569ba721fc532ca651ba3299c51c4dcf90ea1f926e6c2bd06f5372e03d80f89b9333544644dc799aa237a6e2c34101ed370e4208dc18e561e0a617c089185d36fe15382da9b7b03ec3264db980aa36e26ddc07505f536e622b85dc9b6f36444584db58fbe0e026d9c62919c136c660189d69b5f12b43da862509e936b631288ba9b5718546d4c18d0df5369e03182de9b4b184c6d1c58b0df136861ee8ccf1b3f0c246ceca6b12ff29444bf4d9b94d628865288a209b3329bc6cbc8ff0b8d36564f48a071305364e07580e300a5364600380090e91363e4f18a5b148936362d6849708ca17a45db85c6998f331c6bf4d8b868e03e24f0c0930bd5240e4eb8093120627842f54d859b0a0b726c4c4650b8d361e2d685c69b0b33144b74d839086237a6c0c48d09e132d639287f1108632d43a94d7f8b5a17226bec2010f3d35ee100879a9af31a3c46a4cb7831a32da6bbc51d0cb535d628e8662934729c420889019202268a6b9c51d0cc135c642887829adf1b0c46f4d6d855e0c2a5b6cb6d142935ae19d82bb05e935a62c5887e9acf162c4434d6590a21e126b1c4630ea135862db88ec9abf0f541854d5d8ff2231a6adc7250ff6119c3a84d598f6222da6abc2af1159)) (q (ReplayFast.packedGroup 6 0x2241914fcf820a2e2a7e6c5b505522aac7e689e914d2238c1eb8a971f7e2a9c6248d8315513f3615485bf0e4e1ca43928aa71f7e2a5c1eb8385191629ac5348a7112e62634480835d1e3e04040828a7311da18cc49488b900d20cac16e4fcb91de3f2649980989f8f18cc7da4fc59f7e2a2a7e1c28b030210ca7e0c7b511693efe7d486a90d4e3e1e5c18c3111a539a67c383d31cd13ef64e7864d1f56192a7ddca050bd23ee67d286f89f6f11ac7d3c005135d3e9622185550b92171c02e84c30a5a3e92734cfa71cd13ebe15489e89cd33de45748ae315d62abc5738ae50cce181c4718faf0b5e29ac61289cf199239a473c8d7f0c9a192c260845f00ca01747d54fa795363de47d38a9c9f6b0d2445c4fa7953e16b47da8b45157a199c30382a911c629ac5348a6f13b633244b589cf140a171c6bf85e90886192c37c8527098601747d34fb59f6a181c5504fb59522238c15485ad14d629a44ed8cc912d6273c2f48aa10cce192c2ad8f8a9f0f3de47c38ae915c62bac5578ae715ca199c2d786071f5e30944e78e690b8e35fc326864b0982117c032805d1f56269c6628a6f13fa238c46f86fb02b2157c1398fb39efa041a7d5c5e90bd63eac0ae89e9020e0aac47989449f5f2b8c574860715ce16bc33389e313fe29a42f485eb0df21bec47188df0aaa055c13988f9122626dc4ea89471f6219344f889db1cd2171c7d784c108ce211c2c74fb182ae00f409381069f5f2b8c57385af15d2199c73485c70982117c24f4fad868222da7c3cf8715213eae39187291f193e1e7c38a9a9f53234446a83c117053e1e7c38aa29f4f156c7d2c46b135626c4476872f093d3e8e2f485eb0ab6130c37c89fd1846238c79e83e91c913e7e49a891c9f0f0aa47bc8a9f0b5e2a8454e86670c0e3e7c61289e90b8e1c8c232874f154a2a647c387b51f430cac45b4f9f95422a7430386670b5e278c4ff8a690bd61bec4718f3d011206040ab83e907ae2a4c7bf8a97067e02f421988b711720c9c191863d04ee1ed47cec2c5040d3e6e79e8f9993d229a27cbcbd708aa152c7cac54911a13e4e3f788d09f171ca439387230b8e35fc232805d1f153e460c78f8f91ee253a7c6c55b1f17127c7c4c005136d3e1e1548c2512e227a416f8e470e4e1ca4032805d071a23b44868f858cf2119c2e34f838e4627a27c0cb1f163a1ae458d4f7f8b5e199c37c86fb18ee244c4a7818f024e04bc32685c913b627c27bec94316dd3dee2da85ea9ef33de459c86cb16593de635e86c316553dde1578308843f087c3f44f758bba11242ff4f738ad615d427a4f71801a11442ff4f6f845a32927b6c5890b062e7220bcaa1152e105c5394f6b89c6139c44f4f6980fa0eec17b4f67812617ba7b2cad90ff22b527b1c17103513d86140828503a93d7e0ff879e9ebb3c043f24f5b805e15c43f68a0b045d3d663d987969eaf2a345448e7b14f93d560bd80b89ea729e479e8a769ea318444f04f4f8aea12fa6b2c72b1ac93d0674d8f409e9b0f5c1f38ac89d37238c79e8e9a9e973cf456d8d8315b13d2642087ce9e8f05dc08f4f459caa3d0e3fc87509e832b7c6678ac69e7f1c943a84f279e4e2d743fc8b529e7b0f9c4714f3b8af221d479cc02b0dd53cde3a386e7857e22c2372c6e7005a1b9279ac74511613cce0bd80b49e6305ec05d4f2f8e821e5a796c2bf1162072417a4f2b85ee0bf415f81ea9e532a4c1988a729e4f1fcc4018b509e4b2d143358b3a9e47347c35885d89b1b11e40064d1f8bba05342ec4d1d815e0c8a648c29f04ae299e12587e694b7112c23a8a509493001c1608a4894ab377446288031579294e00f811e94a31f94505883c940f07145034a4f94ea0d045564a4d8e721f9c3b781d1140d292e56a8341150d292603a8a4785f20bdc12c81ea948b18bc521c7b5117528ce16282c7001928be28c8454941f18bc506c7bb1175282e3f282510fd9281e12681e893f31d0468f49f38e8234724f7c6091b19266e3d18c908037266c00d400593360012485c99b121524be4cd892e805327e401449cb93f2272a489ca33122523de51988f691eb28cc47a49c9946627224b4ca3312d1249e5278926923f293c48f48f3949e23ca4c4ca4f1311254e5278952926b293c49a492b949e24aa484ca4f121127b652a8a2e938b29544e2495f94aa257a4cbca53132d2576529895c92af294c4ab493194a624c24b5ca5112d527a652d8a448a73296c29c444794b6111a4e7ca5b13dd263652d898c9297299c4a549a594ce27b2022c9a5008926464d28990927f269449f4921940e24820b4ca0702d104ee503813a922f281c48b49a9940e27ca4d3ca0713d122b652688ac92db292c456496b948e22b24a5ca431159252652488ac8e6b283c39a492794161cd2492ca0d0e6914e64e78538888f269c22349219352111a15cc96d0571247e4b582b882d3252c0b4413b929204ea022c9270089245e4928044805324840144913923e00a200dc91700352446488801a91ef244c00d400591ee001247ac8f5000923ce47980049e0f15340114be78e8e2f9a718c7a31c612fd63928bf491f70cbc47d4e518e46394269ec7a51a7936de0288db69c3f1e9c70f4ea18e723c1a699c2c51a6531a63958c689d331e8c7504e75858a3a6219ec33d1ce934a63a18d2897c71cfc5f14dad8f76) (ReplayFast.packedGroup 6 0x86c4b1892c882f00ec4978aa3153e105c3d0901e882f1af430f88b9082e2a947e08c7d15322aa43f8858b1c05105e195861f0e4a0aa44288ff511be16f42dd8a6b14d229c44bf8a211b7224046b2878303b2123447785ff12b202247fc832b152607e419f834104ca2a5c1c28416a03f187c45a44c5898a130c37c4db9942625c43aa8db905bd40763109019815217f280ac7311fe316ec4f446698cd216162c286f89fbb115c7e2c7710eda096c0f44d2b9a561692734c0a9064500ee4978aab0c3e22d43d687b70f4222e401d86b70bf6123473486bd16962d1c692884716921cac3c18a2314da23845bf83d715a60cfc57e4e6996822cf44238d25167e1cac3c18a2314da23845bf83d715a20cfc57d4d259036349474188d080772a445508fdd0552187c45c832b116a1eec3d687b70f4239a45358a6914e225cc510898d12023f147418d251fe22a9c4288ff50e5635943c1848d0bf617fc0bd86e90aa240541eb838505ba391c1ad835d081e06cc1318411007611040aa8b70a02b2a5c54c8fc70c3229ca7f8c7ad15493f76154861f116a1eec3d687b7117239a45358a6914de25cc4e78a051f8a199474182391a4a2a8437c8fdd1682162c5864fdd86560aa44b98a2112fe1eec3db87a10c3e16fc2f186f90df63fa480a88a70b7a16ec80b88511aca1e0c24685ff011240641858ff1070a06340c582dd1c8e01a40d98fdc9fe3406c2c58ff115b5406e57a833f159540662aa83eb07d223e44db849d0b162aa280bcb5d0b162c52692c8310e72234c12c824f0ee61f9c3f584790ae6349280ac96b0c9619347fa872d0a4a154c08085052027270c4864fe98f5a1edc7f5858b16b13f1630f88b9065622d446dce4b0bb201543b282dd0706236a734c8e311be0f5c7f48d8310a22d62497ce691f8a24bc5554fbb8c0e16b45358a6f13b633247dd896aa01727642e34fed940a1be27dcc73910361f9446888d317ae3f2a497c92f15393dfe3db87ad0f762cd45988b0b190b211c6428da4925f1d2c7bc8f7f1fda3ee45608ab515762ae42d686070cce402c5358a6914de276c66489cf140a17242e385e90bd6192c32686f90df600d421c84fd0202130c05f846b00ce24bc4d7500b91c63cf41eb8aad183a2ac27dccfed1ef20aa47dc860520123f0480585ad0c0e2d247fa8b46a0172c745918b250b6a3fd27dcc2a91fda3de454f85b51f722c7c5a48ff5168e1cdc45b832b201629ac4ed897312fe33244b585e90bd61cc4399848d0f3607c48098a8500c602346bf82dd11da19cc337838d1219404e195834106922b4c808cf4d1eed402e4718f3d07ae2b4c60e8afc9f730aa47f68f790b6a3ee4801cff5154d3fb639c881b11a2234c3b685491f97053c3564fb98b6a1d2c7bc834d202213047dc8fc10c763f2c4f189a7184a29bc4718f3d07ae400c60e8f5320162b327e5c74b1f7222dc19587370b6a0aa42f485eb091a3f9c3cd883f050a237c5358a7113b625cc4b5890108863fb410282ff183a400c1eb83850822391c16e8f1f030e06dc01a8fcaa00729ec8058af69fdb0a1439b800b0362070c7f6876f11de206c41289b310e6154424f4fb98b6a400c7dc8ccaa0230d3480889a714de22d445b863d06920d047a050118b6a1d2c2f4848d1f721cdc7f3879b116a22dc142863d0682403e102900d8016070c5f64fb985522c8c3338fb92007238c79e83d715ae30745804f7f8f6e1eec8048f7f156a2aec55c900315862acc2d686670bd237646d15009a0122c7c3048b0ea013181c3068b089eff1eec3d687b71efe2c745868b41167a16b46fb4fa3981a237a7bfc7bb0f5a1edc2da8f7f16962d1c6fb8b0e9eff16d415487bb0f6e1d2c7d18f7f201217a27bfc9e3134e309453788e311be0f5c4238f7f164e402e03186670b9140262da849716122c5c333884711be3ee65358a6f13b625ac5028fb89eff269c6628a6f13fa238c46f83eb07d2211c7bf8b269f4716d43d687b716463fac5ac86671b4a28044ff89db1992273c2e485c70c9a192c031805d02063e8a7e2ce691f8a2aaa803cc8b1e3e40164808a709f8b3f1454850038f5a1eec55f84971565400624b8e1a9f8b3f145504ff78f6e1dba7e2cf791fee3f1454e4fff9fb22b3a7e2c6050c1a183c7e28b0d1ffb1eec45a4fc5855216fc2da8fc5152e0f5c1c28c8b14d629a4538897312d62634480835b06ba070408081051ffa3ffc45f832b081e0b74131823b00d224b44b1872b04353ffe3dd8a989f8b3f147fa8ffd916a3fae3d687bb16253f167f58fc50f763fee1a488be9fef3de454e8ff7153d3fe61f3830a9fef0aa42df85b51fee2a5c1eb8385191629ac5348a7112e633244b5898d120217a42f5835b06ba3c7c22181c10206040408288ed11ea24a449b806901320cb416e4ff79f7e2a9c7fa8aa50f5a22dc7e3833f14e62a4c7618f3c9feb1cac42889e914d2237a7f9c577096d3fc619f8b049fdf278456d4fed80660254046800d040229da7f5cfbf16293fa67f4884716ba3efc5824fe996023efc5ab4fe78e6e1eb43cb4fe588f211527f1c7370ed93f362b485a49cd32a8c1a68fcd1cd13f861f583e917393f367bc8a9d1f9a2a7a7efc0691fbb23d44964fdb855e3e627ecc8b9067e0d0453d4fcd9f9a2a827ebc6331fab0d0445c4fcd9f9a2a427e9c2a51fa3))) (q (q (ReplayFast.packedGroup 6 0x211c580503395fe408c3db8847160940ae5a9884316a13e865818843160932d63928b3298f30d2419f8a76980f11942e749898d3634124b4ca87165e24be1a4892e92c718ec7e048bf9f221bea16cc62509ed03f63db88b6804f16c4398896a802f005c35b86c3153a3a4c3328699004e0cac45c88b70c0a18a431287a114e62a640318333152e341c68480fd18622a8c55488d308ca162c3f785cf10fe37fc4ee4027802e1adc3618a9d1d262eb434d869905520d34013883f11ba03f454b838505b229cc1c6c0631e3e31e416e42d98c5217f42fd80a70146047c331856f089e14740068b8305af1d1c11187e6804f005c35b8e93175a08e434c86c90c7e009c54b8c3111a6095c16b88e116fe0f4c81f8a9285af18fc00b86c90d6e3a4c5d68239004e2a5c6838aa30d3230c44698823154e1c943f78a6b12d228544b9875320a2258a013c3d7004e238200bc2a9002e03f454b83d7070a238c5358a6914e233244c6890106ba0d6c78f826d14e60b5c1958fa1117218143148a9d0b5a25ac2f485eb0382158c221903285af29c44808a69131a29ac4b9838507ae18fc72382d9180e009a07ecd091552210c81540178552237c5358a6912e633244c6801707d603f411c838d180e2eb41ad8e4704223e845538fa9152d03f645f832b01fa1e8445b40fd91be29ac6648a69131a005c1f588bf1f422a5c6848aa91a0e2a8c0128a6d1bfe25fc4b982a920860b5c1ae835b01fa0574826890d12220b8465a895d1312018c10d833503720c4216bc38305ae23544698cb50d362e0c5534fa186560aa41c2833306ba29cc0ae88b90c0a18a454e8ce38b5a17aa45fc01707d6237c538890114d625fc15482d9152e341c6848aa3155222fc68887a30f422a9460e8fc1152618941858097153922fe6848aa91a0e2a8c46f8a6b12e641445368dff055241347238cb50706338c55342d9870a061c208401791be29b46ff8a69131a29ac4b982a90c7e0b6400b8239071a2eb44688c071c8e0b84195805d00c629cc82582111f422a9c3d0881b102a22fc31d8d10a0970d841ad810907ce0f5c4a2898906693e863f7823b0422220455388151551301e1c682a903b608f4551835b1a0e0f5c54b42d991be0b643d08fa112d31e84535897f055218fc0138a971a0e342460e8aa31552344454987a307ce0c2c55280891f82301c31d8539953a13ee0498a72804f29ac4b9905114e22404534898d05520f5c1c2904b081e0d741ad8e4705ba009c01b81b5021225144a3895311e625a447b81df08be0a4c33c84fb100a162429c42d991be29bc5028a6b13b6414c19582d90cfa019482a8a971a122aa46d28a9920ae22e282cc5ad12d5415e30286251afe2a7282ac32b03161bec7e4c60511710b6682988df0c7e0b647e48a971a0e34245518aa9196a40ae7c38aa69f930cac5378a0514d22634535897305520f5c1c2833306ba0b845398037021222e44a386050c7623dc8158a9885b3414c19588df14da37fc534898d14d633244ed82a905b20b5c8268a9707ae0ccc196835d14e622e43028629153a16b46bf85eb206a00f47e4505391be29ac4b9905112c6391c1c1838511aa234c54b869b1706325c6838aa7155232d4551505185520e3c827c06505b9258e5368dff14d226345358973142a0aa431f904d152e0f5c1c2904b05ba0d741ad802700ba06d40848945128e254c4b188f703be356c10d504d93b6341c6848aa315520764821890d122240bc4b587270e4a1d3c4798aa700ba3ea433285cca09729c44808a69131a29ac4b982a907ae0e141ae835b05ba103c01b810904c63df2824c2dd02520d723e9c7d10a561f4a823c739103e1dca822c7370f561dba821c8050b1221fa74ac03b15563a5454d5041825231861368c60a07f0cfc2164e9391aa3a4c4684f879f521a6434d8f86a07b2e0c4694e95869a363e34a88d511a2097474a8d8f103620bc0118141029619842ef903b8ae2394a81bd03706b9363e34a88d511a2097474a8d8f0296008c5eb866100923d1a6c7c25d0d2a176c2ef862f0a961214011844b1b1d00ee548803b154140e64308796a06f2644538492f8c5222e2081cb47108e2d2a01dc03b020624ba81ac67d0cf22e6a819cb6f007a23ba818c46513b6171a615c063185640b2817c5b10b6623b2815c6790b0940966d28a8ca0472bfc3d68b009f73162c30c86f882072aac54f86bd1536199c2d782a920462a9c8128a972056275c4d28c231296193432588e311be0414081844507d220fc2af8fb9123a2a8c39488f2a05740ac45c834914e640b630a8d46a05718143148e5b0b9140a655490279b4a2a62812c6bd0552178c1eb838511c629ac5348a7112fe25ac4c689cf12020d741ad864b1e3e041408181c1088a29cc4778629126622e404d832b06820c2c549502385523fd4552902114d629a44b5898d139e40543998d390c9a192c0808105020613f427f88f3122224741c683e906b540866c188e31e7a2aa41eb8a930f62307454b403b80762a82701c6b701122fca01dc03b152125662de88f2882f234c46a86a9170500ee20b82a9007616fc4978aab15462a7c55386bd1f7e2a5c1eb838511c629ac5348a7112e625fc4c6890106ba0d6c78f8101020a29cc3108a73070a0aa445c832b0682103c72382dd1526090476c81d900d2) (ReplayFast.packedGroup 6 0x18ec50650d3872225bc4bc8c2314c6237c6ee88c7109a1a0c342880b1fc14346623897ca19f162c54c50cd8ede1dcc3dd8482a19732546ee50c9992a0b72863c605117538a642d84951c5232aa862c47f0bb9430e2db85e8937333144dc50c18f5a22ea1c6c333071942fe2d685e8a17b162c423887ea1771ed46434a438c76290a6e2c0a90c5237125bcc62516f142e6391896aa16f0f5c47150b5830a2e72859cf470cc142c63179084a15f392c847865ca133426432d50ad90261db2855c7732153281c3f550a7858e22c284ec66d2139055e37d86f902ae063c2c48f8ea14b0f5c1c28f1ea14715d437447f58b0e1fd443f50a1858a427e3a388b0a13b04043264ced83e233b284dc17700a542660bb8660a12f063c4a7c913129d4256101879ea12713e43f2509183fa0c82847c13f009201fa824c13f0bbd40863d78c869ff3206c46c4f7b8a6e2e6a774c95f04350e36154838c9acf08343f34017802e2a42630c393118e08fc1ad4a4d87d60fa45b74a35855e3fe24c3c3d70669161629d85a4866b0e2c062c18d0821017e52688b0802f017c00b858506562a8454f866b0d7a25d46ee83eb07ce0fa41eb8a5d14ae298454989db199226946118a05066a2a6c7eb8a731172181430f86fb153a03147bd43358d7a237c2d7902d0c96157c48c8987066927d633d8ee88b0b017c154801707222a8454f866b0d7a25d46ee83eb07ce0fa41eb8a5d14ae29845498a9712e633244d28c23140a391c16e88df067e161454d8fd7117229cc302861f0df62a7405f8f7a8b0b16bc02e896b0c9606dc2c249758cd61af46ee868799aa238a2c2c55f088a2dc2060c15d007a042202fc05f1541027634388f713e9017e04e863f0552005c1c8805f15360304195858511c629ac5348a6f1992311c4c68a051bba3be4463835d06b619fc11f88f7128e1bc45398333065e2a5c5498c1d1172181430f862f153a2a64841810902ba05542f786ff092e162c84746f18c6622e22c2c32b0d8630fc54e40c185520e44060858511c629ac5348973188e263472382dd1bba0d741ad823d036a00dc33f8911122a23dc4a98965128e077c0848d5d004a086a2c2c0c105520e4436486c70b0a297452b89731316308c16e835d06b6238401b8c608b0b1b0c54e86b705520e446ee86650de21bcc30f8e4b203e17642fd80550f42115c24684db05ba2a644ba89bf099d030615483911df2297452b89731316412202fc09d0c7e005c1f583e707d20f5c54d8a93152e0cfc60e88b91f8e181430f862f14e62a7454c86c300be03043408ef90312032e5308a050df503060608029146a244c4a38b6f0d861e841548391212a297452f8a5714c225cc6648dff1316308c50288df018e2e6c84980cb05c2076c1208aa31ace1edc55440cb8552030c06580570bde1bfc08484970b160d84108885e818f19fc2c240c18d861e84249857f2122237c53589bd1992134c06385ee80bf1b0c15483910182244c0148b6f128e25544b2902100be25cc74850218f420aa41c8909514ba295c50a89731316308c72382dd00ae04241b081b5047a077c10d8b9b08c61f048108f44a12b0e446ee88c70cfe424c5cd40c18d861e84249857f2122237c5358973137a332416e84d3018217ba849c80b101e39bc5545091909a216c847caa9211b1ec4552508b806a16e42f550898f6e3072843c61f0c662a023e4c7c90435421623f85d8a10716e401e85ea9fff11e42ec426d82b21bea04ec017013a09b45504f7f92822432136c63f05520e4433d8ddd14ba295c4b9898b18460d741ad88e111c6322c13686b70d921b1c7ff86050c262a7454c8913128e17ec7bf84ad06562a9445e88470f7a2aa27ffc67b1bba295c61188e30d8e1b2447083910552262c1ad826d06ba29744b989db0c7e31744898b6f128e042403282e10b9206d48374fd980ca0b827e1c62920313dfe154905105ba01740844c5d8b6601742e4409d802e0274550493594462522266c6d118b9033e3688ccb195502761eb83e907ce0fac31f83910cf6377452e8a5f14ae29844ed893b12e633246ff898b184628145498f7f013a181430a8fd8813b2a5c549833f0552415448c8b6f123a261c4a18935066a018c81682e10b9e35fc2d9906f153a02740da81d906c22a8c0848dad03122a6438084cd019d3dfe1eb8a9707ce2a4c19f83e907d60aa4723905105ba01740318a731efe18147ec4f7f98463dfc0ec81db21053dfe7bf86c30b5a1be42f48fa512953dfe1e98fff210a18a431d87a112d23dfc58587b711ba2cd42c588851f861c027ffc92f1ffd421660e892f159d420e22d90558d8e415222dc91908b62dba00bc017152142063928ac0a0ff2b0c4238abea0fb23544698831175941ee3d98c8688b7243422d88eea0f327145b750778e521c9c47750758d86338a00bc017154141ce4288b48a0e32d2c4218b48802f005c5555035a06a40b4837c5b10b6623ba836c4570ee141ae39c876ea0d3072c1174c3b92fa29a418588e3011230ea74ac6e100770fe401840179d2a005c01d438d870a0e32833c63b1ff941963148fd4a0c7180c830c6e10061417e25a8030a0bb11942e5505b86ba03ec32e445b8b62116c2e350579f3e00f41ae4f9f861609c47cf809aa0ab31dc37c505393fe3692826c4650eb1412e3128fc0a07f)) (q (ReplayFast.packedGroup 6 0x3a6450e888098530e4433882dd185217224fdc34313f544fe0b980b2a27b1d0489dc743001944e62b0816716dd44de185826f061944d602b82ad05b944ce2ed85dd029e315a894cf6917ed2e5e3958b96a2371d9c3b4854ea1b3069407c50d38d9a32aa774c8610f3124962ff8575195919063158c1a8887224c38f438f8d962cba109c29b086106462d7864c819b011c03f40c38536228204dc2a9002e026c1c88aa9124a030c30280cd088618e4311863511c6443c4708c6314e62a7454c86d30d96210c03180290426259452e8a5712e6262c170819106b503363158a9a81870e4415480c30886238c88788e118c620fc4218847154e2a940668a5d14ae25cc4c5835b06ba0584489802916de251c4b28191180a0b841c7832b00ba04242d7896b20ee430455144438b7e0e441548a6b14d225cc623898d1bba231c876835b06ba19c434186850fde200c3f9820d153e23dc48a8aa321b22a9a10dc6cb1539030e1c882a90dde030c3208a69221e2384631883f1086211c5538aa5019a297452b897313160d6c1ae8161005225940c89133180906460da823d0435033639f8391118e1fbc4018aa30f5a017a061ca9b07220aa44718a6b14d225cc6648c47131a377446390ed06b60d74332812d1012200c04e88f7122a24443228105125a25544b581c103be23cc60282e1088601540c88e4b018603342f78a9c924b2aa41c882a907ce0f5c5498a971836181431c862b0c4618d45398a9b153a2a6403185ad124a2374368912914ba297c4ed89731bfe35242e582e11dd2202c1208ea90996220a492c5ad00c60fa41f583910552434c1709131123a00a48948a5d13b6332488d896b0b9617a40db8465087a125c4925131909a124c6fa512d98e2295a320c3910552311c4c68ddd118e43b4320835d101244ae096809c8f8b263c53587c4924f24fc4f542138b5a0e441548ddd118e43b4342868310061fcc47b89111736251c5b7910f14d629a4664896b131a0d6c1ae82130212030400185ed092e249a320c6cf0d9a0e441548ddd21da190433a867706ba2e6c4c88b6f14e2443a3e2c35b0f8a2382894cddd21da3ba634286831fc134fe52b89a50c9525364c88a6283230414080806881370aa400b834d15562aa40c886b70136181431c862b0c4618d45398a9b153a2a6403185ad0d962a7c347912d1a0e3ea45518aa708ca1c942e588db91fe25b204dc6b705521bbc1a688db152e44a41eb838522662a7c36686cf0d962a748958a9b0b5e026c4b789711316308c4a5899f06b6443c47081c1081e2dbc421828f1dd1026e54e838507ae0aa416e905100c601745399065152625344bf8f9f0616238404d8a71126e2404489828d081d25361eb89a114d61044887894e91b70aa48838c1b154e2a4c42183e711c229ac4bf913518362a4c35b808911b617f454e49318e4a25aa46dc6b70d96024c54f8a730d1e069438c419195520aa446d8a9707ae0e144718a6b12e6064431c862b14e62a6c475c3331a7d064655488db152e0e141eb82a911c629a44c6835d14e22404535897f12e61bbc89982dd082223ac02a8129006e055454e910b1536018c539819120ca2534549893101360c2a475caa911b62a5c1c283d70552238c534898d06ba0d6c538890114d625cc37782dd1c8e10442078055025200dc0da823d0302055414690ff153616b4031896b14e606444758fd5129a2a4c4ab81fb1b4143fe34f85e10e3e1c642b58543116a13942d348db8552441c5538d8314d6332446d86050c7218ac3118a7315362a742d68ff513c225ac5528a930e4a43fc60e48dba20e2a9c6c18a6b12fe25cc50a82a918362a4c1f39131153a311445c87a106560c2c0448c73153e236c54d85af1fea25ac552872521ff1eb455148db91720cac34f88db0bb243fc551513198362a4c8838aa71b0629ac4bf9131226b0c2c899c32b117144c660d8a9301263ed4539512f8b5a2a6a896c68f11a2235473f825d078e05040a3865f0e36159c2d3512b8d3e442c5f9912b01ae1c62895c69f22162fcc38c8047028a01fa46dc8db203d44a6347871911a223540a3912784ba0f1a892ce4b0bba1a74891c4db08921212491c68b0bb51b5649186d4a2433e64470511f8e321c7c2b585a691b71a7c46d50f59442332430890f4a23b1a74242511b804e33242d68ce312d6023488cc73311e5445e46f8d83108e2d5a693c6351ff9341669386a51a09441e7d486a5220d445636f86dd0061444e1a788e0a22323f44a4510f87d2443642788e0989720bc625510b8d3e176a884c7251295441e7d4903d220b0efc740510390862382880c72b13d1275600d89d49fb319443258105020219bc5c5438f85520e3c7ec50ff88ae1c9487ec7f10ea1408639b9020a1f714442d350f980c6172a87bc60d21eb125c3c188a70bd143ce3d888baa1e31a041ca88c8a1230b1484850b58b1618647dc80c70dfe1a0485a446d88da26b448850ef94023a44063890ca1db0e4c875c80b118d43a666489db19c602fc6bf50e78c4e4062872c8071101438e22590e18a7a1212062c3d70189242648489109413240450449b99372133a86fc48f218543760c581370df5436e31085da929f253c0c850d9928e259439c8b930fd6144486681d705c201742e1810912d600943e4c1c10f91435e4b982dca1ab) (ReplayFast.packedGroup 6 0x644471855f02be00dc0948273122624745b7894711e641dc08382b513d149ce6b186a51d02325c7d9c3b511a51946328864b02be04b47d94d6391aa23441db8c96932f2e0c1e288d48aff20346b143f187e210bc0ca802287e30a6c216413187220e841f889971219031e06386f90df615fc0988b9ca4e31cec39e800ca4df0afc936c2c1001949ae4708c6302b209a45b75269a3f60ac44795267803628c4408526580ea01f40905179a2f21972931c60700ca49744ec8d7e939314144e48946a37f0a9c8df5261854e0cb4184525f8b1219e491c525d831619f437d525b829601fa861c28f173940d621c90c2920f018c0c69233072e035481a8907002149660a7814306f9495e2a58484a4ab1b2c46f52538a7a146a928c141023d493e1e18e82a49b200c5fe524b849a08ba924c253053d491e1de814911a949160a28430a48705240d452418286048291fc1eb05f548f62d68df2a4771b4c1f088e6a4731b0c37c5237873623322c3c46708be161a91ac1a70e35352e2f685610bd503462f58d4b01a148ce0ec82ab05bd48c604980d0a45f1ef4916c635116948ae31a8fc0a197432c60252298e7e21b48d7522782e602d2912c6cb1b05222e445871a872f0e5c0ed82e2a4471b8c2fe52218cca381290fc6d11955487613b8432a43716d490d4cd98112336290dc6cb0bd548660c680d08b2331dc2c85217907e1f9a90ac67b23b622ac816521387c22e72908c6cb11c5483e2da86b90bd5483633d8d86a41718d427952098cb6481e2bc87e482b305640ad88e2a40b0a0c1034ec18e421e141bc8ec1143d480e1428206a3ff311c4cf426f84de47fa900c1bb03660b6a8ffc265081d47f66ca85eca3f70acc2d989e8a3f300d45c551f788b22e2a6a5c1811a9547d63328714a3e7182c4f051f18ce223228f7c5af0ce217228f6c58b110909061cb82db0482103a022c05d008947ae33d8ddc98cf2404633490984560e02007c909001d47a62b08782a3cf08ac3f651e5850e101a8f1c6710d961a1c70251e18736103a1edc23106fd025e153832d07b6025c185504f8732413a249c6d1092617a28efc16d0175477622f88f2a3b70e6c031867b05ba25cc52e8e04898f16b43058063229e0b744b78977198a24f426349df80c6182c4ef8d48a3b30d2c45c4c078c2e301a8ebc5af0c1635243658902a3ab1ef445e51d3a192231a8e8c84317c9473e1028798a39b08143cf51cb87de0c2c0b288e2a39300dc08350eb874243aa8e3c3ef238b023c18551c38d7a238c32683d3238303ec1bd51bf8e4639328dec68311892e1e5c382dca1b318e486c51bb84d624628dcc2f908320bea8dbc43b0a052fe61a48bf884db1b1413651b5812e17aa4c9c8f713260e928d9c34901dd3bce13d829e87d70fac779452f8a5a14bc6c3412fa3661044099812f1afd46ce09c81351afd44c63689130a3631ae46d151af84561f9a8d6c3dd061146ae62391a7118946a6430907aa34f30944f4874d0b8d46960be91a382ee0df28d0c62318e9467e393872911d946764238ea8a33725b48ccc9a71d11465e24b8dc29b0b16b430580631b0a27828cac60b1be5464e7a784eea32303e407a816d0355463e2d68d431bb236928c6c607031a35248c5c9d90df546263da84b6a30f381c4ff518588ce117c5c551839296295a8c0c6070b5a27845db902ca2ff06ac0b591770cb945f60c086faa2f71cac70d51798ae21982504ca09082145de0b881aaa2eb1b0c7a04f0784b63c1a8b9c80f073a23328b8c61b0bb537c60ed8df0a2df207c40e8022a2db0d1c8b5c07b05ed45a600f801d1075459e1c182faa2cb17b48b1ce190f0d45863de84f6a2bf126424d8b70a2bb0f0c1e280229803234c46883c3078a30028adc8d311a21dbc0a78ce8a2af0ed41db9156a2b3261445651579d06008c2a588d0a2ab363c34a88d511a20ed41db91538a96008a87cc5ad0c1643e28a8c1150cc1453e2d6860b00c6277c2e5514d889212fa8a5c5a30e3d452641f889ca28f050c1bf514586f6093c1c041b984d606e410c51439b9a0dfc13f8efa9c5b0f741538e2d16f545065098a3aa27322a416d50398d3e234446a825d2072008c2a387150e3e109c87fc171034d40e60a3814b21fd11a629384689e1f44443a84e318a7e008a5c4c7290de70aac4b5458783b22e22261c73f20710a461d0880f118d090e39482ab13d1059e40187230f46211c14888e111be059c8a082430f0639447188a1f144214cc5098c47147a2ff4463887f0272091c4868c771231090e423829111c2450446f87a30e46200c1218a3d147628546238bfd0ea2231446385330272091c261446386760c82121c8470522237c2b0824311c245040b387a30e46200c43f891911f227444db84630ea223f452f88c50a5e1bcc2c644638ac210e4296849d0d861632148c8470f461c8c4018a6b14d229b450a8a21188e37fc5fe87511d3223144638881048e06cc299826502722e6c48a896712aa0a445bd81dc8487211c3d187231006090c46f8a6b14da28546ff8f0f0ea1090e12188470f461c8c4018a3d147628e450a8c4718462ff43a888c5118e2384123846302724504261cb9b2271090e42387a30e46200c43f88810b0e130c3a88a1111fa308c52f88e1118a231c8a091390272090c5cd5141908e1e8c401826f04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4f366fc8cd525dd4f2e31185faa76711949d946f593d229a447442639b8e390209dc4f917c1016e33d8e4114be28b45f28be114ae26946ff8a5d142a29843fc87252576356c3a9887f1102117c0da823d0b06098c7b68b6f12be271483788ef17e2140c082805b213a0e5437a813aa793125c9e3c8511ca14f1636c8030a7874bbc9e0ccd5216d4efe61189a511c6237c32582730abe34ea9dec33f06414eee125829c9e871c947a153b98a2e146425b49bb9ada26ea9dbc7bd0b4618d48ea87150692004c8b084f50892344a9dac465092e4ece3d28e50a76316b43048d3ca75f2abc1578aaca75b14fc28e53ab8c0e1ae437c53a99222254c0ee4d5f865a357a9d3c5ad2307460c46253a5865a2a4a9d1c01d0d694e86578880315d54e7e026811ea73b0cc41ea83349bf71ea423286131bf54e6e3d287a3162d387e5618ab5157e387c559539995c6018c53c53958e464e529cbc5af153d4e563c193938f462aa24fac9f5163e19c459c5391937a133a5c6c5b103b22e329c7c5670a7616a29c6c3cb0cc6196c9c5c1430a921ad29c4c9351b854e1e30a818d231640b290cc063066648629c2c14b07a126e61c081cb040d260e2d686071c9a22b424d8499130a37ba49ec6070b5a1e8c24b84650b1626e46a140d1854e16b404980630c160cbc5dc897d1306309449e89a70b9219940684b87970e2ee299fc4f309ea150c2445317a3b629ca975c28500614b9e05885fc9f4b229c7d24f8b8b5a3e2a098c39b02614af63d292bca57f1e9495f4c298b5e30a28bac40b22e9493616780168a0f1d142834f4586624baa6c2c2a71b09390e3e08f449be30cbc7214d1d8f464932438c7fd1be121be1638d1c8d5f21bc01788708d571aac00f86ae9f57420c7d54fbd8b6a3ef27ecc5af1fb149a6454926882630e8c09852bd8e464af2960c7a925814a863d4933e98530aa461450e98c1643a204dc2cf01354a6e42092e68a0f141c9504e2d865a38b26c2c32f1b09296e2268a5aa5271c9494d51db8666476a7c6c43f1f193d6e2bc8f5a9ae31cac6b851978f4e465a93cc72524f1442e42888e09ebf1d0c7af47c98e8e4a4a30dc61b221511a621d8468847f08fc3e44fe58e763f92834c27d20d14ad62b793168ec31d8495a524b838a492a89fc04d227d4e0e279856909ed4e0671f8aca99f333e40185227809a489a9bfcb2920ea2cda9bec34121a94dee1d688d4a6f30e0c02a82f6a6ef19ec73c5375800e079473b5373873636fe1968dbea6e308143cd536f80aa173a9b6c2c911614dae35e866b0df14da60e1879aa6cf22cc07853658d86360a9b1c5ef26c33034645535f83864a629aec2bb01520ce4192535b800e01fa9acc2bb1cee4b8c0039298a6af002408f53558f6e26d29a9c39123a54d46031832f05b94d3e3638caaa69b0e44463534b87ba49829a4c1cd04094afe39192bea68f07140f5534587662362318c6310bb53bb602a82fc9adb30945098eec92cf0f546b6429392ce0a4a9a1c007038639da776ceed0b8d4d06153830ca67f119433d92baa67b1ca40d98752a677002c25b53399f8e31d403f5337801201fa99acc1b125e02ca999cd9b11cd4cc62d6894aa65f3724470532d8cf62312995c6c30b5a19ec70385e8a6531c8c3c2521586664852993c2bb08c541d63039074a64b1fe43928d5d0ea60e0c0eb82f4a647070c0f55321900e243298fca6b263b3324671531b8cd6335c98cc6bd199d4c5e22784b8a62b20544685313999229ac66853118d86183c5dc8d951ecd4c3e1cd82a705b94c362da86cb1a85296e23c8a5a9d57125c755530b800e047a984c8e302c617aa703ce0713c54c1e1cf93058d0a2322230c68308c2171a981c3411175430e14690c29f3b0c8c7ce8326a6031eb445b52ff8112314a97ec33100c60e6c1538b8725d54bee03182e2a5f3024436985ea899b331461184cca5ef079417d52f588ae1db2979ca6b11bd4bc65358a6913b6311c2e38cef918a115c67752ef8716231a976c08105f5155e2ab856510fd4bae1ee8bb8a5d3146432d52e78f4e1cac93d52e59846238a971c2f9008e39da0c2c1850df54b8622884b8a5bf114425f52dd848a103a96dc11d06fd4b663fc8752a5af03ac04352d593aa163a95dc803257538f63f98e3ca5a7288c5368d6ea00316b480052d18c7618bc04352cf999e4b360c68deca597113424452798f5249e2964c7a71ad14b1e08e8660a58b39ec33d8a3b2587311c6f352c18b16119443f91410ea14afe33d92bd88ca4aee3a892b991fa297c46252b7889a121295ac44d24ad4ace4f492b192fa2ee2957c5b51f324842956cecf04094aae02788b0857323d415c52a983e21e6a953c0f901ee011c05d52a580f6176a951c4f5229a13da950c81d08ee1f942bb8454a53f0fcc94f813f17014a7e19b82f6a53b0e2c563529b8fe21f3a870cb6b21c14a66192920506454a5e0a68d21252b00240405293845a1faa886c2f905ea052c8865291857a4a3e17a928d875e0ec4011528b857e1cf417c82f50ede1dc40a5854b221b0974011426784ce4432944c8c5119220241ca890ca50f0d1c009528587564a0e08a8150a50318f400984f0a4ff0d1463c8aad1a93182c6a4527d935229ba93dc611200149e63f88d44a4ef187c2ec52758a9a053c01149598b76256283bc9cf0c96) (ReplayFast.packedGroup 6 0x2c22b87a109120f2c243801f0a86139c27484db0f6a3cc4a8b551f96c22cdc5af8b55169a1fc43a88ca126c9547672a8b510e562d3a798c6d90dc21f24164866106d23cc4a8dc1c911611d663ac8aa29e631adc164800726da1c8446c8f310102542417d951b158a2d8459b8b5f16aa2ca454787f10b5a018c5ca4f31805e00b47ea84071e623c841a4808501e9546e79383d311c629aca8cca150ea22a8aa8bc7c90d5e15eaa8ac73d26d9544e10581d4aa2332843a8550f9086374aa86c6c31689542e33d8b44aa135424a858a7f0c1e2c7aa85c6070c162a12a84cb2d16361854540550795962b6c56c8ad71cf62b4aa82cb7b118a2bdc33d8afcaa07138ca80c543090553fe15e908ea9fb008c2888f5ca9f70af43f388171e0250069469400a9f305e40b98380a9ef05cc02680baa9eb1a5c72554f38fe253c63928f0ea9df2d6c3388b3c9383125c2d684cf138225b2a76c01f00420f3aa75c01501f10f96165838087c70f8c1f28b6ea9d31cdc2ff85fd0aea4b82a73c5430a921c7a9c4c72b271153961fc8432971b31742e78b8d0b8d538e1e1882d11a553868bc8e530cc1537e34a907d11a2206c6258141029653768bc86611ca6177aa6dcd870b8e16bc59546378b4618daa6cc2b71295535e93788b0a9ab1fcc3e754d380aa03e20c5c8af05f1003e0c5818d001d3f3e03d8620820304047e754d185060812a67c3cb09e153360bb82c307023c141278230a9970b1c0188203282153261c8934d129b25341ae53ff8cce40b230ec61d27fd531e2ee8d1f00fd53162ef80db0bb1530e33285d89853018c56f8c29160d5306259800ca97f0ff41ff8030a97b12cc3cf54bb87e60deaa5cc29b1ec610c2a5bc5a70e3d52d613c88a097bb15e40be8bdca96702bc301403b87f600eaa58c86d10d600c2a57c8a31136095c14e495392a62442a56c519285924164828010983f0e2c19a899f188e307aa55c01309e952a601184810bb1529e00f81450b4e1c5aa52c7410019528e73b94a1810200740f5549f8ad212daa4ec62d287a176aa4dc1e505f1446e17c82f7148e446c5fb5499802a03daa4bc4a90c01504e36d9412a92b0afc00654938b5a3932935c54d24d610c421681490692008c128837d06f23acc0b582cb0d1e0482935c54d04ae008c0a1925906f609d4164829f102a08c28fcc7e90fca074c11751c98ce2193a5fbc3bb17ed454e72592770296454a5cfc65d0cb604545cf426f873609bc16d824103f647240ef51e187ba1dfc39691f89ef70e6c4d08a5d14d647842088b7b1c0a091493581331ef552464bf896b0e5a37baa47ccdf19c218ec3df548d8682004aa44c61f0bf53bfe1da8efea1ff1c7c87f8714997734c465d9488a91718bc635548991a6493c468500b8cce119480593aaa3f30e6c19682a711c229ac5348a7112e625fc623890106120c2c7028b7b04820b7490081370a6e47e2a43c7b5116d38464288e111ac9521646a8cbb11a13fce3cc8ff30f350d4e5358a69145225ac1a987d0a907004c2774229845200c2a40c79f0f321ebc25b547f87560ea4011547d91aa23441db8c4aa8f713f45ce5479876a3a0aa3bc3f3064151d624b8e4ca5bb092496e54738242008c0ba83b528e308841bc546f8af200c2a36c86310ca00c2318c06f0c6151ae1248992a4830dfc1bc8175248151a61bc837b044a519e08a80228f671ecc43384ab0f39519634b86930045518e2da86b91a85188631085dca8c301eca2fc1490bb54b6639292d8a8bb4574469945b84b60beaa2cc7f92579515e2a5854d0bbd51561ee8b04a8a717e47aa54518e321c742a285a69303370c4c0830aa89f053c1e652d584ba096c17e434380ee0d0c79550dd8df2437496a544d8cf639029e8c7b527a1512e5c187e6a8933a9443f544782864e7aa22c5fd2887011c0594f0582fa3c12a20c8af0f363cbca1fc285040950f634e86a1004550ee163800718120cec0238a46a87318346a1543791ce366c9945435908e4ccc74c54338d261982a18c3dd11cd50be1038328a85b1fac3f28281045d50ae05b817ea1cb0a3c87254298fca1fa43a3827f045d509e1a28f2aa84b0aec19d82f6a8471a6434d915d2079265e4cb88d0a843053417b521f94d628043618d6f0cf63bd490f885d0df23a4446488c516de14bc1248b9a9e0f11fc842876d0ee2347c783541f944629b44238d6ea83b1b0c6fb541b892e18448cb8e199c3217ba84dc8af02f6426aa0cc76d0eea505e39e81e8a82b15bc227851aa82714440118691021e1972a08c0af0651503e164800ca81b00ac01784b72817002405a539f82e64e7aa04c145034d501e3f98ac0a80b1eac3cc54038ce22312a00c11506fd4ffe25485faa7fb214456053fb82fa4f128e4c95712a10586327864b02c247229fcc29b08694fde056800ca7eb276c6c353f382f2014a9f8c7ef0afa226a9f7c1ff00614fb633d86c313de181c2d68a6b14d229bc4ed8cc9188e28146c38d7f0bd22314464923908ce04d424d880f25a9461e451889d0afa1fbc8c386f88acf159c2c253eb87ce0abc18853e98b5a182471f53e7813e00329f2c5a70e294f8e6e388c4a7c3231466a8ccea7bf059c56153dda77622729edc70b03464f6678088a0a7af43a437d53d58fde34f29e9cd6d13fd4f4627684f10c76004a9e7c6252569)) (q (ReplayFast.packedGroup 6 0x13942a192b72ba2176c02a8fc718ea22e419595e52a8629ac4748f312a72286c4bc93fd1cbe0b741c88a94a7fb4ff455f53c98ff24f22af2cb5f15ba2b1459b8b5b151e21446f88d9d11d15746ae8879eabc754b4ac886412235578624b8e50abbf0cdc523552dab1a54b4204802f050e09e4ade88a0abbb136c2388c0b2bb3011c006552dab22446cac695d91836175430f86eb0af215aca9688a10536106caedcf2b2aad57663de95d7a1c6196aae5c5fd0bf600c405784af0019564688d958d07a6101420095c72b965644aeac62b2b91574e03a800caba3136cae25591805e564437555cf815e0032ac8c6b708ae1e8430f8c7b15562a8cac880170e4a2bbaae5d11b2b1a1014ae38279050e00bcae595cd2b9357242ed55cd8e0e2282ae5c6eb1c965726ab094e0ab8f00bc729865aab8b112425b55c396be57064288b5aab7f2c4456a8b51169e2cbca0d8a86ab7b13942a185a4ab7707b412f55b98b5a386aadbc613165956d633095b3823a003288dd11b2b630f2c11986612b5f04741b995a5801a1134458511b84665694468911aab5b0aec67d511b87965564acc84570f42102420295ad14a65584018865b0dc21b6419f87bd0f6a56acab182bb223556b61e58660ab572d545af87252a3d56a624b9492ab4f107438f55a587961984ad2802b14a61ed46db925111b1569601583cb0cc2294c32d86b707a6115c3d095a50f6a55f2ab0c0492ac1569601587bd14a5568e45c84210e3d43f65aa8b5f21fa2d82ad0cf27118d567e14182872b3b1e7c3df559b805600bcac585f50dd5294e243848b0012294aaccc4e50a86122aacbc5431141561600f8021079913a626d8449090d08ce119958d006213a4acc95852b2d566639e87692b05565e274823329c20da446c8e530cb61adc16483d308ae54ac3d0956aab2b28543a855919e4e238c5358a69142a311c3a888c72aeb2bfc1cd8abcaad72aac4719569954629ac50a953889d308ccab5958d006209fc1438c8100160f4caba873d0ed211fc3f381d52ad2394c15282bf058a538432d84e901f6050435b88d92b1e3d7c3db86330c3e5644ac9cb1916be2d6c59b8b61151e506c56e559195222aa455387f329922a52a0dc0932835563e2f984b6ab1b05f40ba865cab170c6445c5569800e55a4a7055898c561baaabdcf272af62d52ac3d2e5142155d6aba95858e8e55daabac02b2ad6002c00394e1023e558400f9555090955ae119800b2ad655d439e87692b0600c408d817d0cbe394c288822d09061f9c3d787b910e9560e16482832b03089c0ea5575aad6002c1e984570f420f2c24387c90cb61ed43de95752aff1adcabed51d1546238c5358a150ea23c9cabdcb5f0fe22d82abac8d906d21982ab5d56b0f7655d2abcc8e311c254bc4239530aaef0a1c13f87e6aaeb002c24483cb003e13a2ab9cc7b080155c65088c23222d55be3f993c2aadb0abc549556b8016120c00f853d09d313a4aacc17d02ea197a274c007023e1982119c4e904665564273802d000e45e4ab4d5610bb5559eab19565802e2bcaab1c01715d62bb40b38af0aac304fc08f555989d25584aac555f8f421edcaaf5561805a00bc204955b8e7a556aaafc01715c22b945768aef15d22bc424b941f1ae1557655f8ab715762b0ca0f9546aab70b144585559805a13a40058007090a007c08f9178aaaf005c54a555589ce176a65cc2a9197128768cb8a1d1cf5551e55f8ab71582465c55942338016551c39e876904661424866554b81ea03dc0a28084aa931cac3c2549b95e22c145618b4b071a2a3294dcb270b5a2cd27f4cb250e562c8a119d5470ed21cf4274802f005a002c003845708121014162954b219a0cfc00f8021023e197c35b86e10db215e43f2823303aa07c418f88d1003e1eec00a87b7000e0f4c3d0952329360bd4042929b01ea03bc302818111c629bc50280171fd22b84572954f1bed4a6e00b8ae115ca2bb4577954f253629e2a4dd52707a60e0ca7695492936181402a952311c629ac53489db188e55542e58eeb0b5a2ccaaaacb251c222c8aaa9cbf72aa30cdc17a554f95ca16b4571554d89ce136c2fd554b858a1da439e802f00163c343d78201090607540108232aa9353b420e80f726e9551e274802f005a002c24384e72a8b102460d8404aa17542c59044e985922f3c274800b08ae1ef4242853d0cb61b843d886b70f921ef48bc836911b20f4c3d08aab2a8629ac4715543942a2884a9c953eaa830a74450553f96a22cbc5a78b112a7b125c6b855399c862a9aa96c41f11413cc65a88851169d13a61648bcf05923cc4a95917906d204541ba80072a721b843df84e709d211ec2ed952d0045549e58c952716c154eea8e8f27278e445c5358a1514421d445a88b2f169e465c58853c79e4e2d645ae8b53166a545c9e3553985923cc48bc8369022a0dd400580070cb614242b784850046522427384e90bb654b6a8d952caa6f54bca999535966e1b0c5a65533aa62059ca86d50d165d54c65a386c3166154be59a86c3169554b6017802d04be0a8420f842307e63c84953807eaa571d0c4584f31aa2a3cc2a94c4971665549e59b8b5f169a2d6ca0f9196aa4b45ec59a4fe98f5a2d1c7f486fea2f72d645ae951710a245eaa91cb591c222d727abcf571515548624b8a98aa2f2d6424b8b169e63) (ReplayFast.packedGroup 6 0x290416b80312aee286c006958b2c4d3c5e850962c8447088c01887471e2d58a6b148408abbf0aecaef562d82f205d400682c700a558ae613800cac5355dc50d800d0172589e457865700a5587e1c8838b15615676029800cab371c8c95d554595d6314457f45c1863a08cc2e0817d0ca61b8450d80308b8308cc2a491230b82139c2fd45c18a92122c2e885fa863b08cc2e0868b0ba2587c0be95452c3e05f411985c10d2a17442eb868b0a92448c33283d308ae1e843708c810bfe00c4143831d2b361004ace84710f6a587493783452c4b2fdc17b559da2464adcace431dac3e1b840be82330a92448c2e085d10bfe00c4143868b2b7a51943de80c3256e22c418e8400a96b0a1ca5a561f84661704a3286950ba2175c34585490cca0f4c22b87a12c3e11c43da961d2ae60d145fb8a492c470bf4b10c1e10019587e119960b8a92438cb058484ac3b005c5778aeb15e61fe478c561b805e1022a8cd57b118a546452e561988965822318d57b0c61336e01681751ca6198a2e0c2330a920f2c2748d132596122c00484e70b82336c347866302fa585caa2c6eb005e5512b0bc5ff1162585618e8d2d125e100270bd15d1c2d336e11985490916115cb0a86b70cca0f4c3d087bd0f6a5474b0b8b6121fa336c5ad5617aaf60f4c78c56158466583e1e58d132c170024b04c5c10cc556c638e842111713c66a8e88c514ba295c50a8c230ea23cc447046319426311c46290fc8b83050c0ba811e846708cc2e086311e321d74abb95b108f25634b0a9610ab633c643dd960f0c621704af6960aaaab4a3417d4f19ab625634318960f1e323a542e082332c125552b0ace9500195556871960a9e33583c35b95b10c62170411983d3050e09fcabb8f192aaa22bc08e851121c60dfc27383830bb601cc01183b50f7a2aac4718a69188e231c554961390062a8ab08cbbd0019583e11985c10c6258365de92e9001956c6ad88630ac172f74aaa55e38f7a1ed443a55558fd20dd43304f19850e2dac0064631ab1a1704318875d2aee08cc87095771e3150a60be90e19eb600c278ccf19006118c631882330b82578cac695a72852002401891790af25584aaa90e0a85308cc2e095e32b1a50a4b04c471001950a68718661023e007c00e92b72859438687094290909569e32d865d21c65584aaa463184661704af1958d005e0a1c13f827914362dac8708511001a139c26d84e50c62176cab08075008e01cc32e8c0b00461bac0f6825f2b4e43faaf1c3cb2ab2286c018865b1eb615e49659429804250a250dc287043e50a22e0c23314361704af184792c0f56cca7055e3943617043ae87bb2bda1984ae5c373116156466cd910aa4032ef488d865a9d2b00c42b892c684df480413745c191a21704af18a1b0ed208cc74a847908fe12043db87ad2b221024017800d1ca6169c25c865b2b961bac31595a2ab97392c30f80470bfd56463d683f922521904aaf861f20c2572a6ddcbf7058236ea894c2bb066e44a417a47c5a2162bb415483910f8a4d3274ac5c114361da43ae82331d2a1edc3d687bb2b22580435b95e3081200bc72983d308ae0d149fd838317ee11dc63a800d0c0a0b048dc805500da581436b941b2b26238c5358a6913b6311c2e588c72bdf4a6c2d695eeac0b238c5348c4715422aacb01c8c90cf62c947758b26ac032a44affc09b1529532615494c8abfb180c2fd8629227d4fee17e95610cc13a562e083f92bc6286c3b482330f5a1eec10395fd1d2a57fc9fd955eabff0cfc60493592bae036c7ea55fd8eba5642afdc5ab0af557b629e844b0905571e576884715e155be9cf865e8b83578c50d875d080210140178e530b8223643308141214e047a2e0c2330802286c3ae85c108f2429c00645c1ab8e1adcaf184050506100450d876907a6115c3d087b70f5a1eecaf685c12ade57d6579809b158955beab795f52bf6238caf98a6b0c12179c5108b131ae22c52afdc8e32be629ac2d6917b199228842f49547154a125c04d8ae0abeb57d4afcd5f32bef182454c55f591c629ac6648ce32be72b9404d8ab68b83302419d82bb0112575c17a8055070617045948b3716c22c645ad85ad2be318246fb45c1aade57c44718a6b14d2332462388c9118e1704af987f3162a182459955f3966a545c2f8556f964a2b8c57b956f164d57c64718a6b14d2276c6648c470b96338c463929b2bdf1fcc59955ed8506100436b959b18125752ae3d5e32b8e1012af5cd9b1ae157a657787f315e1506e5928b1b159a2c245918a7f28362c9aaf3cb05258a2bf2af2caf915ea2c048cb8b04abc700b47299558abbb0aa41c2835cabab5594ae4809b15c62bbc5708aed15e24b1457455c995862afc5598abb15824b1455a55af9606442c58055919162197432d80512235286e50d82332b5e5382a96c85111d1446e225800c9437234488d958d0466564450d952d0812571caea958d2a5a102401786eb1c965774204802f0dd61efc30f9557254a176ca218075298217faa96c6412a5a1adc1e984570f4257242ea833f2af6238c5358a150eb2075caab95d785760be2ae4d58d2b915746ae8800caa5b54b419f95d709ce1efaaebc65b0bb6112c00682c72ba3011c94c552d8f6a575a50dd591223656341e984570f4254b4af18409005e0a1c14182792b8e2284ae686b70dae))) (q (q (ReplayFast.packedGroup 6 0x2dfc56a5699ad2e211c56d8f3d15e15a5e5768f3d15ad5a5668984890796007c010866121324e7c7a380070bfe3cec37587e9005e08bab49cb3716522b1462a8a8eacdf196c28b85db2b4e59bcb48c02b10e95a3e5788ddd15855a3608c800cad17200c9a656898cbe1c5c0b5811ead0f2b540b38adaad0b059c5824ca199423d0ab41d34d15755a062d68f0eacd31d44a85436586ca5384b3485daa78b1b6c9e2567f95be0f74563567dabb217fab3dc74704521f9ab3ccaf92cef35bc57e5675804659ce039800c972317fc45880af172159c632d96690cc159be32e8b6300920b5c00653af966e2d6c6a18b189cbf397c9d7566d96662d24b228c8aacd70f9c566566982ee5582b33caf307ce2b727a1d66507ce3d0a8efc0f91492477c07a4f439e862baab32d66515a93d0e7a18aeeaccb2b647b28f3eacc72bac1eb8afeacb32bcc1eb8b06acaf21446fc564595de0f5c58155e38d2a344aa37c299114146ce759843099631a2c68943658cb6569c0168e52846755144648e411ce5088e22b82330a92088c658844b089a51bc66d83650ed211cc23c87b70f5a38e48d9801d2bc600c42038ed50d6a1b64b225653aca223846cd9652aca35944423884316ad594e4708a6d1bfe22145ac8b17166a37045ae565196b221445ae5615aaa63754b1455e384f2595a8d9c015001219941e98bad004604540a681490d22198caaa86b711c629ac53489db188e2a8455596291c0a567c1fa80310dc202ec8d9950928364834b0a559f94de281457b8aa91e33369457a4365844632c4a378cdb089a1124225800b046619941e984570f42578c345869508e20d94abd959f0062596cb288f192a4d594671c91cd116215e4b2c4365844632c422682332bc638e4a3285d728de336c0059651080e0ea41b2963703da56961a282f686cb08ccaf19465044632c42268e3928de336cb2884070536002c00483652b49594613c88b12c6e0d92af1c223196251bc66d844d089608cc2a4845709161ef43da87a12bc619941e996532ca1598636c857aaca355ecb2856539c723b541da84072c9a58dc45855e387a62eb401181152afe198a658c22304661524b27965319621d743b487ad219a50a4a324cb1aca608cc2a4964f044619941e9912309121214345869528ca1ed41129429115e1d1c65886530cae52241bf83832bc5597e1fe8030abc72aac6e4957899631fa414395e30af232c400656538446594c3ae963aacbb379c554565ba0c25222b2cc3730cc5595e1b288b0aca708cc2a4964f0cca115c3d08489090a1a543da9652acab547452e8a5f142a28b43a88b5116a63d245a75653aaf60f4cb28cf19155558de15e9636ac9f1edc3de8484ac9b09fc13c825eac971fcc58243db87fa0b0c1ed56498cc6050c35a546f889a112c3f5957716d60dd4331817d28dd591e3a888fd1426297c51d888116c239045ae5645ab96198ab21c2250fd559062bd8030ac7f2ccc3618b48ac7b101c66dc17d19b558ee5d388b0996b32d45975637859207b2b0cc8af0e8e5672b0bcb37158a2b746f88a8eaaab0af4aaa5429aaee08943f387eb0a2e21d22e0cad90fe62b6a1b2c37106ca097a111c2330a92088c3ae87690b8255dca1490cd0d164384aab5429801650a43e256098ca61f942bc8874a93735bc57250e191623cdc93647c580121464b0445c184461da43ae82330a9219941e984570b8205f4870844908e611e43db87ad2936585c36c86910d1e1c0c018802304fe09e412f87c518f62fdc20056178f5a05f4375961b1c42557aa4dc7b702fa1adc33283d30dc21b5c01896372c2e58643148e2107f2238c5378a0529362c2458f8b271f7229faa4dd49b2c73005c5748da515c158de3d687b70d6a05340a795d51c420bf41a28400ac6b320c6d256338d22008ab18c17d0dc2320401882870f3d58565858b2d16662cc49628b34a1c317040be823304461da43ae90e10d1611fc2eb85d10f5a5854375955f2c360cecaeb561582fa1b8445884b92c2a17faaf4d62d2bd22312b0ccd07080157e659485ad166d170611985c1001258623e2d5f52c5e57e43e2562f95c6026c55a47c5abe6361c4eb89db1846300c52e95532c5a1f1457751b9a3722c92b16cddd2c532b0c6f38ac0ac4f20fc3cf560f8c12361aab9c2fb05ea0ce404051b9a2162c8a894c14d029e0bea2e0c2230ed208cc2a4866521c21a2c23f85d70ba21a548dc87ad22521004b0d85c1097217ecaaf512988fe1da489487ad002e2bbc5798ae915da2bc4570960f1bcd44a68949572ac3700b4b0d560f9d4a39eaac5cae5012629e2aa9d547158552565af8b19166e2d6c8cb8b60a3731edc11150e184461da43ae82330a9243322e0d1b90b82525278bc2bb2aa536ee0ea800c943728cc45845c1858246e2272cb29063b0e2c57b422384660c74272817d0ca6286c111946f16d5088e18e823309ca194c50d817d1e2e519411186950d1617042a484850f7a1bac202800d1e1a15e43f4924b1b76559a78bc5491a264b2c00590e089cb170418e82330a92448cb0584e709ca583c34586970bae1a54a3284710f7a3c5c3da958b005a00ac0bc81752bc60b5c00680530582559aac5c40128ca102414382d71f8e58a2902c6c327c53c5e78b87b52b160a1caf184050446145c519833f240a198c9cf8324ab17) (ReplayFast.packedGroup 6 0x5d1cabd95332a3a11eca8f95e7118a542cb8095712a715d1e01184570f421eec24090092e3f5944b8f88deae8b40ecada573ba076426435b84570f421edc3de87b12b6a0b241bc822700621b845558aa52a8629acb9ccebb154d36ee16b973b2e722ef432d865d173e2f5408d82590a2e00343a38dbaae73088c16b97392b6a088c16b97391c4e5d0e5d288b0ae832e9465f573b85ae088c75c973b2c215cfe1bb87eaae77088c16b8eb92e7656d2b9ec7eb06ee22c2b9dc659174a0deab9cc7c90cb23afa713c8af0cb2389a75cc2c91d713afe1648ebeae6f2a94b9ac851154d5cceb2888dea8cf196c32e853d28cd5cc656c83dd16055cbe08d83809d93360c4218ec8ae5b15d42bc879ea7df0b243a193ef25d95cae11081d4ae530a9c54955e7aca2371a6d8d4951b625a4aa0ecb1516ba50745a450238f761edc3a5839b20462bd4af38af6a8ab515456d572196020f7456b5701ae022c9ab44cb0116b2578e1cd8eeaab0306345444ebf845a0e02274c2d704460af427495810a92175ca32928d1d7e5552ac0c4e905ae0af4ac095e309ce1754459848505f222c40109720abc70b5c27482bd0bb601d4b4484e90bb601d4006845705ae13a49a295810446176caf190e30f920af43d0971703a60de41c18aa3154e5bbc5555717857a22c2adfd5bf16a5578e03a807d2bc55a26a95800cabc70af423d928d004651c400644e989d2344c3dd8d2089d30b5c11195e3258e4d1422b87a12d121224243959909d2007c01087bd0f6a5c5c00687c92e520e0c466d51d2af62a8c3a888fd14be23345555729857a0de40e296fc919b35744669727954219ec5925717a58e4d1415e9695001a1f24a8e86af2cc200c4113837907060e9c1519651154a0a240f887851556287c62395a0addf390c5b68d5cad2b046c36d865ead130b5cac0c2bd2e254bb6ac0803093f70af41d389fb25d959be3e4800cac471f94b4e8874abc70af429e83cb251a1da41bc8dcd2aaa04745b1822122350b5eb8d82d72bc6234216bd71b2d125a5416b95570f6a438c242801f0a923894a9d85d5116654ac523475994d629a450a8c470eb2075c17a959b8706231aa8cd519154155a679f8aa6aa331b0c54e42d7ad2a5a24b8d82d70f7a593c871801f00421524a9d861f0cb6198484c8f470dd6001c6db802f10c6546279cc02f1e7154eeb3885da89b7136ca4d966d1e822144a9842d7ae360b5c3df40d781ae10aaa99d527278e54cca9d5519845e1fa216bd6952e36559ca8c968908f65c6c1a28bf714920b5c2eb962328c90b5eb4484e70bb60b5cb8b5519ad2a5c6cab396952e36115c3d0966f0cca2aacab4951d2a3155a62738c7b1556115c3d096ef2ad2566cb77cf4114d2311c870872115464aecb77559bab3654c2b92c16715d559beb4a84e718f65c6c22b87a105ae594426d949b1e8255a635b954c89b755a455542d7ad1211ec27385db00fa008c03a84db2d2a5c6cb3782d71e6e59f216bc00d1e760b5ab91c20306415a56b44862b12465c6c65896950f7a5c468719670ae1b2a54b50c3e715255a56b0096890c56248c03a971b19625c44b8b5689ad125c6c24387bd2c015a26b8d84870f6a1ef42738489003e13a41e58d132d12196c33096951b6e3d1ab44d71b090e1ed43de84e70912008400f83cb2b32344c11196a12b0a5a24b869721839207aab50c4e718e95a2668983cb0912008400f958505465c340f581c50386001c3f596a12d121abc36c828900615c7e5358aa52a5326f45108aa12a525c766b88a99092e2a72b8dc7b70eba535cb005719aa4e5944a4d8a69188e5bc2b8bd67129c2394c0169560ae2b026c5484dcfad3a48246e757138eba22c2b88cf3700195c3e31c8c74ae1b3894b3882faab372aa4acd8aa2ae170aec19d95d71162072452357099e6e574a722c5ad0c0e3912adbc67b155540268048b0b2b6e2c6ab83d69f16455c16b548b36ae0719ec550570196c219ec5a5569fad3e2d6ab7fc34106455bf617d82f5068e0202712c661213238929e0d3c118a15bee2468d708bcf16b42f385c6adf3314466a8df8adef211c6fc56f59192587c5578e0515bd5abeb0f96af155d5bcea4a96f19192231473987f32ddf2bc46288b04addb1b5c32d56eba16e40fc46f56e99bf22ac2b2bcb4715d2595c57e56e7857639a49ac56e5913210cab71cae107ae2bd2b70cb5f16662d249068b24adbf238cb6ed64510a25b22b6dc5fd2db315d425c56d7a69a2afab6ac7f3110159e67a5967915dd5b4e5778d6515d95b46578809b15855b3e577809b15815b36026800ca80f501c56156cb95e62ba433d8ae2ad932bb41eb8b00ad8f0f7456f56c59ade2ba2b61d69911bd59e66c18af0a93759e46fc949b15d15b0609e8e24a413145c90456bf852a097a6ddc2291b75481e28b9206ad7b1b0c572503fa07e2c12b5dc1411c495ae628b86d90cb536ee3f392eb1b7554a65ab8b15202e54a426756b7968e330458756b59662278454456b3966627845454245910a091443f56b1963e2cb455d8c5515095abe1cd8ade9237050448d56ad9596350c56b56ab96462c6c58f9439161149160a59244ad532cb433d8b1aad4f5a7401856a3ad462b327afc0311ebe0032b52c1f7012a457ab51c3d515ed5a8636d9688ad3f19ec5a3569d8fca0a043f5569b95d6)) (q (ReplayFast.packedGroup 6 0x4944459801d2bb54ce636d8030a0475c5cae44e01abca2c0a237d53308de01fc2258661022a42cc35b844d2412088cbbe93391c021adc22684570f425dd2700c44d00161e8423987ad2e2638e43578209057a0ddc1449747051629a47008c4715562a84ae490232c055df635b844b213200c42bc86e12cd25dee2268449001611e42388e39239a1efaa99c46f00fe112c33090992166113490482232a665dec01786eb089a11240048e3911620db4bbe577f95a619ec566575196be2c645948b552ea22d32bbec92f1d6602cc21788b30bfd5dee35b80310af21b84b34c44d1c7254a622684490016473422b87a12e6629ac5348a6f142a311c5028aab2a5255eca8e9669118954a63d08aa108ae11cc804952916b23fac591969f1b4954ce237807f0896198408a90992166113490484490016115c3d0847908e24ce471c80310af21b848e69532aeef0af41d3834513f511be03f844b21321b64018844d2412088c36b8661022a42cc2379776aef3285451087512a7d5dde22590990db200c436b8661022a1adc22684570f425dbc35b97759c7222c415e9773ae8e5dc6abd8a6b14d22854623956916aa2d4c5a88abd2bc62bfaabfcaa52afe2a8c555816728a95dbe226800b0f4211cc3d684771c721abc10480232e8e594410e8a6b14da0a245108dff05165254554888127931fcc5535339889a112423c847108ea008c87ec21d0f7e22c41b6963704be3c2e13d82770f3d11be99c846e93f70de413a842c88df5afc005800908de0af41d389fb06f209340f5446f889a5afcabd86b700161e840f6846f0f6a22c4152836d1e1622cc384842e9e17122c22b94e7034a43f455387251e7e3c3c5088f0b253543f65a88b21165e2d4c55e8a872ad6360c5d88c5488df5afc22b87a10f7e43f4237838327915afe3b484772cab51fc9e4d6bf00454ce6004862b2672176a859c8d121654bce371965aa16701fc22593c90f7a1edc00490b3044601fc004844b089a482497993c92caa1ec43de87b70d6e115c3d0976f0c3e5db2bb7c07f0896113490493c90f6e0d92bb6d3332a8629acb6f50b38916007c859576b95de5bbc5755655acaa22cc330976992363d1a9e4c8d12791595645c9513868a555a9e4d2f30f621ef43db86b700fe1134225822308ae198490495132caa38e4458836d155622cc3d093c90c523acc2179768acab1edca89807f0896113490492f30f621adc22b96551c725da654d87a115462aaca9c8aa1142223f433d8c2314be3904a385655a5e61ec43de87b700fe112c22692092a264264224800908ae1e84b2a93350bfd595635b8aab27934024aa18a5d14d6237c79893c92a72286447f96e110a251345a3551380fe112c84c8661022a113490492f308ae11d471c80232ed2187c375951305365952bb4c07f0896198408a84750046113471c909924121edc224800908ae176cbb493392ca95da6b2d88b1052e0874bb3c36d2c6e097ab2ac7b10f7a1edc35b87a12e2e57065518aab2a8629ac46f94712caa5702979c8d100fe112c22686db0db200c4b4e92f32ecd4cce5af8b1916b62cdcb2c885126663702bb3c44b0db61ef43db976714a7294c33057678f6e5d963158364aec75d5c58597618c2e2a02babc6090c1629f29e4d3c9164955ae5888b210c2e2a1aa33c5ad15394cc65888b21165e56a45a752f380fe1b6c36c80310896198408a946704461134b4e87b10f6e547436b87bd0d6e002c22b87a12ad61c2c38497570916008497981a726620af463d834706f2291c1c1805515462a6c54e97610c122c54b778b18aec316b42e589d7184633144a588e319c60c1cb56533187a24cc41bc52f385324bca998d51d054a2aac551953915362a749988a10aeaf115c23a8023052e4bce450883f1556550c979556b889619843d886d70db61ef43db86b7089a115c3d088b11c720db455597572a8655ac53597212ebf237c4289470aebb2d7c5818b4915162b0473996451e3d5d6e0eb8f16aeb3308cb6f57578db25d56218829900615b7eb6f88deab73125c30495b8aea71fc4ba8c72510864b02ba7d28d06f15d36b5f974bac6e0de2ba4c3a92d7d5d1e47194711b065152b5fc21d2d7d5a9e57f8ccf15a94f265948b1b16124f245915655a7fa21445ad839b16015706b7795c0ab2f16b46a1546784ea519aa89c56b0af22282a38cb03199e2b62a33c21d0502565c0115209a1324824b534dbb801a0ea475c407f85ae115c3d08dbb28e20e0c03f865b0cba4804a338bd509f214f4729836f2a560ed412c964f005e544cabd8aab2caa5682a89c75d2a2501fe468807eae8b2b0c56d9455160a0cb42074e019692405c5ae96511c02237ab9dcb2f16a654fca0f8b44ab132d5c58a8b3316922d74b28941f198155c612c81ee80ff0b5ca388dbb207619841b683832e8a54ac35b84570f4201fcb8990fdaa3a594446f8a6b14d2285462395a121f913a656c8b331b0a2a2a03fcdbb05ae13a4a3883832076198408a9099258e1adc22b87a10f6e1ef43d8964f090e00841e8807f0dc22aacaa18a5d14d6231c46f8f312a3f1fe455355139c72544a03fcfc700fe176c7259588a8e336ec16b822311b2547c9009467059251c2a8fd03b0cc2045484c86b708ae1e84b9d974505923b3c1bc8221044e074c01180310aea15e437086d90f3e) (q (ReplayFast.packedGroup 6 0xb401595bd10ee030c26d8c532c3a5b74a8755659c725594ac0959faaaa0af4126974eab032a8c54e8aab2a86570452e86c31c822d22ab2c29b28fe10c421683491d65557e3db87bd21c61d64331807f0a92448ca448015256e593c345869528ca175c34b85d10cca088c3d08b6b17265a74b21883f10c622441278031273e05ac21880f12abe2d3459b86c32b01557ea4d8a6b14d2288454e8a99154a311caa295478e463302a87d5652dea3354a4d54b9a8ca52e445787472b664512a5cd6430cae52e2979c7f915fd0d963318365228a0b2c88d5023853651fc12f4d8b8f5a1ed42454ca18f6e1ef424548cd849e1faa3acc07f0caa194c35b85490446115c3d08d8b0eb21b5c37086e325e6408c3dd87b5259600c4b1188cd1942340c458955705762aa4a8e8aa32e8e29ac50a8751266b1fc45534ca18d6a00740a6814f1942559c19d8f2a919b23345e88bac919b19943d086b50292053c92c88cd04ea10c2811d2f30eb21b8c37086d71b1601fc32a86530d6e1524332822309161d743b487ad0062588c8118bad1a062f4499a8e212e6629bc502950f2da14cd6554974714de281454c8aa11b4a2a6a811c7ad0d6a05340a790232a8e388417e83452abd408e0a781490cca496413a84312e6629a46238aab1542408c702959ea5e701fc32a822328ca4bcc23895d4a5e701fc34a85d10eb21b8c6c586530d6e152422b87a12bb6448c24292b725e617fc00488b12d3a4cd2b1cd47f06f94cd645c9335062a02cc1a397729c33370424b8e18ac0b2c545a48b57231e2c92801cae115d22b8c8c78aec919b2a8cabd951d0ea223f452f837b057a23345559629073639045814f75aad22a8a3accd8b00fe19542a486650446115c3d08759175a1a3c34a96691e72002c2268f7509161ed4b049003046e340c1508e45aaae457412f81d7154254745518a9b1c8a2a72801c6b7228a0a945528a9b153a16b4801550fac7258ba7bac07f0eb21a546c587ad0d6e1eec3d0868f175a59a42268f392c12402422b971e8eb3362c03f86b70a92088c7ba96051e72543c24492cb09161ad400587b5003a3cecb04823124b21d62a87d6051e7201fc2a48f752246362c3d085d728ca59a4005844d08e2596cb699533239a5decb85950eada7581403f94652cd211c42268f751b161adc332822316d62e4c903883f044a093c12586eb02e210c4b67d49b14d229bc6238a052afe5b3c58c8b371b462d82b67caa3118a4e8440193c11609596eb02807f28ca59a42388f751b161adc33287a11e76596ca8e95272b12594413196bfae762d3ab34c07f0caa088caea565b80fe194c5b587e9044a0b5ab02cf751b1601fc32986b70a92199422b87a119621a2c22693c509165a743da951d2e6618c45344f759b1601fc32986b70a92088c3ae87ad0f763dd479d8f390fca576c24196690eb1576e03f8655044611e4a3295d585ae52e61b28ba522893dd63dd87ad0eba362c03f86530d6e152433282230d161c0c34886d90db61c1424180232c4600c400586af2e6629ac5348a21188e3dd4b798295183610c4104824f05113dd6b5f976e9b1701fc32a86530a92088c22b87a10f6e1ef43d8964f22464adc24580150012002c2e886970bae519434a868b29721b8cb2d8f7511625a74aea95db2e1631d405991771b15576e16683151171575610e8aab06fa0e0c55195abadde2a9aa5cc07f0f6e15243de848b0d161a54a3286970ba2593c00592b70f62195435b822308ae1e8479c95ab297208dcaea8c752ed95756bb681ed002e0a6c12f956507065daaa5cc6b71c72451415e95c128fe3f1ca5c55ab80fe1edc2a487bd09161a2c34a94650bae174400a92b72c9e1ec435b866504461e845b58b93240e20fc4488225049e1bac0bd817101e210c4ac0d49b14d629bc6648a21140a2a7454c957f0c1a43dc37d9581160155fe5a68ae927822bf2a94c28104fa1e7a5e8c3b517a10d961648221070101fe03f80090896113423783650cb54fee3d087bf2a1e314c8e650b395d24b145714f47a0122bcc58c8b5b166e2d3456e8b29092e1b0c157949294a718ac38c446f91b2198484c88b106da49421b2c46f21661adc03f844b089a482411184570f4254a4017802b06ca3d1c37593fb14a6139c3da8ca118f6559aabec081148d3286abe8aab19425ccaab9d57b2ea22d829fdc44b0ed211cc3d684772a8e4fecaaf833b2dcd557e555967914da37fc5508a951e9a5814739838b160a2c0473d8af4a7f70d145fb93faaa8f1eb4aea4f4786ca54a4225800908ae3d1cacc8a530f6a1adc3d086612ce2557cabf97332e165dc2529c02b14a5548ea8e97789e8f54a4226844b001600242398477005e169c36b87a10f5a55cc35b973314d6288435786611e8e007411a82a3051207c410495232da6388404d9546aae7557c3305563868a0bd2aafcf472ed204f4459871e86cb112c004847906ca11e4bb255298d6e4f14a9995db2bca1d663d084572abe56ac00580092a521d643da8207264e558a3acc4572b5655ec24590092a1e007c01082bb067607acab987590706231c52e8a1513b65b846c18f3f16a5579637086e30061557e00587ad040e11cca9493272abd576e9e2844b001211e41b2550faaf6005caf996cf2da22b84a878ae8aa6715e443943658cc24264b3883651e8e) (ReplayFast.packedGroup 6 0x5ede15e928d28d15ed62aa8782af671bec37c8159123227442c784670a621d42bd8d15d11b13f866558fe111c55ebe8788fe0af5b27442c757ab84ea1fa2bd4c81700fe5e8abd3c80f073a231a873c6b715fa2b2453d86c321ce2be2517c745145d5e9629b8750ac97008c0d1964aaf47205c288810b8d1a153a022c94111da042c022530587464c129a3c24d268d484e9839212a36f119c4068750a02715748db424791be29a45148c4714d6285413192d91c8635745f08533048e04e42ad9013236d5e865098c4726495e7e0b5813d827a069ab30ca29188e3904b308be086a729a41a99648af3b02bc252800caf372d646b28b5caf3300ec191579795da214457756e980ea177a7fcd6e903ce2eb47fc56e984b2206c39c81e522ba1444a1655dd96ba2d2480b887e9abf5ba45574bc7855e57746af815d007a2f1abcacaf116fe2b6abc9c6db0cb95e465168a6caf1f5b7c6fc96572f1b1b0c57c578b8d0a1a0c48657898e721464b7092e92f0f198c0a1916e869f311c514834f1dd55e16050800caba30aec3b982f90e761cf4ae857838ece207488657818ece20748b78bf72efb01dc17e45618e5a1e0a2abc5570ac228f45108d7089bf180c26f85fcad9f01f4b675217931e29ac1ad88e1041a485abbdc39105520d6a3e9c21112190d3e1c98395069e1f4c7f057798576388439d873d0ebe57440c55775938a293211bc765046d5dce1c88d2eaedf51fca5d576d91c6237ca2a88472e4139ee6ff8e7aaed71cac4208de727c6460c52e8a5f14ae16c42d98a211bfe308c6b2855711c20fbc5e354bb858652eabb4d4650cb95d96b958b18aea314749635745822a0f42b9dc45500195cae584867b161d5c7e1538a90ae3700c4b79c3730a26198ab1fcc2325ca54c4885963e97a70b241c0828917a54b6e16592daadcf4d140f38bacadc3146422a87e50aee588ab6ec7c9045a075428b87e7050a21d2b69ccd711c15b3ea3285dea1fb0af408e90fd17795afe2528454acd3197432d81150a1a008ab30c66509f2196ab2dc11d177a45141bd866328ca58740a7853f0d69592eb0e84ea96eb2dd40065649988e3baab23c3a91d9e5caa275c71b09d61c62273ca0709ce07a2b19d2590d6946be43291aeac3b1a34b1956158a2e218c3f255db87422322aeac6932aa956f68a29464aa9b214470d53fb8a2600c29d1c021274543f6331853f251a3dd66e6837f04fe08c2722cf7b16bd36c612c83d08eb3198c08e8221043a003425783ca89cf09641be4223868a291a03fc2370f6a01fc2a48d8b0d2e1eb487187590cc6139c9cf84850012047c0b5802b005a4adc005912329121a2c34a94650f6219941118db116d62e4c41f824f049610c4b67952f2a6a526c5348c47118a200caa24db18f621ed43d6887327f5139e11b807f0a92362c3d687b5256e22c487187590cc61214005869528ca448c3d8866508ae1e84b9e8e3921fa58dc1b683772af6473412f883f051612244628b5f16aa1c94b23448994ba28547ba43cb8062046c33142d7aa1a5a9a11bc4e71a061d6416b807f0a9236c424584892a9a32841e586630d1e1a6c5d6800b00124b2c33284570f4256f408f802d0056588c15082371c8956f603f84e72b033ecc5d646318666453a273c63105ae01fc2a48db10916122400484e72b320f2c3ac938d0cc61a4408f816b0e3918c616b807f0a9236c4650959925960f2c89187590cca088c22b87a1271a198c348811b0046590c357857b00620874357957b2a3a18c4b288aa5143e28ec3c281f105120a2cb23888116a536c603f95810d1e0b5c6d8971b08e61d64224869b0896198c9cf86030a9232846818009023e00ac150800b005a2eb43b4875d0446115cb11823704be0e0c8ae955d2e26385c7ce82a506560d04ade55c18d862c6aadec0172c5e2b948a78a78ab0301fc2a4875905ae36c4b8d844b089211cc650958100121d7433282230cc6050c08f80230d6a00b40b596232b7a5144459842f04aa10caadecaab2de2594452e8a571442308c7008df9152956069e5964884271a443878213004554de58f858b161136c63db87690eba0b5c3ac807f0a92088c22b87bb219a57b400484491c72198c0a1811b0046590caaf8db1076a41f26d8c143001202143578023002a19943d086b5279653dca9b947f2caa00c42bd857d0e1a1c44078843115520a2c6d895812ca22212ac0ca3b2acb311c6f38aa6aabf4a3415e96fcaa6f1abc005820900121994042955f0af600c410e828905162aacb0a950f14ba298c51089011c024e941cd9745081e5944a9b8ea8aabf0054332857d0e1a1c440788aa92abe36c65948db12eae2cdaaafd50f14ba297c52b8a211bfe308c700965111c221fca9bc3dd0fe62b62a87c8c9118a58a4a5c839b2c9552e65608e0516054f1eaa48789092e2c5226dc59b2cc10b5e3ac807f0a92543c89194890d16136c34a86970cca115c3d094b905ae0024225844d08e2198c08f802d2c465474a9393c725765afaa5cc75900fe1524a87912329121a2c26d86950cca088c22b87a1297254743188a692a6e5ccaa5cd465297208945c9550f80fe51943ac822308f20b5c1b2811d001a0b24b8944db8eb201fc2a487b722465224b2780090f7a4adc871868b0d2a51942eb86970cca088c22b87a10cc6557cab2939f023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18242328f4301120c8ca9c82a522213d0e8b285ed03e2278c19082a513d13c5ea8e98032e6a2a64b338cc1143e288c5098f432b4e16b42328f171291569eb358ae282771ef4c508a9d0f421ef43db98a12b4e6264b0d833f31225474b1287a10f7a1edcc5095a7313204ec41f83d3314504de09b85cab1471ef43db87a131362a62c4cd899153962863118c73313f17ec95a9446b1330f4c2f1803b30065a02ad3c7b70f7a1a2c619985902ea569ac01d51d2e6a626454c4f1795aa0abc575413b8f6e1ef43d0961b0b36190478b980316162cdc5998b1b165e1fe4232952314562cc459987f92eb64ecc246813b0af5600e3118c730bf615bca23575b90a22cca78bd8910f6e586c320833f2a3a1ef43d08f172c4b2bb45a78b5716462c4c5ad87f90b5a18242328f0f172a0a9415480552c4a2afa78bd8910f6e586c320951d0f7a1e8478b8af316be2ca458c8b552b8637042d68a1f1f5e284c562975b17fd3c5ec48961b0c820f4c3db87bd0f42600c78b989b162a2384c4ed66114d1626ea8e989999824d7e5118a6d11c13c5e2f1833f2a3a2c445908b5115d654fc24b85ad0c12287c51291011f5e269c1528abd0bda3c5c044935f1811600eb0d86410b361edca8e87bd0f42624c2d68f31312a182423298970cca1c6c0d1842300462284c0187ef2a723c3c5ca88fd14be4ff416988c6b12f5164553589590a22c52c49c8511649624634685090cb5623e510988ead0354745768b572d022d6ac47ccc115311a26417869911a104de09b8688ad032d3c5918b3116262b5c3fc8465055e5a02a23c65b288e198ac46c97f177160b6032982ca74f19ec9d3494d855e0e2c97783d51299622e41881e30ee548665748ae3155e2b7c90c8a78b11315cc28e588796662ee4545588596920634545588396962c9c5828ac324322a32c40cb2f166a4a4c5988841166961fe571954f0b91047e01680090a26047c3314e6184b23982c3ec3d5177161ee5698acd155a40b453b57a58a665e92c3ccabd0e462afac3bc5770ae65cea6bad61d2826196a026c04d1aea198c29f865cb0eb4ba49d19786b0e709345c957878a324ba4bc394acb0e3379c5ab586fae025d94b829707232e5c9ab05c7392c153d263958f48b0db1a5ca32916f208e09343f3586b8a2e282ac34c51714a1619e0b7817901ed4e86aa288c511924e84401838b160961965ac8b4f2e0e618e40188c4b0ab4a6cc2a8adab0c3153432d585f96522cdc6a48ac488b7085c22d585daf820032b0ac7392c2955860b59560b0b714fc33158598cba177c0ba9560ac171f9c9258772ab4f582cad358579e025852a6cc7230cf6232452e8a15236e295c4c589db0c2611945ff92bf0b8e173c40788ab0b620d741ad8129036a53626b3c38b188e2634977835b0fde359ac2ac2af13d16146c288b10ab7b1954ade5853a74643f2b93d72716bd61465a78b212b2e2cbac27caed15ca2b84aa78d42b09b2c8c58d95471611612e157835cb09308ccb65950b2e4e1fe49778af7289a2bf2c23cf6f00196116b0f88c6b0870894c1e52098e8a1464904584196aa2ffc594583f916238de08e8e3725b560f63f388af07015b3e00e96ceafab2c64bb297d4b0771becc195839966e5c1457c8c5115c960de5968b3715ca0cd457c583581460032c19cafd18a22ba2994ca231bfe212c9948265110160c60ab8ce2b05f2e4c006582d80ba161ac15c69511aa23441d9915d0a961504c14d6710bbd3e267c4849c9347268c885582797061a6cc12cbab11a9242e48589aeb047423c2ed5821a11e5382c0fc22525b5607628c800cad7b01e44914f09822a3c24a005657ad7a595ac0dc05528b94d7615d901926ba39a437086e31901508ea118996b0334b54a3249f782ce2d2a344c01b13ee1a22c0bc22d03a95bde5b08b072dee2bcac0ac145028e0bda75aceb524dd604e53c8a7b18a22a3ac08c68d0b3a1c52c07cb2702ce2ca2c06cb3502ce2cda2c2c8a10b0a1fa2a6cc90d205e5364476580b902e5f3a223c499088d6026164837eafa3224cbe88c96b00f09fc1bd58058552252a781c3a928fe587478158018a1260042a753db853221949ed5803866e0aec010865b0ae6228412d910cb00322242bd57ff843a0de2bfec6951a624c544688c971c9e0504a6e57fb8e120694a4157f98b5a2b32bfbc82d077e235abfad47f07ea10c2bf9c00701015fc66c897ef859622c2bf6c95d03715fae5898ebb16295fa657282a9156d5f9e57482a9157557ae58586c3161d091e58a885111be091caf557af9426311c2bf97aeafcb2abc85b8ab0afc70b0c1f997dfa8fe51a2bd7d7df2f5d5ea62d097a8aeeb5dd428157e18cfe203446257df901e0e4c46357dd988e4cb2bedc7472c2a5f6c0184eed83ae3bb2a56c00b0e8a52b2bedc8652cf55f663a2851914155f5e5768c5116015f565708c5115e95f4eb0e8b9eafa3051c38d57cf8a221f22b2dc3d307014fce165965b27e600c2be6c7450a3258548d783caaf9704543315401857a500401157a38b425e8a2aad25d0df22e6c2aa97bb93a65eeabe4d1452ed15f1e08e82cb2cb631341c086e32f8b08ac0184f6f8e8e0b247b757c38f923ae4288947eaf830b2cb2d57bf94ba3dec909c3df24255ef642d849b0f055eee5b7858f030e1bf2bdcd465173d5afe3a285192d7d) (ReplayFast.packedGroup 6 0x2aa455390b30fe65944bbc92c515415de656695371d155b16af0833b2ef1444e55598c92bc21eec09d8a99152a594455493c9153a444c553517ba01245ecb2895890e561fccc6596c51542444c9628b1aa2271cac8cb8a1f1446311c5148a6d1dd6444c3e8434fa01259448bd95890fe62e5c044834f31953aae66a932c869f1cacb28834f2d892e5e6048c5303e20f4cac88b96869f1fccb289009069e379ca248a5d0b1633245108eab16590d3e395965120125c14c378e19143e288c368834f14da442aac4d5891666229ca0e517ba0122cd494d952f22f55e2639c9788a6eb0afc9ba58c9abc204ecc6458cd8172014ac65d5eb2e564f8ac64c739046e5e26bc490e0b18f1ce43b996e103ca58aac62d00915e22cd494d8b1715b62d2c1f38cccb17b1ce4710589186766242c53d5d9148d627e0b3980f162e4afc5a5572584a6095417d55e1ae4a2aaa09bc5ad08ca1824aa395e1143e201c4028136b06318d463d5725ae4a2a8a181ccc9144252442f683030f1146ee4238aeb15fe598c1c593cd1bf25be4743880b101229ac534868514422634486878923760d6abb0caf1166a4a6c58b9517151a2b6c744985513c53d0e62980891e855126a2488c4ae4b04ec8fac16715513b7eb928af09cdf2d4c5a88b452a162cbc529cedf26c918c631898a5079a39ba318c40b314a0f345a98b21168a542ca868b2f15aa211c30385ad1e7a4f8c6978a6b14de202c1ca8cc9140a2784c1843cdb01a603c0b38b4b2a5e629c56d413b954a2aac09d87bd079a294c89786310f6e1ef454a8015002e62948ef8a9d15323d3424b8a93152e29cc55082af1e524c428efc07b068e18cc8ef46318f7a0f348978631153144be30f989e8c632a5409d83cd14a61edc00b98a51f8e2a7424b8a9314e62a8430886c319d630347b343cd8f6e2a8c3de813b079a6284bb0912f152a1ef454c8a9b0e461e842328a9d0b5a18243188e5f317a25ac4e0863914ba15f48fa96f48c631194b0f98c314e62a4454b82a90c61630e31c8fd4a25f2a543db813b079a1ef4c5098a515322a743918497225e62fc5498a73055e466ac60c9a712d962fe31c8ce0aec35d8454a58b5868a2fdc77657618f7a6284bd487b70f425d8454c98b51cbe5b9454e98bd8e4662e454d84650b5a29cc4a589d718aa2a42b72c7bd002a0d240d2863901ee1c7495381792dc962d6c5a8a9d0e4662e454d84650b5a29cc54882a911b63152c5dca1117fd62d619f87bd002a069431c80f701f21c64050869101095d8600a834517ee6294c5b8a99316a62e4bb08b1ab17318243088a7eb16f069431c80f7254e05e421758b5b1521c8c54d8eed88ca3274152894b1422275c5ff8eed0b95327623282f705ea01540eb8c9cb167070c0064e6faa16308657f950d27810f3673787bd079a62ac6108016b1632bd4b9595eb278162bec56838b07ae3334a6c8b1a999b125c66658ad95ee2be433d968098431ef473783cd315604ec6108d88b1572b945718ae115d25b2cb404d898f7a21e46c48b0f16122c2caf58acb314f4fb479e4d899542362453498a69b131ef480487231b1262a68978a9cb14f2a4c6758a9c9b1330944f482af159a5dfc6c44c218f6e62921e6c7b702761ef4c54989f1166555c79b98a5314e4ad4331865b02864e8c78083cd03d63084a16589fb13e17f2c52c33b314962a63db813b0f7a555c1a28f37314a629c95a86630cb6050c9d18f0103d652b4a16800d0092062ac53cf37271a180cafe8a2f288e1974aec851127461ad40a78f2ab14b3cdc15d970b314722c494c87452bb15ebeb3688512935394652e8a211ae22a9a09dcaa515562a9c31f87a10f7a04ec3db97af15463944c5195eb048d628e3d087b72f5e2a8c72888512cc2287caa38a9cad8b2b946608a2314da5b12728d489091a2a9c3fc88511ae2394450f8457188e49dcc4cc665118962467e19358af5f5ebc5555803a0022cdabd7c7b715461ef454c87a102762a6c55384650ff2390c47e8a5f265a2a82a9ed53d2cd62c54588972b312a57ac131566ba0125474b358b2f1e625434800566b88ca59ac5998b492e4e5a0636189eeacd71fe442895232bc22974b8288c4aa7b547458f8b1b15c62c2459098930d8635bc7148a692f5e626a09dc13b0d1618ac38a85d9112601fa09dc13b0f6e1ef43d0953d15da2d3c5ab8b2316262d6c580846507165bbaa9ec7b702761ef43d0863f31421bbca8e96812a7a2cdc5af8b1916aa16b430484972b86119472887830ff61ff450f8137984a04dc6c3553daa7a2c5457a8ae12cd62c42a9ed6812a3a54f45978f312a7e598c2d68497143e3a1c4f4553dad0254f4553573594ba231aa9ec7f92a7a2be4572975b279954f62328e431422300ca9e568196522bdc5718b251642624cb12566bb12a58963fc93ccaac33c5c54e553988ca54e2888ca3515253f4e00480b284472bac7d78abc82771edc3de87a1314204ec5298a9d2a3a3f4c5768b4f16ae2c8c5898b5b2d0211943fc85ad0c120cfc7878b95054a0aa402a832306422afc699822294a71a2c619862b14a655842ed4fd3aa3a3c5c19f8fd315e62d7c5948b192b8637042d68609092e287c7a18faf0112314c5624fd395320cfca8e84972222330450f8a25134e2a6c2d6860913d23f4c2f65111892e5474c498f310b5a)) (q (ReplayFast.packedGroup 6 0x2bcc5948b55166e54d458396590e46181c2d690b714d629a453789db199225ac4c68a051f0a4dfc2f482af056a0adc92e80890932126c56e8c53181223d44798283128e244420280c1070e054c1af820f12395366a6c98ad8cf62a6a81bc65d01f640daa6cd8f70aca21e409d88bb29b262b4c55c65d31fe5c2aa6cc63b29b262aa81bc67b2efe2bdcb5182af19a20e2c81b53f18b5a1c8c4a488fd08ca1e94aa389c10ea220fc9f858ff809204fc04058fb917618145e2c2a511562f1417b58adb15a6404a84990b315963e615491dab15f2adc562990515613086c588c210f4a62bac56d90715c560ce6499214980f2bd453d8063180d55fe59b9535160e463454754d9b20e53645aa966331f15366c8394d9166e54d44f78b18a9b362c4c7c83d7315915963328879027663dc45b832b31f622d4314856519ff2bb45ad8b4716025b2454497d723fe0cd22b2c66510f222dcc7d8e65116a18a42f1863f152a63fc1958cff169a2bf4569957f150a60ccb7c82af0aca297442e897f238e1b5267fd8ff15362aac5518f4d19fe2a5c1c594d9153163fe19d9556b1f7640cc8898ff320663ec55059119f5a0cecc86c01731b62b945718ae915be29e4361918cb1ff2b945718af315d62b1cc7f8ae8b217642c56e8b372a6a2a3c583923d855e48f2c85cc211e9a642cc8693c118a21b0c5318a811202643e1988334b21b2be49f68ceab2172b3c56493ed22e964263918465288d63e6c588c21315a1e94c7c590796522c6c57b99058d864f02c80d90115c9640e5768b5b2a624f04580590195e62bac56398ff95be63f69f68cd0b1f72a6c5558f4d153a322c9f68aa2b15762ac57558f987165362b40cacb159e5a0456a58f7aa2663d2c79c54d31e563d609d88b6b1e7151445258f19da203ba9d7cd011545118ea9a93ae827704ec6c78462b1df2b9458d8b2d15f20e3454058ed957e2ad455e8ab727622acac75cabd0fe22b02c73cdb731cd63a645c80ef0c79639e00498890cc5624634c8bad22ba096c46944638276118cc48868f1af2234462598e582821972c48c13b08c6595ebe89556ab1302bc94c42ebaaae1eec8048d070f6e08dc3d084eb31222a94b2895890e560bac53597471d3a595ac48c81b318d5f4683e868922b913ae11b98de88c704ec23198910d1e35e446897d104ba637473f83c7106e05040a3865f0e36145c27585a6b1bb35e43478c3117ae196ac48c4632aad61861eb838caf37005c576578f8c763f52a23c8db0b8d4c76575924d1579118e2318aa489bf1a3c6bc88d122ba1504c304463827663843df98e708c62aa487398e509be1894a2385fb089e15bc28e801f0d324e7c32e50e7b1c2340c1a28989077a328c5d6948f172f096c96a98dd05e9118ec73813b31c21efcc1890e7172e118a873c2bb067604ecc7087bf1162624426f94470392114cc534b97b1c25944c74833b0f7e1e8454a979b017a2e5ca8e87a11bf229ac6648a210f0a07c4604808915362a8483a8a9c972f0bfc57c8af715fa2c0c873978f0c0e2e5c535808926395e6e54a935903ae2a5c5518aa71bf21fc45358a1517f9118e09d98e90576639cc7087bf0f422bc45828b5d2ca237e45358a212f3635c40f8848d181250ec231817931d618942fd58eba91e02d2c74c2bb0676340c651854d221a096c5d658e7a84604eac72ca9531c72a5c55198a91526211c6fc87231fb56386a718bad2909637e19d875b1c4163760258080827704ec55258d796b62c8cc328a5d14ae33246118b47166255e483a92ff87a64bfa174d8a915322a74c6b8aa682770ba409d9600b1b7005c55758d98c7206941a49451005a4a9ac6bc72b31a563561548a94b1a724d466058d1897615eac67c07f0bb12f1e1ea8bc6b193200cc228a5d153a1c8c2d6896b313f0aa4548588f82ce2c9c58b9651276561be2328b16a37760340b3980f162e545c9d94e7b9cf65c04ab981672a1531b65f28aa686073b7c0b38b2116222b5459797190b5a0f9c304849715aa5a6c5359131060527562328f0e8b23197432d92b52bf914c6298816716422c4459785ad0c12125c6fb91310da646ea298cedf166a2c9c94d8b53162e2c1456186090e4611941eb82a91f5e3c3c63689c114d2203c298868513aa1642a59d2e90cb622c495a87472966003209bcb6116aa2c6459b9859026d617e04d8abc9cf755ecab988c5313e297c5a98b11168a39ec5a85859908e2d82b8cc84716a55a46016969098db3b7cb7a8a5d14ae28546118e1f055225ac636929a9c3f387c55e56cfb0be2a3aaf0c54d1079530e14a8288a25f5b44555911382ce2a8a175d88f15390ba688995e1046e5dacb6787bb027644bcc3782e911660d14a61971885d304ecaf09113046e5b3c3dd912f30de5dac55496510dce6324b7485d90bbe197432d98590c663acc27c800d0e7622c417482eb085e1dcca4d8aa70fde29a45148f48b193444caf0823728ca63242e988b88dcf1cf437358c983ce062c96a8772b0df08dc8b798c6aba32a8c8fa8aaa8eb71d7c3ad95d0aef318bc63d576b8d1618ac2ec4a1d964a287458456c5b0ea438250ecb1f143a2c6a889caab22266324af087bb02761e84b6290b3aca242cc8d093cb091a2aa45538dc3144629b4b95ce9d152942ce55490b316122b8458a972b15961fcc157976aa167) (ReplayFast.packedGroup 6 0x18e49814e739bf25be45348665131a416a202c4052c01134e5ab8b592ca21fcc9e6413d8e3604f432f4405831e03b409d922d09a63eb445b832b1c8a39cc2028aed16462c0455f8937151139ce58d8ae515f22adc49b8a80880b2a5c54a84051535391639c88130eda1dbcaf690a8880b16b4b0f840515220aa4475896f12e6252c39596451c89101653a82a907ae1012269c13b09a52f3631c88b4926f0f5cc8946c1b22a0cc453a44d3916e22d431c834a880b29d454599071ef5063e5558aa5080a4024269818f15c62ba4b658ae515c22bc4361918e831f2a8409d80ed080a1b0426998c9206e40247399839031d134e3608405201203b409d8f8f09a62ba457286c32f5e3034c2744d3827603b420286c11f1e402490682ff06760aec45d863d017a2a6c5e68b2d15fa2c3c5a485ad2f5e125c42884d314d64f34b7c82b719921ffc40086852b2e17b447b86d3126e02625e6c67b179a2be4bad96f8979b19ec09d92f50e761cf4c8f88c9179a003297ac5ad0cf6402497897aea41b3e3c80490370f122cb456985ad055e134a7c7c73910261db43b795ed03ce0794a1647899ce61e2454e4e738cf622bc39c873b0e7a647c73988c9001a0d1c5e6c383110f01b417b47898cf65b146288a5d323e276c40992f524191b06202801720122ba4b658ae52dea1b0c52e8cc9309d134ebd78b49220229a20c7d00902762a7433d84d3160a2bd45648497231e162c3d382af0d821b143c48a0114ba1c0446290f121da063c4048f8e8f1316b44ed8cc9144225ac6bf85ed0e5a1cbc01a8bcd11de1e244258b6e89a716b433d8c5114ba297c53089db137a37fc502920d08ae1db43f78a991552125c2c587a708c2134c4438701051e003ac91c96b32431cac553587f83ca2fb290bd69d24961faa202c0ed02761304c908a9b242e2ba4b6590dd06760aec9be8404a1bb2b94361860715be553c5638f4127c229ac5348a6f25e2276c6648c47140a1ce4c3f8e790bd2232491c8aef0a5a126c1ce87f321b9485e09d9921242e18eca10c3471175485ec90921706760aec202c40528421972c1cc67b2d8a314452b8a63184624049ce9175159d5b1633d8af9159216b49788ceaa42f542409d80ed32422a6c90b97031e9a2a74abc85ad14d24bc462387392de1485ec8e96c5165a2bf456985ad07160f54a6c987d055e1c84395897f1692204c90b56c5ad8a39ce33d991d2a12647cc1c88c918a216b47398ac90e561b0c6ab592181da005c5718ae92d962b9456f8aaf2dea1b0c52b918d184629e49be8f40b23f295c61197aeb20f1cac4b55037963e2c6cc838665206d6466bf3961f15fa646455d591d950a29ec54099058cf66412802cb1f16362bdc55a8a7f07ae42948028c8ab2370d1c86a506d83ae41b2bb0c14902fd25eeb518acd15ee29fc198897aad8b1ce4b62497b963e2c6c57b8acd14fe0cd4181c97b30f903b60768aaa841f1194b7740ed81da083c311991c81db03b41818b4f22262d4a181c303154914c631c8ffa860714c409d8c1d0e46083c29880ed0276647c9cd991b117a0d141a48e5f06065d82c8dc7230c72646ac8fc20f0a6203b409d8635117a62861a296008a6314c4551516192fe0abc74f896b06b6030411f81f727d514c654a8aa5314203b48b0939b01da083c377813b0a62632619d88b6a2c362848b080ed041e04ecc8f86393191647e391991b82ce5d82c64c8bd068e6324554591387160aa4ac2587d855e0cc4c3e58a1841e18d4c8e516181da32c6c078b228c6f12342be84ec81db083c09d98f506562a6c076833f276e0d141a498a11cbe18dc5758ad5165e2af45438b1101260e4426346379cbe2a9454e87230b5a5d5cc8d40edb1ea083c09d86370c4617f4c5085a301da24d638e8715029205b40d34637952a2a94551813b116a63d431b820f0c6a181419d834115360cac09d9913152118de54a8aa5154624d4c8e40ed8b4618dc38a80ed22c213d42248cb0b23b04ec45a53f1914a228c40c8876926b083cc7a8a9b02762a7430286350c7224d41958f4d2ada16b439189e912fa287c5dc93f11595646e4f48a1f27e22a6249aca77055e24d2c8cc3d72b0924d63918a7d150216b449a93f0b2270aa4b0f991315f229ec57a991788ca453ac89c2a93226018c16e897307ae3deac89c2a914fa2a041eb9912b22b0cb41978a7ab2273dec51093f0a2573184895835ca843198c9d1853f289e508435a590f95ee5a8cc878accb1f32bb45918b4716022afcc7c8a88a25f1c8c5514e61855e2b2419a8a76841f083cc7a9911225e33fc730512f955664444fb8edf225e6406195834732022a6a4fbcb4d168a27dc5a35911868a559ac85cb312a62181c2d693a70bd241547c55903a542229c71f58f78c7622eac07d80f1641083e1078aa099ff0cac5ad97072d925f5c67f8c471f8618a41a38e5f18762b5a107caab041e63dcaab832b068e2a6c54a99018cf62a5c6288a631202261c53958ab92d63deaac2c33300c6435e86b8f7aa9b30abc4f4897d1e89083e1078aa09f5f0cb461d420f841e555a730d707320515962d690b706bf3ebc534420fb1ee15941078b5b2e0e5b24beb8a571846322c1af8b30841f15941af820e91eb2bd4a2c8b02880b63fc17b82f92b0a39821afc13b117618a431298ab0b21083ec7b863f29b2))) (q (q (ReplayFast.packedGroup 6 0xce49ae55978c12565abcec7772ca13a5674a8bbc8f8b1f14974515384ba454abc4c5af27fd35f63a18d7ca8c71834a31529f85764a7abb9c20320bd1b0620586c0ad831cf4c4556bb8d2a1762809c527202556b619b95acab1f15d4ac752978bae4a5ab0ac36d2d7549d60b596c0a4a7112c929506b84ba49d20f9cb9b121a2dbc0f988ec9097206c83541878d8a061c37d41f3909607cc3c2554987be2174473485590aa07dcaa44ec58d863aea6a5c8132c290e36b718b0f15ea2acc1c68a7c81a704ec0698ec51a965dcc7c3868f09be35e44688e7f170605040a388b50cbe1c6c31a85170b4d5dceaab80d32846352abaec73910363fe43b756c5969e2c8cb5acb472c3f2d645ab8d5f162555b6a8e89e8a79f17f49e78602a9572aec53a8aad012641d27f7d50925362cd4546952f1fdd4f5e2298748a5175ad456b520d96362bdc53f987d159947fe2a08836a29b18942fe979d0bf542ce57e8b031abe2bd2802c6291175352e069813b1ada352cc6495569adb1a3c26f8d7911a20974c6e98e5078d352e6a58e9301a5352e76280d302761a6434d8bad1ada341c83e97d1189609648ad87750e421cec45a8d210c4a18ec6a54d6d827635b466f95569adb034c5d686990cca3b1409d955721ce457446987ef2a3a2a6c80288b50c0a18946888aa3155259446b688e11d3a5b8c9608ae89adb29a47358d6ca00b54248028a94a0df3ca454b500595365474b288a9d0b5a3a7453589db12d61724152981a9abf1fc49604d4b9cbe357c8028f4d1a9616b44f48a692af13b16069813b31c2342476293150cca1a3c8598e6520de3eb4c86506fa62a1a3c859906f262a638472f868f2166399468480171abd3b160698ec50d1e35e446898e5192d3b16069813b116a261c7628e6521663a4a4c3d07d104a261c468873b175a096412a8e632a062292762c0d302763b1445b832b1f5a638474986650d321a6c5d68c9711a60e0c12a889d1e2221dcc73802b050e0a1405a8329054a005c5718ae5155e277c53c4ec581a604ec7628e9320de42ce34c869b175a325c46982551ce541be31d88b49d8b034c68498e102763b0e1a588b69ce7229478885a49abf2b8c5748ae52a9e2b7c53c8ac70d8646526a5d8ef156d33fe2328ae0930f1a24412915a81db3b1458d40d38276034c62298f52a2603b21f4cc5123fe261a076caab07d2034c09d88b50c4a352c07698f5067639cc67f40edb1ea0cec0698ec301d9352e555813b01da0fa4c7a80d3116a18947c78a9519fe268e5508d5f15350fa655580d301da04ec45a86290c0a41bcc7a832b0c7e352cc7c83e915c62c7c57b8a7f164a587c1eb818d134541be069813b18793b0ec3a85911a425e22739d0b31ac32a643d38aa89abf2a9c33d88512df22a5a6a5c73930ea22c45f681c7001a01440278c4d0972180a1f4d8f907d22ba4c8c8a8487d319ecb7a8a5d14be295c5308a6313b628b46118a0512024154b6f975d0d921cac4288d5f07d22b7c90a8a7887d3308c470980507d216c45b789c520de085c6a74c2b95ea4b145814b87a5e229ac534872113b625ac6238ddf31f5063e578818f16b124e62dc8d60898f079494543118b5a54241888aed15d22bc45638a790d86211c76188de862354242d68311168e2b5ca9896b5181a33aa188d509031e211cab68a6b14de281418882af14ee2b4cbbf86c327ad0c465358cc912fe16b44b5872125e25084bbf8a8507ce024c2f687810621063e2d68b4b15b654bca1082af1fea1ce45ae40d38276063c4da818f0276307406943a1950a483454540d3831e03b461580d315550116049832f0c16211c2d687a71bee125c26398d30da63a241d083a30e5a1cbc4f189eb008a3094230890c81a7580409d890501a62a72482c5310e72204c72296150eda18d42d1914d2955034e09d85311cbe2e1c5768ae32a9e2abc5638aef14f244043058063065e024c49c897d13c6034c8e391370bda352c48c849712092e1e09d85311cbe39ccb628abf15ae2a241c883e7170d5b1609d85311ce616b472f96c5155a2b0453a83e72202182c049897d13c60c2c2f6832b092e22f431a8ab2ad8b2a4c1c8813b0a620f9c5398b8780c60cbc5c34e739cbe2c8c55a8acd2b4e2c94c498a7f072237c4197897d12fe25c44c6910114d644d4602977b0b6e23a40da82150da21b4c5b84c2b955603b43a5813b185639cc39c801715c62ba457294218c0e16b433d86c325e25a646b74e739cbe39cca108aec9ce75b147398b30ad8b5dcc59197072d8a2d1abb9d773163e2ad45938b25312635bc1c88cd51dd55dce2d696512ada29a462391012e4e58b2ab6cd6f16fe2b4a615ce5f031e03b43a5813b185655b45768b232e0e2d1c59896c5957e2b5c3618fbb19d530ae72f873910261dbc0eb8e452d8a005c53c8ae315d25b2caa78aaf158e0cbc61556c58c763feaab6ce5f002e50865748ae52a9e2bbc906c6c31fe939ceb828acf156e5d6cbb94405850e21da0c7caab02761014c648a95152e063c202920d154a55b47a68e7325eb211c5544e73871639ca269c4d32ca237e49e68a6b0b820abcc91520d8276416c54a9149952e632454e8f2914e642a44bf987d152542a61eb838b13422974535840f25de238414587ef2291416e31c942098ab018c30589db12e6315483682e2a06f) (ReplayFast.packedGroup 6 0xa443e980d31e7239f4548932718a6081c0038d331e66036c63d4c4394d6308666490748fa72a74550829101a62a6c610923d0b5a310c7a686b70c7e181cbba82eb2eba2aa4a6f976d199a033c5358a6914de25fc6648a29140a2a6455385e924be12643e98a9732363ca46f78a928fa70adc15a82af11e623b456489c724ba1f4c6a757758522034c54d8c210d6e638cae8d76d30aa29a291ec5ad0d6e397c7cc97e49887308406986b72c8a48f462183470c7622f43dd95d0acb32a1c7a18ad4a6c32a4c5398f4393c23654c3e4ddfb17a62925e2cc25188e27a46ef8bc49a1b17a40c3915e9843034c61098e1002d308679c8e7d0d6e5914bba8c530112308459b8b4d2cb24d849bf4c2198a6022499382bb067656242d69881201217ac4f18c472faa125c7a187a10f4a343461058818f7a22ec31d92e32fd7070c10357758d6e48f462196c9868e4752621cf4d18862cdc5a68b190b5a3332621d58918860abcb64523daa125dd459b8b0715ba48f45475775aa126474ac485ad1aae5b26564977f2781591655d8ac50cf662baaf8c33b264e3436263820686bf4a4c6ad85028523034cc7d829106be2a52274c68f103623421afc6d90db61adc686991906be2d6c1c8809b00622cc459186b7059e159414c8a891b0a2b5c19f908907f254749ed843286bf6464391872b15360d7c274809aa2571c8c4538b2f16a657c458844e9859e159455190890f6e3914274435f859e0d7c04d4d0d9a1a1a3c04d8987262a5472686c8a90db21b6c37786b70c7e44ac686803116022d6c13096c927824f0c47186830d0a29a4623898d18c25dec8d6c91512ca08fa686c63f0d6e1bbc89582cf0e461cac686809b23c21edc7229645166646b458a51e1acc62cbc58891ad91c642a660695969a6b1edc7224d0d8c7e1adc377912b0db21b6c04d86350e561ef445e8d0d1a6a1fbc4098b5f27862c0a69accf500613436195872311522d5457f89372152292c4bf8989a3c246b2148caa505222a521e3c84712090a4606998fb0db21b6c35b863f05520a4434788d111aa1fbc12e83c71a0e3e1c6848989186247fc29185471c4a34d4bf5988d16162cd45978d0d2eb62ccc93c8465276628447878441092a308c51388e92eea6202c46c5ad12da269cacb8a98afd718d438f8e19884e22e269acb1b00622c9c5909893164a1e8c69a86050c6a18e4584941b1c320cfc1fc8fd09a6b306c38f8acd2b4e06944748a7f14d60cbcc4643c7878e026a482c7a719810f1e34788d5059e234412e83c7028e1fbc1548987102a2a6c4828d3515f22c2c597975b07ae11943d288e92a4629aa69ac5ad12da27a44d38a692b2e2bd4c4a8d34988716b44b689e9134e29a4acb9926920b18d48a5429181a663ec1488aaa86bf15943de8fe085231b6c36c86b701360e44167835f15360aa42b28291188616b44b689a72b2e24143db87bd162124167f0890498870aa45408b2f21122b3c79e8c4326a124162d6975712da27a472689a714d2125cc2889052fd53f8631a85a300264a8a2b2c1a5069218e4c868015254e03e407b80a10062021414c83f924890a4654e82a90b5a252c4f48a5714d2377498282910d063f821afc2a90dde18fc895835f15f22cdc9e083d7070a1a0c34290b714d629a44b9896b188e26342d985b10b8631841ad82e1122206d4479435f8b5a0aa4167856512da252c4f489a714ae29a4acb984500621fbcc93835f19eb1ef42d18cf4b24f42dc57a592595fe23ac543512b85522bdc594838527820f5c9e190b70a6e29a4623898d2255647e4538b611bee2c62274cb5f072213a2610d00916aa542c6108b44b233341c7c3951c9ce3228c738889cb22729a485b40cb81962312928cd49192623126dbc6611b6e4942c86c34923ab18ec8ea590799aa3cf2c7dd24d15290d7e1af96eab1f3170c16e58f59082357ac77ca2f00196396bc787bf1f59637ec3a980512dd3f7e1968dbf05ba07647ef58dd8c7a22e22b2cb070aca2cdac45ca9908ca55a2c3ac385055223ac53949878f6e261c45a586d8012002c16658398a8e16a2c0dc00d2f3b11cc7e2558991825c149e08af8900f29a46fc41db900e076c5fe516187ce458283bc5af20ed56161cd9584a43f181c90f490f90b2243a1a9c7f306a54a268769288a017181c8054123800e048a3aec0072b111d6e3ae875aa99b05f4a6648cf919e3b521a1c3bb0685551e3d29546ac6312ccb1856198e8a58628e4c5af2391537e43c979ca2a741ac8a95411858e504294fc3b1253d3496a6f8d24a9c7538c7409484920f0ccc4834ec1915e3b02244cd110911270630489c09c2f2ea470b4f099e12008a9f9c11d27e5402e2d6900aaff7388cc6f4ccd8c1a3332b58c01d2fa551cea8496b0824751cc09150398c5640e28c7c613231d033e24d80ceab130b1cac457af8e165fea3adc7370eb54ca63d19328adcb5b9429849fb87ea27ea7bac2bd1ee9591e164964684271a3410951958b5a4652a66c02b2999529e0a694a6a4d74354a7548cf919e49aaa2ec02128b90d0e00e8342a4c719f4931525f8c0e497a93fc33f24fd450e15e9142aeef1ce4c3656bd87ea5dda811c0212045567e010959eac631d04b1855ef8b7e57ba976c2c925d951060059440a757199c9d5535385524d4a8bac34d22e918b631696bca6bb)) (q (ReplayFast.packedGroup 6 0x2d7a1e3c0d30db21adc67796eb14d629a46648a21188e111c19d835f078e3a84acb8af9166e2cd41c592ef1dd61fbc6db8b329d432c5c58c8af507164bbc77587ef162a36dec63873919eb57b4b1143c796362c9c1e38b08888f33bc06986b70db22a6c54e8cf50e7216b4b758a6b1992565c5348c47069e61544f48ac915ba2b2c15b82b518a24bbc98390ed0f761a0c3f789110eda588c479845709f2111a67ac5ad2dd629a4623834f15922b742e092ee99df1edc82d914915550f3631a85a3117a4a1c951435f8c6a2832188ca9106222c041e6835f16b50f365918b4f01a62cc42d686db0d6e4f049e186650d061a143f788030ff2203c4868b5916ae5f6c904800d314a00cc8cf818e86232a44188835f8d1e23548ae8bd7132e034c36d8db686232a740698a9b0d6e18fc2d6831111521c8ca8e8aff16aa0e2c9e093c307ae42dc341868514d629a4623898d18c224344a0895d22c2629456a4311953616b406986d90db61adc1af83cd15565bac5348c47062218c6b428afe86230aec19d803107164f049e195a10cca1fbc188920905060a1c604967b314d0f36ae8834f15ba059c56a435f9536034c36c86db0d6e18fc1af833b3192630c3d087bd314a4d640eb91e126665d64c5d824686bf3d342d688e3069e29ac564803115ba33249e195970fde33d4565434f855e3e6a1a1c67b184a311c6779376867b1fc442088fd145a4ca483c835e86230aec19190911e6a629a05fc739215900d614880d30d6e00d405f8721114e22a4c8c98db06222d1c5918b312d3e2d6c303833d184a311c8d59377265a2d3c22b87ef0eda1edcc63987116b10cf64f18a6920ea5a5c97f88e2862300d414898db068a02fcc8c872101a61adc391872b1e720c4459b8b29169a2d545af8607067a3cecc8f87bb098e18c219ec34507990c461488035017e636c391991901a61adc19e8311069e2a6c5728ae915e25b2c57586071b12400a188c72b0e46229c390831115ca2b8c5748ea115d50c460698f3b32323ce439588a70e421adc1a18311166a5c14599884727c61fbc90396232c162dac3f3851124964332188ca9b01a61adc7508ad31e7a29ac6649597161e1eec1884ea181a63cec79c86b70c0e3a84c6288471bee5074a1098cb046e1fbcb054ea18f765082318cc911eb63a843758bf702fa05c421543438c62547219ec291006a02fcc6d87230e42034c7a38f1721120aec60e8c1b2a3a1ef431e8343067a615c3754f47a6aa2baa78bc291006a02fcc6d8f170e46229c06986b726aa2cbc56a8b4507ce181c6458ccd14d62c44664990d13c22a1a78bc723068a1c840698fe916420f364098d4b0f6e1db43758f8f08fa05f45fb83f0817f034c35b80bf16462cc45768abf0b5a1e245ad818f079a635c5ac98bd16ae5cccb288352879b1e245ad8b4716460d1459885ad0c0e422460e8b4f0f421ef45898eed08ca0e0cb7798a516ad063e5768ad71fb65a5a05fc0d30d6e555c3c480bf031e2b945718ae915e22bccb6586072006362476f418f8f1202fc0c78aab069f1e241e68d89136a1e841a74d898f7626d21e6ca9b0f12034c35b89f70c625cccabd8eaa831f1e245558a9d01a602fc79d87891e721adc1e68a9b0b5a063c3d087bb046e4024554917b2c16211c6fb87ef3195063e2d683112012063c4238df711be3f6c5654311b2360c421e6c9f7079a603c56a85ad055e3e6467540bf817e2a52699c4e30ed902fe3c480d30d6e2a6c05f9089183a306c3d087bd0c0a6294a9e8b192b86600a05fc0d3017e1bac2bc856b15361e2435b93551a662cb459b8acf165e3cf46c48a691136311c3f7932c9a671e240698a9b0d6e16b46999355153616b44da87bd154219ecb4082af1a8325b44a5896b11fe295c90f40bf95361e241a280d30d6e05f40bd817118a610bc219838307762fdc1dc9355017e2cdcb828acf320e232205fc0d30d6e16b405f8d33969a2b747a386071aae08bec868a8e817f034c79c86b7017e1e843de8891112a3c5c28894fd0fd21d1c11740bf917a18142d680bf321a2a8400a867b01de232402a8d408fa7276c2e440bf8b5a02fc5698d57150902fe33d88c914ba295c53089db1992308c5028d7f19c61bec05f8f528f13341c873452f8c762a1a175c2a5277a397a01ac03515490306394919f11e624344a2838701823a7a01ac7d3114e1c8406986b705221c8c395803515ca2abc5718ae915d62bbc30382eb15e2211c6fb88df15c21eecbae8af32d964bc2175ce211a6500d63e987231152229c06986b705221e2400b803515460bacbae96df324629aa01ac0d31e761c8c45387210d6e2a6cac4923d0a5e3d3401a8afd160e3334a1087bb316114bec6487a10f760d3ec5e834f2a4d00d6391923d0e5622a43908f4d006a2d245a690b71ace29a201acf4d1152229c303803515ba5bdcc8f80cf232a29ac3dd9491151e0cacc7b40358c0e1cbc3968723071619ec4648a5d14c2276c6648a0526ee35fcacb8ce30df200d42978fb68f131c8c06986b71e7239f486e98e1153648f43db95892be21e22ac4d589166d1e26391923d15421edc3038789155548f65aa8aff168a19ec9e050dd956a59144c398788fa72a943e98a949a672b1c5728ae315d22b7caa780d30d6e21e4c708af32d963d041ee93ed199a2bac3db90dc8fa7) (q (ReplayFast.packedGroup 6 0x16b43d18e1b0936280451e8a6b24be552491d891921ca2432136d3a32bc1010601a804102c7358c34c869b1752325c469404190f200d41cb8041157e2adc55a8abb15622af456293ed19a2322c6b78aad07a64ff4161851704da4b1c08e8f1d06f501061cb804116aa2c1c5948b4d166e54d493185ad16b61c8c3038551005e00b401a863f13060b0c3aa86650cf23a5413695c316be237c7fa8a6b14d20aac1568cc9145241e2020c1632e0a010458d4163872e15fc2d6816315fe2d14a86950b0c0e38148c68a5d150e276c664937730a217a422b87bd0b3218ec24684ec82c7154443c8035069a058c550426d8a2e218c79a8be70019058e2d6867b0c0e058c5808e0514ba295c4ed8b89184623c20b1c6070cf634349f68c8b04da058c2dbcc21140115fe1cb803516462c7c57b8b210e4645242bf851710c60b0c5f38f35001a4b1c08e86651e3a38141bd8a5707a6334a1cbc879006a0e5c3758f3902ee05ec0be86810b6e2ab455f8ab7156a2aec5588abd31fa2b122dbc035072e3ce4375817702f605f434081530d6e16dc5ad8b550e46260a7cdc2cb1e0a45149c280528d030b0c4dc83288b6f16dcb828b1b165a2be47028a5d14ae276c6119215199e2a0456782c32dfd16de43c86810b5a16dc57f923d168916de2d6921d0b5a0d343918f9b1d7e343457e91ad0b6e2b4a686c5ad0cf6181c68680cf27da322c6b7827322f62662340cb2316421c8c8018ebf0afe16de161942e8aff2bdc1cd8b1f159a3c5c1538cd107ba46b447d868114d616dc2dc89731fbd0e5e43c8035072e2afc55b8ab515762ac455e8ac527da33446458d6f155a0f4c41f93fd05865f047b785c4872f15fc1cb8b54971b0cb44bf8cc9012e498418596a50bd10e5e5948b4d160e2cdca9a926316b61c8c01a898305861d543328bbd072e29ac7628b5f240e171679a800c872f2ca433c82c30e462cdc30385ad13b625cc6648b8912d64dfc2f482ad01121264476890d297e0c8c1958341072e1714b494755aa6a2d3459b957f13de0d048ea8b188aff439c8ca970500832cc45968af9165e38143918a5d14ae28544ed897f184648545408041159e0d048ea9009161611943d292bf0afe1d544078b8c80830a9c1ee832d235a3bd418588e118c601047cf5195a1ce16b48ca8aff168a543491ed50b0c0e4e1c7028a8714ba29844ed8cc9140a4ddcc2885e90df2115c3de863b0c6d46562d68879006a465490ecb4716025c1c3038e0514ba295c4ed8b8918461334478d37718ba322c23283df11e1465643c91951541481e47188df07a6478641f8f6ea35b0a9c1ee832d31554656391867b0d863e6c68693ed191635bc1e9883f22f65f047b78ac9001a0b0c79a517b99161b0c4f785ad0c0e033c39182a7237e25ac4a5877b07da280450897b29a1b1b0c303867b0b5a381452e8a5714c2276c6648b891846281462e95491a19439e01a8b1b16462c7c57b8b212292439c1618f3522f629a462395051c0a1fbc3328bbd001a5f6c11683ff2e5d45ee6458d6f07a620fcbe09846a1cf2c6c58f86c315ee2b3478b83dd0cca439c5de92e90fde0034bed82c91ea545861a091d4a1cf1a1ca8250798bd2126447989c71222140c3fe87cea00741e48a48f9b9f360e6c8018b4921ce3aea801c67b1c0a27bc52b9003184655228a4cb1f15ee624c592839b1ade439e66a8d5c9f373e6c57e50dd8a2e5f2cc2b50ad8f4a59aa83ccaff2a1a542c5a884471d75400e2d6867b0c0e1b0c067900305560ab44788f9b9f362c0a478c6c30c0e19ec2d68e0514ba29844ed8a051f0a4ddc47897baa007252c7fa8a5729713f6e58d8b2315ee2c84566989316120f743d2989a93072cdc5a68b5b16522c1c56e953507ba0cb415389829f374fb47624f538056046c32e86630a7e3c749d186b506fe05349f98f470a3a002c1184f478a3208b40064f1796362c7c57b8b29159a3344223ccd51c09063e06986db0db233bc3c483450d6e063c018844716462cc45a78b5b15ae2d642d688032d2e29ac5348cc9188e47cc4638a890706069421a8279085d111e3c484471d43603459744479b6e603c2d684469b6f5a1c56e4447a25e0d3a0c7c0d30db61b6467783450d6e111c5918b31006216b43c0951d031d111e06986db0db233bc2238a9a99df0d1460d82bb00760c84384921d0061111e06986d9078e1e241a286db088e2cbc0188b0b0f4a55843c0c29910ca4f6c21a8bf72f523b92223c0d30db20f1c3c486db0d6e111a269cbf70869111e223872316222b54acb8c0d1e79111e2d6834f15ba2b540188acb0532565c23287a50c12278cc5a90011426007c2d0883f27b259921e6c639254d0c461888a94878f1ef41e6431195220c44be88aa501a61b6435b83c70e56111cb758a6b14d2332462384d306760d7c3c08ea12b2e62f45994781b17a3fa2269c3c70e56111c06986b72dd629a44c68c4711521b6436d8f4d1536134c57c8b3700623144977838b260e31841308683235a0d6a269c72b114e1b642698aab1e9a1adcb758a69131a311c5358cc912fe22a46308cef0e5e1cb45648b050f02025447688f325121a0c34289108f03229c2f8878127d533be4c68c47115231843908c5125de0e2c9838d670d060d6c43a82612359134e58184d316bd111e06986d90f6e416c1e68f8f2292) (ReplayFast.packedGroup 6 0x15542f4491f8b5a2c1ca9a8b5f2b86033c46f8ff50ffa1fec5358a6914de33245148a0520ea17a492e803f09322444486891f138606fc6a74e3d8b5a54745a28b551e6219ec90a8d6e867b2a6c04f8763006a0044a0c863f154a2a845548aa32af6181c55585ad0f4656dc55388411bce38f4a248a5f14c2117c2c1833d140a061c54b541da83a2d4a9ebc36f0cc24f5c4585421856623caa0ecb4f168a2d5458892c516a1506615e83b311a6235474b8bad3122094496d96fca7b7237c5348c47265a2aaa9ecc2f306fd4ef636185c4a503594447045c5aca2239a0c5c2bd1eea0dfc010801d268e557a04fc0350022062c04f843d857a1d1c1168f5529f6218c018811b06fe602c946409f802200d415e92810b8a163c79c818b006a004415e876331c24a04c5285c510f2027ca36858f023a101c0188e95228a0dec2b5906b2a81027e2c786b7023a0af40a9809f1e0a05f484d950907064a3471380550a464b1c33293bd087a16b46638d7f092e275c662928a8b1f047471b92630cc510f62d6843d198e35fc2b189d7184a33144ff928b10ba24644e8858f24722a82663c5ad198d4ef658f8af7159a2ca46e48cd0887b35fc4eb89db18462974464843c813f01b404f8052a6ff0e0c6e44f5590ca08aca7d443d960e10f456e418b8ec600d400882bd25021d143a38f0913ee0034658811d0c0e6294a478aab258619ec0c58f551c6e373479c8f05080d3d5608e82bd251a0bbc28880531eaa198a0c5c18b252201542888d7f0cc6275c35b933398465db2961d34703d6096496d4f0987663c24951d81f00193c265d6934510423c22940c0352e2e0042931c511251947b641e95e117b1452628c8dcf2dc25a74b04938ca1cf209c7514a1d803e28727a7c76f0ee2152caaf8a1d803a20e23b1c03500225f4415e90e7143a1edc3b191ed1e9e452439e9271023a43f48a2882903ce4e8c1d7958d2c9a3a5291ec5ad0cf6378287ec2bd21fa04747aa8f7505de014a8a4c2bd247a452400581e517de007c89483b1022a50046e68227080e00b428e9558a29348f48a4923aa47b00740f38beea4774a3401181151ee93d3e8f6801121ce28743db8035098e487401091490e7622ec31e847d0b3e4a047a790fd0019487615e928d25220bdc0f398ff1ee945264139148a3db2a6c50e8035002201dc41387b7068e131c87387632fa2452439088bb3236181455085ad152647b45808b5b2e0e334490acbc514d147b654b85ad07ba33446668a692eca2f1458c51498eda32f629e91488ec71edc01a82bd0676131c45d8e390e7632f431e91ed03ce1d8c0099299244e49c47ba90fd251a3d3c2cf84f0a3db4a448cac82708fa398a65ec7b70676131c71c82bd197a4a62743c06d0019287687380112fa247b454d8aa10b5a2874a8486c32e8e29ac5348cc9188e3a1c4f08a729d0f2b742e0932c943b0d1c86a90092a4e3a1c5918a1d164d3a1eb2885ad232a2d1c57e8b4b16922b4c587872b07ba125c3d38e8731a546562d696511ade465433d8a6916b22d743958bc4a3db13acc6451959ade1b0c33d8a69258658128a4c4770a9256d2873c0111c1600d203bc34700ed141e39c881d0a225a74b118dcf2c12141c331811d2cdd01de15e928d25220bdc0f380770045439639c82bd03ca08b4b6e881f103a500283cd63d0ee940ce39c881b2dce3d1e3b9807f0edd386e5d682252c8650a4344c65706f900460088a9c80bf1e9c8f6401180222a92020c2ab1f6d00465508035008200443448a9b00be2c1c5588607107e16b43a586c310ba214481f903316061ce44098d4b017e46bc3f287e7068600c422b89e302a63d1c9bb85e90066275c3be915f0556252a02fca9b006a0104008805f107e216c42e8e1b27fa41fc40980bf16d6400e5d38cbe9c371b0c33d86071c0a463452e8a5714c2276c6648c23140a317483a8ccf030e392202fc03500820044344883f30b21edcae187391026017a008c01114d659dc70d8aa09fbf45141184e1b952201040088a5d153600d470d86891555386e1cd867b119137bea0c876d0eea096412696c10e76262696d800c92170b0c190490795ba4df458c449b8d8650c221ed535286100460088a9681ab352487c808d131100465488aa1120e10f43d38a9b199225fc49d89db0b5a01043a586070d8617a424d84991bde386c5398063066606346a490f901aa19e4008443d95422a6c66480411fbe1d2c21e8a731216386a2b0c4990ac1242e2d6860714423af4153890a887b332430389db144224ec0318333031a352487c80d50cf210f40088fdf8d86565a485c6c307ba2e32008c011121611aa70dca9926fa2a4a21ec499087a1e0a65ec0a124e1261e65e800c920f2a444838aa0817f1edc05f4907953601044838aab130e2aa24c4c6791f6d260e08a8380927b0a9c19689892359241e33d89828d1341f41cbc689175101065488aa300822a5a0c4c1890df5010654e8aa51542010454d80350d86211c931893d072e288474c81f1199241d4044897f0f46181c39185ad0d86211c70d8499093637bc4838a9314e60b0c1a08324808301045544def854e0f741968dee9f3f3644853490793b624ec4b989069a1b537c43f4cd3851a2202610d58111a1260e7028cd51add23c628c83ca8eab14643f6457f9d7e00321cbc7230c0e))))) (q (q (q (ReplayFast.packedGroup 6 0xdfa098c7230f4a327206ac09f00220e84684840b006a0d34138951d01aa2c8c5a38abf169e2d5c5ad97070ff223149d38a5d054a0a9c4ed8ad7026249fc1f98fd081ab09c400883a11a12027c0df8a9b154254745558aa30cf616b443c86c313de247cc868d4f1a96214406a41bf84e200441d0809f006a0fcc19f890b03e21ff40df8b1f16422c9468089c2837f00441d082710ffa342404f81bf168a2d348568b0e8ffb1ef460e41bf806a0b0c00883f3067e0c8c044890b03e20e84138809f2a3a06fc60e41318c0e16b483a813113c630947c241bf8c0e16b43d087bd22ca125c58a86c3037d09c600883a1013e21e468487c10ffa35045918b47157e2d3c5ad970715ae16b430382a7235625f44f189ff14d241d482a8d6f1dea322c18082711a75350654d8aa107421ff404f80111a122aac55186c30cf627bc39185ad10f2247cc868d4f15260a9c6a04d4f955a52ac4f18cc9184a311c90f4d4b9ade29ac4ed896b054e61ea48fc67b2d02247c55947fd806a004416183f32fbe205cbe7833f0646307460d8f350f7a0034050863c87430e840088345006a0af41d382f700aa027c3c487fd199934769a38378999b32c44fb8607169e2d645ad9707100635fc649932c8ffb027c00883a10f1232c44fb8607068a00d415e83a705ee015479081d7059e102c1a687fd0cf635fc4eb89dd13b6308c47e8a5d14a63474462880d2a5e297433d88c9118a181c748946a94a75c646b747fd80220e843c48aaa88c7233c9bd43a1813e0e843fe957b13ee32c4555867b118a118c52b47fd95421ff454d49c38d8638423fec011006a4dec6818bad04ae0e849bd86651386233c1e983490d86181c9de87fd14d643a453949c38c0e4dec33283ad085a10d41e981810ffb1b0c6f693bc8743027c0088f8713ee32c45558035074219ec2d686070ffa2afc5a78b5915ae0a9c40191ab265a278c4ff8a6914ba276cc8547fd8cf65a1c3fe8b531586247e9f6917b1add1ff6361867b108e059c6b78abd054e3eea1d0cf8713ee102c1a682ff07e60b0c19f8c592fbe022429181318cf6181c361907513c633246238a0114d63a4499688c90df635bc645946b02b209cc098409f8022027c9aa8a9b0022341c01a809f1e42079c1a282bd074e0bdc1d08aab00aa2a84303867b1afe275c231cc230d865cca1d0c3a7057a141ca34802316c60fdc1fa814d045e00c219ec67b0d86238c5d88d7e845f145c330409f8022027c6838035067a2a6c55085ad21121d2c303822f0cf60e8455f8b572a622b5c1538fbb1ade3a3c42b8859121e247452e89db12d6009c62e911887434224303822f08c6181c3db87fd321a0e845608a750d86024c0df43a18cf616b4153891f0e42252c4eb8d490741247e33d86070b5a0d0c97889e30d863b14b5947fd916e22d43bec3490c79118e33d90890f6e2b644288d6f14d6276c93f88b6845f16b45ad8ac52a6a2d7c56e82a70e5625b44d3846323e608ba19ec7b70e72352c05f8813235e1dbc7228a0721ce11cca3f92db006200341fb97c281ab2a2c8c08ad8813f027c0088d07067a035454d433d968e2d645ab8b5b2e0e294a06ac0111a0e027c06a8aa0837f4c7c75d415793b6352206ac6070b5a1d2cb2886c311be29ac53489db1992311c83a94390bd2126406a867b2c0658a46bf82d31f75035636185ad0e962b145af8ff505560a9c06a8907151d027e54d8011006a141ca3f8d07013e1ce43a58157168e2afc5ac8ad716b65c1ca9882a723023eec9038a892af20d241e99469059643540068b13037e36943f797dd13fd055e550833d00221ce4205803502ae0f4c3be97c30ff63afa3bec01108161ce419e815707a600d4283947f28d20a94165877d0fde06fc006477d8d8619ec30393a726561df49f141578d8619ec30385ad2af233345358a6914de4bc44ed8cc9188e28143dd8d7f20ea4cb45598b1700ca018c40581568ff704548b74763869243522aac65b0cc6045435a433d8022341c55541bf8a32378c79d87e4813f1ce41f982c3067e3cd48538321001a3b3cbe183ab22dd00fe4ed896b0b8e0acc15891dc80232a7454d876300220cf4c708879013e00d415e834d0c7e00fc55581bf16022d3c5ab87fb15ad06fe5558aa1037e0d1c15c867b0aaa231452b8c230d863b14a3845558ff21b0c9f694708573181c57f8ad516aa543491e8a86807f004419e98e1013e16b43b188792a3a00d415e834d067600fc5a38b5b2e0e181c48f403f86760bfc31f8aa10ffa547416786070aaa00fc33d93a7118a29744ed93771afe117c02a8039148e06c415c47fd968a181c71e47fbae0e54c4281c7f927c106fe2d6951d0c0e38f43fd85030cf62f144628a6914ba28544ed8d7f00aa0be40eb81bf0ea5140e30385ad160e54d45af8add19a2570c0678ff514d629a44ed8cc914523e142f487cf0932140c93489c68ff7181c71e85ad2a3a15543fd87f90cf61b0c90a94708ff7181c2d68b072a6a2d7c6688ff50ffa1fec5358a6914de332450285e924ba12649348910923f2f144f18a6920ea4bfc64541bfa6561dec6b7403f8b5a54d45af95c31fea3b145358a69199228a483a85e90fa200fc24c81bf0571155671e855516921fe45a645559c7a16b4a8e82cf123e1fe4406880f0cf61b0c5818bc513de4fb44f189ff2a92) (ReplayFast.packedGroup 6 0x4d64275939591621d74b8581c9294130ae31280a90682401461584e10bfd45de008818b01a61b8c37091770bea555c1d0c3a1181145de0c59557067613ac6a7c7bf117513ae19d84eb117530ae9ae80a906821d74aa543a19902314a151c01715d1062e00883a103160a8c30286290c4a39ec6a78c2b057a1b9c45892711bde1adcbb68a6d14de37fc5028a9715422aac5548f5722f606345918b252a6e45da9c9cd61154945ee5548aab0cf6409a6f7c01130a61642615caa1153637bc5808b0518562c1a6f7caab2b924e4cc198a729a9f0b0c00882a30c520e8471c873b0e7a003408e80af00a64a6419d917b0ebf053404342a383160e8400882a30ebe55ec4fb8cb11cf62aac6a785fb0bfa12a42528def23bb44fc8b3c663275a19726f7d48f23b91d7e15183a10316004445a88b90f760cac6f786b71fa229a45368a71188e37fc4808aab1542541c54b83dd27260af43738ce111623d5c39d875f29d20634aec916708214e4eae4839b2c0537be00888b5046e1eec2fd85fd1d1e4ad49d18663022a047489f802324e233842a688b105922eba151c3a103161abc0088def13ee32c473d82a30d6e4d7eabd965127b54d1633d93e2a67f308c46f42a3858617ec2fe914d095202c4a5f8031044e07f41bc82a3051139ee658951d283a39ecb2896b49bdf22d471c87bb0e761cf4ae794e883170e846f780112fe2062c3128a9b2ca24ccca8e8aa315422a9c55498f515314ccea8e96c4a62f2d24c4290170dfd48f61ee92148b57196c2bd86990b55062e1d08def0022062c91e92830d6e1b8c05985ff091a2a8c97fd6511fa229ac510939515494a0e2fe8e1b227e02cc331865d005a4eb291ec18b1bde0e843578011058638e491e95e507fa49fc2fc80110dc2004c71c921f184260e4277854b259549fe7b881cf065149ae279844d267d38465538e11154948f671c82c30bf6114400681cf03a6487c25494bf17a60de4151c2550545487e3df88b4a42b56446b84c2f969e2d449af8d7083172a6c1d08def002234ec61792150d6e34ec91e8587057a0ecc90f82f5031607ac32a825b2689161e5498a9722ca161a91ec32b068e2a5c2c3caa30b0e47ee9c98aa48b0f2a8c549951d1fa229a455391fb14d625cc50a8aa90fe22a443a98f3f054e413c2c352158bf61294006921523ba487e1d98f2ca42b0d1c8eeca93242a2a5a617caa11546547468887bf117659441a390b323ba0f7490a86b71fa229ac4bf8a212c3e2a443c18c2f1aa148561ee85fd011248546a88a90a42b59444bf8a6b11c14776a8e8ad915aa2b5c5698adb31ea2b2a859cb0521662bfa8bed8eb158535461968d509f872b5456c87f115b537be7e18def0e7a1cec45797d107420044314800d22f61a645d4907ca2f704745de92c70dc217d428e8053003e021a8bbc6ff19063aea7e1cdef0e7a1cec45797d107420044006811d1f861b843718031215a476439d873d22330034051906729d142b608e8d3b015e0ff4029837b2053052c0434fd18b8a5c842e28ebb2e613f0e2fd85fd009a15bc3314def9536004445882cb059238e4be883a11bde18a431280831fa21b8c0d68ba72bca40a4625869b1f8540a635b846f0cca2eb432a8bd107a640a27e8c6251fa216426f7c0111c7222c416582c92fa20e8485686b72bca45dc3328bad0caa2f446f783d306962834814c5c514de28148148aa09bdf00441d097d11c7222c416482cb215a1adc8bb869b1896003488c87bb08e637ba8bbc8b105960b240068e39054a5f442378c4b022a198422785ff011259445498a9728620f74535897f061645961968a90a233005400888b105960b24be88e39215a579435b82a50742199434c869b175a385c32a808522ee08741be926b01e20f4c1958089154217145358a6f12fe28141858adb1b4a2b2a237c46f11b214345d450ad801a17ec227865b1fa31a6470b907c9f870edc9414f098eda236423b8ba89c3717ec2fe844f1a8344fc33143a180220e8415e8f37197e22c479a8f09001a5f1c08e858f189a1b8ca5f803123ca08ac96d928d075e14448f687e887432a6c1d080111a8223044fb867b1c361d143a3800d2f8e047462694bf1f8638dc78e8bbc9f87047462686b70dc638f4018838304564b6a70dc3a11a82004470d963a9e774db40064ec584b607ba747c5fb256a196a6a7c6b71a9d38f66e4976c9c3723044fb851922921fbc13692e90cc21adcaf2811504561fb41438dcf06f20b0c6a74dcf84ba0f426cfc25d23d9353e996933314ad352e2a5848a9a83270c5554d3b85863f0c1a08e690dc252fa4e1d8271841247e64083248ff718a47e180a91c721b8497085fe87432a6c55083a1002232fc15287fb1522236e98b8a968ff732fc16582c90e72419c3148015116a003411b851908aa5b84344916f029204540a686630bf203c21d0c3a115551a2639c8dcf0ff619821d0c5070e72206c5d48e1b11b10cf63449642826310cc2168147035100460088a9c81ab367c470409fa192232201ac8db2059004606a8011068a00d415e83a705ee01541d08d09013e2c8c5a38b5b2e0e54c43038d7f067a30941e989ff22fa10ba04fca9b154216b406a8011068a00d415e83a705ee01541d08f21013e3424303934706fe0de4c7f83d3321a0cf45aa8131163109c6c7f81bfa68e)) (q (ReplayFast.packedGroup 6 0x640430a8a78a57f2d34547861514193e3e7c788bb0c0a49fe54d8a0d9e8229bc5028a69188e2a5c5558aa10cf62834c094f8f95563e3c56f990115f93e3e54d8f41155629bc5028a69188e2a84c808cf50cf629e4506c18d3075236e3db873910263e3c458876f0c4a0b945064555801e1354c70801100d6034c37186e10d6e0cec6ef85552a3a236c9ac81d7074217d445d87a10f7a5b7c5358a69142a311cc2498412fa9236e314935c8aab0aec19d87b7098e22ec2fa929889ab555c035c00f09aa1ef4008862502c622ec46d806b057a4a1c1a388b10aaa49ac25484a5215a384cbf88aab0e921adc3718031039246541c194faa3cf3354a6f5195857a5bf408a8deea15b0af4458909f001a04742c786e328a600c402988f585de37ba2aac347057a189439c86e70e76384c00686e10dc604740188def251a0bb48ca406b91b6135400780110c4a1ef445d8163069623d40358aab1542155435b8e1b14d2311c54d867b2831155631287bd1176058c9c685fd0bf6038425484a505b2167c28e855480d7058c3de86251a821b84371806b2a2a003439d979c80d70b2c08e80a30062014c03588351bde3c746d892c71ca6398a6f7d80706fd35062fe85fb014612945b6d2711e7523d600884d50c4a003c3de88bb11b60d2c0b18d41213e23d435b86e10dc6319c0068aab154262b45b64c678e8a1464af2886523cd2db6be3803107a608ac471937f25b523d69c685fd2d7e60d246dc01109aa189400787bd1176058c1618e390676523447a88db24d65fc425484a5001a52fc0e9837924fe3c742fc865b271a147429d82d891b70b0c39d873d11b523d61618011213e3cd446dd14d001a42b4af244d5801e058c63388db0022135427582bd11622aac6f792bf0d6e2db457b8b0111ea2bf295fc0112fe213ac15e88b102c616445cc93a31c861d240e481d31cee5004459854d24c715148edc8a5113609ec14e4e4388a61144a554def955637bc35b8a9716db2a845b68a9a9bdf1cf46f7927098cf236c00884d509d60af4007816311ce427c79a94a10d6e1b843718aab1c862c7c57b8a7f159a4c5c018800d031a0f74667822b14e2319c96d4e43a3b62c0457e8af515fe00347218030a3b72a845b6ccf50cf62db2721d2bf28da08ac3f792db1a77498c3f44b6d95264b3c53948db8022135400781630c520d1c45d87a10f6e236c5558a9b15462a642328d3b168e2d5ca268b6d1c8534ee5518a991542547c95f48db857a427c79a8e87148d13ae15e88b11a760cec3ae93590392003439d970b268e63fc9ec44d5801e058c46d84d509d62aac54d8a9723b62a4226ac8db09aa003c0b18e3915360044a1a8b0115fa2c1c57a8b030cf65164a598afea86b00445559435157e2aec5598ac10cf6516455e94b38e761cf40069541023a02bc9e78662a86b2a848edd1af14e5236e54b8a9b001e058c26a80111a762aac31488db168e2b4c55d8b490e5650d246dc00f02c613540088d3b155619ec46d86b72a16386a46dc00f02c613540088d3b155618a42c885fb0bfa4e8c95a80a30cc60454011854d0a92236ca8e8a93286a2a4246dc7b724e21db226ac00f2a0e2a6c00888e7138652cc2758aab152e549c35b85911e3a1354a8288db157e2acc8ed92bf0fde5f3246dc2a711b552ce00882c31e6a427caa094b2a35f19ec8d755418dc61b841618031215a0032a59c01105863cd4a598f1d23b5541e00789c30022427c69d8aab2a0e1adc5509527153554f60069531814617faa93ca970cf62a4c667950b94d2311c7028a90aa0f004431485910bf617f49d192b50146029ca36800d0cc61d1408a94fc9d6f00340598eb6aa0b19ec55691af14ed53eea6f8a571846386aa6fc8c9118e5c9c3fc950aa95757f433154a1857a3cd4a38cf371162163c0065439988e30eaa1ac2a707360f741968c3b188e25c44f498f911915066a5c944d22162bfa8eecc0715fd476e84f8ba7307e003284fc2c9213d46bec198e0489ab2b5454384d51579330e6618d6491eb2bfc33d88f4a217231470294b90ff22af270dd75f2e42238a709c5fb0bfa386c25491dc9a8302fc65f8473174d33d667a8b090c2a29f267ac6130c3229fa5ccc5fb0bfa4ad46a048e78e7202fc40995ed235e5cf4af2866289d72c7c57e8b4d15a62a1455d83dd054e561226ac2a723b5062e470910b2972570a02fcadd1c0a2ab2007c4eb19ea2a84a0c80110316034c37186b711ce555c5358a6d14de26f46ff8a0515522a944238a9b152a3d345518167286a384c555848d001e2a6431285ff016634b445894231b21003e3d190430b16017c6d2861308ca091426a86ff04ca19f40078b9899eb00445548cf5286318947fe52c589ea13cc2a185a899eb13ac0c580d30d6e239c54c939314da37fcaab8aa5108e33d445a82372fa22a6ca1c87ef318e4b1267ac18b01a61adc27588e7154a211c54c9393002229b46ff95570dc217ccbe88a9b28721fbc67a92c595562a849628aa699eb3cdc39c8cf5286150e643f858b154150c639c8a2f2c5550761a39004a83300443148ce10316555a9dec30b146a5b1a473d69911cd4eb60628a7491cf3a6cb3f88e6a74f61945ad531795ee29fc1988acc871b0e345705177a62e2c0a615cb4516962c3c93c8b4889d7062c00891770c4a30acaab82bb0676) (ReplayFast.packedGroup 6 0x34c35b8237048e39941c98dd5001e083c3c34393801e0044123820f09a9091e11b820f01a61adc007863f0726342446d88e72aae26d43d08aab15365c0c551824716ae5a5c66a8e40848f2a8cc4b8246985f291c4588d912945239e0078393002224bc10780d30dc61b8419f8eb691b7003c1c9820f26aa555a1c9c237041e003c1c98e7b0f0f1e24aab45858f7e30721c9c20f046e034c35b800f1a0e319a11bc011041e034c37186e10d6e003c2f18f87046e189473284d5196227dcc888c2f11761e84ab38aab1e6e239c79a88b1148e003439080552cfa01b424696c3072629ac30a8a211512383c546439399620e4c4fb44d5aa2636b211bc00f0022083c06986e30dc208dc26a892f2aae0d1479b89b518ea17cc0188585115e0b040068519145e5a742a58ca08b0b3cd45238865053200340388f011ec6161413f843289ab003c7c3823709aa004410780d30d6e178c65889f7322234d479b88db19ea239c45887212726291c02a8aab072719ec7b893a71192231476f8395072619ecb618db7069e29ac53785b113b6288450285cf0a6a2e6c48689b3205e07d475e878710b6131424e48e7915e0b04473800c91b734d411b800f1f0e004410780d30dc218a446d88af11ce49ba830cabf158a4f7c55e4f7194ae308cb614d35801e083c7c382372acd236e79a88b109721d1ca9e4237841e004411b88db1a6908de39c88b109aa003c7c3820f01a61adc7b883451e6e0b048308237318e45bc3b383bb05fa0534c0e9670a0c30044007820f01a61adc7c384d50e7222c47b8906105823cdc1a286e1117617cc0068519145e588c23b876b17ee0bf494b9670a0c30d1480282372f02631a7b8d62f2bea5b4400b82a32d8619ecb1a8ae089ab003c7c38011041e034c37186e1067e1354617892f1d6f00c4098c29907f204c2617c03107f221bc848800d1e6a1d14473c519229209b4712801f003a20f226ac00f067e004410780d30dc61b8439c88b1214e0b144738237006200341fc8519145e17e426a48e780221ce445882c5001e62f419f820f01a622ec7e285f52bda57941fc84d5864e09f414287ec841f004426a86b7041e239c6178e6528623756658935f13ed34aeaf388c489ab0044107862511ce13540078fb51c2527eec498b22841f1354008800f185e239c10786b718ce24bc3718d2b2fe202cc3708aab1d6e0824af283f5053237541448e7113f6490cbfa854d1cb927ee1fa89fb06d60ddc216866111664ad42ff49fbafe222c49eb8f71116627ea6eac3f5107e0a046ea838323660df275bc2c9006222c41fa8299044e073c1448379107e0e0c6ead1e711bd34ae008800f185e239c10786b718ce24bc37186e12a2a1edc9aa88b7116a17d467e800d2bca1cec1fa82991f8a34ac451847705025fd4759963899fb0b2c08e803100a637bc0a592d698cf5ccc5378a05154245ec54d45919baa35c2107c00f18ce30bc00884d50b224e8c473892f19fa5fc475b800b059222c40e9820f07a60fdc1fa80b300624f3c30185690cc612345f581150d6a153444d87a1154a394690a8aa6841f2aac1bc8381070651fc83595fd0a8a123425c857711361e8454d8e51169e2d5c1078b129ca33944a6f4eb7925e003472188b11d6e0fdc1fa971a9d6f00347c7924301664f3c3018663095e5854baa4cfd802224bc2c887b7116e49fc20f83f707ea63cc01886b519fa5f2a633cc2f002213542c893a311ce003c73d95151346319c39d800d023a5f0433183f50a7e08c4a3f92da98cf545445882bd03d21dbc11b8bae9347153441c48e78022239c7328011001e30bc473891f13461b8c35b862509aa427c0068eb72bca1d1428c876304565a743f68cb113ee1fbc41f93da923f18942fd85fd0952129484f800d2bb25f1c1fa93f291cf30bc26a800f0022239c48f8c671346283684f800c93471b8c37090632f8d247e0088a0d213e247c40b97cd0019239e61788e7001e004465889a30d6e1b84371909f257d268e4738c2f213e268a473c01109aa30bca8a88e70a0e32fc165891f0dc61b84007906120c70fd4018506180221354617951511ce141c65f82cb123e1b8c370800f28fe00c4115800d06fa146432a8688923f004448f8590985f135400780111f0e341c231892f2fe20fdc1fa8c2f0c4a41849414c2f89aa0044007892f08c60fdc6838f872fe202cc1fa8c2f091a418a617c00f1a124e4c23183d31f0e30bc5919215164930be0078d092726118c1e98d030fde341c7c39651185e4ccc9d992151629369e1978da6a57f27dc01883f504565f1c00687450a322e4c3f687ef107e4afc5ad970727c54afe9a28b5516c22c6439192c0a4ff0044a8a93a32f823e3c05993cf0c06198c00681151c86112435a854d0ed93e3e016802b02360f2c118853f2c71268e008938d09aa003c2c8826d13460034506d7c7023a0fdc1fa8c4d0061268e72196e0923f1ad42aac115303a198a26ac00f07e60b0c19f80111cd2242c71c81cf040e09dc13e83811d6610ca035c0a90682247c734400f80d6034c35b800f00221354c708555141a236c5528a9513462aaa506ca0d0f7a005454c8aa11f1e33d493f4f8f8c520d1c7a08a6f140a29a46238a6b13b62aac5508a9b0cf6184caa2983b08ca0604a6985ce941b50747c7862511762a6c95f8a0d1542))) (q (q (ReplayFast.packedGroup 6 0x311caa98b7b0fde1a2416188b113aa1cec4598237258e147429d801f21fd2756008804505861b64a8a88b10e76275428e92c7046d275601081e9197a1dd2344c2c32a2a22c494c873b244e00c433083fd1bde135628e914509a9161639c8e38884300441cb80450d6e18e40cb98c314aa3f445548a6b144238046708a69188e29ac51095532bc62a9a1cbc39711a9065e65f909f0d120b2cc0e40458c7e004437783930b0a32c409b8421032e0d345d093930f7e30744da88e71d4216b4a8e957b008a2d3c55f8b13054e2752022cea11e4e16b4b28957b237628945888b53054e01125d0c7bf0a612db66338ba10ed916162108011032e0e4c00a85850cca1a348bd83d307e663645b6834526ea48725b6cb6d21f659448969148a2f700442c2961d0d221a340cb801507261084be08db7046e6364c5490faa2934a6c4628de72bde2c9273dd7f9159d16160cb858507ee0fd45de95150cb64fec0064585977a065c21086af0b0a49c473d50fb95262a94b289393205e2896aa98ab314ea2adc5128497233140be15382e896db2b7456282a716d939ee5de95151162197432d920104120af408d811506ee39ec011800d29864fea73dc0210a822eba5b6cb5b16c22d7cae1872b205d16165de82368843065c008839316da108431f86ef196204dc332868d2c3a51fcc0f858507ee0fd401890fb0e8e39ea87dc3d3285261a4872c7ef107e5b4a2c2d61d303e3ae473d44218c7e0044377839316da32c409b8197177a4ba400682c90b0a239c87283d307ee0fd401885172cde197c5f387ef06d220fc2b6871b034a1084c7f8f2705ee3a840688ab3157a4ed455f4ea19d422cc2872cbbd25d20034164863f00221bbc65881372fbe5f0c75c85470fde0e0c1d387150c723c9cb9a8a1512e6387c831c2a726a13c9e5448a8d02ce2a1a5b6c011032e3c9c5b64f7187ee418a793c5070e721a44b0e916f044a50a4b2186572c713b7e76f8e009b6f079caaf4d3594aa43ec940972128aa5cc469a8de694ab2cdc5ad8b6116322c1c5af8db715b9144e28c92e92c3a41acb21419780220e4c377863f0a2632c409b819711ce2954abd8e37250229ac54c939315461194a914a5594aa239a71bd72128aa0f747b84a558c7e1bbc6588137213e39ec165811d2f822ef445883d30cca38dc2c7838314aa015402980891192297452b8a1512fe308c70f8d51207e238273dc00d0e8a1464974868d0916294451798770979065e87280110726144cb28957b0c7e1bbc6588137032e38e473d83d307fa3c9c470833b14d2311cad088c507061994796865b27f61d2273dce3921ca144cbf8801107260b0c31f86ef196204dc8a4800d03a6073c1c083291cf6242a8a4d6512af6114c32d8665118a297451093932a7e46ec55250e580220e4c6c8509191c229ac5348a15188e387c5bd86318c622c027b8c16715fd36461618f35213e003408e97c10cc6145ca5f45138022144c3468d91032e42448728407005e379433283932a2a3dc2872d09107a60044289868d0cca0e4c6c8951521ca4a0487dca6b14d228846238e01292a3814aa950e5867601dc90e50918022144c3328d9107265f04a8a82371ee3003439d88b1054a0af47b84d3594ba34d45108acf232e2b2a817cb3716522c642d687a731a53dc69c996511ee20ba4b904f7195563c9c2e08aa91a6a3d8e3f994b88b235c84a2a97310b22379a793d65111c229ac5348a21188e3804a4a8edf96f6554a75bcb0515922c0c69a8eea9cf70d049134513aa2a197408a865b177a065c008800d0a2614342d3871b034e375631c87149b6f125c3d3923c846f545411b8e389b2300441c9873916da1a44b0e916f2c8650a4a8a851930b92db69748bbd16d9319e3b8825b0ed9065e00883930f0e046c377863f032e32c4473813718ce3c9c69a88c50cca197269aca5d14ae28846118e0119cf59446734d0982365e4a633c02d005600441c988f118ce236c34686912c3a427c112800d25b64fcc946808698cf00441c9857f11e218fc3778197196204dc3c388e7005a00ac31c8c670cca587484f8225001a4b6c9f9806d0706015452a4c6782de00b4aac90fb0e2d04de5ad8b55273604da52accb114aa2be457a8b0527d22bfa52ac8c914ba28541348e1e91cf36dc56b4269854e0cb404f4137826e2d6a0cbc01107261e1c08d802d11ce065c1348a5507a62a5cb288c6694ab046cbe080b702fe1c3c32e426980220e4c3c388e7005a00ac43a811b02a61bbc478820b0afe0f4cba08a971e521ce431f82c9045a43943f3837f03aa1fbc1c181d70ece2aac4638a5d14ae298c4b98c2312025db44708c63081e41fc1348dbf0daa2b3462a8a768aff23c408d97c10afd23c6015802d11e1065e008839311ce046c01681972ca229541e98a9718cf23845358a691442311ca4a97930cca1a34348961d1c0a23246f280812aa60e0c15e81e705f529561c987872f8249c445882bd23b1236e08d865c832f00b401588750236141c46d819702de45bcc21802291cf004431c802d0336514246dc02d005621d408d87390a0e169c38b86912c3a45bc112942930791e1e08d82c307fe4514b0e979289ab007c1e843938d1e35e4610937b076e2ea42a38bd70e361c54b4a8639034d091e0168f52846f1cec006420f94aa5a3a008c011041e) (ReplayFast.packedGroup 6 0x22843f78d4f15323f6c8b48dcf1b7e0de415282e913ab37544ea42e9aa3a1994c7682e91a6a3cc423298a91e1d34d6997839b1a690ba6b90973110a20ba26dfcefb17b6002c0188d858976136a6a7d6b11e011d3e11a8045002249cc9e28cbd2f82121c08d857f15323f6c3a7834b016e05fc45c870f2f251d3e00892730afe046c55587a10c72066c38c817f0e3a1994b0e80890afa451445c8663054a0cac27c874f1b0a08dcaba8d4f061536163a78237265e0c2c7988d4f92fa284ca9c474faa3a5c84b9888510e9e33be2d698d2997b004493997c10586630c3c38c91006202d42cd832913aa2284103906b1d9d121e11a8045002249cc65e98c919de101c016811b1a9e21dc478843d090e563400697a32c3a4a34c0f4d4f857a52bc2d0928d06fe4f74128961d173e20ea677c011008a32f482d82bd046a49ccbe08c9119de2f7c018859b1e22218c4ea91692c3a0204acf4cef857a3b9444e928d2f6e20ec8b4825b2df932f665e8ec3008a00449398235197a2aac3c38cef07a600c42cd94af107e218c2b9813d0cca4cbcaba8aa70ff234d41cd98ec9a6b2bdc5808af915ea4ed457f4cf3966e2ca45ad8b55276a2c62677c78705865f0405a83290d02081c01881151d9e166c6e783d104aa229265ecbcd002108de5678acd1596182411b4c91853a092c12a837897bf00b42bf887694ab5874b34474f96662be455b8b2f17be2cda11bcacf15ba2b345648ad715962b545568f7b092e11943d29390846b004402287b7046a08dc36c86db14aa00c43a78c9123ca09e413f8c99113a20a4a004c9199220454c7f88352b3e008c2d08cf31931324615e8dcd07024a3413a8c98974309e44514a55802214ec02244d580163f1211bc235008a1edc0089273046e1354017859b080e5f0429d89d50d1a1a44b0e8db71d85275638d979f0cb913560088045046e135411a853b13aa00c452a868d0d2258746f28db694ab2ef452a919503ca079c5d04227977a089c10e8ba1acd2003252ad28d0762168491a49d58a761d3e3db8ec28a771edc5e644d5817e204caf697cd1a42120c2d087150c7204f211bc7b7002249cc016802b116a08dc46d88770d221c3441a889a846f02fc478857f2bda3484aac4235808a1edc0089273319222d445b8e45046a1b6436d870300620ff411b84d51c3a33f226ac2c31c7208dc39d811d09aa4b1a11ac011008a630c3db8787046a00bc2cd94af0ae604f434686912c3a20d445282531cc62fbc14ac44d090508d6008804524e61e1cb2f8133af8208da022c011008a0a4406983110db21b6c5488cef0266063c3c4819795d62bb4578816715e504ce008829106222a441a280d30db61b6435b8d0713aa4dd49c98a9b026659449e29593032e08d4145842d07a623a45358cc9153a16b4bab96ad23e629ca11ac235166a2ccc3f98ec8846b59442d697572a4a445c5358a6d199237fcb6a853a832f2a6cb2886af272608241c183b9046a065c145828907a623a45358a691992311c54e85ad2eae14ec7759524832f065c5988b3516661fcc8ce4197aca216b4bab9525222e3aa453587f3026f332429d41338e7204cc09b819704f255dc21a81a322dd065e39c842f085a068c13d827522de1f9a09bc40910ea324421641338e722fdc1dc8511103a50b2022c011008a1b6436d8133026e1c14346961d00620a54bfa41378022011436c86db0266108425e86b70dde18fc9bd8197006232c447383f52d7a04dc75085ad17423c9c8f989e3142630944b88e1f21f20a9c0318d85065e115c4f482df07061d3cadf822b145e3ae44c44197802204cc02286d90db6108435b8197278a5af44ea941b2ca24e4c554911714d633245109553153a16b4bab96ad205e4a2a4eac349034a18e400a92a6879b0d240d283cc92a7051421a4689869262da210cc1b07e60cfc3848433121609dc01841338022011436d86d90d6e1bbc31f84210cca1954347961d026600c465881370d1238f44a98383057a37ba344c2c3297e4512099c01108421a3cb0e80450d221a3432986550e061b6c36c86b70e961a244618133057a4a346f7803091871ce4112916f0fd51a261618fd518f622e48a280870632014c11b4421808a1adc21088c313aa32f4658957b11ce29547508fd10d1216b45358a69057a33248f9853b1e4e0d1c9c997a1154532f602286b713aa230c21088d50766161e2c38a9a944b18e490f49d5808a1adc21088c30022270c31f86ef196204dc4a98ea10b5a239cbb68a6b199247cc79383470c72353a4a9c8e719625db47508a6b14d216b450a8c471c3e0a9c4b5912b16022d3c5be8b589187108400880450d6e1bbc31f82c31186254c658957b1d4204dcb99868914d629a419d8a151992288462393930a764c94a9f49539186011400888d511a2630c5d48541258e3ccc35b82c30cc20da419481f127263842461c2c30022011436c8f35297e38e471387472b6914ee5928b572b2e2c52099ca552eda34d43448a6b14e2170429b9407118625cc4bf89011d6e0f74930832d1b7e06cc20892dd03be04cc4a94421808a1adc210853b032e506cb998a6b19922aa454e97570b5a4a2c6fb8a988d135ccc5358a691442311c76f453b846e14ec96398c92bda5fea29dc011008a1b6436d83970842161435b973314d62884a4a8e0114d2)) (q (ReplayFast.packedGroup 6 0x4f40fe823503160a4c13f827907ca10f43d094b50fde45a44e086b715462a647ed84652a4629ac70d49c184fe0af44e092db1bde5bf412d961d0e2a1c6c31c979e93834a341b4906b0a82197a4c4d5c319e510f67aa843d2f521d14946898887cb3b9444e928d28024b6c00e8c2e852700bc25e801105d20e0c94685a117b61adc14987a11942547409bc3e515462a647ed8465153a386cb77813714d50f9659b8b2916b62c64ae195b885270044174928d0b420af414942e9857a37341bc8115023a4d1cb7e4293805e12f4451889b04ea0f941bc8383155608de54c8fdb275e2a8c23295aa83fb04f4022801124e608d40fe883f10ca0a0414382852a3a27045558a991fb608dc6808ea915a908de551911714d6238454e97211c3e4ed20fec13d008a0044939823510f207f435b82e907a60ff413c828304fe2aac6ea87a111c629ac5348a15188e3844a5a95cd0afa08dc54d82931d6f445c54c429384c200ac017967b0fce2e4c390800d11724b6c19583831a3a238c5348c47119214dc538890114d6332475b8ea90d0a203c1498b012b2e2be2149c40f17360a4a708c7a1005e12f43f788c7070655d496d8e11153254e47ed4e11af52122c7ea4dd5802234d645187078e0e22d268ec8e319aa231a174c1fd0d6e04f401784bd008a0044939823505d21c1c45a87a11942347411a86b700220b0cc6197f11e660ca40f88e1085d307f435b813d005e12f4022801124e608d469a87a119420ba468ecaab15323f6c70d911714d50ba693982c331865fc4799832904fa09dc1bc838105d22282650c22b2f520f94650983d023a347269ac8a3113609d414b83e522d220ec6e785410a960de496d88af05925cea1f2c8171e02122c08a83e51a39270616198c30652121e913838083fb04f4022801124e608d424387a103fa0f4c1fe827f155634d42be9599112608dc4e08a991fb62a8c88b90fb152e29ac40787f9101a459463197bf158127062be802f097a00acb3d8a2f0fce003439088af023a2ef496d866507062a6c75b8ea91d86119402a8053011227045808af91baa2ac24e0ce35157e2adcb8f89c09a6b0ff41e994b50fde353c54c8fdb222e40ba0fec4870f4204f401784bd008a004493982352f822f6c44c85a12b3234740fe8aab15323f6c88b8a5d152e34d4332910a9a6b00bc11382890412002c6bb41fd808a004493982352f8204f401582c331862aac05a83291c7207c413e81fd0e92114c1bc865b0706199469a88c914ba288488b953f1646624cc265117942a2884a9c953e9a6b2c4c5859895162a2c449e39661143d2f6e4ea961d043a0a5c450828920d63b3c1bc82c30411121e09e8045002249cc11a848715562f6c2be8d3507a609e444e87ef046e353c54c90fb1fb508de5648aad274a08da87dd51d1d5234042329543205f2a5c5358a5d16f64ff44704fd5805600bc5178819001a07bc3a392ec9a6b00445ed85a1090e49cc69a8edf8e1a22d269ac2270cba04540118297113a0a246e78ecf041134767b798ee97b7228c14b961d13a9121e01592730586630c1fe97c1016a0ca413e827706f20e0444e82e9822a373a09ec235008a004493993c5090e04f415e818b05d2223c5ed84072f8227543468691251a3474aaf4bdb911201fc447802d17be12f443b816f087a5ea4517871b251a0034c0f961c85d300440228235027a062c9e2848705d216842cd8031251a0af408d8d0906fe1a44b0e9347044a3794b7e42e9857a49cc1748bdb080e5f0464889d511421a34348961d185f096caaf4bdb857a00b45ed816f0e361c7434686912c3a18e44598de52abe0784abe4bdb82360af46488dcd228a0e0445083b12c3a2f6cb4a42e9887a5ea46a7928d11425f34951829c83170af400898c3314a0cec9ac8e39039230ba09ec011008a49cc9e2848705d2062c447813d080e00b40b788770e361c7447886910c72021c84f8cbda7e6003209ec011008a49cc11a93c5090e062c4448891111e20fc17483d30586630c3c38aab006215cc431813d0cca1a34348961d31ce069c05a871d11660c9494c81c30396097c1c1932e83170ba4008804524e608d49e28cbd1556101c08d816f03161c6c69a86652c3a095c12a824b06fe22bc3f38a991fb62a8c55394591549062e11a8045002249cc9e28487197a2aac174840702f2046c1e987a10afa224c68486652c3a1c3476f8a991fb62a8c2329543154a2974535818a9dbf2aac11287e70e4222bcb0c88b906fe01541958383046e3b0c57b826915693b0e75b8ea908ca2a5c464826914ba2adc4ed960e9d532cbc57f8ea915793ade5858af515663aa62d691ac9a6b004438d88a10cca1fbc6a78a991fb62a8c95e8aa4997b004416198c30f0e00c42cd8d3511420a7412a801d049632f269ac59b24e61e1cc6182c31a9e45a46df8dcf197b069c1bf871b0cae136c71c845109750ba6008804524e608d49e284870f425f04174888f17be27543328cbd155600c44318a991fb62a8c2329539143223fcb078a9c997b0b0cc61874f9c7202d419481cf040d0ba6008804524e608d49e284870f4232f4555874f1a6a0a7412b889904aa324412582a519662a647ed89d50cca0ba455184650ff2550c52e94b89c3f3d94b9883dd25e534d60088d350b3600c26eac2a7138134d65558011278a) (q (ReplayFast.packedGroup 6 0x239c6588aab1d4216b42c384bf09da144c83f903f16f60a9c52e897f12d615942f2c723154913b63f795770e423aa41058803235a2b0a25fc6b70b5a0f4c203802d023605e443a88db0cca587411284bf0a26231483f903f14ba0a9c71a91650736276c4b9897f23a60b6c2f28d87305a159225fc7ef0fce1c8445796191d520dfc02a820b10060e0c1348ac285271c4406183d30022011431a87bb01a22aac3a78787250219945358a69155234244bf8c47080e2a6c149802f04fe209c463838325b649c4c0d800b2b0612fc3c081e3022a008c2ce847d09d9209e2e094070fe657bc49e8b028e9f1ce41e9874f050e09fcabb87ed0fde207c8b785192c3a04543c083831a3a1adc5cf474f8e72101c36d874f103e35d23c3d28114d2311ca8747819bde4b6ca07474fa8525874684471181860f4c008804507fe0ff4388874f0f0200c436c8d910d111e0600880450e221d3c31a80c307fa0ffc1e987bb0b0a2aac009928114d2311c3c088c50cca00c436c859709ea1c5c2b7979f0cbd1e0653589db280e00c42cb84f708ae1e043f98b27166a43e45464781964a2ccc87c8a8a8e23630c0084689aaf65944555851391c229a462388c72aea082c1cd8a9084175a1458041d5854e3e62061c1d50d12136c1058cb111ce2aac71b8ea10b5a161c35b80c30a25161e4738aab1c6e5db45358aa912fe159440181671a3a2c041cd8abe8acb2bfc5a7893d1579030e11597c101863ae41bc800d115e14649748de30fda199487240c3af8208ac061906b17262832061d7c125d22f5400680c30e8e3d847b7420b8d12136c008839313861adc2c341d58d12136c02280110aca32c4473820b155638dc75085ad03aa144ea8e928114d65c7c4b541d5854208dc01886d92f82144c1648eb9045a1d1c06181d48a27165c36c800d03da128c3a292e91482144c332961d107e089412f88e10fde335a344c4db00220114344802b3186004c3a787812ca21c447cf80b48e231e04abd802f002218d416183291c7207c413e92df24d61e843884781858608ac79a8381023a28323a7c6350d1e23541db8ba90b3a43fa388caab1d822a92344c2c3318615943c380310db25f043a74565a78a0e4a26dc0111a4e011221ec5970e2d0f968148dee872f2be45648a7b052b16b48f94293957e5a245ab4271943a373a09bc13716e908de36d857e846b587428e84da827b0b2c653413788e60032068c68f072d030e50389831b610116008804501860a44069831115221adc36c86db068a4d540c78ae515da2b8c570803115d618243d287230f025e5c80040c38022011409b80c3057a3c841d3834505ee03441f9935504e2005434440d1874e2e0421781a531fd030e09b8045002249cc09e83d307ee0fcc1fa8235002a2aac1498031278a2a6c2cd80d110c6353c06181fc81a34ebc14a93fd104e2ccc56c80d1151508d600887b70062166c36c81fd03163c4441488352c3a068c44541fd8b361b64451829b0846587438d413d808a00449398137027a00bc015856503fa2aac11b8a9b046a20fc43293af052b547454c83e5154a54e45088c0319822a7211ac045026e04f40fe8011005e00ac2b29273046e2a6c55584bd053208d43d08ca1087a1fbc55388270e220a540f8820d0511209e4288aa48e232a64a8e871107ca2a94661953887cb2cbc2d68b2f169e2af41f28ad48e232d5c59993b516a1136e1b78660887b0a6445085a128fe5fd40d1870b0e22008c11384da846f0cfc2108c592f8202d211ac2991dca228cbfa8713116907f614c80110f6e3264bfa81a3106a3b9c45a413d808a00449398137027a20fc0fe823515564f145ef80310b3615cc43182370f422224448807f021651fc21881a300462a9c26d820d15360a56a8e8295153228ac21e87d089b75d2c811443daa3a3d943fc8b2f169e2af42d683e5854e634a11bc045002249cc09e8137278a2f7c0188573046e196c10988b4852b2a8c6808eb6846f3c0c21388b683fb00443db8e4510ee166c36c818b19323c44a3f8edd1069062e14d961d0e3610a445b413d808a00449398137027a00540c587a1046a08dc14993c52f8202dc758803101861fbc8b48dbf03fa51fc1bc82a5059200349fd84db091a2a6ca8e8a99052a2cbc5a78f3119dd0a565528aa710a24eca0fec0210d1a07f2061c59b018601fcb0e96690e3612ec0d1980100450a4eb7286db079908debd497df115e4f1486e857f006108d6161833f3186316419092271371062e008813d24e614c460e93c52f82062c05b8eb10062166c451889b0536587441d81fdacd214246c2418ba78a15fc018859b1a9e226a09ec01121121edc298813d0b4251fc0fe889d03160a6c50381e905920de20fec5a128fe20a441a88972c3a068c08a924502a1062e3db8e63052a1dba09ec8a311360a6c41388352c3a51fc0d1811502a21c6c38f842f2f26020ca2186d919f904de022801124e608d409e81fd057a062c149886505020a1c13d951d06f20e0c94685a10d1a275435b82370f4204da11bc8a50fde08dc4c442938022011411a81fd031604f4130927305260f4c13c827f07ca1e8421e89c10b42224c9469401047259340eb8aab2a3a2a8c54c8fdb17fe284450c88fd184623fc52f88e3153a56bc63185ad0c121b4c983846117392706022801124e6) (ReplayFast.packedGroup 6 0x22c45d381332c6e38e434c8ba90a0e51041e5848d043a136c3cc883f04f62a6c12f87ef093613aa26dc21d2012199413b825f0fde136c83886890d5f2c9c4218b248d1334445548843162a2d4423289bb1bf5136e54b849b95422a6c80484db166a4a6c24d8ada89b7402454e84db0b5a126a2cec79903fe072cb9780308b231e7c7af81cb2e5d161e2c3858f954e210c554458795362a5c5508aa720122aa454e84db0b5a33442c3893114d50cf634c8ba9175a1a6c5c182250679126e361849a8b0f2cbca868ad51be62a1a2b2c8431abd141e5d6844f0cae1e5c5e8887289d72bfc58187252165136e5668ad315962b6456a87252581126e665849a897f37ec58a447796422cbca8690be85232e0c6f141378f364bac3cb4133808a1cdc3d681331c72545445882cb001a5304a204133808a1eb439b82912f8222dc099802d005e0c441e3847720ce04dc67c8201038621ac7a7834a88ef01143d688b7182e18f432d83471f5a3c749564133808a1eb414888b72f821cdc105906702665c5c1a54293894e11cc517420b808a1eb445b8c170e6e18f41a38fad0416002c7e288b108ee0a4a228c00b2401082e39b84b704162fb2148c0450f5a1cdc1488311078e00bc39b835f0cb50f1e2b9856f0f2d0d7e34c8ba91c724ab2188c7990aee1e6a148c04505221eb439b8311175a319c239963a8623197408a8c4b0eda236423e8ba8852301143d68291008a1eb439b8699175a38e44588c670527120cae2944085231cdc5de865d022a312c3b7876d1e125714105d8b30f35065e2b4871c831f0e6c54b40d3892e46fa061d8951625028e1059574809b00843468b9e808b004402286d70c46034c1c9804d125e306c5cc891f1c25013600880450dae034c31185fd27960e4c06180a3057a22c4228818f095213ac02688e71556065c55196510e2262745534197857a51c2026c8b1197e0134938418f80221b5c06982bd2796188c74792b50d1a1a44b0e8663251a0474b1096fc81871b5c31185fd2796399445a88b91d1e4ad43db961d0cc61d640618b9901ba1c742cd889311324b84bb388b081871b5c9e58e65256a198c3118e390ff64b84bcf859b0e39028e00880450dae034c1c986230bfa4f2c0618cb120c2063c25484a501461abcbf8800d059222c40e981cf032e0f4c344419785922f4c1bc838104aa5d12051c089213e364400695d911ce5f1c165811d01464fccc8a82a707a637bc185838312fa25c48318512831f011400886d701a60e4c9e5848d0186063cabd8aa31556623c552418f8022011436b80d327964ad4331811d0c463a3cb0e87590726030c658848d213e364400688e71c862e4c3f687ef107e063c71b9090831f2c645ad93b316a9030e36b93cb0c4654540618d41094a4534ba08e128187545436b8393279612343118e8f256a1994348961d1186198c08e800d24e2112471c8c670f422aac2c88786808b004402280c30522034c1888a910db20d143c483c706be063c0cb40c3802201140618293321a1ef47f086d91a4e4eda149c0110186011414982bd1e420e9c1a296bd24920d7c21a82f7268e0694c7f837e8527004406180450c6a0a4c1fb83f500621b642cb95b08527136c00885650db6030c022863508c61b640188507106655ec83088b5117201fc1a48293002619942c382c9059658dc041800d097e59540d192848b0f1b642c392df1161161ebd784ef0b3a51fcbfa827506f115960618011008a18d4c08947f08c65f0426d8507106655ec60d9061116a22e4b258349052602dc3328eb10e2a165c01882272e99144e7938a8e8a0f030c00880450c6a118c26d82370a0e1b64018822b0a261fbc09e86b71836239c8308cb111720cac1a48013052619942b288af0592003428c86610fda0db413d84310302161c24697af08ae2aac7938ea10c1616b448190f88b0f41844738aab1e4e3a84049860b00c616b42f8892724611596bef8f350b3a152c8c94513827a5f0cc17450780220114061863508c6136c83097c1302251fcbef8eb9001a22e49748de3069219943f7829399622aac75092511e4d030e00880450c6a31ac06140d1a3ca2e8420340c38022030c068829309db2aac174caa323ea2a92149c68f07662352068c0c30a260a4c1748045002203442768a1d0a0e4a3441c8db704a24b6a283c011008a030c289829305d213b43468541258e161a276c7bb057a209c39e927132360d7c08e90fd075e079c6f7907885d300444e182e909da141c946883d003a607c61745078d1a1444b4a92c723ca101c5f3827f001a1d143f644ed857a13b43a38745001a04742c786d90db600c48f2827f1a7637ba174c7390a0e13b440f961d280208ac3ee9695080d0a4e28980c300221594174838307664a341d788e715560a4c55195a114ae308c388cce704150a4e3468aab0a224b1c38887ef11ce38dc14988c70d6e295cb348c23001a478447047118a224b1cbe792090019159628980c3008a159438848278ede1db40f281e708fa48ea3a7c72b0fa11c4615e801132360d7c2c38007023a451487e4587857a49c445845658a0e5eda289c0c3002260c402244edaaee50a4203961d0db62e7a25fc59d0a1a153a149ce371a39030e00880c307a60a4c25f86890d1e23544688ba906d22f6225fc01101861c4414983d31386))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec9e880550c0a2a6ca338d11153617244eb89dd184623f43ac8b7520561194ab48ba1954e2e7e3f88aa896eb31c44eb49c18a2e27025b9c2c92a560112520c72510860d7a4ead57b2ae639bc4628a570912308c3ac88e111c61194ae09070938321ac5f34689a6da1a22413c2c90d322eb45d4822184420dfa344c133044e5fbc45896f30019089e02282270e7e209c344811d048f616c6f2422782663dc4113804513821eb412389d50592002c02297170b564fbc0f78021274635da4eac04513821eb4123822705920114b8b85ab00624fbc7629228938304cc12382c9044e0114493c78707ee16aa02fcac915ba5dfc02f45abae2e3d4a123c1331ee204ccae580452e2e04cc12385ab0a0e089c331865d0a7e4e8c78e851d07b6113c14884da8b5701143d68227026616ac08e8375001a4ba41368b928b5701143d682270266198c32e853f0a3209b435a9577029a32f2123c227026601143c385ab11b6046cb8b82470cc6113c5d345ab823616aa3c3c13719022fac3cc45abae2e19743318f1d0a7e146435a800d029a0b2c6f793f2844f01143c38133008a24c41134507850e21ca1afc7cf2f222382113d7ef116238e41b9865d0cc61a6c113800d089e136c143829185061e7a113c291001904ce02281330f62058cbe08507227a33c4498835f044d141e09981632f8201143d8913d0a0e219c3cb84b11e7515562328b0a8a0f058cbe080450f62141c1af82c91a5200c408d837b183a22dc1a4842728550d7e0b197c1008a1ec41af800d097e4e8c7c781370062129c14c88691ce1141e0b197c1008a1ec4113800b059234a4018811b228a0dec1c081c503961e6c25b8507029e1972283c3d1264e141c1a380b71785141e8ea8e76844f058cbe080450f620d7c00684bf044e113c1e5866310d204543cc86b504ee15342a2889e897f196c32e811b026e113c006435faf8215fc2aa8f00844f058c9d180450f621e6c3cb886925d608c408d97171e3a0df2099c0450266118cbe08827044e0d7c01684b50bf6180c3148e3901650d7e022893106bd126e5a48b5d097e2d421afc0450266118c11397c1104e0d7c2d5938d0a0e126c32e45abaf8201142bf826d0cb64ba43eb984686bf118cbe087ad2a2a126ca60865d0b56236a113c0450266118cbe08827044e0d7c493936d1381270e25593d09383209c022800d271a26ee2588b72924f00bc9d187ad0622249c4d1876f0eda070c2a482312c65249e4358f6f1fce12c40064827a27a01121afc227008a04cc23193a32f82209c4d189bb06be002c16489270f6a12dc4c1859106f20a0443949278592011423193a3134626ec2ce88731ec20a041bc83a703dd0d7e41380450266118cbe082272746268c4dd957b0cca00341af87b5201255cc73788c514ae29842448c23140a1d642328b1b163e2c9ca9b923886bf55ec46d848d094e40241af95731cde249c72049bb8f5a1dbc3b688db089215245d3800d28fe3bc2413c227008a04cc23185ab04da15fa2d5c4630afe45bc08a92590fba198a113c133008a2ef43448227104e00342d5865a93735ca4548498996922ccc5af97272409260eab98e6f2af60e0ca6f892794ae1224611875908ca2c6c58f8b2726ca2c923accb0b161e2c5c9b28b148b5700bc2b985090ade35f4a3f92ad0f3d0d968318a8486bf0d94592422782662ef4022865b0cba046c1af8031044e260a1b2cb4916664cac5af4227844e4decb34844f0752236c1bc87ad2c6e20ccba4435f82662ef49748dbb173d04ce022813306be249c1b297c104da4e3489e87591e1a16aa498c2c92a551d66022835f06ca5f0489e8133271a249c136857f0b574db4283d3a3001a530422a853f0d6a4964a94823086cb01141af892702661a645d48365096a17ec30186251c3a44f42d543658d320d9439f875886cb2eb434c833d1c7222c46f282c9174e126ca6083650a0d249e5de865d227a126e4588e3905925304afe435f808a0d7c45787410e86003408e97c1177a45145d6435f893600bc0168133008a24c43da84ab19f215b4493835f2f8226240058d1327a126269c68b7486bf249c022849b005e24c43da835f06210b5e5908b2f168a543455e8fbb05ad0ae659082b9168924c624d8133008a249c2d597c1126212c44c1c00d174e54aa498c1330b5600bc016963b27f64e3422a45ab808a00bc0168699091622c416482cb174e61dc25893fb0b55249e24d88272c75240e8268b14904f00bc01693fb0cb5161e55e82a715a9126e022849b2f8244f424d8133008a161c13688270f6a15fc48148278266126c2c3826d104e55ccabd8665118a295c6118e6f1c7222c4ba382bd2bd61224232891f9e2e2ad2413c0450aff15fc91480308b0f126c02288270b0e1ed4481c8db094e58ea46dc79b0f2e0a1443945878b0e12dc227865a8b0f126c09988272af60114b1d96691c7222c432e801d054a0af48bf94f71da20054a20858726ce63a2413d7c1008a15fc974800d0ff73dbc3c4c86d0061126e022849b0f0f1cfc34486990eb3379489e4689808a2ef489e449b808a38e44588ba709361ed432bc4a72881126e7498045175a22c45d382c90d3204cc5d48e390916126c28387930f22113c1e5821d0512095c4694507975a0cf422a865717a2136e43991cc89373a4c19e8045175a) (ReplayFast.packedGroup 6 0xcf44398691239a1eb43da848d089e426433286991752469410682d6867b0cf462f4691841638e4099826d008a00ac24dc873239d0b5e804974705ae29ac53489bd199228a414b91d108df126c5924297966a4a6c2f4426d808a0134bf788b104da003401886910dd65304b18952908de2f441be8bad052e2ea2237c0452fde195432c846f08aa2ef62a58d8a8d231a3c6bc8ba92c2a0a5e286866084db003452a81370d1e113c6bc96150cc1082e0228931008a5c5c099804d04161eb434882970b2e00c408d8927001a146484c826d0fca01fc3c88a2e96e712ccb1d4691808a082c3d68133009a0a5c99c8597a45221b411587ed0cb214646cf8780852f0134022820b0f6a1eb43d097170d6e38e45488aab052e5684aba957b16f62bdc2cb97468523141c148439395560a5c463420b8266013402283930d2222c4165800d14aa1b8c10584a708e628bc46d4a558dd6530409b4691872604cc02680450d22295437581370f0e5f1ca604a558d220e4cb8b804d023605f4493800d0a3242641368f1d0fca0dec41f82c3116a181428c90990cca1b8c35b891f14aa123454e85ad1be92956a208044924f05ec0be8f9a9207232440195748f131bac82f81368d230e4c099804d008a236c348802b1e72091c3c3813d29811a460228133009a1adc018811b299a05f4ba38a69188e1a44381cba70d6b3f7c1c04691aaf6129c2279573313242621c9c0452e2e04cc02686db026e1e1c99c84db048e0e4c09e800d0aff11247e244db90da08ac3f6813d30390e4e0228133009a1b6c3c381372e2e00c4123813d001a1124227827b03da38e4419957b009a1adc14b8aab118a568433283830cc2097c08a80230e0e153a13dc27b04ee1e6214bca5718465d1a123c27d05021e620c5c703116904ce0268045005e5cb44588e39269101360228133072601343a087430e7e062c3d8829709b6091c00644db801a219c0fe97c0852f1cfc14b87b1005e219c2cd94ae831704cc022804d0e7e1cdc3a18741115e062c14b8393008a00b42c8800d023a5f045de92c307e61a446898f2109b60054c6c80873199062e022804d0e7e062c14bc2472279062e0998393008a013439f87372af61d0c3a0802d005e003408e97c1177a198c1e984070cca15cc2b7818b0f421ed42bf912d118a2aaa0c5c79d062e22da026c133008a013414b87b110ce166c1e388a31136095cb0e871b0e2a197c31c818b2f3d16ae55e8b2f15aa37c45434597aaf629a4bb88c4708ca2dec57a429796e60a5a2c8c4b52795136e2cb89c2852f01140268133052e0e4c26d87ad106601fc4dd963a8aff40ac54d957b1556231452e8a153115136e022804d005e0c4425fce3904090a5e28b886b30d6587432d404d8266011402687b109b60a5c0058d2900620f2e08d9166852f04cc022804d0f62136c123800d14aa12fc14b83cb089e15fa14bc7b1052e3b7c687457f8b22011402687b10f2e04dc3cd8869023615fc16193488aff15fc1bd4591808a01343d8813309b6091c25f800d14aa09548358edf114915fe1ff820489b72184be98423844a20643f342378592002c003802b07ee21cc2c8404d96e60132113d2d9120501360998393009a011411b87ad10665c5c12381ed001a089c52a80212e920ea4018811b2ede136a113c133072601140268247001a08dc3d6971703da20ccabd87b50f42089c45882c31556136c08d8377006215fc332961d04be0a2c55488c514be37fc52e8a15110240acab48a9b08ca108a2bfd6690cb6097c2278f0a89b7091c00687ad2e2e07b41c988330cc61974227961d09b60874b26837c844f04cc1c98045009a1eb4abd87b50f420e0c45882c306da2f54331866509f22aac4648a5d14be2854516857f044e2a8c5f09730846f01340998393008a236cb8b82472982003425f8449089e129c332961d0796198c01587870b56319c419823703da5d2211bc133072620cc022879904f6587410e86652e2e56ec0228799107e00ac1c19615046e0ca41908341281916ae10e971704ee080c7e2957b106607b4688825f2e920e0c11b8aab1192297450a857fa05655a454d8465162e108e4218b14846f2a6c555822728aa2a7455193e91531013602289310099089e55188e114d22aa46238803118d013602282270f5a04cc1c9804d2fa608dc2118bbd303e00c4835922888471e24006851914a108de4789742844f04cc1c98045009a5f4c11387872f8215fc006881f0a3200c44368a50844f04cc1c997d3003a08944788237001a56341e9981f0cca0e0c5d1883f265e2aaa099c045044e058c09987430e7e44f408e8bbd048e198c9d1802f0a121ad2123c11d048e2ef2099c045044e1ec409985ab000e002c1648d29124e00b44338cf1062233e43cb82010386072ca4f8015080e02ec79088a30846107c20d88bd06fe63c431e4927808a089c3d885ab0592058c49381328d131a245944bd9803e3c6a344cb4d0c0e2cda2d5c045044e1ec42d58867078e1e5c33184b12b6516ae1138163026601143d8878707ee0ffc08d85ab0cc60b2c006844f2881089e0228227005e1a243a087430e7e003408e8bbd0cc614fc5ec93a30d6b1ad4118814f25b52f661138689008a1d0c3a0800d023a198c5de853f0e7e00bc5d48bc3a5b63bec610475987a61e7418f831700a6)) (q (ReplayFast.packedGroup 6 0x3440998163008a1ec402f873f0e861d04457804d227a047425f802f10d23ce46f78235046e1e74640826c846f17e42f9805305de22ea11acbd91e3a5d4209ec737095a189493585ff1176038400940d1808a04cc3d8804d01a208dc9e240d1808a013409987b10e0e1b640688235006204f413a8d0e846b011489e805e8267011402f873f0e861d04457823502660fcc19f9723001a047435a4133852e08d4022805f0e6e1cfc4578721009a1adc09987b507ca1b8489e811d00620fd46f78463070655ecab994df14ae122461188df0d1a41c481586af16ba4a8458a43e5808a04cc3da8297046a017c39b873f0e861d04457804d1e72003408e8e950d6a19941e989d51a060eb477d92da8267011402f873f0e861d0402683e50dc2122c09943e5852e011402f8743009a1bac79c85750af20e4e102879c852f08d4022805f0e6e1d0c457804d0dae1b6421082970f6a00541e680b9227a0474961803100a63c841f24235808a017c02684770f1e44f41c982350dc2597ca084235808a017c23b8235227a013479c8e9500be22bc022873f0f6a1cdc89e811d0e86013479c86b507a619944ea8bad076a2f0a26dca8514fa15945454393808a017c11a913d023a1cfc3a188af097e37bc1c1804500be1cdc89e873f009a1adc1c983b317520ed426d849a8a0f25fc6a844db975a3c7225fc4070d6908d6022805f08ee1e3c39b873f0e8222bc02686d909b644f408e80311bde0474018943b097e0ff45ec813d228a08d226dc04d0db2011402f88af227a04740188def009a011402f87370e7e1adc1c184bf072755ec1c944bf8d1e2ea424dcbd7258d11de026829708ee15d4375848b8be622d223bc297008a017c39b873f0e861d04457804d026600bc370856b0af2003408e8e950d6a19946898759080d0a5e022805f0e7e1d0c3a0804d0dae1b6491684b7026704cc64085070f3904ce09980310f3a0034136c27d027904cea998281027a003202fc04d04da011409987b102fa046c0158e3900be218475f91ce80bf011402f813304da00ac02686db0dc6046c0be8e39052e4db416bc02b0e050a5e3d8800b040a1e6c2538c7d0efa22da136c045009a04cc3d8820b04da34a4018426d80be011409987b1009a082c09b826d0dd612cc3c3878905ae0032136c20b267208de43482991a1e3b9438597f482670134099817d023608dc75f804500be118c36d826d0f5a1ed445882cb001a146423b90990f224e8caf087e484db013402f81331c7205f408d82371d7e2e04022826d197e0b2c006857f288109b602681330dc6017c11b817d08c61b6c01686b704da122c24684b7089e426433293a32bc21f9441f8296891701340998e3902fa046c11b8ebf008a00ac9b844778a321154148909884db013409986e300be05f408d82371d7e011423186db02f61adc136800d0596014c78297df228a01541c1851123da42643f286651a26151441f93d1091a11bc5948b370d12331a237cdc911bd0a5e8048aab11be29ac5348cc9188e0a5cc31847685231524245426d846e14640268133008a017c0be9099023600ac253879b08aa1524a3f976f255908de026813302fa1b8c02f804504da00ac016887300160b2411b91890b3909b6022805f009a04cc0be846302e21b8c36d802b04da1eb43da8983234a10c4125823084db013409994cd008a00ac016849a8267017c0998f87009a011413682910f5a165c23789c1006111be022804d00be04cc7c3826d05221eb42cb80311f0e1eb42cb84bf2e590a46105813716e61baa136c0451f0e1b6413687ad0b2e00c2136c6d90f0e1fec36c84db267104ce02f804d008a04cc231937b07e60fd432a80312a66209c2ba91cc82670114498804502661eb4419807f2af61ed402f804d0d6e1964ab9826d174e003408e86910dc200c41488def091a0e0ca6f8a5d14ae12244de8c2308de1a3646f8d83205661bc357429185221a32348c6eb1e72260cb9694bb040909b600489bb006209b4a6086ea8cb3011409987ad2e2e07b441987b500be013436b86d900620fd4ba48659001a12dc346d52902791966b0e805f008a013436c803107ea04cc3d6883300fe55ec3d086b704da113c33081150046153c38588b12c2a10c4554828b1d922a9a136c3f52a52115432c850d2c7104ce0228931008a013410587870062091c09e827b026e017c0068a55089e04cc2188709116904ce02f947f0d1a19841b688b080bf013402281330f62058c105805f00160b2469480310db6046c0be8f051d7e5c5c78e8bd91ae5017e022804d02661ec410581630d6e5c5c13688610986108c3cc848d29fa07c408a86910db61b8c493800d0a32129c84c87e52012199478e87ef1e0a0b0c02f891e867b2c1c1ee8adc80bf017c5358a6912fe33246238bd1118a0cf202fcbd5188e017c4628ccf160d2f564be89e317a2333c19e8afd26562be25e8cacf1cf617a2348c78709b600c2136c04502665c5c0b1804d04da00ac36d811b124e0034348844f21324e8c78e823123491a46022804d026609b401594cd0f624dc219ecac526962c1a136c7b104161e1c136800d00620b5e123813c84db1ec4105800900622954434827b1a69082e2ba85790f2d04ce0228931008a082cbf78133009a1adcb8b88b11c720a94136802b0db61b8c08d817d001a) (ReplayFast.packedGroup 6 0x5fa8cbcf6515b946567bb958b061d464e15f952aa31347bc2e58b1908ca2d528bfc6712da52e562328b94a2f70becaaa83af22af16848ed40818102053446b515595a20f7457d4d198dce34628a4c867295d43e68088a5c9d5b3c5c7564d19a1f21cdc3d898c9116e34642248d0b22570b94458512795022cb46d48af8a22f2c1c3388af6a02325fc664901114f22b84572954f1d11442e13d8d0e9a331cdc68c87aaa1fb2bdc0c68a7ea1f700bc14e50f98e6e58aa876cad315922b7453b83e9158d439636f86230bf943764928cad005a510a86bd145270a0dea864c69f17c142ce52e89f11e7a19ac2da864d0c96424646288c90a5604aca354507999e0f742838a6a93432b4c35e8ad0933b267461189a112fe3d0470193bca08f411ca2150799bde101a817c61f205640bc492507195762bf456983dd1aa1418e332927684430b2411049258c3e24945f9502f8c3e40bc823c02d02f632b4a44502fa88602cc2ed80090d4e1212815c5dd298e011c0048bf32db217fa814c0930c1e483a348c6330d2120164029320a04723544118e80a003018c30b85ca9fc318ac45a4fdf83ce008a7edc1c31fe51256248849516e1062633681889fab2c8459d866716893e7e4fa8b43169a199c5944f9b99ea2c3c30b8a849f1f2af459d8b450b5e3da6333938689c3138400a4f618dba525a7afc8d311a20ed47404f55a33e1cc4408424384860aac408873313d13d4e1cd90d69e9f199ca6d49b7a0565a6a1e3c3c70a39127e47c89b70b5a338c2f48e490006127a79dc4a708e613c2751c02318963a8a78ec8af08a9128e25284a30dd53c6e2a686ac9e173c5c78585c89e2f16bc2d68b2a9e1727d43338b4285a3284c96c81d910e2311c3928e411aba5e9416883a313d224444ac809c8f5f1cdc3d7876c9e1323442a3871e9e0b0d147b44f03802a03e603e83470c66518407c4ef1853a09d413c83789dcf0ef44694edd8d464572768c6671bc133f639b87ad062233f2762cf4119aa5bd2761c97f1ef53b0630f927721c654ea75bcae7269a2ae2758cac7269a2ab2754c1cd115e0c443cc886d0fae42640184e958e7245bc3b981e703ca38c4a164e8f95ce1af45744e45b0e652b2721c1f10f1538d60f8879c9c3f1b842f988da9c3b1b8425688da9b071c943f895111b05384e5648aff14f60abc6df4e11a5de29745538aa3153237ee50a927894cf013454a48199032299c44e4df583ce1dba4a7c155024e253a6f9c809237933964f48ce50611379639b94d69bc71c9457f4dd58c0a3f048044dcfa2525bf26e4cb29164e2c846738b090f5251226dfcaf916062ee439291589b772c6c5718acd01da47f490645ed934e17b26dbc32f013d20a6414889e8f571cdc3d587969b3f4e8c6c8d5e12959353e57e8d4f16093636876978b251136160e582049aff08943f44d7795b20abc5774d758e86291a097c12f188e30942d68f8522e6117c47b8911125a49a41858bb9012a019a3fbc28f0fee220269dcd3b15dd35066a08b029ae7063453e4b77963e2ddc5a24d5f8e6e50126a7caf51bf62bfa6a0caf524f22bfa69dcae124f22baa69ac2af23551b1636291b49a534e3ca674d018e4a393267ec737290133e63d68737026d33ce9f48af499df2b74bbf8c50879f10b4219947f17ee09740a383ce92f72b8c4bd8b2899db16b44bf8cc912d60c2485f872119d9339ea9b8b269807235460188d099972d1c58f8b0f2b2e2cb2615cc2b163d330e58f8d7f165932f600481190061326664c8662994f200c5544ca1a0d6516a025c04b001932662b7844f22cd31c639b88b098d7074c458452d8a6614b437c4c5f95c22bacaa38ae4985f079c8234c218e72319a609cb2d2a8e2d120f1c73d03c61dba601ce97224d2f868ab88d4823304648b34bdf8e6e0f1c729876d143a2db25edc76500fd2f561198aaa97a35a0c57449bb8e8226ec0184bc38e6e2ef623c95152e851e46165879096e701fc8aa883296cb0b9c52ac075116254aca524a4980ea44f24eac7a91ad127062278f2e9307433c43f430396c20c0c58249278e8222c248fca492279209e162952a8ff721fc8678aa08f671e3c19247919b1a3f12134c39b04d11e261cd9237054e0cb4864477d83560514a2f47598e723c1a385d76928ca608a381c00d0d2301bc2ee468d8c664a9403d8347303218cc1a38b6500fe22ea344d39d14e50c0e5468adb16962cd457883032739196645b86330695167687187e90b2f438c3b087ec8acb1d8403f448ba2aa5aea244c695305623548aa925b0bbd11de3dd8c12884312dc09b43e597da3f140f4802109050e5e59b987d151d0bbe1e3844f026d0a5e0228bbd00fd09b6a518a46846f2b8caa78ae115d62bbc23294f0846b2b94571954f158e47cc53c4163872e2bda099c7ef0eda55ea08ec86d0fd903461a38a4280bf60540d5404d808a013402f87410e861cfc068811b02fa0b5a068c04502661ec40688c1d046a03440998163008a1ec402f873f0e861d04457804d023a1b8489e803107fa532a08ec6eb1e7200342b58579023a3a5435a93a3053a0f6c835889e846b034402281330f62017c3a0804d0dae1b6491693c5096e21a4101879c81a3011409987b100be1d0c02680d1046a26d445b88b5069244f411b86e10bea33f211bc6eb1e7218f410287b2846b))) (q (q (ReplayFast.packedGroup 6 0x2b4430a85af0df627fc62389cf118a192c3f781bf232d33b60c687b119da2c8458e86bd26324c6c53787f9140a2c9437d84c3095a33d2676c18d0c2a2f5498c8a9e97ab29bc50286fb15e71af454f499f951e2c1c56e8b291686063430a883b8d7a37b498c4165981e1ec44da82e51a3203bca0e89f3009a20ec4bd816514ba2f520b2caab02ca2a524bdc73f21c105964bf85e3152e3d34794838b18a243b41f48d2f14ae0abc51a8c2313164f040b28c6320ad20ee3d889b5009a3d3460782e51a3203bca0e96cb155619ecbbf883b15ee0abc4cf838b188e537c39f88611acd20ee33d990f14fd156658f8b771f36171a15cc64b037f1cfc430909281df0b9468c87b1136a20ec0268f79037e3e7c15c80ef165a2bf45428ad3163e22d40688ccf0c0a2ddc9fa8a6a81df0ae441d804d1a3206fc1728f9f0f6226d47568f7912f603bc5978b1b15022b3c0688ccf20122c2c097d03114d503be3d889b51a3220ec02682e51ef206fc15c897b025e2b3456a8add14ee2b4430380d101de2b2c6458d6f08ca402c13983e10ab24ddc48c89db21de2974bd3412f85ca3e7c68c8ead059e33441ee8a6b14d229c44ed897f120203bca848a7f150e2a3c7948d87025e1722077ca6f140a29a46238a6b1992276c1728f9f1a323ab43d8834701a2402400a85eb0bd21bec044848d0302130c0778055153e46245948b211c822c924bdc2cf160e29ec57f8ac915ee2be457d80d115ea11949bb89d713b6308c85942b99076013468c81bf05ca3e7c3d889b51d5a3de416780bd181e0ae45838ac915f22bec0b18cc914d642ca15cc0bd2a12063437d89fd18460ae46678ace8573063405e95090df627f461189ff188e28044ed82b91bc22b3456e84cd1f0a45cc9098c8a837f0af46b183b311a6325c8948143037d20ee1728d190f6226d4c54883b01a254244bd98e11ab23de41958af319da2cb457e8ad31e862ba2676caf31ef254247a68ced15ca2b8c5638adf1da22b9a676d50919da2b2457c8e13055e130c246931099db3de46778f4319da2b32677cacf055e0d3c6678cb514d629a4430897f19c933b60c68f4315a245d43338dec95e73de4a848f4d14ee29e45428a7b14fe2a1c5408a83055e33449578a6b0e4a33b44308a8a92f71ec44da82e5315220ec068897b181e2bcc53c8a7b150264145474c0f85ca2a82579cf4d15e625ec3618c8b14d629a46648c47046a058c8f98cee95e72cdcb548af915ca3ca41f4483b90760d1c6ac483b85ca1ec4281c63d116913963618c8b181a42fa172d4e305c90c7636590be85cb1ec4c6482e500161d0468d844f063a21843cc8205048e1fb218ecd190f6222d431582e50e82002c45b832b0c6a6324622905b136a140c0268f4d15262bccaa795f9063a13945928b21241a43446ae44e5aa9e3d3441d85ad1e2e20fc597962516650c76272831c95e71ec445a862b136a6324172800b0e82346c2468503009a416c3028c451b76346431a8aab1e9a1004258844f001202dc45b832b107620fc4348031233203ec6878af290773d3468d848d0f3207c41029011152a09ec52e84e5113a1fbc46345038f623114c648d19116a18ac60782e500161d0468d848d001222dc19586350c0a416c4da8ead1556140c6df883f0f3207c4102827b1dca22743f791692abe3d346dd8d0f152643e446345039a321ec482d8c45319222d431a862b05ca002c3a08d1b091a3ab46078009116e0cac37789b51526140c41f879903e2081413d8ee5113a20ec8b4825d2abe5bf47a682a522b24652281c6051d5a140c5554de38ce22a7a607c2e50f621d0489588b68a07378c2818d1715fe2a1c5888b3b0d960f746078e889bc72bdc1ee80ec8a072a7c3388de316162bd458a86cb0a05378e23294db13ae33145398e89153936fe6df8ad50e4a2b626dfccb51152378c6df88e114d625fcc438f450e4a2a1a6f1d73107ba378a6dfca7b1b7e2bfa687c4e515292dd6564929d15b913961c58f1685cb1ec445a8635188a26d45ba84e505ca1d0c9b442e58f623464c6489b5188a22d431a8b7509ca452441f88b705e20b94176934709860cac315860520b607ac68d80212e4a096c3909889114a538c383870d0cb645ec8d68d0f01da467c54a51ad86fe0de40ba91e4a2f70f4c1bc8f4ca2931e5c3ce8743040a4c8c13b825b11392dd625b949f005e4522272c7b1116a18ac31a86053192311482d8d19136a130c8c98d1b115e538c272804d1d5a46b441f886710d245ec35a84bf07a605e4006805300aa03b454f8b75231103b65668b1b01da2c7490d8c0d11c145eec7f979f05f645ec835888b02ee1bb28d6c79d040a09dc141827d1dca5d3a272d4e30f6263248c98d1b0e42130c45b832b116a18ac622905b1a3226d46878a9509ca467e7a68f1707162b7459b85ad23593c5e57c85ad1c25343e54a8d190f62311445a862b098663244da8a9320b622dc195919f01f6346c39091ad23661e74102802f04ee343c38391671d5b3ab478b8b1aa36720fc433886923662bdc5948b252c4a2c828d9cf1700621b6c8b351ad9e9a0abc456896b130a29ac8ca81f10f3a20fcb95519f95263d348cf81f10f3a20fc579caf314d25caa579cc47131a3a7c5794f4d9e9a59fa8cfd19512fa311c4c6984b15e72bac5798d5d15dd466636d865f0e1e) (ReplayFast.packedGroup 6 0x2b3a1f1c2af10fe22042c08ed907c647145b7523d83e2035291dc6bd1dea031e13980c68ca30ac415988f30a02194291bcd95243548d69088c0d243548c62a4814f0d61487e83487eca43b2c1c57b91170b5e34fca015215934a295a3e3c66b114e311c4e788c50f8e192a902d465305147f634f88d484e7237c13988e2a2b71ec404d4edf8b1619aca2446a59ebe312c35283b711a9385e365954c98bf0d1445e4c078e72206c468876d0a92456a351c8d50d4a40f2127d8751535066e98a88150d461a94740868f11a609541278ba310ca218c0188c0703363b7ca7193150d1e2ae434f8ab5102a1a8c35288d31d0209541278ba310c22afc43188650cca4fc445987b70f7a2af45598c5f153a1b2c4f74c5f80624454627c71d02da17f2603c68f0d3e3ab431186df21ca3b7c0b6871c8337245cc6a8815262a1a8c352868f11a63a0412a824f1746218c432803110c220fc1c1869f0cca0cac48b91071dbe4fc43d088b30f7a066c3db87eb0a3600240058e1711620d0418a90e513d222b44a58a1f12f2275c5528c5f180e64945904c07b09a61d4603419b902a4c5435186a50d1e234c7408255049e2e8c43188651dbe00c41c1819b00aa313c16e419b8e8a1d1c006910721361c740cd979f02da586276fc88f1dbd2e8e3f48ba31142114c2cd851aa25f44bc4b551ed965e2bfcb2c8aeaa3cf152c2ec51e1805e101a8e9c5fd0c4a4b828e7c46514f947265458b3f15b2183c2da8de0a2874e6c3c243b38bb2176c2a58b62838b0ecc46a9143038a46f634a804ca2870ecc46988d50a9a46ac15e80071b9e40f40119143009251726e7c01d029a48fa0e2c3b311a623542a691ab057a49041288e830046373c0a681c5247d46ee3338a9aa35b46b46d251b58c3e12b43da8e2f23673dcc96251ad93b2399a8d5c2bd0766234c46a8c15189620c40a1912903ca3dd28cfc345152d466656c927915a9465e62587672ef946564018ec6a2eb063430c8700a2e71af485b51498786234a769ced3164142ae40d87392155245e48b8f5ea26b2e0c46c5023a0aa425c37d49779d02235a48bcbab2045023615485b5020a023402b9135122e25da7d1d21b0d963e8a895c5b50d9637da87cc093262641d2877c2a7318143b62d78d9926313d4e1ee832d054e3d4a4cfcb4d1f3e267a5ccc57509522e6285dc5dd0a92392a6aec6ef166e2a3c3078d5ca167053c35941378bf205ec09b438d95662bd42df86ef14fa0e340268b0d0b5e199c35e9386981f303c551507780c21722607c6670b5e36cc8258cf5181e412c54c4c3985760d149938c390402011a82dd07711bd303e23285c7184a27fc35e8da481df3564607833b01dd017e1a382bb1b8a39a40b7805ea0af12b46d790bb0ada236a7aac7371fce28c6a1f879a919b1c5438e8149034d214e34f861b24b6235a169c4ff10a61f3a09ad06b029e1d1409a4243a0d6053c3a28773026b152422588cd004500e623c85df20d61dca001cc47184a16bc8f888c50b8e092409a8535121a23dc00d892d135e28c482b800300ce0b4c1218f5513d1000e0018039235611aa82bcc250b5e171c29a89cf08ca1164408824300ce00e401b89e90f8e4722121cc250b8e14d462e824311d93fb630f92770bb6249486e94430dc617ea7b2cfed14dd398642387a70c1a330436188a71bed38565ed976a99834b4c66042338c56248a0b2c01d0d61032e79a962a80eb356419d88c102ca01d43178c7c80eb0b9455087b1136a34646078d59067623040b2823300ea0d1c17280ca93430e0c23740cb81960cd639f9716819720ec0658a7b150629dc19a8a8a8197385456489a115963d940c686190195385641d8a9f0d7a385498c8a969c2b29a45378c47140a390478b8e15162920ee57f8a8716222cec56a818d0c3220ea6dfd029150d0cd63fc931a80eb5c5c3a082bd2a5600346df807525865752119cd59067623040b2834706560b943d889b5154208cc19a8a948467303c68c87b1136a231411987ef09861cfc430897b089e1f9219acf4d14ae298c6238c231202322c73083351502421c61d8a76866b3d344608335306e2b2430f8c3aa0830abc61d503194ae40466118f409f0b0d74820835a9e531af45a14f17b10a2c0a6aecd5d151d3b9689e87969abb2c1c6ae8adc9daf2cb459b866b165536ee6dd8b2c981f303c768c33b1ab1011e523804704d937b615d833b1e7239f49938c530402629c0048f329b7f0af4458913d2dd2438c9634dbb8cca2cdc3358b2b2cd258426aed53519da333a68dcc23263133b6535897f1992346a607c665181e35743d885db0bb2464c03a800d0e8233b26aec7b1136a0b946078aa1152e2a4c30f86330c0a2a7466886c314d634be4bf8cc914e6346e76b8f449a1f19ac8aa8d1c99df2bf45698b4d07ba3472676c4491a35303e607816531c20ae654d812f8cce2a7a077c0ef02ca31f431286051a3263843d8941d05ca26d454b8aa1057229dc53f8a87150629f498c85af025d0ae60c681bf159a20ec58e41bf953e16bc0c686bd0df628044fe89db1846171c98c96a708ca2b2a0b2c7b101de507417289b5181e05947cf899f0f6226d454b82e51f3e34643d8941d037e29dc53f8a8715061af498c85af263629a43f787f9139e0ae454541bf8f6250741728f9f1a3206346768acd1342)) (q (ReplayFast.packedGroup 6 0x1094931802289c720943db88a5116a2344469870d31e6053c739802309c609647314da9850a09dc44e49cb957636a455841378c4a1ed42568b790af204da2aecab324f22ad2014c55d043225944e580290d9e404a9a2d4e722454ce6a28801f02924f92873cc7b152104c601581308f731ee48734c5b85760c8c62d816d25493a0655387f915450efe1df8e80a66720fc997514b834a452ca4c532584e639221dfc3bf27f147ce5fa8aa6a39f0a64a7250b7a39e29fa855caa9152a2a9c4218df89463210c7454a0994621e5a198c18d066228226f0c6b91bc13d961de88d69e37235478d88d2878b0f148f94edd877a3ea4773903d104642aa351c9971dba1a8a751cf65216d310e621936484873a8c12152c581263e8a8c7c6b9231d46ce8d985faa04318943dd8daf095a40842b692c4a647002c39e987ea4fb1af464242f3a4fa192a040c2f301014b365798aa09ae735cc57a5197877a26d48cb88d2a3571d6c7104fcb868a521a74acb05259a42da4a9c3bd192e20b444a89531e5530564688fcb11a50ce699183c3078a312c19c497783ce25da19cce8111a101b6036833905ed30068d5881b132e3054600814f1d294c8e46988d510623a02038c07100194c864188df489af135ca80531b8e6e3f1445b834b12c63d541f284b12b894c4e1a38639218147862bc86ea9e773cec25385a90ada3f9a7fbc73910263fda8e9c145219b10bc21a8279053d42ae0a6942684871ce440d8c1511a2053c011825904864332751c82111a22f5c2a490aa974b299446f4a09941245d25b6c7bb1d451e063d68b6c83a31e046f781d11749322625b949f191117b62f6896c8eb318bc3ac5159a4a615cc3f347918e72427c3c88cbe97872f0c7e244d586221e6c7f995c509a934fe447871f02e21c52687cd3f118933be3d188492f6a21fa60cca8d15b62cd4049860b24692e6601691e091172ae45588aad156e2ad4365867127c11176477845d17350f2640a83c91555192615e837e8793218440a8f0110261f5c432886300620f24445816f02fa05d444487d9154a1924200837f057a198c45b88b5069618e431980eb0d560542324c17d02ea20fc1e983f71732397c54a8c1914ba295c611898b11d22a8c391896b0cc62a4454f8649197130663f7934d15212e66446816f1831283615791591eed222e5558a0d07fe0fec41f87ef07a62b7c44588e1155e29a46238b7a941b2aac1fd883f0fde0f4c44588e119aa6112445c88931910f260b7817d111220fc3f7906b2ab2222c50683fb07fe63241e44a0d87062aac5068419116d28361e98a0d1f3e4cba506c3d308063de46778aab1a1e4cba299c2bd141a2ed42994a0d857a00bc1158def06f20ff4143913f141a0bec17b909f11622e640f5927f0e8a187c010821f009a146a856c7e70fda150428d4b99805e0af484f88b10bfe07ac93f8745215a008428d821e941b0af46f780491e6a2832299c2bd0a660bd417b934706f20dfc0ba8b99006114ce29982bd067627249a3822d05f622c43a2800d2bb201241bd9313006205f48e98e58a62700b42034b99809204fcc7f81210c3e1b84c5294448a670af479083a7068a4d1c17b837924b60dfc1f983f50062012409f98ff227e048430f85ff0a662e62988c1d5199d4bee7cd8e652a113b261cd92fa9a7315242ee490987fa24224e3cba90d4e358a233c633068e01ec07a41bb8e46117c2338a210b5e3a64423899b12d6237c0dd8a69139e28a40c8864b0086156c4798961138e14143f88ec917ca34e45f85269a4d22c7a979cb1f15d22d1c56982af32112e5e5cb9148a5db28044ff89db188e46249bc91f0a5bb2c5c58c8b1102ce2c4a5ffcdab14e90b5650a89db12d62ffc16a85cca5b72d6458991ad169d4b6658b8e6716a54b5e9c38a80a1f354247568ab514ea2aec55c8ab1156e43e40c68aad0df60b0c4ff89fd139e308c8e149c986fe0de40ba84068aa7211c92a4187830e1be408385531391460657c8ab11592460453d4f8f950e3e3c57f518b80c606348c585ce9e3340b461289ff270e3c628f9ce9711a52ede55d8b2d150a35245db91f29bb32c2458e8b1f16363ab480491b11bb2350a51fca3f0df14b4e5618a7515762ac455991758b1645d2967c6bd27c54b1e34b8044a58718ac94485db1ffe59ca960c04516462cf48eb866526f653ba6d3c2a71b4d028e1cd80a2a57f33244ed8ead2012332c78596aaa54f500c649cc9323dd443615d833b253200ac0bc8207264d342e39b8d0b0ede152c88647698c5222cc30f87ad26b21da4bfd52a5b02a06a28fbc5af0c2e47bc2e3846100c201648fb52a3845a6022950c66b1a7e3b1a7f8c72d1fe108a601881ff045221b4144529d8e8212cc2fd86dd026f17fc09b85faa51350f4a544c578ede1db40f38c56a50b01f435085daa50700c4102972ca4ff096c0f552718d7a2c7a935cb450d7a2cea934cce70df1496e1fb8378a4a319c45954c81a9821e7c72c8c809f6f1e6418888729cb305f472c4f0d821e1982774d47f07ee10c2505c3492009219e31c8c7c8e6b21a443380308a67313428b86e10cb6050c435873f1e1a282cc2b8b832bc10d7639f8ee8838314cc1ae835b025a07047db800511e6350c48882110e6919be337890ca4832bb45808ad730fa2a228e2d67129fe198276ccae5055e) (ReplayFast.packedGroup 6 0x308c29041c1805a00ac43b408d880a22d40e68c9700a623541e094851ac602343118aa10c5225a2046c6b9116e014c46a9485039a20542718405116a325c0a083c11ac620ac046863906824c7472f851d03820b2c756451d89ba1c949268aee838327a45348520811b1ae445b832b00a623541c19485039a20542718405116a181464b83c11ac60d2c55382ff0a3a3ab42978abd16762c845758b2f071e292c5888aff05520234127914f13be25bc22c898b198a0704c02452f9d5a0d2c17f832b0e4a14bc5598b0915c2637c80d451d880a22d428e863c8d73101445b832b116a073464b805311aa0f041c194851ac6138c7a696e32cc63eb44e586230a5f14bc2f6d89f152914be5398a9b153a645c548451d880a073464b805311aa05046b1882b102a35b402293c50e0e1b6488586610e821472202c8b5116e073464b805311aa0f041c194851ac6187c3158633080a2a5c1eb8a94880b1014290caa119162a72202c32b14e224042028a9514e62a848528a96880b2aec55793ad15610e36b8e8aa68597003c330865d0ae214743a08e56846b2abc5728aeb15da2ba45738ae10d72034a056ce1315bd014e27181cd102a20b46918bad015a3a0c11a8c97028641ac02982cb107619941c688b5153a3de4a8e8ead152227a44f18605080a2d145909851006a14ba202ca9b12da23fc3028d49288e1194539863b15310e361528e5f1de20dec20f88b685970e34029c4e3039a20544168d23175a02b47bc8e831d5a08d44468c97029a050c3328d5918fa03bc6ea8405053a09e413b827504f61e7492c8721115e1d0489d848d00a6364c04482cb2fd217a44f5893f002e4862165c5ed059510161958f791d5a0cfc20f834908c6397c1658405067e2ab456a8ad318f22b646788acc880b397c20289e113c627ac61289e9130a13746a495a719c913768408abc880b29e45438a8b07ce1c946808a0d091a38d2165cab716362cb45408cb5006902b60e68235112e223464b8149028620b47418bad09c62054691866510561fbc2f18e65116e22d441d862905960cfc14c841f08c610144f980ad2b1e1e743cb81cf0409101672f93af1536101426e8d16880b4ebc2028abd15822ae45fa8ab2880b547454f85af006a373c54340ad93f2148477e803102fe17dc0568ee4859722d4314883b116e08d40e6882d053a0d2c017802b04f20e34a65913d04f508d60e6881509c60b2c41d88b50c0a22dc4168e83192e05245d68d2320d6199441587ef071a08d420283490c523ab47bc98ed1536304415388a51e270f7454b4c1195ae5a0456948a5aa3a1bd4998944708ca030a202c8b7069610c4202961b116a229431e4405880a39c2452c4312fea3ba40188f132fe202cc301856917d6228a11ac81509c6547445a88b7105a3a0c64b8149175a348c83586651056189431d8ead1ef2004c1a5823508625fd477483d300621664451883f0aee1bd427882a5259622c21c6c1cd102a138c41d88b5105a3a0c64b8143175a348c83586650fde30747d6838d0c4a3de445290f931b522967bc8a97153a29cc550918d15350e369d7838d11563d6426e896905860dec1bf8e3903a60f6a26ecb4916722c3c5fa8b1e871b4ebc3028c1105860dec1bf83d3041a3d6455084dd0d7a0e3226ecb3d161a34f458e438d871a2c8c4528b24871b0e3469e84dd16023e3e9c38a889eb349ac7c78b209cdb54744f4896d14d223fc2ac8dcf1e6249ac4744dcf9b9e2a6a608c605263a005c5768ae11a7a2b8a165c1cd102a20b48358c97028622dc1658c111f5a307441d8e6c815702ac0064e6d905a3a0c27188151a46272a608c2c306f60ffc1bf83db062e1cd40e9879893972a844b4ca9715222a5453998611535137655c8ab514ea1af423293d313950b2e41d88b7065622d40e68c970292050c4168e83175a138c40a8d2320d61994165834b08620f4c26e85e30c4a304441f873507ee397c5508a9b272e373c55e926b12d223a45d8902c9b9f2a445538a7319e31c9401a4c119ce200bc25a8cf10f3a1d0c10244dd8c7a304445184dd1eb21e743a194d098233ab41e9883f0e6a3de41fb8e5f11d21bd453589db12fe61ec2d58725310d0b2e45a8605116e18a44b180e31d5a39b445782a51b9e24c41658a09001a12342588e71107e1cd47bc86e502fe0f4c37a8c11196939b649388b10e86364c0064dcf915e61b46448ff30f2e0a149a4483b916a22dc0e6882d1d062eb427188151a4641ac64b89b50676071466f86050cca03bca8e8dcf0c4a404c57982a52252075c9d7951d153639b441d8b44a0272a6c2d78afb167206fc5414af3aa3a25b447f855915e654748094dcf9ef23ab46e782a5202725ac5358f409b9f44a4a8d8dce997b4b0454448a590a223a4bc8874e846b547472f896b12da29ac47f89a7046a64347a04235aa1261ec11a928b2d6621a61f3952c904b2cc43658b3c871f0e3c59d43139cbe0b7454841cd997a2344469814f116e22d4412802322ba30c45d48255114a22743868e730c5e137460a800f10d21e6c80988b1062607341665013800e429c1024cbd91a2234c0a788b5104a008c8ae8c3104aa229444e8f110e1a39cc31792d109ba305400784c30e6a21a489e909b1979209645b802131e6151421291da89c71edc41284e3116e2344469814f04aa)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c0988081033616fc05780530f7a1ec497d8aa51526088c72f82a726f63b54559866527a9088e02987b1154a0c4c3918969153e147427180530f7a02bc09885bf12d24bec4b6944711fe2ddc11a83128263014c0cd84e3068a093a052c32306423ccc00382068103066c19f805301b6234c468910500a6066c19f80db11a2306c2df89690f6202948328131182a2f5c2a280811f3a17d405885f70062490c2bd88910865020627180530f7a02bc05290650b7e066c19f87b10eba02044b480db1daa23443328c1b0c0a0f4c1fd841b107e51b4a8e822324d617b44b6944711fe08d45bb42238dea23a4bf38a6b14d2276c2e38223046b16fc23290b7161a5e2455940db905622546188c6e814b25a42df819b046a0cfc60d80530f7a3de4372863d064e107406d80df014a56b48e7803105d6106c4158895186210d2175c19b067e473c02987b1183618142df80af0f7a138c231842f086630c444c889517ae23448fc857b0cca547424684bb0016081c1759331288e524c2aa441d864e066c19f85bf12d2014c3d8841d11a2305420d854528de3e7220ec19b1836014c3de85bf0c7a325c0cf8053112a066c19f85bf0f7a0054c748e4f0869106e0cd85bf12d2234c4688c1508363972193c19b1836014c3de85bf0c7a25a47bc87b10c0a0cfc057801509c620fc44488911dce3b5446988d10cca0c9c24888632a3a14bc7ce83d3083a23a4c748a6b00aa1f4a297c6050112037c21983d30dea23a498f97e8864f0a1c14291cf01be0c9a248c031014a0fec7ce424f92a63b9a0dfc0530f7a2a620cdc0530f7a2a640cd8969153d066e2df819b00a61ec42718491049e06fc19d82bb272a4d6228ec667154106fe0cd94e3152e066c0e289690b7e124497d80530f620c4c23280af0f7a138c28e89970cca4bcc29781be849f12440cd8313038a02bc4b480530f7a1ec43d08853111a538c12748538b7e014c3de8c7b29c618f2248c19b06260714057896900a61ef43d887a11b66124444698bf049f3de42df9009049e214a446cac916022be456f82af0e461b2c30495a88923014c3d8819b1b6602f418981c5015e25a43de87a105fe31ecc6186051ef2214c333824f09222be2429cb47165a1c8c24b89ef1c2e19944cb8b48849f16fc3338e6713ae308c6629173309d066e2718aa312d2014c3d88aa5153e02bc0cd824f20ca11943918a97152229cc30b80630b96275c4a585ed24e6358c55086650d7a462a127c969153e014c3d880af12d21ef4271824f24e6358c7bc8665154616fc80484650b8e275c662893e892311942e389d7134a06446628c230926486c841815d2649093e02987b1033602bc2718a9d0d96093cc61931d09222a92127caa50c1216fc6a189e312e2124455e8aeb049e2bfa248c5ed138d066e4b480d3153e086c02987b1154a2a5c2718969153e034c5518a93152245943918465015e0a9c36686bd07ba22b44b68aa1130a2644939862306122a5445c8bc703362a9c2488501124102be4b480af080920569388b1c8d732cf42d78b22888729fc2d78a82846b008400e86ad2fed0206ad682bb12a6020473b40af92d202bc35c8c1b0c3e08d2057c6b91fae014c3de87b1102a187c63d902b124a02bc058888d0d3e186c42994090885223635c88150c3e31ec44648779a6222c473f92b68d7325a462486b9046a21a6319805309c636cc45c80d30d6e2fcc2fd80d90bb6177435391228d73014c3de87b109c625a435c8a9d197640ba40ac969046b1ae454e408d80a61ec415380d30f7a1e8427182351f7e21dca8e956d12fa3f1c54a82a7011a0cbc1658a9c846b014c3d882a701a6138c40a8235220e55b45348a95154e21a4552423581a60a9c02987b10f7a138c11a86651f5255b44e5423589c6014c3d887bd12d20c4c15380d3102a08d480489e1119e3ea44524235a0120f9c11a49e19536402415391a7139740244f1893e919f014c3d887bd0626199454d8a99153a4ec455248a5914a2a6a40ac96900a61ef43d884e324e64dec76a88cf0cca205444a83d31e2a0d24736493f95322a746a18aa48627138c55140d389c62a8c02987b1154a2a5c1898a910e462a4c06980530f420f746a88089127e188c93988b9152a066c553886914d62884b7d85fe927f25a454f801726222a542d7838590ee2a6a189ca9701a62a4c4bf8a6b0e4625a454f83dd263223a44288aa1154e188c0cd88b881a7014c3de8a9909c62a8c54e80530f622a945498969127e272c31988770e46397c54f8a95152e2a442da9165070a034c4a5860d12de2a84189869f13bf01542ed49cb9536014c3de8a9909c62a8c4e58d630cca014c3de9273201225a4756846529b6275c66289df1a862a724efd08d00a5272e4b480530f621ef42718a9b15323ab45518e5f154a2a744e3c6090e4651d24b4c0530f625ff4022493f869622e402987bd0c0a24fc31e8ead24e62a7454b9361152924fe315888daaae21de4e38d3090772814893482d8e4a2a9a35cc5b5153d14760778a9f0d722bac28e8ad48d7303bc54f86b9037f06fc53b46b98a3a33fc35c41bf95922b4c33381be8d73147456f8ae90a5f199c876451d8b5e0abc550866715e5101654f85af15350b2e1f38bb8811b29e45408a8b14fa2a24157885131a5014e0298d63290a02349179556839b) (ReplayFast.packedGroup 6 0x544c21a842d02de490a036c0a10d321a3c5d688eb008a01344ba80c500da341c681892f116e22e461882910fde095c3d08435085a039c06f819925aa1394458927507f21024b0d986d1e72459a1fcc3f9214e0b144dd800c89cb22bc3d9895280db03140508bad11d6011446a83c300da22bc443913c80db02845d688d5078623ac02280c51e5a1a3c4ba88b1184e49bc272829100da18a4a6085fb0ca63c72036c05311d601140508bad11aa13941e188b1054a01b43478975009a123c54d44e58f5a4c82247cf4d152a18fc0f085ad091e19f42728b5283c32c2c5978b2d12422cca036c2bb1ad601b40f08926931f402457b8b1b19ce2b8c58f86c31d452486ba98b3491ab028434788eb07830134aab40c581421a3c475804d068e555a050c05311d6011402680c5014218e460b88b919c20d2460140a1924203144758045014222c415d83c081430d04457913d01420c943c788b6878324840628341116e014c4758045116201343d688d5180630c41e08bd71c492486062897511d60114026899112421eb439b8c71283a61b45f681c707c92486475804d018a2644497805312ea2a9c554867d9a22263c33e8ed312422b8a4c7cf4d1422308c881467d953219e693c8aa289cb3d344c787251f3220da247d00916062d245778b5115b22c9458a90172cda2ccc36184e508ca29ac534834f1d46123c4ed8cc9131a19f433c85cb0bd6422c06049c19aee27041578ae315d22bc4575975315c1270656a8acd15b62b4cba98aca932303144ba88eb009a014c4c88d071a0634443f78ca312a52646062897500a623ac0269657152a2a8c54d8f4d131e20dc54c8a6b1bf62a9a4c7cb5d15b654bc94d8725069d25d64758045009a0344aab496980a623ac02287b516f204f470e4837a20659b22a5caa109ca2a72177caa915322a6c5518aa72ea62a8211bcadb23322b2a062c23705de23ac02280c50f5a1cdcbe888b7214e0d2a062c8d111aa0974749805311d601148ff88372132152c2a380c5209625d2062c05311d601141778009046e0134601926f11a2235412e91ff2ce2309c6ba832b0cc203ecb8587211d261adc3f78383018a5bb48cf8969153659e45498a6b14d228544c68e9f1a7525a65788b35151a2b6c94d94d8818b34447a68721152a24840628b1716a6561c6a240c59a222a544908f4d152a5d1cac38a6914e2036c615898d12023a7c0628a7692432c9c6738acd0d5e3a2a11bc05311d601140268d071a061fbc74b88d519463a4c1c18c3117ae152c2a386612132389407d939f116208dcb769556846f25d468887b31cbe248411b47b3867e1ecc60e49218e4225a460e892092eb270c91586ea92d31c843c78921067e0c92490d8a912d6263c74f8a9285df014c4758045009a0bbc89e89211a0e340c74b893e92a7397c00b8236924323ac022913d05de0134490893f9c4a22c2490c2ef124219840a0907c9243014c475804d1806014c490801f1d2e5ec2490c2ef11d601140268e251242249e493800c924323ac02282ef009a3894a9548ff8c0a1bbc5d984e48a834cd455142ef91a2014c47580450a820bbc3d6883704ba2352177c2ef138244ec1e3487389663cba177c57310e66224015913d05dd23ae2448d8e8937044c0064489a37a013424588d50c662ea424d8488919f51f474188311f65229637780172da258bc570927d15cd22460298aa8911b1edc45a487787ba2aac1cd8a9b1bc64cba434d1410ea5214e4fa8c931c0920ae1f389749017485432647d39cbe636c00b9399013d0676016819d0dbe5142360cabf01362bb235cd4ed084e42cca5b45f78c622c1a2fac80b073a46722f6c39b00c623ac2e482a90c2e2b822aeca7315220ccc54b452f94ea026c53c441d95ee29ec57a86170839138e8678d0c89232bdc57e902d14f50c5618a8b48883b2bdc53d8ab118522bea20dcac30aba2af218ac3151649090e6928c0104850f365808a89167a2d645918b470d722c4c1898667077f27648ba43858d82645455843278d7a3aea18aca8b167e5e24560431395122cf45a393ff157d0bae15d82c12982282206dc7370e7e3502057c4ff28f50236029862b207222e2029c0531892036a040ca75156e4ff493d4053811a0204057805318f606fe30f8a9a80a706fc04680af20ca020402987bd0f62138c54d861f117240ac492831510ed088e53c861915d106fe0408384815f02041c28a9501022a6c4b48a9f00a61ec455284e300a61ec405781bf19762a7424b808d1fae1e8400b869f262a547453986111c2e2a9a098c49722c6350a046c22301b604c40468a9c81a71b2c54f408d92d22a7c11180db00a6138c3de8015011a04c48ef86cb01a5088e046808103373f1c54d413190d202360468cbb01b7020454d408d81020e1404080af12d2014c3de87b109c6036c55f8ad7164640bc412808c81b7020454d8a9300a61ec43de84e3205e0c4c3918e5f015e2a6454e8a73092e466a040c0af00a61ef43d884e30336020409880db24e6441c72f951d12da23fc1118aa315322a44127ca7308ca400211ac38d1549088e06d80810336014c3de8015125e06941a483cd0c725b941df817b2295036e09880530f6202040cd85bf015e25a43de84e30626088c49783491ef2402406d8ed511a2397c3328c11011a2afcc848ab28447)) (q (ReplayFast.packedGroup 6 0x1b04782834517ee0aec17e876b0bbe347c33286a10c3e3de43c3caab19ae5b0a360c24722de206c409878705760cec36047878fde3d343c384771e064e4c552886f2af20c0c53688470ff737fc3fd486f8c3e407c3b28d1e8f0f18ac94242cda4222a72123c81b00e6204c3f782cd0576091c40e8bf7068a207c8b78813136a1d9c8e982fc8ebb2a945508aa915362a649668c848e174b34b6146e78d7a2cf236dca850d7a2a0a166c81b00e6204c3f782cd0d835e0c45b42cd868a0cec123cf4d1556091c151cde315350a4ea778b22848f5b4c5548229908e2a92111c847104904767cf8f791d5a043cb6192f12b4d02a621a80a9085d043eabc8f9f19ad037e5938c191681020e54d9403153d01ce40f875d010601cc08780df0021043e03987ad136a207c3ae807301be1ce461387ad021e020c37188b50c7a0a4c43740df8e721b6c06f410f8e72043c28c978709665794089d5290239043e39c80df91621b9c93640738e72088c06f881f0eba1b6c50d9465010645bc3d690b111621b0475482cd022601ccbb485db29ea043c37540df9036204c3ae95f50e721fbc409881b0eba020c06f82230f5a2a8411482a32d962b8c5578a79118a18540318a5d13b6091c2e742a38106005a123c8271fb908a6afa8229002e2b1a114c0172c5e14bcb658aaf265a18540318a5d13b625cc2e7906d1b4d037e11180830eba258c15182231036204c041875d103e1ce43d680df0d821e1c018824704f60474114851907c91b0628b886b243e0c4206fcaa901be57d454e86c3002e58bcb658ae10686414a087d16f021e3c3432e87d72b1e3f9a111c813155245bc11180450c660b02111c81b1026020c3ae881f22de1fbc02294650db61b04302953b0bb61c2c84292b500e61adc46a800d2ab65b0c5358a6912fe311c11188872cce585a443c8872dad088e1118ae08d83206c40980830eba207c8b787ef28ca1b6c49086c12bca42ba360c6c1216223ac4238b4d2a6a2412490c81f0eba1b6ca32881b1026020c8b7802f216212e446a8f3912422d34a9a8b5b30b2241659b8b19323e507c4824921903e1d7436d916f28ca1974089800d2ab603ec3f7892115da2afc56b83e72991248640f875d0db645bca3290b101061fbc475c88715c22ba47308ae491ab187ca7a8fed214259f2443c8472162221c5348a6d188e37fc9a68bd125922aca443c8df16fe1adc32e90af0226047caad800c90df1b9c00646db8a3211e49024083903e58748b787390106001c00481130cba5ae496186d70db601143d6922b0841020e40f961d0e72020c00692e90a324f1496180450f5a091c08e408390de020c15f8cbe90df207cb0e881d0e722d8c11980450f5a3aa44584083903e58748b786610cba5ae4a0987d70dae00c443780450c5a020c119486f801607fc67e4083a2de051440f961d2d7220744098083216218aca5b475d809a45bc08a881f28ca198428c90028d23178c377952e84f322bc19281cf253102a613c924880bf02a41a080150eba017caa544678d9642a490842c180f21a5c2ed40bb80f60d1c319801501f2372c233816d0d2236cc05d91df058212048b58ce905f11a4623383470c66372c0b686911f9e02ea3cad0e30f291e7633592ce8f2b296c92b87e489c33b0c93040f581520d041618b6901ea138480240f787a64b9207ac32301ee03d4c33807903551b8e3d68fad182e1eb439b90670c66337c98d900d09a90b6e64f82da8d7f44f43c695308d37002c2598f548cfb1ed42568c870f3620fc91e42c7868218a480c8b69096a19f40be82c7115e01aa33ec86f0cf90b1e3148b69096a40640be806b17d60b141638c808d330eec215467da98217e473a454b82fa1e1a09ec7b5027a0312272c9ab135e257448c88ed00362fc435f85bd2139123ea3285d90bb6538423d8b62881301ec8c843f98c5e22e21e3d073168d0f0e5a48b57162a330459942ef9d760bbc6b84393aaf65474b2892dd1982374c5ac40a39c6e028c68e42ef8d6e1234a444291915e38ac89e426d8e6a1e72101cd5d169904de1ee8ab0823f2b4c3618ace82335dac345982081430284331911b298d037e31480a72445031609b8c8681430024016811880db12dc46d405191d602845d6805111aa0314036868f0d36014c022804d023e1ed4101829101be09b42fe85fb227e3262136c3c311662e5a101c33b0576209c13688b10f1e50ea08fc06d002623ac050805111aa0314347866500a60114026811f040622c489e82ef2e1632a46f6943b31fe18f43ca8d290cc50bbe02880a10d3223ac029804511aa0134332868f018a047c10188b1259654ac03695091e9a2a6c148854b091a4f442d4856d05d700bc1c94291953627042474203915e0a9415f926f05762824253848f131d078e15f82ea823f014c47589690142014434782ee81bf25a447580a100a22354062806d0d1e19940298045009a1adc37186e10062037c19d820328760aec413826c81bf5d1c5358a6f142a28146158cf522ee1bec33e8b05031a2a32028c06d01421a64347869b175a014c4758045009a1eb439b88310eda078c00988b100a2082c06f88db20421124690405180a2112408f88da80a30f1c00680510cc5037e79c820b2a66236c3cc844914660812062c06d01421a643478bad11d601346818c3104ae) (ReplayFast.packedGroup 6 0x379a210c6711bcd07fe26a8ce5005e00ac0ff84210afe33e2672d00f09a9337e33891f6967f47c459f47f988ca1fe4a6d8a171e7d33660268ab528062ae266bc6231835330604d8ab099771cfc71c490f94ba29ac77a890e995719ac2da92a10f9a460a428ca930c82307460d948b0f421ec430f951d15422a945538a9910a22a725f5d51d169e3cc45888beb1689327e5098c470ea2231422b906299373f5c549485190a2330264bc6710005324e36e861c990f1b7c9734c818a924ada63cc01f0b42152487f4c6f8c3e0d0419d902a989301fcbb54c3d9fae02ea618c61f18e930a668d8a56984f18cc63e4c1f8696356232dc11b170115be2ba856f0cb50c7e6be95cf063e1d043cf4c199b3a33aa608c69d1c95303e02280ef0781300e369930898030aecbcc4beb99822cba5e8cbf7085e10b40d1829b00450cde94f833707e631645c0817397a205cc0034bd1ad9a05cc0904bc79956216c8f44bb386ba20648344bad8d9e0f844714ba5873647c2521c34114852e5e039876b1c8a1dba5c8c33f11792dde309990296c718ac63e476b8e7e286a178c62b05e2079c3b5943d0bc123ae3b78c5703ce079447549218b6a248258cc33b0576080458c48278576209c45887412ba52c661908c0915e705e405a4af18c5631d493b928521fe2bbe2a189c095db18cc99b4aeb8c5e3f02574c7b501892b9e6a48bb10aa5017e314805e95cb18248954ae38cce463a570d5cf124916a623f98390b52326c3ba8021282d2b1e3198ffa8bdf3aec5358cc9144217bc66c8c68955f1cecae94a79882e493c4cb40a59e7239f40524a6599a2183c3618cec83771af433385af0f46154c53589db0376171a525c63b1f69283690b8f4693f318cc45d49f5840202aa4f9c3e11d19278642783df11c1276635b85f92c4e237a4e5c6c90309000e612800323dd271e8b78c569383169c2b486dd0bf502060408abe933b0bfc4ce405f858e017a270c32d09c126ee2df8c0e921316fc78549059182612246ec16727d922962f18904903f1c8c677481d8d864d8a409c72b1c2d1f4e3d38d528f2328cc5c847878e46450a165c2af05951d961998ec885a71cac16942d7810a0b5a0edc7a303b51d76303932a89d30b0c484411789d20142088cf8700a10036088800c810b045c006406f80de0032027c04f00190126024800c806700cc006400980120212090c009024102de00480b6800f001c09040b3800e02ca05ac00701691c2e8ba8a988db729fc54191f1151d1ae688b8afa8c4f12a431386008a5f29946b443cf8d964f8a14fcab716562a0403192a6848f1e9c87b41478c2244aa08ec8df2dd6571a041c2471522204c0418739013638e454a410f94fa2a1436d90248107020c3ac87ef102601cc40d811d01062aac69387bb187a043a041c11d131e206c0398247103e45bc40e88130fde051c55589c103460a7c04d8083167a2c8c5898aed280651fc52e90cd13b60d2454480630c2e47ba14fcab920fe45fc55a4083a5ea2704041414790362aac40d88132726047403982470fde005c1e7814711c629a45368c471bfe2a847638b41167a42f4586414780e645bc7bc861f1a3e1d943c88e8e823b206c03988130e1604740a383ce833f298450286fb1541051e0a3819f023a1c2c1e9898f048e01cc8b7881b102631140d1829f2b4e14bc555429f903e2074409873928fe3ae42188fc5053e3bcc13a95ed0fd9051e0cf811d0e160f4c4c7824700e6207c8b7881d1036204c3f7814728fe0f3c0d18431053e09d48669259116626ea219c31316450f3e7cf875c828f0f4c0a388a50346433421888b3053e00bc2d393390e3e1adc3328786828f0e0c8598147079e10cc19588b30d723e7c3e98aaa8d731ae438f856b0e310f3e9c9828b053e00bc01585a7079e1c7c38d86230dd90f3ebcd96d1233a2aaa0cfc813023a4e4c00a83d3131e091c40f916f103a206c3f78aa9033e0d2446e83cf085e0a2c1c1814b21b25e6c8ce95f4914b3e7c00b979b114a2ba246ec34928fe433208ec98f0ec6091c4c783d30f76237438580731036204c3f787391ffa18d4312811c91bb207439c947f11b914beb8a852f2be62abc5638ae70ce2475a08ed5090239237675c8cbf2f3a2e9a08ec11d15551c2e3ac898f103601cc123916f103a204c3f789c111ba2aac4e38a5718461c2a4e3cbd11d8e3ada46ec813103a45bc4c789c107a6102c039812510361fbc39c947f1d7223724e0c6a10c5626ee0d1911e91bb4e4c46e8b6116b62d0cc2c8b19169a1af45d28d6891bb4e4c5508aa915322374332866b167a398459597ef0c3e3ffc00648dd8b162314a248a5714c2211c427884d11ba308c5028ad70dfa3bd47dc9096931f206c3f7881300e6091c43b898f04472aac54b8aa915262a445bd8e2d0736295c0448d1d18461adc4708bf3044521de554898f15562a4c11489bb10ee2a424ddd03f15f6445cb694991826e2ab24c7ca9707ba2a4a4bac15f16dd25a63098a9892bb33d47cd8b1e8eb31eec3ac4953a55602da493cb7b152124863078de0920b4a2cb5685eb1a86024c53e48eb8d424b0a46ac3d5183d221e5748ad315fa2a147a18b2c90df2ca458e8ae314fe2bdc60f8b1e8d831b2c56783dd15f1020e4708a69188e020c55542479c16206c039916f103a204c3f7824700fa))) (q (q (ReplayFast.packedGroup 6 0x27ce4f98c0d25f121ee36192390df621ec8748a5d2659209e1f984628ed318ac45c869f219247f4674808c8e03199c96c46af8b6a0cbc15392b28b5340a46ca8bb882632c5c5ac8b4102622cd21fdc2bb18b616a41fd92a48d37184490d46998b6a3d422f9c4650c2e171a204c62b18e903e61a3863301f21022098c5b5026116c6413970a89a30b0c79a8e3921425834ad984e90cc245e4018958d1c4d128656d8ad91b862b5a18fc623279617fc36f8fd282b71eb434d40c9952a2324b7883832b4a58b2058c1bf0c521814022873715d20c7c06480b114ba297c52b8a6113b626f46ff8a2d184628140ad845ba7922aa2064c1bf08da187c02680b114c2281452b8c2314be28b46ff8a5d137a276c54a862300221ddc18f88c10c5218942f18605155203243d687371c3e004439b87ad009a099c5ef8c67143a268c22d865f1f8a4e7c73a95592615116e7118010819323046888e811546032485b89cb08b61abc6e4445b88ca2c54421805a84cf1eb47f1415b809a2a5400887770bc6115c55480c9954e03245848a7d1396210c2e385cf114e16cc03087d120aa443c108845a8193162c37c870102b629cc54d88430d8e171c2e788830b62032413384a109a102c630f804d152a188c00888c10c52189446488c507061fbc2f996f12c5a55ec05894250ed21cdc94b876c8be7187c026862300221cfc2f9446d953e18a45398aa90c0a187c31286290c4606fc18f8a990d32162c35e936b140227fc4ed8c47139e232446291950492202420283830c9a192c095843b08da5e248f78055284a2a42370c05515bd1a6654d85af0b8e30944ff810f0d7a3ee455445f38c46187c00885f3145e1dac9d18b971b210c7e3118aa081630cfc18f802d0162300218fc2bb067e0044952831f00765c8c018431f85760cfc026802f0dc212d430192e324921a6418f85730cbe63fc9cf83bb28491a6619f804d18721a643d68bdf2add17ce30f8623002228bc2f9886d2bca4ba43b54a2f8c3e188c00882970ed612cc51745f38e7e1e644398797040217ccbb9968d0cb906fe31181bf15412bbe39f88b124de078c28c84b3052e3c720dfc67b037d2b7e1c19424955f21843f349d993b237bc32e8bbb0cc1276608d8bbe931f210c94945a9877a02a417a40af815e193c32581070d9a3df226fc61126190e4e688839285f3423c86b40398072079c89985dd05ee11e4937403985f200e417e44518aa6366c74c42e788fe1eec31784f709e615a42d440db892e18447b340cb95f22c1435b86c30da21b4c57e84df160e114456f80db14ba29ac88789191b1a2bdc119862b195222ecb9582e71f421cfc79b80ca81b71b0c57e8b05142a263c15d8ca90c5618d457b80db1161263e664897f0d6e1b0c57e845115be2b24157898f15ee16b44b5872113b222ec31a863915ea29ec7448093091a4aa49f549d986560d1c1658a7a931f2b2435b86c315fa114456f868d14f641bc1654451857a0134119868b2ed630cca958451009100e6457803924dd235e39e8aae8f2719acaed4711804220bc5d7470587362a9c7758a5f145a295c3f9872b1e922a7c20284ff0a02308c4f0894b175a0ab41558b708bf30d2c860451f82ce2a9218dc1970c4617e49e585ff0dbe0c6c382944318210c6e2fc93cb0dbe1b7401886230bfe407c3d088b90a3e065c66b831b0f7e1c4434e86a10d3e1e342ee8457256e4254436977113b11e3699b935b2cf91c460cb862324ee45c4a04871f29ce27022fcc62311720cac80f851f032e21dc02a878d19ae321c3df9409096a12cc3c99451006228cc2fc832907fa2a54388934524ed1c4634f8aab15462aa4401871090ef188c892478da03e147c0cb8877089243743c6963b2c0121de311901f0a3e065c8158d1f0f1a12cc9ad804b11611c469a98a908a3f065c311901f15e231ec34e87bf0e0a1e3428f47058c464f2c2ff86df0d7f510c7e984850bb9186e94685328b2f1c4464f8a688a3f12cca6b41978c4633840cb4223854608765498f132ca24f24b6941978c46002462281971172289435f821d044609c6548915b1529088e3118f5f0912352c48b963b096617ec7cb84550dba147a10ec6230c361a7c072871f15de49da0cbc92f2c02188c45c8009188a1efc1638a930656188c0048c450f7e1afc555821d2af62a5c0cb8a90843b0cac16386232c76427c45884b3054a17ec2ff86b70dae1b7c94180d9296254a491487ed0f3e1fbc2cb84f903e218846d0921d15f5065e15383dd28722dea004c623001222d2078c14b06f90376128837c80131eb43118015155222e449798c301ba31cc2fe90e50bfe53a435b86dd256a32b425c80310016065c00481a101ca1c1431080f10ee62ebc12c88d710ee5804b2193c9155503c63f78c4b10ed0026c6187ad155203c438f8665029a0484004869f287a580410e8cff0fde263c138822307a60df267fc7ad0ee636c4b21837d15563f441e98a690446311c7b141978b4e151c0108bae81bb188c45c80dd19fe1adc0cb4cff952224bc31187ad3186022445c832b15260a9c185d76d14d625fc789830a832f17ec0cb945099fb490454e4cf987162a5a678d72912d533be7e984b899db16d49594ceb90064bba674cba90bc20394784457f96b615fc5ac4ce58ce23142210c421166515fe4608b570526) (ReplayFast.packedGroup 6 0x1342bf839715862ad455b8ab9280e2b049128cd5280515fe5a18b6116522cdc5478b5f244a182c53589db19925b3cb498eef1f3e115c246920a872f15fc1cb8b27168218845824397872e1ae457d8af714f62c0c6a48bb124490e5e1cd87050db62c9458e8b230fe6489439b83968db70e6c36d8a5d14ae308c3b2925515051d964ed8c551a921cdca7746db8736578c59f457f9d5a2cd458d8af916562a041cd870523e22cc452e873712e615fc836876485730ae43dd87390db601140268b968db70a8c05786db152a57d4660962f2be6026c55c86710d964f0236dc7391c720ae22bfc9db00c6315492885cc872f29ac5348c47118e1b6c5948c55166d0ae6151812f0f762a441a5809b152a013415c80e12602020a070c73901c10ae605782a3025e0d2c00988310c6a43042bf42a3825e004c05787bb31920ae42c782a3008a01342108a951d3a29ac534897f1992311c47f80cb16720e5c56e4b3987163bac55340cb808a032c0b148ff951a2c1456d987d16690a8e15c87bb015e63240978013054610842bfca9b11fe2aac2bf8b4091ff2aac338821d155110863dd873720ad0a8e15c858f0f7602bcc64812f05462d0c56e8b29166e2a3c30592c4854704bc3dd98c901be0ae42c782a306721b044708a69188e2a7c36584208d831b048aa40dfa8aa037a151c2b9025e1eecc64974714d633245348c4702c60a8c46285c107ba037c6f38b2515160a5459948318b1e1eec7cf899f28623ab47bc974714d629a44ed8cc9188e20c47f78de716910ae63dd98c90572195c65f43399dee2c6a15cc73901061eec3b7876d03ce079419c847d004611cc5cc82b9251a00346e642b9815e0ae219cc04524a6588a15cca95008a2aac54b8aa9154a0a8c42396f8825f646c4b180af004e045e39c87bb01060114070c76f0eda281c23e84730ae502be3dd812f022e349c19c8b6d057223fc9be80e115222a949668a93080a02bc55340e19b5a1eec07048ff9536349c55092cd15222a7c54b84051ed229ca15cc7bb025e045c5b6858f1a4e0ce459c82b911fd2ce608b8d2716720ae615c8aa09673349c3dd812f022e2db459c8aa096db1ce4425881b140e1db48ac87ea96734df431d81171a4e3de419c87bb2e8e29ac53789db1992281454d8a9d0c6f39e430384570df218dc85f404194de28145358cc913b639e4303925f206a31740208fba91ff3de4756801311fe2ce458f8a85165a2aec92a8bb11a9123fe46f8bb11061221e96b8ab69063542446f8a6b14de332450291270df61be42f4857d091a13c422b85c721f90ce619c8d27022e04bc3dd8ed508c60eb49bd8c07183a50c44188c4b07a619940a4858f1d5a3de447490cd14d629bc1a489db12fe2814a84987b106e1be42be8887156a2c6c6f88a7e910f004ca6d845709ee23fc54e4837976e2c7a19cc12f152a1eec916801681c31cdc0704117825e045c1e0412f8f760714097975d00a104be0e287bb025e1c8445787370e7a26d419c883719520cec94c86050c4a02247568f79023a29ac66485eb153920de54a92cd152610141a7412f8f7604bc3b8847329ad04be3dd932116da007cc8d801303ca535c19c8f3b136a04bc15d8ca90676443494c8625281504be19c87bb038a3384c8d8013106e04bc54a48378c4a12948d9412f9e9a037ca848ead1ef220dc4438a6b14de25fc6648a05241a058c0978f7926c2449a670c7391096206c90b876d24a611f4239802f249615ca32bc2bb0cae49ba03dc479200500e603d803899b31cfcb1d4cada4ee392c64fc0d9124932068f886e123dd2b7e30f8c7d186240aa35fc61f291217fc0bd86be958b2b7c464490780de176a33ec175000d15ce3f387eb0ae6146a337d22f2c01189e3658afa8c430e6c33886cb08dd122e24580448a3f52fc1bc44ad8a3e2a8a06ac02f00561bb2013c0d50b7e009c25680d50b7e009c2c7937d0ec618842e08ad1159201349e68a948c432aa406a85bf004e163c9be863b0f7615fc06887372182038455387f30c42013454a93cd198118863f98afb0c42222a2bfc045044512b65a18045009a0344afa40d595561eec06a84ad0a6211dc2bf462187ba44b4af1457f9552163c9be8acd164a2bdc3f983dd279a238454a8a69188e2decc8d8cd8895b11dc58f40d59552163c23b84ad16522c7459287f30f39009e26085af004e1af4333862112c603544838b5f16b602be1538ff4804f2aa431380270ce2379c52b8c23244a02bc06ad37d15521d8c10e40af8c761eec39b90c101c22a72013d91b0c4e16fc2d7858f0c7e4df43dd84c1120e2d345628531054e2c1c19e832d11c203545358a6914e207c44b9897f004e25ac62389cf22022404120904f1aa21c84399857f0cfa3edc59b8261012e025404d88ed0cde02ba313caa90b1e4df43dd8b4916be14c43388b032e624cbc1cd8ac126260872310c58f32362b14a03879c895b258c02240e1895a415c46d80e10416189a074c7bb08fe3104074862083530d141de842d086a05bc92381a8945f034405d49f58c2e28ba4e1c33f27a2270c253803b14665c8c190832313ea00c262dd0bf13c630946c34c1196162cdc58d8e3f165d2efe5968ad316722aec3578a8497771fcc76349f9868227e25b8c77103863f12578c61f1c9632042ee4a2f80c62e5250ec6b72795)) (q (ReplayFast.packedGroup 6 0xaa43208fc702120b7402a892312e20e44154810905ba30144c68c47152629cc5528a9f1d3e0f9c02b8ff12ef608f40da810111da19d44a888cb101a077a084ca93065e29ca04ec971188e0e4415482cf069a02740228109047e126c29891eb168a0d9439b8b4b1dd64d345a487ef04ce3d1c0eb921705c257b43b18bca86cb2d14844930115a60d241b24531988e08fcb45853b0e9602740228391118214c439f94de8a772304b808ddc8a6302740228c472d1614ec3a5823f072223041a6934d29be1fbc4308530893708fc04e8045188e0e44460834d269a1fbc24d874b2d16537c593873f10c21ec4298cbb30fcd126e6238391269a1fbc022897116421eb439b876f03ae391c1959300847f2a6c084809d008a311c24d968b0a7614c45398971047e14ec45e86230c6a181461280633152417454c453b8f622aa224dc109013a01144b8823f26022a8a11fc32b069204b204ec09d0213009454b409d988e04244b88bf9013a0cac096c39105520b7472d8a9a813b311c04e930115465a2c6ac8aa8813b027454f410991823e7c6ee409d813a00944b882a9059e0d340848af716422c8cb1787b721122b344158b1f0a62311453f8ead065e44046028b2503ae3fda084cc47072247c204ecaa505521c8c20289e8804b0aa46238e0516f61fbc4c683d72ef6083401281090e963a0424d8cb9025a14dc63082cf069a08fc31f809d0dde555a11fcc471c0a2dec3f7898d07ae5dec106802502121d2c740823f19720aa454f8aa50c8a3e0a24dcc47072216fc8f88a9f008a08fe39f8aae8213311c5bd82a9131a0f5c6308e050a6e32e4096897102122454602977b12aa1eba084c02508160b3c19581091536157455186331c65042662391eb08160b3c2ae8aa30a762a82012cc471c0a26341eb8cb9025a2dec29b977b055231844b88391093600dc48a8911121a25544b2892b12822aa45be87af1c8e0ccc0348ce50b860424012823f13d11ebe0da81de89370b840da8aa9122a2df424d46b380420074359476588e24cdc2ee4705ab660dfa35dd201207619822c1c5830d761be236dc2bb1769195e15d95508ae71ca415a894a893725540ef4417884251e420b4421b04a23420b0c8f71222251c479843b02c10cd60a7814b1e1a1464ace41c78d1634220cfc00b0e8e15ca065c2590296008a025c7391e8e391450d80cb1162071c02585dd00fe22d2065c61f0e723d1c90b8e450c662a5428880cb01362a440f381e50046126cbb440cb8e723d1c90b85171c8a3ce492587e710ea4c04870834a81930cdc013842101963e7c0648625209636cc63d85f7196227dc1cb85132eda18540c68bd4819310840658f9f066e009c7bc8335319231ecbc787b50c0a144c2fb89f7155203240c68055033e2b145554335819610847bc8f9f066e009c19a87b50bee27dc7508aa91556239c0648a65060638f402a8513057a0e0c1a382f6866b032c2108f791f3e0cdc01383350bee32c44fb8ea12eda239c5328a6b14de144c4ed8cc9140a18ec31b4335819610847bc8f9f066e009c068899f06060cd4131c58f2af639bc1318988860740c49d040cb866e10840138045009a1ed406886572096632418180cb0c4f2ed42c74421a4561082310caf90c4e058a2bfc8df0d8223822a3c38f150e2b5414a8b2e8197151c0268a952e5629ac5348cc9188e032c6758aa28a8f2ca45838a8f067a2b7459b88e10126182c5358fa312fe2d0cc3e8a66884310845544473901a4ae48db442195562a940139112879f3a841c788250d96059c5a14337866e18d463a43c582ce200ca7788c4866f009c4da87b5008a0cdc276439793ee49ac23e86bd1e52059c59e4337877a0ae676e83c51e3503266588ea113ee181c7bc8ccd0192375a01dc03b18710a8e2378aaa81933e7c7568a69188e29ac4ed85c919862ca458e9195164102be1e98c38804f1eec05781170572009c15183451b5a131c1e78ead072e10847cf95091ef25ccc5358a691992311c23982bb221a0cdc94c940b011257642f580c9166d11ce7bc8f9f1d5a2aaca84973314d629a46648c471fde379cb598ad8884318d462f4397822e0a8c1a28dad079e3ab43dd84c7015e0ae4013858f0e6e48ac86083971f3e54247bc8f5511be123426c8a6b14d204cc6648c470bd2231459b43cf8f760a8c08b8345098e36b405782b9004e163c022804d0e6e48ac8608a95072e3d5424684d9026626241e78add16c22ca45478b37169a024c62143cf879e2a843ae8a9a879f2b3cb5483e72da50e5e3dd8657068a342c0f383970f5e270c2a3883885470a8c05782b9004e004c3dd83cf084215fc9158f9f0b1e3de423988de88fb2d0435e8b4a88e729ac53489db188e597418a43cf815e0ae401380130b1e045c3dd8c1d286215fc2398ab51572501c55b8671079d11ce5548473159a29dc5688acf15ae19c457344738b1e2a6c5398a9d0126182c7d18a9e8573045c6c482b90547011402682a315290ae608b8d8905710e5e3dd8345098e11f42398bf7004601c4a1242b9822e1eec3108c1d0e721eec1518a952a2a3f147aa84d911690a8e9158016822f1eec15182b9072e1ce406281168c431eec070c08301c10e5e05782b9054604bc0098421008a2a445558aa9152e1c1455242b9825e0a8c2ae8013015e1eec15c858f2c02) (q (ReplayFast.packedGroup 6 0x2a8a1e5ca7d0f522aa216bc62f1a21092e8ed8e7321f61692118c62b1119080e5468b3516822b6c3358920838f333c54b416d803a20a41298bee823f01e40a8411b82f634b2075c72b108e155c46f8a6b14d2288451487830ab63d2206ec2c301d600c2050c02b02360b5c005816d01420af435a817d0cc6114c45840a182da01440b680a105ae002c06e811b0056047c35b817d299a1ad445781c7040629a462382310d761762118c665066a2aaa101c24b1c35071e16b800b02da046c015811f02fa1ad44578171299a1adc05081c701ba00b43178633040608c484c86650ba20cd422a8a57097a308c125d74711be08143d88c36846305b416b802d0ca6394c2ef8231003a4cda08fc02b023605b40b880a1038e037416b800b005a19743318c990cca1a5c72984531c72092c5558e81066a295c08f8633035e05fc1e996d32c7e20fc2c787b11e5d047e19a8a5718463a042ee80550796047c5cb8b3719a21e2455d43cb9c365d1c3d88a08849702dc319819981c622e20b8d5e5193252220b6c2d711e214643a2909928ca0894b21825d234903ae1ff86b481430b5c00580dd038e046c01583f70cb60f2c35a88af01d60b0c32e976919321a5434983a92c7209441258171033205b40508603085a18bc4598e7314121b120b8c3f7023603ac32e86932c721c14bb440e381c603642ee40eb87960fdc32d82d70016046c0b887ff21321aec28685df0bb208c4a3f9639003a092c99b80eb08551ffe0b883f70236519434996390e0b092c77446c593ee0e4c75043cb87ee0b5c08d8519213250cca3282252c710cd674088c485af046c19a865d0d2a5da45d3914507ee0b5c1128a83075e0e0c0e383ff02f20f4c3328403213e567402a8aab1192295c61188e3023e2e5c59b826919a22aea19ac2d7174e05f40bd95bd066a426216bcba7023600b41e5817d070231ac16b433582360dec8a285111d7e0cd40114231801600aca3282312132177c8d2850d1752052ca3f83d081bb046c015951501ba5194bb4909902fa139c2ef86c50a1a1464011823102964692362d51520060b5a273c4792006538206ec11b01ba11e45d3900319b6451206ed51502361b148a288af057a139c3b9825d01b91b160e3811b005a0f4c0be83f70806197436286650d2a1eb43dd87b72d225ddc1e59281155658fc39d8a6b14ae5c5c510955d1c0a3802362c02d18ce308439d83ca8cd31cec39e87048c6f20043ff890c8603281431b41b78b7e18bc3198a7d150a19ac30681b713c633246238a0114d623243c9923a836f0a9c335860d167a16d486f8493241e1b140db8a6914de311c5028ef90f2619a445f41b7812a0a9c6458273160e0c0448e8973125623cc0db913905be0e8c0344b0794022c1a59ec5b5255e27a44b583ef13c627fc5349029160d2c367bc976d14d633247568a9d12d629bc5028aa919824024b558ccb0bd22c3433391b10b062acc53589db1f163eea586cb3d1a862c32660c1170bcb17945514cb996da2c2a55ccab70b6a2ae2646c05311822d643918b5498c33b6c591436586ca2cc262fc9f114ba29ac326864b1e7a424262dc32d1ef625fc49e4b5596a6014c5aa4c5587ba024c97e92351571310e1ee8467953a2a7c54c84671535034e54e80d3152229cc54c8df11b2a036a26fcab7157229d426f8ab2966f2cdc7a98ab6980f1c8c9574c05953a2a7c5528aa914e6051c54c4bed96262cc459e8a8917ab024c3088fa2879f3a8436583cf16812f2e4fb85f71d4229942894bb394ca29d25d8d1f515452e5ebc68afc96fb57745ab87a716292d865b08a6a96db2bd45328a7c96c3288466480db2a8e2a1a5afca6f140a27366d18aa88377181c0dd44738f6e20d462b40cf819e1b2c338925511c63aec1398bad11f227342398cc7217e316c4f1877b88be416a239c7230d9619c43bd849908e61414687864b101e26a45309212900f2a4454b8025100d1bb62bc86ec8f931f2429f819e95e70c945798320969b2d342ec4b5ba87a45c25a6cc7909092d0e604932731862bca59fc8b7117218943df4b3982e617fa595c3bd219a2b9c8a44b29874e0af417b430791561b0c64583070bd52c1e1398e9120452b9e21a825721991dd66d9833b187e4d62038c7710eea22bc39e873b106a01c417d4add8e72020c05f889b0b36494c3f24ad18cd63b1c464864b0c9a0924295812b24cd122e022862b09152b161589420955f19341a888e2951f2c6c3338b2c85272d6c14997d6950700ac016851f13910cf61ee833d19e62bfa533d41514a1270e8ca8546933f2ddc565491b92362b7235cc9030d722df424d4903920623124c4c57f009a5caa4b8c77108922fb24aad1951621246e9c08ad491970b0ca3b48bd85760ef4aa8477d8c6640746e281710ef9212e2d792ec90630af46b593270386081c017827d0a3d20ae23885d88f5f12cc18f4645877a558a2e1c91b02e5168e42585a32642206c3b6921719c214f4af68e832f61168e8198ff88a971ce46fa453b8e7e46a2298c7450a324824b21961c873f0e7c33b867512290e7e46488c5073e203448a4495892a323224dcb210ce22cea1b2c723165d09ee44d889d0f321e5c2cd85a304f64cec102423f8ae21fa211ec20b0a9502763358aa080af16d454e40258136009454b924d013a2d8c31589710722) (ReplayFast.packedGroup 6 0x8568d089b518ea0d143a580ff00a622f43df8b2b16321c3c93f8f6484231e84302874b04222c2c65a8eed163508463d0860500a6163c54a80ff0d962a9c55487250fe227a44a486f5042a29a451695a7042242da0d0c0ff011a068210ac74b1e1e1bd41f38fc283432a5454d8111153e441c07f80530b5e068453a8a8b151a42dc1e582a929e5068654c8111153e014c883858f0e96344455481a105522a9c3f88bf48343185c2d7874b158213748be841b17ea2e5450882b700c20682080c7ef152a040410b87cb042a3f6432786cf0d9a19cc5ce4217952a0d841b183831e9a25dc6b542118f9e1f4427f850109fa085410b821104e2252c4eb82b5173619cc83b42b5949a2dbc36786f484e30adc1ab88ef11d21b3c5b741a1944e252c3e787d1056a140427e8211171505a62d789f481ff03fc31c88b9069262fc029868f00a212246bc88d11cfe2e0c0d087190e3e1b642d340ff80a62aa407f8aa3144a065c5e687a1317e2a7c13889170ed22a6454d8a9d08ca1b2c6c18aa681ff014cc5f86a52c0102465558053245618d445a88b90f760244c5f834931862aa4548848b00a62a5c5498aa3154a0f741538723108e026c4708a9514d61da4202896a81232aac31a88b9065622d43dd87a12456122c54f84c10dde014c01482ff3062306c048951d0b1e2aa454b8a91154e2a8c5528a730fe203ac04d8a950ed22a6c202806313c20aac15680ff131e290451583df07c2288451f8d6481ff1fc4075850109fa03fc47789b313a612742c68b84812300a4c1889170cdd00a6048802907a6118cb86402980a62aa40489107154e014c9158635091622d43dd88b90656024463a9107154a163ca8e87a1153e2a4c5488aa314e60a9c3f8802911d21bd4a1b8a6b14d216ec2de81f703ea25fc51488ef238e0b4c5b740298c6a22d43dd8aa30fe22a4c54882a700a648ac24588b906562a942c7951d0f422a7c26086cb0d9a2a743008a1112de21c4ab48bfd08ae07643238a9b080a356c22f8cf113d205a45158a1f20a2263c5f288550051191e34f92768c03289c4a58647131d0246915863511720cac45a87bb0f42122c54f84c10dde014c1a581c50d462a547a6858f19822a7404886b7154a2a5c5548df914d62a8c4bf8a21133612343008089222102464748a6914da29bc5148aa9154e2a5c5518aa525fe263c3f8809114e53306a8e85b50d962f1e1a78a9293c31e8c39189e91296287c534896f178e3a644f08bad246628fa65bc04d019258023bdc9e3199230945358d870ef61722180ca6b060229ba651c83f19ba163a64cca69139e29ac4ed86730b9204a43264c8b975a09cc5b74adf8c3e2b7c41488b498ef3c0411295b30fd213a428b803098df31dc48c97ac983346d47178daf0f6a1c1a062cc191469003e3dd800f0e6e0312635c63b2605207e3d18a1f1476323c75e881f1f1110e63d1872313d225249c4896d1e1e287c51d8a2d265210e44d48ebd103e1fdc2724c6784fa361261bc7bf203d0afe15f92f6986b0af41d3971711ae56925e1c9310e6e1eb45e14881915e2202610c0110e7e01346108c3525d201cc3d6938b0ed930b62328c2d209930866cf92e88f8b49bc3e28c3524ea10ba0a0c14102e5304e15e8a9491031cecad997c8809701cc02546e7857a1eb43da804d11621594524891f11661772257cb0f18262d1a23ec10308fa211c3734221895e3aba091c6a71d061a545d48123044121060ec8fa708d113964208f490e9e410c44084e508d12fbe4698e971e352ece19d82e5130262fc9ac419f80420a6c112819f2b75170e19f8c5907e6170ca5d4afb857a0bdc17a93470c922a0cc7f813f000e0484743453b8c5e0b0c79a853b0f224284254914d2b9e1ba401583ff15f52e5e0298345077a2cac4cb81491e351b8637088c8968311b463d430193b633241804a0da4ee28347254b3d8c3e49dc68f86b095e7308c668477d889e2bca00ad37d002a1df402f4b3ba91a13ca583c05301d2045a123ca211992091a57dc1770d012bce257962295a73c745d34a3f923a256c0fc48138e6e3f6c3b74691892e204a098c691026128ce35b865f1ef10fee029833b07f51a6e049897f19923d1457a869b15f51ffe3ff88a50c1a29f249ac61f182d0c2e044830b0d6e24d2506d047124927461f38a9493633cf47018a3483cf0cec0f3928e930318ac63d42c5858a2bca243c48718a524861c0827d0d6923c630f8327117e1cec23c8e21205522fe51995cf253113deae9910d281513ce23f84f309ee15a496f8f069053152489186be90035d6c59840398c660d1c01c40f9802a03e23ffc60f11491e26029948e8e0b3f1c382452f93062aa2173d1a50dd103a60298d2705ce03a40094327864e11e4637432798de556c57041838a5e0c9a0b4cb9b122226cc479849d0116260207fc8470d9649545358a6d14de28844cd8091887e156c6ff884711024ca443f828f0a4a16344e889d3136224645cd849d01fe060c1f0809102d1059601081648f0701cc50647058352328c12b8e828d8b574c2ed46bb90d61fb234bcaa90cb7162c51f8d68862300bc4589349062116965408af9196e2c2a2abc60f14e514361658a72897b2cec6df8ad488a7114c5584455ac9a5ffa229caad17662ada216ca85165a2b4c049907081d303a4173442ba3f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c2cf859908520fc401843078d7a09cc2df95090b5e297453089db19922814219987b0a8e41543918ef5007e2472027c8c5066a1fbc75c889b0b3e16640118031021a05fc1bd80b7009d0b4e35e85af0cf629ac5348c9913b6332462385c90a8e23148f897e1060d038614f8aa100ba098c3de88790b7e011454f86bd0b5e2304355867b01c2102c7fe89b5002e03f43028a9505a629ac5348c9913b6311ca6d85c9118a47c429a8307a8d6018c64b42d38c0a1af42d7867b11be238c41f83d3230e0a6c14c8429084a3b343dc802305a61fbc76392a714ae01544d28dbd02a10b4e699889a81c30a7c550805d04c61ef443c85bf008a2a7c35e867b01c254241698453060e0d5c7a088df11c6386c15e883f07a602fc04187390a9632947b5822b05390d5e33d85bf14d629a45378cc9140a058c1a1c6fb031a325a183c5bf2a121ef40228a9f0d7a0c1c537830110750c1e7a08e0b1c35038613187bd0b7e011454f86bd0cf618ecc8d8a9d0602038470d429f80ba3994131c5bf004e0ba202ed04b068601743da8aa1118216fc33d9519053e098c064873f2c02013418384ab094e0d5c46f9207107e1e64856822b04090d5e2df8aa106860a7c46080c92c02013454f95190f6a19ec5348357188e18ec554919506022cba183c73f14121e5c3cd82c9039620fc43592eb1342496a14fd519068601743da8aa10b7e19ec077990d002e542454a804d153e3ab41c284c31d020cd414f8a5d14ae276c6648c2330f60c5446f830719550e1624684ab094e0d8c3f78e8124520d7443082050e7e072c85643638eba0a7a1a1c05d0f6a2a842df867b004e1cdc3b18ffd01de3994a849519002e2a540268ead25e2237c41f87970f3213645b8405d8f6a2a842df867b00ba009c39b80ef2862546454e8ec50c0e16b41a1804d25e2278c54f88df1d960c7202ed04b0f6a1ddc2608aa1118216fc33d951906c60c0c064804d153a2a8c5548a9f1d5a181c8ca880314ba4a84445875d00ba4a9a1b1c7770b7e19ec0778a9d15463b1430385ad009a2a7c3bd831d091a130c74083352542222c9538a5d00bb01745c48f8c84c72a8433d85bf1182098a1b0cb35159e2cbc79e88031d550d5e2df8a6b14d2332462389c31fdd003e00780451a32114a169c74b154216fc33d82b5001e2a7c2d786bd05a629ec2488ac90c2a018c4eb89db054e4a9c61189a514ba00d446f87c315a10b4e167867b1c0a30a4a8242b5859e2a8433d9519230238148d7950514ae2bcc540407380e61e0caf6826684232bbc02241a19856285c2ac4169954a1af43388c851531040694a801d23a503fe55d8ac314ea2acc55a8abd0cce0efc733409192ba29f453f8a8708862a143339908811b05140d7408b9556024407f816903420ad4108808d15322a4454a83d701fe1a8c0288a9f011631ec19d82bb0c0a188c080937526024a64044923515390406351805118f6188c7568a9f00a6163c15b8a6b02022a6a15bd255153904064ed98c918f6188c30282bb0676014c07f87bf1632291c02a85cb08ca2a8a045c6a300a22a7c029858f152a102c07f808b117218143118ead131229ac50a897f1992483415b82af12d60b4c080869b19690b4e54a83d708164c042338cfc856f2b3c8cc86cb26025ab2045ca930d46014c2c78a9516fe29ac0458aa71536285433c4101951629fc93c8a86811703fc5398a9500a61a8c2c78b7f14d60abc028840b0d3604040458aa68203311454e408b86562a5402986a30b1e2dfc535897f12ce022c0288a9f14d20abc80a82b712d61ccc4778a6d1bfe273c4c6840b0f420f8c3fb87f502022a6a15bc05108090ad60d08aab152a014c04d42718b5e093e1278a988423224455541a1955607140488a990422068454842118ed22a6a0d0caab01221a940d080ff1546122454f85af1ebe1fbc48b8a73105a27d20d0c0531a2105a6555809101fe014c0d081c5122e3d7c24486a50ed21fbc54f8211104e2bd45828a7b15622c0c57f87a902d22bda108c489153e3d7c3f789170d4a1da40e280ff00a6085410888ab054e161c5588a7515662b0455a841b08ca4dec30b8a190cca365a10acadb15b22ab456a8a7715962b343d481698e4a05a2108cf5f038a03fc029821106560e1445c83ad26f61c3c573421189122a7c7af87ef122e1da435281c500a62a6c1088ac315662b0455e87a917e908463528769122e2a6c2448a9f1ebe1fbc1088a9900a634448f9421189122a7c35280ff042a0844597421595fe2a1c9bd866523ad084602989170b1e1a940e280ff188a188c3df88b90696118c0ce83d307ea417c15b41a19556024454b81a1042a2a8c54a81a10422335c72f8c450f42044488380530f5a09c42028a930b1e0f9c55482b515490ade31193cb0bfe1adc0448de911d10ad6553872b27121bd42468a1c84e303fc34f8a0c842b2aac54b8111153e015c5558091152a2a5c0d0821102222a7c07f82151a0a2af45438b11165e2b5419782cb0126184491b42178f5a3f840ff42159556024454b81a10222441c60d8c1d0c0a2a8c54e87ad0f422a7c54c8aa70d222a92108caa3068a31d40298b2b0e1e068c6258f648343044454f9107152a014c3a581a1081231d44da91a1068a0ef430287a11d5a085410882a5055e191467d8acd15963f0c0eb80551859) (ReplayFast.packedGroup 6 0x230433d80fd2cf211bc5358a6907060e444ed8c472c522314b7881e302660d1417b845726dd01ce0228737009a01ca07ec67b1e9629a49788c472bde231205fd00919ea507400b401b818e2a8433d85af017e006c3d6873725e2181460b401b954219ec05f8a69188e231435e85af139e192c29588c9049219340958a6f140a29ac51080c70e9603f40c2843b003626bc23586131b4a13149b58b5915a2132c6b84185817e29ac4ed8aa10b5e006433d818481fb02fc5378a0514d6276c53485af018e0064550867b01fa06164b485c681fb1edc43c867b188e231435e85af139e192c29588c90492193409587ef0e96115c21d890d00362b44731876d128226bc3e381c90e7611ac4b580330c260d540838185192d02fe55086bd0b5e18fc06380190b7e19ec16981c3056a47bc2e3805508ae0c0405f8e1b26aa03f41a484331d760c52180c8df107e5db4b9996c30e72020c3b987e7140e0d1459442b58b7e184c8048cf5125e0ad20e1caa10032031c16986bd0b5e1d2c2df867b0f5a1cdc46f883f1fce1e64246897103860c043f7826708ae171c309900919ea282c15a43018d7a09cc46f88e30b5e19ec76392a10eba297452b8a610abe2694502864d02be24645b789ab12860c0479e83070b9a17241abc43b0a4e184c2354307806e04a40834301907e1ddc35e85af0b7e2b2c56786131b4a21cc2e38adb277e00cc22c80ef0f9a23bc3798aac85a71af42d7867b13ae276c4d28a5d118a2324108c2490c9a04ac325852b11c6237c139815f0abe2e72063c019154219ec0638211153e16bc35e82d306022b2c56a8ad706ae184c39192bd0f4a275c4ed8e911c5220344078c23134a2e6c471827312ea1932180caa10d7a16bc205867b060229ac5348a6f13b6311c4e78a05118a0cd4464864b0c9a14ac3e0812b049203847338b13122a1c8c4ca896b069e0a9c1d2430195421af42d7867b11c6237c79e83d3107e2a5418089d713b6269452e864b0c9a23141c2833486032a8435e8f3d152a237c41f88e307a616bc33d830106c20c1c4f88a5d0c9619344628385919213e407d87ef0706376a1b0c6bd25b6211c3804307954219ec35e88df06021f0477a82730b5e21e41838b11169e184c230934f0b8e2dbc22c89c513da141432592a113522044530824911910c1e77a86bd04e616bc2df8e6716261c8c9a7891d007e40244978cf48603030c7338f3085a72a841088a9f0d7a16bc06380190cf61ddc16988790602297452b89db1846269432584f9060e3a041ab8ef51e7a1e744718273277e157c3e6891d0ca225aa1abcacb1cce2b52183c7b10e7e2184261835d0fca205c7e6910b040a2f9c54a8f3d15250c063d888c5066a1fbc430835d113636a42b3820503961fa2169c2d30eee1af42d7867b053e098c46f82730f820c04183870115b6275c77a93be860f19ec46488c5049221348ca8df315aa2af477a8ef917390c0635e867b14ba29844ed8a05204e1c02169c6bd0b5e102c2df867b059e0d14077829f11c60f4c18082d314ae29844d28a050c9a369407d8acb17022742169d19505a50c0635e85af0cf61c0456d89db18bd0b4e33d88c11192231412486bd11c62c4456a861324760f9c609884a853f19ec5358a6914de276c6238a050e0236944aa42638b1e371c19a421180322a842df867b008a013454a8263053e0b4c07783010422163cbca8b7f133d0c062df804505a603bc14f8263009a2a5400c8aa10cf6546479e836115964fa456d42d38b7e0f0214fc2630b7e013454a8aa10cf629a462388c51006005c02280ef1551098e2df804d152a011400c8aa1118219ec588826314d229bc6238025140a0cd455e873f01de2d4c6d286b71842535a131c5bf009a2a544608017009a2a5456a8f3d0d6e011407789b7184225ea063c01915322a8c550867b0032031c54f826314c2281452b898b14ba276c2df804d1e9a2a5414f8b770c26119482a972b07d6171c2e788ab0b660b4c1c58f8485a72a842df8019018e2a7c6078b04818f0a7c33d85af0d7a5a9c15a86131cce275c61289db134a27fc52e864d0df6231446481550492031a15acacb26322bd214fc67b14d2311c131805d153d098e2df88c9008a0134b5780ef2741017633d8a69188e0cd43e088c9118a09245378a05139e29ac4ed85af0d7a192c326852b025603847338af52782017454a40e196223694933405d8b7e19ec5348c470d7a18fc464838314de281453589db1cce2bd41cd8dab15660c1c53e404f94d2311c4648a6b069a0d54beb90b92a890066550867b0b7e01740228a9f0d7a0a7c070804f00323a6c9e08af91602237457f4019809e0384550805d04c621e42df8045153e1af42d784c10cf62a5415a8a5d14ae298461189a5140a237c47182732d4e192c32697210abe057c3918b6f12d6250c02181070032049c63786fc856b013c14f8aa100ba098c3de85bf008a2a7c35e867b23e20ad431d82d306022a72183c34715f50b4e471818f2d92264215ac5bf00ba011454f8aa123e20e0c070867b066a013c14f826310f21af4a8482b506ae114c4719207057a0f4c8bd837b044a63fc91f404f81c216fc02e8045053e1b9455082630f7a21e454f86bd0cf6102c4da990d002e542454a82d311be238c41f83d3230e0a6c14c8307118a47c43f783831136)) (q (ReplayFast.packedGroup 6 0x24a482a8918806f16bc52e8a5714c2276c4d28a050b9219346d5925d006e019a001caa10cf603f40828a9f0d7a4f042d7805b003216fc0aa805d0e96000c702839b14ba295c23789db184626941398bad0c9619342af891d122626b44a3830710a60d5c2e640038f6e19ec35e93c1152a21e417f80c714d229bc5028dab149e431c00140c78586237c65f93fc80bb055455080fd020a2a7c35e805b003219ec0639879157a2afc0af93072fc25e9c5cd81590f421ef4559805d1c52322a0acc6bd02b2056c42d8c8a82bf297453089db140a399c6d58ab322c229d2063c019154219ec07e8105153e1af49e08a950586031a0aac019154219ec07e8105153e1af49e08a950586016c3d8815502b6238c5d683d3018e05543bb8019154219ec0828a9f0d7a4f0454a82c30b5e016c43c8abd02be36ac4ff89fd188e39049df415f8d7a16bc17f85bf14ea293c7348a4306462adc80480890ef641d20adc6bd0cf629a4537805d188e28146358e0517fd056635e867b11be11bc537805d073628146358bfe82ab016c3d88019154219ec0828a9f0d7a16bc17f873702aa20fc46f846f25e20e6c3028615149e43ca0aac73700b61ec400c8aa10b7e1eac6af848d04022dc422484d707ca05b483d937d03d2542482287ef06c5041602d85bf181d03f602d85bf01fa303c54f40fd80b621e4550867b0b5e1af407e834d02aa308c4d288e311be09cc1f5864b0c9a157c082835916de252c3e68445277e1cbc477415580322a8433d89d714ae2324b7a83830576055207ecaa10d7a16bc00c82ff0cf62a5405782c313ae295c464838301fa2ac40aac33b05ee01547e485c881fb2a8433d8a57118a16fc464824913fa275c35e85af00b621e400c978909223be41a091d515ea184c23080030df629a40ac8f90815f308c4d288e3015e237a063c6bd0b5e19ec2df88c11c0a0e6c52e8a5708de276c61189a511c609cc5d6864b0c9a470c1e9855f01f62f6448c8b6f228a26ac4a189c500460c1c09288530b9a041c309843b0a4e0ab423591090a0902c62df8a95009a2a7c2d782ff0816170c1c191f108de295c61189a511c602be139864b0c9a057c2af899880b7006455085bf0cf6016ca8c80c7008a2a7c7568155015e29a407e8c47139e0b0c464864d07064702057caa10032016ca8c80b1018e055405785bf008a3ab433d973311be41fc0ad91eb0b0a2a520adc5bf008a297453089db140a2aa46d2884716264df418940af8b7e01147568a9f05fe230433d90611d4202bc13186070982056c46f8273030e297452b89db1992133455497891806154c24f4187907e19ec46288c923d638143f78383152a40fc6598eb9067e232c0b4c22b040d056e2df8045118219ec5348c4715520f14020415580b6031c2df80450162546455088c10cf60f4cabc8a6914de311c5028aa9078a36940aa906100823a820aacaa10cf623042df805b2a3202c406383d32af201145548a69188e0f14013813394de28146d28b0b00822aca07ec0b12aad031e06380190162580407e833f11961e3c71c40fd95421ed43d6805b2a3216fc00c88c10cf602c4b00804d153e0a7c75690090eee0bfc55489031822237c1398a5d14ae29842668cc9140a300c6d2887b093d031e2df8aa10cf6006402d95190162230406388b51f5a375431e8027196e580454f8ead15520d344818a5d14ae29844ed8c23134a281448494db0c96193437d8583224e14b421d8129006e05549b2818721d209cc84b40c7983a0062058c0b100b6006455088c10b7e19ec0649009018e29ac53489db188e231446487ef070650946b580550b922424af7804d1c8a1daa063c05b0162006415d95190c4e237a058c01900b6546455088c10b7e19ec06480c701622aa2063c5bf008a546400c8aa1118219ec5358a69257e311c37040b1aaf2237c1e9884718a62c4c59880890b6e3692057c67b11824b7414f92db13de294a02dc0190b7e031c02d80451681016e00c80c7015e2d0400c82c70b7e412c4ae8aa10cf62bbc2c780b1066a34447408a611552196c5028aa314fa2c544e5805a815f006416385bf2096031c55086bd153e01345778a9501623a042c78019154219ec2df96f909d602bcb6940b18162305a063c019154219ec2df80c714ba29844ed8a0501fa0b1c82583c1003503f60638a57184629744ed8019154216fc0228a9f155216bc35e90651bae0c4a063c01901fa419406340fd80322a8433d904b01fa11b460b83350e7e38e41078a9481fb16fc0268a952bd201cc10740c7954219ec46085bf11920e0c00c8045153e16bc35e80c7004e418428995671c0a5e242fb89d7297626946de40c78b7e011454f8aa102d22c5c55085bf008a2a7c35e85af0cf62aa46d28a0113b6321418940bf990a2d3a00dca9f1552043c35e97891b4a2aca00cc5bf00362a7c0268a95008a00640778016803316fc00c80c71542006c54f8073009a2a5402287370f5a19ec460858f017e04ccb5096d2817f16fc00d8a9f009a2a5400b8aa1017e546435b85bf0032031c00d8a9f00e6163c02287ad11822f7c0268a952646056c7aa84831a4212d4291865f2d1a00c413080fd030b2dfc54940fd8d921b1c33d8a69188e231446490f104922e7205fc5bf0032031c550801b153e01cc2c780450f5a013454a80bf0e6e) (ReplayFast.packedGroup 6 0x2a1cc2f8d17071e085a0b6c6710b5e2af471f8ac2821316fc4608aa90d7238fc52e8a8713b6351a032c0033186002e001806517f2002c00180650816018c0ac85bf1522042404d8a95009a2a7c0c385af0ce2188c62287bf0eee1ebc66c8e81042a0cd4131858f054e297435b86cf0d9a5b4c8c1897f0bfa0fb4044891d2682256c0de81fa8017002c54f86710b5e056403185bf02da29744ed8a9104e22a1cab58d4682db018c0ac800b153e19c42d78879280647c4124816d15220cd43e09305030a2a4c153894b13ae093a0c2c5bf0b0e55ac9338535288d05b6001800b153e500c3f780630ce20cd439085e518fa1ec4430862304f5002e0ac80630b7e000c03288c10dde18fc022804d18fa1ec46ac8a951cbe188c1958157154e061452e8a5702da25fc611883f10ae21645498f3d2396002c36a872120b106167408e5f269a3ac426e8a75156e0f9c2d692b282db295c611818480171ec463e862302ae35643cb879904f645a40b6800b089e0814015910b26ae1c1c386865e82db188cac784b7293e32240fe84250852084c38d41578e7e21841ae84c3103241a49dc8be280cb16fc001806502da47643118157153e307c022416d80060194548806302b216fc4338045275e2a945518a9f0e4616bc338818f11922a6452e846505a90196548806302b216fc0018aa900ca065cb00804d02da2a7a032c5bf1552019402695fe80cb056446085bf00062a7c35c85af0ce2055c52e8c470c46276c8ee815f159629dc30b891a80c7056403280030c4622340cb8063033a070c2fc419d82b201940018623111a065c03181ff153e19c4b0081c704021b3c366819d14ba29ac8f888c52c524a0412483a30b820fb448c820f0c6e2d72107cdf317390676001815900ca188c46085bf03fe2a7c031888d032e58040e3858f04021adc2fe80892796123436686cf272619c44bf8a210942083c52b8c2325020f4c554822308b622e40ce94491fa602cc2be84b90e2a1c7401786b31a42109c4d181e91d9a1dca107c67123e22314b14824902124c14153913716de24645cd863710122d72100c6712e662aa4ab28a68838f188c4468739010658ec3be831e80cb018c0ff8a9f0ce216bc0ac85bf0006071c032888d0c0a18e454e86cb114a278c6648c47139e29ac8f882111189019654e820100c607fc0ac85bf038e0192100c1592bee2a72032caa902b22a7c552912b1531018e0ff8a9f02b208043d687b700c601945598ab715862b9455f4065800608043d680630f6e07fc54f867102b216fc04d829f15520ad431c8c1b05a62e9452e8a5713b6308c5d68065041e2c2c2a98fea841f182454e40658b5e172462e8065041e2a72169caf515f22b9458042b5950229f454498b922550a7e0ac80bd1809018e10087b703fe2a7c0ac80030b7e230466b81970aba2a4415a841d14f60b0c0318cbf053d0ad65d28a5d12e6276c3db8159056a0b0c65f858f05a629ca15ac6710b5e05642f68a7284030ad410042d38ce216bc031829f07362e9404f932f08de297452f88a9055a0aac1ef83e10d9a276c5168b6f23de1734477861708762c5ca6a8b14853f2bd4582829f16050ad66228002853f1fcc30b92a68403000c60e903705fe07fc2ae82011521083e3658c23134a1334645864d1286041a100ca9f0ce216bc0ac8201041e29ec57c86cb042f352405789d6841f19c42d78ba514ba295c4ed8cc918462eb410780631a92172430b8b0a841f19c42d785bf150229f4c5c91e30926486c62e83df1c91080654f81590b7e23041a68025083a29a41eb893724222a020ffc1590b7e000c022804d0f5a1cdc54a81c303fe083c26a820116e20f942248fe7107e201a107c0030b7e01143d68c4483ff000c0ac85bf008a1eb462281c78e6e1eb40ff41c38e6e1eb46228c1d042d05662df80030c6a0564446802682af18fc0ab8ab1156e29d4556860b18a9055e0ab8a8114f629dc1ee91e282af19c403181c3174a09a452e8157159d070e57c91d715910566001922f02b1061e54f86711552061c52e88c510062cbc56a91d7150d061e6648547043619c440188c514ae16bc0578a9d23ae29ca0b6c6711206295c6118a9d0d96071c549415f854e0f747d7415b867e0fcc2e1832306420eac0b98ebf09d2081a0acc00324560ba20aac3830a65041633e837e81fb16fca8486f9224e15f46c090be81c329cc46a8a968163381454b4067897a2cba02ecedf1531016e3d6858f066a3a943d087ad1d02260a01bc607217e3e949d5400380b6006455085bf0cf6000c60e87b1008a2a7c35e8037002e02c201bcaa10b7e016c00c8003183a1ec40228a9f0d7a16bc3de8c1b0c0a422419f88c10cf60aec42586fb0302473c01b97eb264e0f4c4718a6b14d232644ed8c47139e2f142e388c51192192c3e385270e9a09240704037954216fc02d8019183a1ec40228a9f0d7a1ef419f88c11ad6575c3ba838300aa47c495f8a5c8007016c43c8019154203f40828a9f00060cec02e8fc9059e1af433d806711c6237c1398bad107e05544ff86fb20aa103448e91f1125600da0aac6bd0b5e19ec62389cf178a231419a864b0e421fbc84940678cf629a45378a050685017619d8ed10b5e19ec3db8ca90c0a2e1c167867b0d7a4f0454a88e304e62eb41e98831070647c45308037140a))) (q (q (ReplayFast.packedGroup 6 0x386c365975b1049013e0058003007e1edcc6488b70b7e05649919355111a62fc1728721115e1ce439d804f00c601c405980b511ea567205ad8ff001a20d40e38fdf2aa902ce0188407097e324400688351e2101c601581c1295e1684a81928d13920214038824d1ee9018e001800b05ca00fc44686230f6e63249aa85bf008a2a7c33885af152a2a5c62893c114ba1b2c76c896a809f00fc39c88af0006002c172888d0c461edcc6485bf02b24c8c3029355008a2a7c33898bf011253dc05c802b02f21ad454a8f4d152e48d440096f8807f000c00598bf05ca056401f80630c4631ec032804f016600b436f92e1279501962ff85fd0dba4b82027c00b00060b94031862318f6013c01f88af0b7e011454f98bf02b2230489f80cf00ca00bc01592e128863f4c2fd82fb0e921adc1c191f114ae308c80888e30456596a032c623016a166c03240cf8c4631ecc5f913f05ca082445c8c45115e0114176934703d60dfc00e82530d66100487f888f0b360a24032d2e100620c7c9fb4063807e22bc001800b317e0b942df812d00c60cec023827880c70564001800b317e5d8c02785bf05ca011454f88c102121fbc03188b5019e063c2be819d11420a7400e86b321fd018e001815900160b94c5f85bf008a2a7cbb181090fde00fc2d78671009e01943a28063030a00bc43281c7113a146cbd5412d82b2000cc5f97630b7e0b940228a9f0ce216bc3a38064809f00fc2df800b00060b940228a9f317e056463a91a10c0a013c0e4874717663a04084404f807e1c840058c750c0a16fc00182e5008a2a7c33883450b5e46845e28a69115e62fc523804700aa4a6495387ef02ae04b452e81eb1aaa47c201fc5bf0016000c1728045153e19c42d798bf02b22304027803f136a0d1463a91a10c0a07ec08487ef1d02055c4f88a5d14d647c41c1812d1e5601540d1918903d6275c17a8f21054a2a544a58aaf0d960d92096c02105362f4409683d31c1a22820d1d8ff07064a8cbf98a950346053455784350d6e226438d41fbb17e0b945d982bb03f500fe0278003001662fc17285bf007e188c0318bb305760cec0fdd7eb18122d0c02340638006002c17286230c0a16fc0228a9f0ce216bcc5f81591182019408487ef030a071c0318a95152e086c9e041c78042455a031c2bd0b5e16fc94689c9268e0894aaa829d00aa22748c4883f13ae308c4c4403f809e0564005800305ca4ebcc5f8c7b00c615f42d0859b0062054c06781c7142a00fc0fd861b2a3a2a8c6a28a9883f7000c2df800b05ca011454f8c7b00c61684027859b0062054c2be80cf007e500c62388b906562a547a69041152500fe005800305ca16fc0228a9f0ce216bcc5f815911823a0430d8a95153200fc5348c4723e2604caa28b750c2e34d201fcf4d18c65cac005800305ca00fc42e8aa4807f3a043e081c70006002cc5f82e510f2247447c8a3710be07ec52b803e83f7276c2df8045153e16bc0ac8a9515322a8c2b9880f0e46337c4b582af14ed00fe005800305ca16fc0228a9f0ce216bcc5f8159118247c41c18533302655145ba8a990e46185c01f41c78016000c17285bf008a2a7c33898bf11822974535940323e20cd41c182490a662a547a682932a8a5cac1ca8c63101a21745ce40cf8016000c17285bf008a2a7cc5f81592ec604240ab80cf14d609cc4c4885d1049018e027819d0016000c1728c7b0b7e011454f86710b5e62fc0ac80b52ec6019408487ef00c50676005800305ca31ec45a85bf008a2a7cc5f8159107e223c05a9763131204240ab8a6a816b02d436f8c4e816b00c436e88cc809f002c00182e50b7e011454f8671317e00ac027883f28da0cd452b8c2311be495435b8a9d0c4631148d0888f1199013e015802f0b7e002c00182e5008a2a7cc5f8159009e0d1463a91a10532181409688a10fde04245d98c01016a49fa096c7130b42134a027c02b005e002c00182e5317e0564096862318f6013c35b93cb19de17f2027c00b009e5c5c7a0404f8b7e011454f86710b5e002c53489cf0c9a5c5c0278a94825b00ac0178003001662fc2df812d031e0aec19d83a1016a011a0c7c1590006002cc5f97630b7e0b9402280d504c200ac54f8109019e06142be88cc819f000c00582e502b24ebc2df8045153e19c4c5f815714ba29ac8f889890492061c40680cf08ca536c4eb89dd198a26fc31084cf260e2eb42b18b9c830b000c00582e502b24ebc2df8045153e62fc30288b302ae297453591f1070606140c3c38f2d4d06162d780cf1dda1c8c1b297212421033e2d78b1315ea033c5854157953e19c42d781590b7e276c66485c90b8e151c85b874d08ca203c02c806112d62b2c1589184825b16fc005800305ca011454f86710b5e62fc0ac88b53192181403281090fde227413a87e6821319c42d7940314ba276c66485c71cd6151a032d3af1d022a645518d3d0ff22d5a031c7e727762282005c06315462a440848a9f0b5e002c0328159025a29744ed824e825b2a7c3388ddd1c0a47c454a83830b862a5a084c1090016000c032806302b216fc022804d18fa1ec46ac8a950c46307419581571d02611452e8973152216fc09641098b7e042402696008213056454c8065021205b630b8a7282132a7c33885af00ca002c17f806300061bbc0b68aa9021238fc2058cd71836) (ReplayFast.packedGroup 6 0x505456d88c30439013e549803f93be3d4a01dc6050c464c3458d400b9536000e0ac8003001600fc027803b0c720d1c45d806100b21cfc3df4061800600ec31c800b068e22ecb87804f0e6e1d6c0384059807e163c005803b068e013c45785bf1d02016403080450e861d047438d7480c3000c01d863900160d1c45d87a102b200fc0cb8aa9009e1c8454f8671280602a4a2492bb14ae13246119255161501667408003007e163c00581590076065cb8785bf15fe4f3454a804d09360e3c131403b809e22bc390803f0016056400186ef0b7e01cc02c873f0e86163c0318a9f009a2a54059803b16a6345c5a880df0b5a0d4c1a289b7008e1eca01dc159009e01640318a9f0b7e013454a873f00e6018401f858f1d021c8401d80ac81670564027805900c62a7c2df804d152a1cfc0398061007e3a04390800b18ea037c056c0ad142a1d442328b171c222bd2056ca5d00cb4bbc54b406380e62a8c039804f00b21cfc740940314ba276c0564061807e01cc0ac8d1080b301cc01f81591a2200fc039815911824b7479386170b7e011454f8063016629a450f86710b5e013c390806514ba276c8c480cf08c2171c030805916a602d45a78aff08b204248698bad03e501962df8045153e02cc50f800b067619c42d7803f02b2230496e804f115e1c848f8833507061d1c3a282f7193a57645a78c092e323532031c5bf008a2a7c3388073007e002c0ac810b23e20cd40328383068a4e842998062821700fc03988c111ce16fc0228a9f0ce216bc0ac92dd1e4e185c027872114ba295c4ed896b134a462406784610b8e0abc15982b100c22d4c05a8b4f02c22bfc3d38109851e17d2032c003007e01cc0ac88c125ba3c9c30b85bf008a2a7c2d7800b0ce2013c3908bc514d2239c45791f1066a0e0c3a3874505ee0154c7f95d92312275c4a582af152a37341e992111d42188c03240738b7e0564005803f00e6013c39b80450e761cf4084833b117e3012084c04f0e6e000c005807123422a72039c5bf009e1cdc0228a9f0b5e00fc39c858f02b21b2c92a975714d629a466480b31149013e01f800b02b2000c2df804f068a5c3c8d0807326020114602407380e62a8a05ac00b0006468459785ad2e1e2a1c01f8b5302b22c4420582cf118216fc54f838f0936051c5a780b513e2297453581910c9647c49088351212102d654f8b2f0b5a5d8c4ed8cc92312151c02a8b192bbd01ce001800b009e05648d0970f2ec600fc0398a9f0ce202d452e89db1cd6536a05acca7280502a633885bf1d5a02a4a018803162e2cd42328d9924a902a652e8a5713b6308ca6d92550aa901ce027803f0016000c2df80730b1e00ea039c04d18ea5c3c1a28073020202a438487c5116101ce1dc8bf707765874288893e807716fc0268a950016000c02289b5052e1e84b878345007e05644608e81106601cc50a822703ae04041c18bf7118e295c61180b5007614242c9810a82030bf417a810124dd02d65bf979515b249e456540738b7e013454a800b000601144da87a102b24684b879763068a00fc52e8a6b2b422dfc1c1807315b22b2c73d87251dd901ce61c83d311c1013e01f800b02b223042df8003009e01cc3118197016a2a7c022804d18e61b5c54a85fb0b22344457784b30b1e49bc06f810914ba29acad08b7f07062dd4ae79425294e5fca084ce81011200fc00581590b7e28544bf822703ae4b8c195833b146a08da06fce8115fe38445a940b582b200fc0018073032e013c05a8a5d13b62a8c056c159153219c42d7803f08ca02b42e386171519033e4608f270be64b7205ac6710016056401f800300e6065c02791f1066a05549d040ad8ce216bc0b68e3e80e702d4027800b000601cc05680bd0c720d1c45d87a1019e2a4c2df8003009a2a547a68a9d00160b3c0ac86ef15462a5c40182af0b5a0e2c67593c3279a253452e8a5714c61b44369884f129e28544c58573120224641ad84131532254411d81dd2099033e54e8a9f0ce2002c1a3803f02b223043658303019e29a40c3921127d20cf456540cf8b7e311c8f8838315f502b6039804f02b223042df9763015a2a7c75686711822246c365833d11c648d4535809313b62a1c85b94da815b013c01f85bf009a2a547a680cf1d02163c54e93cd20de16b405640cf8b7e01347a68a9502b25d8c039804f1182033c56a8acb14ee2b245678e7b16ea33ac9f4913113e6298c34286831202430c837840e819f2a5c2df804d152a0abc7a68073009e033c41f8d6712fa41bc5398bb91539033e15785bf13124f34535880312fe2a1c7a28b2e809f013c039c03f1551013e00580b500e21eb402781e31161013e54e8003016a05640058071262616fc01f906f0b5a013c54f804d00e62a547a6858f1d3a2a4c5358a69055e25fc623896b277a621c6c687330e620254476404f8b5a000c05a8159001601c498997630f5a19c402786cb25e20af47a040b59c42002a059c00b184a311c6404071952e00fc55485bf008a2a7c338800b007e08747058a9504525be2031c5af0b7e5d8c06f82d300c62cc46218ace80c71b2c4528c0d2ed9013e2df800b02b24c8c01f85af0ce24bc44c4883f0b1e3824102828304fa32947a682cc807f002c2df800305ca011454f85af0ce200fc44693550f6e181431198c9009e4bc44c4883f15ba)) (q (ReplayFast.packedGroup 6 0xc5558053011616fc78c81a0841b136c54341e180062aac029858f038a0d3404585bf153e16bc7bc900903c23e8c92a8a6b14d2326450a89db1992273c6158701063a199c09985e71cce1934325845f1f562aca0afc2c318e102660288a9f0b6a178ca8e80530b1e230404589e9054e0aac1568f792e6629ac664820d0c0a3e8c2f4849902be23bc1ef828d1266103c1998098841b178c02888c101162a7c2da951d13d20a9c7bc80532e6629ac51082ab1452163c106832b11761e84bde8785147e09ac6368aa2841b014454f85b52a3a27a41538a9305522a542f188c101163de4029973314d62884155820d2a3a014c2c780510586083c20783d307be05640af8e430651083e146815f13362a8a106c0511182022c7bc80532e6629a4514858f041a2a8c5538be511210806029858f00a20b0c46c87ef020a08340ffc7d1154d0416082837883f322c422681eb8bb22bb42ef406980a20b0c41380691d061aa409183b51162234c3a4825106fe2a0c090406980a223040458f7900a65ccc0fd8fd70b1e0b0c0e288d117c21fbc74b81eb03fa2242000c66504021fbc46c838300a62304045937b0c7e071465d81ff1ef22244114853711be29ac51084af0cda00045888ab316162c4c40287230b6a15844b58b89055a23b2000c8df14d6288425782ff0b7e2a9446f8a6d1bfe162c442824514e224045358a2112e6091c57c8ab7165e0d94146890d11ee1e1c7148957123224b40fc83e100020aac0ec8f1f00d20b82100c8c10116199431f8073197607fc4488f790452237c5358a6d144237fc4c184ae83ff0b0c79a9277213e2b82039c0531552014c0e281ff11b20edc10780730401083e029858f1182022c0fe41ff80a6163c460808b03fe08260fe82018b1e0ada0ffd2771c724adc23a925683d718bc57581eb0bc107f63fd8a6c83f71e8416b88b483ef1c945208be50ea6190c28081b50dea2fc4562896083e70a9c95741eba6b64cdc0eec749116107267418146838f211466941c187320b720dcc2bb064a4d0c94c415fa2be0ab40af41a78e5a1dfc476887f0b1224320d1d47d02863c6a0cec3a7057a48fa0c7c93912a1062e0b58430830f12d413641238d52048a0c2c581109221fa060c7270181051e415814682db20ac36241418586147c0a0838082c30e6c27082a704dd057e2dc89e882b30de41c083b702e5055e1618281050a13a41bc8141065105561649816828f17642ed847b2ce904b60509209174e56cc1c091792f8904a62ef848108f251fc5d3946906f20decb038a07022a1cf4b23802282272b7c50640f7a38a03da085ce05192a042a04fc39b278611bc42b809e82170e6c16d90cb05c622ac155864d0c9611bc094855f013d042628084e481ef146439f92e90bbe3d6c22481130061037e0fb83d90611013e027808a819b1cf44578a0703d219a40b240b5ae722a92059ca9700c6230466782cf002e2a5447183d301360b0c549409f9c0a295c4d288e307c209cc1cd8c8b123a250c4ac864d060e027a04dc2f90bb6026c2ee409f813e0ab408340ad80621ba42fe9443227e176c2ee92311bdd026e2a486b102862f02038c2c30142427ca3684d11e6a4b1c63b946480c7013c54b406196ce400a027caa500c2013c00582cf00c648bc04d8071015a02cc54a82c31e6a01c4c61862b1c722d3434e86a1287a4adc78082250bba423c1c0837f07fe0954a368ba281672a7c1eb802514d20b32056c0630016026cc61862b116a48bc02782cf205631e495b91231c7217ec54a86b7004a644a04dc063245e002c31588b9059e476404d80ad0cca32b2056ce05188e02a60af8a928137002c0308063059e18ac8ec809b153e013c54982a707ba2a8c6038a9c813718ac45a8c490c5a3c02031c061009e002c31588c10152026c473803f0d16018a04dc00b00c2026c54a82c31e6a230402780a91d4218ac167909f015a033435b80b501664b743df80710bb6125c81b8a9f21ae3c9c1e9861111c6033e6068eee819b002c315804f01362a5403080a905863cd484f80ad019a30cc3df9037180902b64608ea12b660f3c05640cd85860b3c4608c3309d20f3c05985db00de59cc86b83ff0062069c21e40b5a13e0b0c79a839b0c560b3c46086b7015a13a405985db0bb21344b3990d708f60f4c1ff80231a3a00c437682250fde08fa059c665287a38148a280f714ad02b607d95b300922a7c2ed85b50cca202c70240a981362a5431582cf0636324c84f80a90586321c8a68f35006201ac3c884e9211e45c443b818a8153230447393a5054e0f7401f8c3b0cca311c70240718d165dac11984d12e21018e1ee88c11d422a7c2da8c5a80c32a940278e8116f6295c6118a5d1442002c030922f176101869d78aa705de0e32027c00b046218ac0278aa501362a5402c8a9f0b0a163c030806300e22a9a039ce4b203a03345f94071abc6297452b8a211846495454e82ef210a4e4a031c00b04622aa2030c2310b1e026c54a8059153e0e6c3158665287a3814997846f0472297452f83e107be1adc36586cd144228b45b7895f15522a7455385fb0fe61cac3a7848d03721e2a027c00b0462026c54a804f00b318ac345976b09ce3ffca8a95b2809f002c118809b152a0e6c3158a9f009e199434e86a1287a381471e8c470d6e1b2c54e85fb02be) (q (ReplayFast.packedGroup 6 0x31c0c3801b05863cd44608043153e1fbc40b8f0102b2295c61181890a76495c59e418985863cd4a8c920711c622c400683d30fb60e020c3c0c700ba62920afc5950af5031e2c2804300ba006c06384770283230454f8aa10d7a5ccc3358fd7180a01040af40c79182010c02e801b0282031c55041418f6e11fc507862f291a13cc16c859f1679031e54f866b00361edc0a0861f1952031c0afca69188e02c454840c78f6e32a454f86bd003627e402e80b3018d050654f86bd0cd6006c3db89f9008601741618141067632a426386052532022427b922705ee0ec494688350902177c2a2815711be238c41f83d3113e121c13a86b482af29ac5378cc9140a483c893414180ba2a7c35e866b02822a5c22380b48283006c3db89f9157e031c60684de82632be4598975b156e371c5bd405d82be0172085ca5d14c233245028103a436449a02ec043153e006c081810b067e35645228cbb0b1e2a84688805d1551042e1618bb5153e010c0818131118205645308a0514ae006c0a087b113f20bfc1a681572a322a8404fc9a518461574335809f15f216d4057409f8cd6027c53a8e3b156d027e335810b154619ac0ec8aa714e62a7404f860f0311056676388c715760e6c57e415780361ec44fc82c30c3e026c3d8801b18820ffc1fe8317030e00c20a0c04302062a7c00d8aeb03f62a6465d858f15423b7c55441338b1e0822098c5b10035010e02181311546006c31587ad19522f0a098c01b0c82018c0988a91003618ac4468477067600e4099943d25860794948848124ee3012099c2c30042079a098c043154503fe5b18ae9063501ae07f8a9c8087006c035804316c62aa2081ccbb1d01010e021801b0c82013c5488981003501ae03580430e9612b4401874b003616c443c8a9f153a03fc65d858e81ff49545348c47124d01ae3a5801b058638e407f806b155103fe320862b13022d8c91798c3205631e495b406b8c56321c3a588790636324c035801301bb306425640438036190454b404196822aaa00dc01b005f002c555401b9182022c5508a9b003600bc44880531182022c2c781c5009a2a7c33380431ef2237c5528c85153a06ec0208133004e2af2015c02d00560372021c02f009a03fa017c04d00363ab4460808b104e07140298a9f0486010c65d90a102ae00bc6358f791552004ca848aa11536199c081903f20fe211c7c7410391be320c07ec0fd0cce449a017c8c10116209c0e28053009a2a7c1619009005e0f4c0c88f79019e48d404380892a2e4a644238341079900be0298d111182022c41381c5009a2a7c1618f79019e0564017890b06820784554402f8206402402682c303e2081c017822b028232941918721068204c40f0c8470799056654f80cf20123e8c46f808914d60c8c1948cc9068207c4c288aa908a20f320abc04d0036428465d804304862304045883f02ae081c0ac819112160d0428141919182022c8048053009a3ab454f83d31ef223940678a6b010e3324a8b985119965aac0dd8aa482b301340ac815787fa055a0acc04318d6004c00d88c10116542441f804d214232ec0e28a9f040e05641e983ff1d0a00c47bc856d11ca13c4535845713b651cc7a78a9a82b30b0c194804d058605643ef88b082d3014c50089fd1992308c77788df027b123465140cf966a2cb45978b1b151e46b45854087819e4842021c2c3176a38e43a2874700a6090c3df88c10116071402682c331ca1084332875f010e5b3409e837b076e010a09ec089003623040459509009a3ab441381c5153e0f4c18c8f79117248d468a8af9110e2c6a021c4211182022c02686ad0a8a38e43a38745038a090c02998e50ebe021c0448d130cca004c00d95090e421efc3d08ead104e2a7c02188b309de3de4246813d14022a8c54d91270ef617aa09ec8c10116014c4ed893b144210cc7079882810f1084161959d02862e0c81e86ad06d20dbc5eb83290fd2055c1034043809a0b0c0ac81691215006e41388c10116006c00a81c500a601340af8b07079a51f43328a9b153e2aa455085af0d7a32145598f1914f9006e2f188c10116014c0268a9f0036130409e80870b1e547455086bd03c206c454d8667154a16bc46f8a6b14d228844b589cf0322192c0218aa323f6323c2ad843f1f11078600d813d010e1894460808b009a453471c94cd0e92128c374844d16d215aca4140878036189409e804d1c72427c3a2914d2b9e1e44254808700560ffc0428680810f230404586e880bf1d143ed800d06fd006e00d820d010d006e460808b104e017c0e28053009a2a7c0f08aa10d7a5ccc5358a6f13b628148dd8a9f0d7a257400d926883c301340f04087838a38e4460808b104e017c02682c3176a427c3a295cf11a630541db8bd7010e56741b4836f0652480c3f4420d9c7223040458053009a0b0c3f7820d20d62fbc78d87db228d0836210804d03c2014c460808b0b1e34440268a9f15421af4b9981fd83fa2aa20f0c0ff1535068671c909f0e8a573cb6d879081ff000c555882701162a7c2df80ff14861ed409e8f7900062aac029858f0116004c5508a9d01fb199c2df950924aa29ac53789db199228146c3845701f903fe2df80031556057c029858f104e07140458a9f09d6078416380ff1c722aa4390820d259a000c5558053153e16bc554808b0a3a) (ReplayFast.packedGroup 6 0x8cc16188b10bb6199419a8a571846297c51681d3039e24c40d88e8104721c84050834d070256f41948379244e095430e8aa117a600c441f8261016a1b243638b6f12be08640ff407380020144555801500360cec1a0862f091e0074015935b0466176c332833514ae308ca4683d3297e0c647b985fd0a4100ae00a833b0682006c3178001091e00743b2948d058622c405087492b661ed48a283fd063200c4ace91790bae4e0a00ac01b07f2006c61f801b00020b0c458802b002a22dc39d873d0e6e09e4aec8051155600aca8c87210f421edc5ed858f0bbe0f0c3328ee1155100ae315976b0aca22ea00ac00100a22aac161801b1162028400a87430e8256cc01583d307fa00c48bc866500bb0cd40e68a5680570b0cb9186b4802b0004161801b1162028413c801507a6242c0e787491fae502a00ac00100a22aac9d78beb2a323a04161801b11621c84b1f8d1d1422295c1c187530ea20cd40eb84570cca35ac2ef94c5211e2762003c14f07a1000600d82c3000e2aac0e2805d1162000465d8741005602bc059908f002a23641bf837b04a20f6a00ac015000e2aac00d80010056017404d8a9f00a632ec055808b0dca0ed45538aa3039234445cf80728137001c555801b000200540158a9f00a632ec055808b0c5e026a059c01b17c2177a057c633120d00ae0038aab00361aa4332808b01563de402980011976163c161805d11621d044138a9f153a16d492a8a69139e193407d802b035602bc1a0978500de18cc07940af800e2aac029801b000232ec2c780ab153a022c5508e830472199454f834d015e01a2055c00700360b0c02e88b100021d0465d808b0c3e02aa057c0070036000465d8a7301162a84161805d11621d04302860f153a02aeae78bf30bfe533485140698d7a16d492a8a6f1352192c3268a051f461bec37c81271f6214947bf4001802a001c555801b0002187c20b8069003500060038aab0116017400a80af0036209c0e28053153e0b0c0f693930f7e27e40598f350156068474186e50bb61764000908f2ce657642749135285e0e0c1e983672af216745358a6f107e288450284af25a62a5c54e900714e502ce00d82c3116207143a4844d205601a2057c01b058622c441381c500a618bc0f681c9003a02ac3a4876501ea01a2055c3b51046089412f8455054100560038aab00360b0c45881c50e6e00540748a0f0c5e1eec59d4015800e2aac161801b00ba22c439b8827011602ac00a88f08157001c16188b10e6e32fc0458f79015501761618bcf00b902ae55580532e6629ac51093930469027e5a48b47165a1cacb5b405d9262017204dcaa900a634447c9813280bb001c0458a9f15421af455280071556209c54b805d000e2aac0e28a9f00a6027c04d9571015629a45098a6d1bfe28a44e780430362022c00d85bf15222aa45518aa1108e076c55387f1252603ac0e381830212360a055c74702a9026e5348a2900360b0c09181c511b2026c411874703de055204fd2072e65026ea8e801b0586048c02988d91d2e080202ec2c3039e22c2021caab00a610aa003c09b0086161419f8c5911960fcc161800711621cecb668920800f072c767838129f20eac00340438136017400d82c305fe010c0ad88508087026c19f8c5900ba010c4608a9f072e27dc335809f01563a0469540ab85863cd484f95ce813f0cfc62c83f30816230416182ff069a3a8413185b51e6a02bc52b88c907063ae4b6694ba8137017402188c1153e006c06380ab072e17dc4fb866b1fae3c9c0c6809b1d42183c37d8a0113fe27f46648c471846486c7029579011232bc830409b80360d34161804300ba031c46080ab072e27dc7eb809f1e6a187c80f8791213e31ec3df84a9229a026c1ff86e8813f027c30f80b28157031c021805d153e006c17f834d0156326c04f861f15421af4059ca9f1d0204c453489ff0cd6237c0598f3127fa040c19d8f1715160fe437d8619018504c66238ec682072a7c3358e4114ae308c05a409f9d022a7c04f8a6b14d228846238ec7078e12bcbbc8158813f54647408a9f11be238c1e383d30cd6231404f8a5d14c202246648a0502620cec1fc80c30206183430c8a8082632a7c46f813127fa483c30280b2813f546474082ff18a6056452b8a611846281446f809f078d02ae063805d0086230400d82c31e6a061c71c874703222f64055847b21c6150c57086e50976057c1bc837b04565b34a17415f87fe0ff40ec40ab8322006c0c388c11c721d1c1618f3500ba010c0f080ab0e06176404d902b0a8a14fc1ff83fd0dca12ec0ec40ab9182010c0c381e103222f6400d81891c721d1c1618f3500ba187c31986e5097602ac2ef908f05f213a41bf83ff00621f8c3ef815e8157006c319861f00420b0c79a85450a7e02ac0f288b323b5079616192988157489c05584e903b351b4b204191803623040c48e390e8e0b0c79a804300ba2a7c0c8951903b20784791860503ca18cc0f385df0cca1ac40a1814f2b3a0dec04483d3246a238c0ab8b2c83cf0b0cc5141e580363c8c1618f35116639cc125825502ca08941bf80490bbd0786a45801a83b3006c0c388c103120b0c79a80c700861214b2783f90c5e27e4a46809b07fe0ff4a3680310b3213d444f94151afe0a720c8c01b05863cd402e8043118214ec5708b3c8313))))) (q (q (q (ReplayFast.packedGroup 6 0x174c04d8bf300ba03ae8308513054e36da04dc575013502ce059959c81d301ec00080151ede22c439f8721197e3cd40668a9f044a2a4c006804906de008c91f80ab01d650f42a495190bba1814317863301d103ae00a8f6f11621cfc0008f35009201ec112800d004602ac65f836f247e1c840668a9f152602bc2ed86050c5618bca8c80e9953a2a442da90ef11490336115822501425ee4a3280310ae245e4ada83771e6901ee00a8f6f00f6030c4578755174d030e79a95b3070101ee00a8f6f00f6030c063cf3500920e02061c0c300f6005445782bd174e1fb422585d90c664cdc84780f0818701ec02a8a9f002a0004549866524b2175c0748023019a09745c18f0122de0de41be8aab0d6222bc15e8173211e1fb45338fc719ee030c09b80c6819b3dbc65987e7251a2ea4a3f88af0e8a012486b407b80f60334074c54d0a7e1fa2066c01500f649640668fbf28fe1ac41bc8cb30c562e9c7808a5b0bb901ee2ed85df0c5e01ec2ce40cd80460334b1d944b0846296c2ef85dd0c561ac2066c0150046567c7b78001115e1d1439f87391dfe0334056c0730d61005620b8001015a2e6400a40cd8bb6177c317859c802b02b4000801506ea0dcc79a909f2b660124006817523ca03a455588b10e7e32fc1b48a93019a1fa43f794570046096c17d807320c20e5c05140e99e021fa45cc80cd8a36494c29f85de815b00541b9909f11621cfc3908f352b662a7c65f800d2d9a01241ba836907a600045498fbf1ee2569405680cd01b2522c780859d033e1fa471885de81b341840f98ea0819b187c7258af101563d8435840ad9f7e2a7c1e9883f17ba218c5f983cf1d42418447485b503a9005684f801480e32a449a58a9680371e744fb40158036000403880ad1e6a1d141b880150c3e100c8f287ed0896113c68f85dd0bfe1e34034c0d91171005620b80ad1e6a0dc43a280710036005454f83d300022aac06687ed0fd620fc8f287ef079200b40b7817d00d215fc5348c472da619942ec847108ea169c0158158819b2aac0568f3506e21d14038801b002a2a7c1e980011526143c22580690bb23c8c68f85dd0cca0154063c4f9153e030c55b8ab90d960bcc90840c389f2018c1348b630f022bfc5828af9100616d43658d0e80d30004555834d0c0a18ac319951911c61a1c5358a6f02b225fc50287ef085a1f9c3358453107e449c3c98068815b105c05640b584d22a5a058c5d523b102b60388001173258ec39f872120062e9c00d801507a62aac03980b50162187c20180ac81632a7ca8c8bbf0d0e19ac0588452816b2e9c000806f015e56740b28179000e41e2039caab0c56018c83091d9245e02bc88e870280e3006c00a8a9f07a600045498fbf1ee20fdc55580b5200658ec03987210e7e0e0ca3f84190de2142c45c8c3f017218ac3728bbf00e219ac99940b59f7e2aac7b88015153e3cd43a2851506e21fb43f586bb107e2f74431856d0fde020c3ce89f70c5656c2039c001152600547df83f71ee2006c1e98ba7200658ec1bf87210e7e08943ed87e30fbe01ccace80891f8e02e45788b5b291641842898397054e0cbc6f540b3815602e43198d39015d02ae30f90ba80e72a7c1e996732bb201bc01180710ad615d4039943d0ba6026eb3e86e480e7153c2ea967d2b461b92038cbf300ba418428986af1d410176a45859531a1006e15e8f3500360e9cb8495a4805718ac38b401b857a3cd4000909f2e2e382cb84959d02f2006c8f2802b044a0d9c91f402b8c921fa4a2b928c80371f8c324928d0a7e14f42ef40158002028400d8407002a09fc324928d0a2250ca00dcf71045e145c34994650cc651fc1128bdd06fe22bcc354015a13e02841e980011732101c8f2801b0cba198428c963b015e1cfc00a862b23b1005605080010dd60054506401ba13e105c55580010cca1a2ca3297d92c76074439f838320d6232410f8a570ca6308c47195190c3e2fcc2fd9835256a00561a583f880030b0c00d80010142005479a84d10ed6428465f86950d161a4ca3280712b662aacbf182250c6227dc8a284e906fe3f5c1e9803107064a342898c4d20c2401c75040158002006c1618051002a0cec19f834100ba0be4015914528ca5372015c00100a22aac161801b116200ac0398015067e0d0419d805d05f22bc41199519022a489c19481cf2b661d0422681f9040e17743328aa104ee0a1430288b3230e098a02ec015067600040288aab00e600ac1a0833f0586006c45880a107a60ff4018805d022a423c1198af12a32026c2ed81f90bbe15bc45995b308ae12143b08d7b0042150c8ed93af2ee2171204dc6650d0e0cd202ec051155605c48bc86650d160172039c02b002a0cfc19d800100a22aac161801b1162028402c873d0e6e1cec19395b301360f4c1fe80732c7e00c4aae8a5722f2488454b409b8e761cf4ad986b51e722202039c00100a22aac00d8059058622c439b802b002a0cec193873b0e7a56cc05083d307fa0c64b1f80312b3a295c8bc85d72ce6199441a88c91cc60e0c066402b802a52341a0833f0676000402882c3003622c4317848f003a1d94015873d0e6e43143dd95b305f213cc1fe81708057006c000862f091e007400a8341067600ac9ad85dd013601cc3de8b72813700040288aab002a006c19d83410c5e123c00e802b26b6) (ReplayFast.packedGroup 6 0x1e4a4e80a70af21ba2034c069213e00cc00a806f004602ac041808d015b2e9c6da963a811b427c034806f004602ac019883f1e6a1d1423a850f057a2b4c1108baf2d3a4cdc24684a5096600c40538bf30d6e237c53593af14422a8c6478aa48107012479a87450a1e5cfa037c069213e187c00a822500de176472580c700f722bc5d3844b2c8501be00a861f00d201bc1da82250042000403d9145115e2e9cb218b93026a113c35885ff03320c7a03dc0150c3e01a403783a9076a0ebc1128021213e00041b68f35197e030c66c80ac80df08941bc837d115e2e9cb218b93089e2ce2034c61f006600540008a930faa02343ec87d722a622c4b8b963b06fa01740118b831e0245bc12b8aab00d219940378ad30bba12942598055211e0c6c0b290610caa2fcc05a80e301ad01be30f847108920c6c2fd865502c901a630f85d91c96112484780690bfd017600e9259076500ce00a80011ede01ec112822b019a2a7c01988af057a2e9c1b5805d0c3e020c3f7808d0046347c2388479089217fc2fd86bf02f6445403c90db00de3a0c88a8457155605649418aa514ba2a8c9d787232b2902362a691e681071f945b5850f1a3e008a02ec07b00660ddc5d388af002a3dbc066822b044a000402e87e516d6143c28a80230062347c315863312a61b940bf8149028a177a02ec41700662e9c058844900f608ac041803100ba0ddc45780151ede033400080b30bbe1764315863312a6023407840b380662e9c058844900f608ac041803106ee22bc00a8f6f019a0894000943d0a9a02cc01186330292254c07840b180f608ac04180310fba1fbc02e803306ee0dac5d382bd002a3dbc066822500023c7423a8023082e2aac0748665287a54640588a9281d303a40c9811e81d32a7c07491d881e31b940bf40e98c0a18ac2ea951902a206040ac8a5d14c2028e4bf8a0518fe10b2041c0830fde01740198ba700f608940008a93014611242ef86651d0650f4555951901634f8454b40a3810601ec3ee805d00662e9c15e88af002a3dbc066822500023f9478e847108ea028c4608795016218aca4e91d881632a7c3f786e50af605642be889314ba298445a897f140a1814319936b0859028e555808b00a61b94afd4083882e01ec3ee87ef00ba00cc5d382bd002a3dbc066800115262aac0588a5b15a612c404183cf01464182058caab00aa1fbc4578a9f15263d740a68079028a02c407480eb966e2be2058c0b11e3903a624684490aea15a42ec802b0c0a3bbc771815880bb01ec019837706d62e9c15e82a5115e00547b780cd153e08ac112800115263efc555805d2a321b9403786050c5e18cc4a980e90baa4cdc0a2817f006214543f28ad30fde12342588083153a16d40758e4d0cd63c94c3c91bf168d03a60008033115e00547b7807b044a03345d3836b057a0174037863312a61b941bb822b01d2177c07887e50a1e14540119761006103c600a8f6f01d2177c3328001006622bc03d8225019a2e9c1b582bd00ba01bc31989530c5e18143728fbf155654641bb8a9f04561fbc3ee854d15a6008c0a4817f006212c454e80eb8b6a381c45240e9802a3dbc03d8225019a00cc4578ba706d60af402e806f0c6618bc30286e51f7e2aaca8c800106ee2a7c11584750ba2296c225844916d6008c0a88205032a1e7c018857b0afa225c44980e90b6a22946648a0126d62a82074cdbb230e2cb2037cfbf016611d452d8b6b00de008c2ed8149116a225421840b38bb23c8c2a6853f0fc901be7df847514b62dac0119245112a22d202ecfbf0c5650f47f08fc70bb2176c99b8a5b16d622549224033802a3dbc03d80cd045608940008f35116232fc39f87e301d20dec02e80af00661b142ec85db028e4adc2a195d9141a12ec0598bd91c3201bca7386e4816700547b788b10e7e000402e8f35015e01ec1128033028e283425d85db2bb259cc65f85d9256e150c07487e3019a08ac3b48fbf0dca06bc037c57b02fe00c2019c0151ede3cd402e80af01d201ec00088b10e7e1f8c39080cd153e2a4c302861f0c5618bc0198053038a3efc519976d15522a445358a6f054e25fc4b58a05085a16d42d240338c56187c5559519002a3dbc03d80cd153e22c40008f3500ba02bc0748721152600ccace970921ae102c0378a9d013718ac04981b714e901be315861f1556546454f80010c0a026c54940338c56187c5559519002a3dbc03d80cd153e22c439f80010c5e181479a805d015e03a43908033197e08945498089017205ec0a9806f1702026e059866b1dae2aec153809a80df0004549806f0b6a17ac04d923513ce0ac418283dd07da5c845118aff15ea1e9424a406f95f236ec5968157199d017600a80e906f60e0c7b788b10e423cd403d80cd153e08ac1128665029e3a0ca1e80231556152402e803100de567405585dd01124f9ca8c86050166042c46440b3955654640008a9f002a2a4c2058b8101662adc55c89e518bd02ce1538a9d013716d4c6085ea80df01ec115805d006200547b780cd044a3a0c55580e906f6053c0118549287a19941c188b10e7e32fc79a800115260154b8495d900de174c86b8e1902fe1b94815948b01d5017600a8f6f00f603341128e83155603a41bd814f004650f4332838311621f8c39f8cbf1e6a0004549802d01660154b8495d900de)) (q (ReplayFast.packedGroup 6 0x2eac3ec837d050e0f4c3eb883f174e10dc15281490cca005402481251042208c40d81c500a60004549834d1d5a2aa47bc803311d221ac6ea8a6b14d229bc7b8897f19922814548806112c60174067848d010d01864e7864d224e20dc2d58da321063ef2019c04d1ef23ab441f81c500a600045498b0d10ea43341a485510dea23a4195836530f229aca488cbc80470a945c1800d002a2eac02481c500a60134000803300462c345d3846306e23dc428a87ec804700cc5d38001002a2eac00684211706050c030804910360714029804d0f3e113c3f6822b06e2118c0114033974e000400a8bab08422e0c0a18061009252f4019406198ce53441be4033974e00545d58b830092206c0e2805300022cfc01984a5089e1efc3f688b506e218a4231834a80670a945c1812510361fbc0e28053001a0134000806100ce054c72c84630065019e374801c80c3014c006881b167e0cac026800115262e9c152801517562e0c02481250fde07140168515044200743f68d4b0d6e0dc431284630bfe00ccbb6808907de37a202fc4b316f2352c78e405d9e3a362c5044049915e017a019ca9f152600cc35e847d102a49ac57e8b470b5e0f74391912080672a4cbb68a6b14d229b45388a1512fe273c6ff8901155200cc58f8ab515ee2c84591832d01be1e8c0ed92f51eda21fa019caa912e62a7c2d7896b30f22a9454f872f0e462bfc5a28fd507ba141c1968da10c9a090401e8779034d008e54f8a931ef2008c58682a70b0e2ad455b8abb157e06ec56140239526473424684a72012033c0438eef07ba279c57b89bf1a9d00762fd86030c5234b200ac01517562e0c951814308410056006804d045a1f24468400d80d200cc41f80150002427c030801d174e400cb1d800d009256cc39f87df06f2008c02e8769287a0ea4acf807280bb19941c18f7900ba1a9c151405d97521ac2011c033213e018400e808528da58ec39f8049200601a40008a93015e177c2ed862b0c5e12140108023038a06745e54023a13e00740578061009258ec2ed862f00d256cc01980850c563de42ef8457153e000439f946d0e42400c41f8a9300463efc2bf8bed14d6358455489bd15422a746fe8a988047181455580d91d420f74041401d80c2005479a874506ee00743f5844b00464964824402380c23cd41bb8745003a1fac225850f213e028c15e802303d6105c358402380c23cd41bb8745003a1fac22582bd0c56177402a8079266d00760308f3506da0ddc0348033107e005400087ef003a49642a68b830046095c033806f00ba08cc0c5812080df2aac332805d04664f8c36096d280cf00540308f3506ee007492c82bd17061fbc0348033107e00045498055266e175c7e3805d2ed601ba02ecaab0cca54649f1401d9e6a0af4030801d0bbe176409f8aec803b1fbc79a847508e211e400e8b831e02008c12b80670bb63cd415e933700d200cc41f88b9116a3f1c07287bf10d621b42d380310e3e0284a8c805c80cf3cd415e806106da427c0348033107e005431586332a323acc218805d01424784b06405d95562a7c6e38158803b00cc3eb87ef00c20ddc15e8069107e00540008a93003a454402e810d0c5618cca368f79107a3efc46f8a6b14da25fc6648dff085a019c65c89d5155101860198015000202b479a82bd00c21f641be825d20d62eac03d847508f2008cb1c883d0296222432c85da80f7177c2ec814b15d9018600a8033015a3cd484f8061013601ec2ee85df082e18ac319808c80f711d403d8022811b18bc30280a3153e01a4a8c80010e8a254c79a82bd006620fc00a86650ba21ac40b28baf0a1e5a74569848d011a060446f8a6b14de33245028eef0df62cb204dd09f002a00cc05680a3153e018479a82bd054a1d1421b80690002015499b863300f2105ca8c809b014e08943f080230a4611d456985d9175e1994246883f1f8e2a4c2da8aab11be29ac53493e308de33244b589cf049255d42f8864d0e5202540958b8a814f1d141be87eb17f6112c2ec40a3819a2e4a04dc0691e6a0af455b8417155600045498ed71f8e02d203ccf35057a01a4019883f00022a4c3b485311f8e01be0758a9f0d9601bc99f896e80df0af40008a9300de4594037808b057a0004549930f152101be7e38a9680c3005401980ad0e8a427c0348001003e01840a5814d00f205141be812d11b2254c11587e100de11c423c85d5011a026c01894b71a7e3f8204dc5790ada1c5a046d519107e2a4c372817f28da00c443588df17da3a845b092dc80df005401980ad1e6a01a45698d1f0aee18ac078803080c3005401980ad00c2112c3f092590bbd01860348001002a00cc056874500c218cc4a9862b0c0a427c3f580cd153e3cd41b5969d057a20fc54986e51ef201bc46c81510bbe2aac0c08479011a065446f8a6b014629ba046caab0c6618ac302883f28da00c40d6886b08163a84041c09b1f4501be2e8814915a605fc5f44061a13e005401980ad0e8a1fac066969d003a01a441f8d1f0bb6018423886651d0650f40a4951900de1b940bf946d006221ac46f8ea113ee2d7c96e406f9e6a0af454f80690066000404480b72a3220fca75834911be2a6454e8a6b1f4625fc306907080d300cc00a8001213e01a4037800d015901be30f8d1f003a007c238847908921afc2ff85fb0582) (ReplayFast.packedGroup 6 0x6e0038001057a2e9c69685ff094a11248154019801a163c5558e81000e006a004c0090002019c00c80670062007c004804d153e001c006858f007a16bc0018aab038a0eb42318ed51542068c1e983f50d7a54544748efb14d629a41bf89db054a10cc880831480d72c9c5dd8b1e80cf00240054031801200c4005c00b011500c6018801f0012000401a801980a62aac00c8a9a806b013454f8007001a0004549802f038a0f3454882a7153616bc5508a730cce648401a40319b5a007c004800106960714017401f801200c400f8067155601bc4178f94806318a4446812f032d007e018801f00d601be314800900a62aa40068077009a001c0008a93154e2a942028a9115421cac153894b147222d48338c150f421fbc2714031806201ae004802e80cf000c01ec009153500c631480092a2a00c439d91188063312c0e2804d175e1c441da86ad11b1002630f800908f23ffc2ee8055007a233c01c8665155622e41a48030807b187c00484790bba347c39d9717266d0026a8a80088063000454980b51521002600495d90c3e17745d39713203d00ae0318a908013187c0038bf30bfe15d423b84b8800f00243f780070e6e00f45de8266800f001c00487ef001a3a044698aaa800f003400480071d022aac02985411551001e00487ef005600f439b84770f5a099c3b7848108f2032c12c81e928fe2ea440980071c950026004803d00562f0a004c06b153e000401e802b00ce00240188c27183d00c601e80a10e6a24c43d88001291600c44518e710ad20baa018c03d1ab202843d8800105320a6c20f8425255a00c4a32856f04d901ae0048aa100de019c0298aab00d6231452e8cc90f6200f40008a93203e0182037c0670f6200f431988b480d7019c0298aab00120272033c03d15d6019c0049519001a163c46f8a6d1bfe01aa036c633319e2b1a033c067153e412c036802b007a24c40f6800d00a220cc050861f000224bc02e908f288605c42ff974909665194b0385d880db019c54f8009001a0144825802b1556163c01e806b203e28ec5b98c47155249dc332890280d72a84688852e80cf00f4575800d0b1e00246888aa10d7a07f446f400980121cdc01e806716c6412c18d406780121cdc033800d007a2d8c2c7808b0dde00ac000806b1525002603380011526003401e8b630b1e18ac015806d08ee1eb40e190c10696002426a857f03e229ac4bf807080db019c006803d16c6163c04586ef0056000454980ff00d701b43d087b5153201cc006802b011600f45b18067153e01b43d0858f1f8e01ac0374073953e01cc53a8bd5156d01ce54f82b70b7e29ac5348cc900e60b445534073953e0e3c5978699150d01be0338001001a00f45b1858f01161bbc01585bf0afe2ac45818aff05a229a2036cfe10079019e01e8b630ed20034345976b00b224c4900960710661b643a0844900fe236a015c03d001a071415e8aab00ce18ac036802b153e2954491406d8fde3a0439b87ad11d500ae0008a9300ce00f4517840920de07145b1800d0b1e18ac55582cf069a01e4ba38a6b14d225fc623807b27c6199433a867700de01cc01587370f5a43047ff88eb1fe60bc40f88771090220e4463823913260f7427d830e805700f40338b63155200045498067069a00340e28aab007a2d8c204858f00f25d1c5348a6d1bfe4f8c54b83dd14d6285403d8d110c7e19940368a71120228a4517906f00562a8c0fb8aa680db003401e806708122d8c000974714d2311c041803d00ce2d8c315800d1ffe1cdc3d6820b203e01b2041c1c51556566c0008067007a10245b1831b01aa31943158dcd02ee49942ed407b801a071401e806708122d8c00080792e8e29a4623863f0c562aac23b904b0f6a098c4638665070605b43a18a9700f6035411e820b1f6e00c463391a280f700f40338b6315520714555800d007a019c2048b6300022a4c03c974714d2311c517906f0c5611dc463839d07ba098c332816d036229c44808a6d1bfe28a42c7834d00562a8c55391d1073e25945f8402b910610542be8181005501e6365807320962a72039ca9d00df00f40338b63000228bc3d78de50635019e01e82bd00ce0e9c1a28291116101a63f78e810f5a315a033c001007a28bc15e8aa100ce2a7c05086e7116224c480f8a490e8202e44c340678c7e00f40e28aab000201d4517800d0d7a019cba3893514d23a0409840678cd600340008a932a322a5c10180670fe6472459940678262278c030ca7320522a7202fd5190d322cb202ec61f0156177424284490d7d012637c86fb0b1635ca01eca9b00062aac029808b009a0034000803d08c60eb47b88bef0e6e1eb4188403d952e005654d80031556000454981c5009a2a7c2d7834d002a199c35e80231521005654d800301162a82006c0150116000c0068a9a806711745b74015801a00bc01e800d0066005476a81c5009a0004549834d152e2a7c5488405004500f6006804d259900ce3328420805b2bdc3338afc80470a9c1968ccf0a0e4c446d08a6b14d206f44b989cf0c9a192c01e815d088a23cc4a283070382041a00ec1c51521005600a8bab170601244588b830842050c40d8bab00a6000401187d906fa0a1c019805d005a15e42bb801c80bb1f643eb8ba7001a013443a82e700bd00ce006804d153e008c5c184210286))) (q (q (ReplayFast.packedGroup 6 0x3400480072a325ccc5348c47007629bc50282631b463b8423b8b14802b007c01b8aab001a002400395192e6629a4623803b14de281400d801500022a4c00c8bbb0cd606dc7fe91b1162900de01a801f00022a4c00d82a7000e0024006805300a24dec231858f153e19947bc83d311d229ac53789db12fe33245028a9d0b6a37c453986f515423f1c7f48e55006d007e00f801b059e0034005862b007a0464491403d800e2a9454f800900ae001c045801b00163f843d0800115260a9c004800d007a54744b5894914d6288c01f948b071900fe46083cf2e6500f6003800b1fc2007c00487b708ee301200fc01b0116000c003819b00c5006e00d80351522022c00184091535006e00d80351522014c5558009000e003415e8f21074e0d1463a9355136a075cad2951d1d024d1c3d087bd17d61d4c508963f07a610bc1be816b003d00d600a8a968037005454b800d0b1e002400380011526006c02881c5153e2adc55d955d24aa292c5358a75199240a200dc035003500ee001800d009a2c940358b1c806b31d455580030012001c0068035196227dc750862f072500d65558003186a2a6a011c62f004d007e07392a480372aac0018009000e00348308ab508ee557200ac01500122a7400f801b29162a6200dc03d092e006c3d2800d00022a4c1ee8e50803f003401e801b00462e8400f4023a3ea022a00fc00d0b1e2a84554803d0036007c0b38aaa803f0034003801b1caa00f4004800115262a743e98aa70b7e01440e28a9f152216d41538438803b18bc3dd84f28037102c00380010012003400d8aab0116014c02881c5003a2c3400d8aab038a00044dc401d80122a740008a9300362aac00e832d007a0d340008a93001a006c5558051153e001c004808b07ba014cabc8a691ef22aa42da801d004619941538a6d1bfe163c00f910116a242c45be401f838a2a443f7800d00a22a7c2da8009000e000454983dd00a655e4538890114d229ac510897f15523de42c7834d054e498404b802303ea19945c688d90706103c208809910fa1bdc858809e8037000454983dd081600d45358a6914e225cc4bf8cc9188e240400d801f00762a441538e05065a0e6c93093730482058433288fb03ea24f40ef803f031e421a01dc40b00022a4c1ee803514d625fc664801b003e003474084770816000454983dd006a29ac4bf8cc90036007c0068e810072288400380090076163c9c98059013e2a74a8c80710c1a34ba01dc001001a006c740840b15260f7401a8a6b12fe332400f8039057a0024033806f0816000454983dd006a29ac4bf8cc90036007c0068e81153e08c40008039001200ec549407199722c3a01dccc900c22a8200fc00d1d02000c0008a9307ba0024003804d163a2c945918ead067224f43f98ab5164e007c58496ab0076223200fc00d000e27ec0268009000248bcc8d950901d9006e205800115260f7401a8a69188e29ac5108003000e0024006801b16f601c400f804d163a2c945918b1b1fd2231446392af1d7a0d7c33b839d056634da00fcaa30816000454983dd006a29a40068c4716f601c400d8a6b1442001c004801f04620164aa996d30cca42c202cc059144200045498009000e003401c8477071a2fb200fc40b00022a4c1ee803514d2311c5bd8071003629ac5108a910816001c0008009001a2a4c01c8477153a027c5328b6d003e3704544407180060024003800d0002163c4fd8f3127fa08c403382bd00720f1c0988a9f00df0284458951501721cec4c340358006001c0008009001a4a0447091b91c363cc41189518803f2d4401c8a8a803729a4623800300022a4c1ee80070012003446288c702720e7400d804d13f62c745928b1b1fd20d7c33a8501255e2b14488401b94d2311c463839d118a04e41c1866516f628a45358a2100022a4c1ee8009003e0af48b6801b0c0a18aca8c803480cf01f446b8472806b00240008a931a5e2a7200fc665000e0024006834d27fa2afc5608abd156e1cac3a790b106be2acc2948497121a5fb4634401b800e2a8c8588fff27261b1439e82bf00fa11ca004c009154600340039737003e2a5c00d8053155600d430f800d00123a0400380012a3a2a4c1ee8aa72da623841af866514d629a42949277007e28546238a2908ae231cbd387d10eae04e40da93a8807b001c552401f803e00d600d803180a600ba00fc01b1cca00240038001125e044a00dc01b152e00f401a8009001a163c0188aab038a2a840288a9f000e010c00f861f2a3a178c0008a93116a1efc2608aa9154a45942df8aa715221fc415384390b7616f440f8a13145236e43a88841252500f60048aa2806300340048e81003e006c003951d00022a4c0188aa2806b007c00d8007001a0024a8e80011526022c5518e81006347ec2cb401f801600bc54d8001000e00340e2804d153e16bc00488c100862aa400f858f2a3a2a4c5528bef11720e0c5d4832b0a462a441538949115a2a9c55188fd144628b44bc93890fe2076c16e8ebd1e9210fc5c7401f8036188c31286290069006e006858f0012001c00d861f0c46189402693af003e2aacabd8f9f00062c9c6739448803f013400683ad17dd006e0048007001a007c4608051038a24bc1d6937b08c63b540458bef1d06100c74b8c3704a2006c3b2810503b9007e003800909d9) (ReplayFast.packedGroup 6 0x2c9c1eb818d0076320c4714049802a011454f86bd001a33d40008a9500b204745358a6f13b62814024870080b32bdc59395371d45015e0118037008a00bcc52804b80021eec6704037809618bc63d8041006e01560068054806f012c3ac803700961d6401198a4806f0104025862f006e49bc75a84a50236302a01bc04b0c5e3cdc0b6804120de003479a97090bba29e402b8165194201fc01b40578002513c91f404b94f2012a02ad519003d012e02a80010082008c006861f203e31ec00487bf0096013202ac00d2a32008c0208ddf003f0004837801e809f0004006832b06760024a8c801f803e36747a04041868e1bc4017824300461e22015cb231f023762011c02300561eb439b81e318e100d600a8a9f0d7a33d40068001152a237c5378a051536199c08780491d2900ae0158053155200d4015804f00a22a7c0208022809f00d40118aef153e010600a89bb153500d601180392096187c61f8c7b16ca0172011c023153900ae0118a9d006a00ac027805506762aac0018015008231ec61f81bf164e2bbc02d4055809e1eb4015803500022aac0068db320de015402b93a10cca0164577890480b31eb40008ec080af2a4c0008a9514ba295c4bf8c231d3a26c4577858e80ab000400a8a9f0cd61af4181404fb19250748378036809b2a7c555801520de2a4c00080e1152900f65558003001a000454a96a310dd00de5558003002a000454a88b5203e06fc57b83e914fd00d68258aab0006008c5758b1a804700d401785e3006a003401e8053006e1eb445a80230c7900de0298aa9006a2a6c02687b5007a00dc009804e806f00dc00a85e3006a003401e95091d5a1b0c00098c923d9013e01b8a9f0bc600d4006803d2a123ab400a86670f6a014c36185e3001a1dec0b480fd027a17a2026c5e3006a003401e9509006e2a7c00a86c31536199c0248a0113b6536c7358aa2807b178c37180531552034401a8037153e005454d8a990b16402c551403b8dfe1bec3339536806f00d400a86c30bc603bc01b803b1552000454a8aab00061b8c57b8b2110064f0a01dd42300a100de01a80ef001a005436185e300022a5401b803d1d3600ec5358cc91fdd00de01a80ef006e178c00680c931b900f636d8050807729bc5028a69131a29ac664897f0bc600d400695090c7e00543618001152a2a4c9068163000616b4671829524be4974555834f012a03040288721150e1eb42d14037802a000454a832b068e0cec54984fb018900d601a803b006e00340008039002a1b0c2f18a95007a1cfc36d919311622a4c74d926f14d629bc4bf8a0511fe00fc3328da315d601c201fc519213203da01ec00d002a000454a80512af6163c555949b15d629a45368d11188e37fc4c192ef160900ee01b80010072178c0068a951a32012c3d6858f293629acc64897f152641bc2864037806e00e67eb8a2e806f00542ab8039006e13ec5494037806e00e615d8c710b6100de54f8015241e27ac4c28001152a2a4c8378967152d00d6029802b80ea2aaa00dc33b319246ac59f400980a62aac0018a9b001230fa00ac00d1541002600a800d0676002454940158002555c006c08b00062a6c0008a950c5600545b188b511720cac00d8981068e2a4c006801f12fe29ac74d86b70276086c54f401f80022a5454985391469006e00a808b16c600aa00ac001152a5c5400a8a97003e006c01c85e300022a543158a73006a22ec654832b15260b2c4bf8a6b21561ce494289c6806b1eb470a8c04802b005454b801f0c56000454a808b153a2a4401a8025015100d63158a9d1522013c3d68737253a286a00ac01f006a2aa400f862b00022a5454982af007241bc0458a9707160f5c00d8a9d002a30ecb248aa6806b18ac15d8ca9067600863ad88b0803f2a5c554801b0636000454a808b003e2a7c54e86cb2c264f0a00fc001003618ac491868b2e225daa00dc08b08ee006c195801e8037022c23b801b003f2914174401b80022a540458aa919f2000400c833b15260d1c23b8a950116007c00d8a9c803f0064943847701ba022a00dc01b14e62a8c16590d119d5006e53d8aff0596200c52c897c802b00543118001152a0c6c0cb873900324a149448021138262f44e38c2f15261eb449282af061500660009600802b022c3118b6300c600348738a92801b30fc7328b6300022a54045862305fe0abc1f38c3b000e311c3328001152a314454b400985fe000454a800920de02ec00b40098c3e014c5558001152a0f9c15782ff1876009400480bb152100260008a95055e26745398a9700a62aac0008a95273a2a82003c61f0bb649dc64f8a0c8003002454e8019006a0054004801f006e2aaca8c801b000600045498007001a2a945538a9b29163f1c54c8a7301b63324535890f1add006600f8aa0802b002400f8aa9153a2a8400f8037155600d40068009000e5464b998a69188e006c77c803b14da37fc53582cf00022a4c87580190cca19fc00a866b153e00f423b812900aa00fc7e38f56807f33244bf8973054e02f43078093065e3d9c3ff830d05be244422085b9036623ca01ec0371556001c25640158032199400f8037155600340048007006a5464b998a69188e00ec535897f0036000454983d31ee237c400a8a9f22f20dcc1ba8369116219a4419806d0a25006600f80371556)) (q (ReplayFast.packedGroup 6 0x2a5400583e7000a001c63a8605187a30c42048a9d14e62a8424b801381262072005c005000e0d146ac935500062a4c6ef8850800700c40028007005e0ef4088800300160ae2001c003005e00140038345232d000e0028007068a2a6c0018aab00a626d41de801302021d9c77340138016003c2608005000e2a6c0018aab18ea18f40888a9f00a6005c7ea8b53168a49ac4dd8012802f001c00580051536000c55589b502222a7c2d7800f098231d431e87a1077a014c4ae83451dda1c8c39280170d7a006433389bb25b50066002811100a6002c0038b9716b9005e00281110016001c5cb8b48800f001c00d401580be2a12003c00700022a5400c8b63002d00264348d68800f00140008a95000e011400c800904620052004c007008a000454a801d00121a2c00b401d800e01140008a950c56005a004c007008a003c26080010bb65c442ec4007800e1bbc0044007803a2a84003801b80362a6a003c623000a003c2608001152a30fc7e3901f0c82001c815869d105211e4b279714803b006c54f800f000a00745508021156e2ad455f8ac115722fe43658fe10e561e84040401d8036003c260800500022a5400e8021156a007c55f40218116006c54f800f098200140008a95004a278c54e85b50d9600845918fc70c822a2430888a480432a7c54e86cb0b6a000454a808b004a278c00784c1000a125c98686050be2022401098b9034a0d24a4c4021801e000454a84c1000a007e7e3864115260f9c069401d80362a7c007800500022a5458f8abb168e2cb47df8fc70b6a2aac5429519004a18444f18d428037000c04580088027000c00780bf16a9003e54c800f000a000454a80130f7648b40138015a6aa005a009c00f003600840008a950026007400b4013803e00840008a950f7a004c00a4021800a1ff419b401f800a0cfca43401d800a18d45c8401b801e006c0028001152a48ac7e5801680372a4c00d8005008a2a7c756801d002a292c01495091ef2007c0108365191a547476e8fa930f219945db91d7150e06ec5444021808a3de47568001178e2a5200fc0451d5a000454a8b1b14fe31846ab401d803601147568001152a014c9178aab1ef2000c630834e803700140008a950c4a006c63a922f002d006e002801b209618940008a95002a292c63a8029002d006e3128c1b0009005655580031961003e0078a99153a00143178c752916412c31780151ffa13b200ac001152a004e460808b002d004630f8c750009003e0028001152a003c0088b0f011619047e384090c562a4c45c8a7d1cbe2acc1f3832b004a4ac2008c005291618bc45c80013141003e002800f153218bc60d400f801e3f1c002400f952600140008a95153218bc007811111720cac1f38a9f1526000454a82af0b5229ca007d48b0026178c575801d09d9003654e860d003500160008a95000a003400b40098002555a002c015001a000454a8023000a0d1c008805323aa2aac0078003008a3e7c5918b0915ee314454f8a5d1992518c0048b1a802300140118011068e4354a474011804600540078045153e46ec54c8005002236cc0078023008a0034554802b002a2a7c5718a9c801f001400680f8800b003c555800d0046001400f80092a3200b400080552dbe013c55282bb14d629a45108aa7004232a43028a9d2a4217ba010c7a10f6e5e84a9f401f801e2aac001801500022a5454d801f0c3e30fc63d832b15260abc54b899d0d11007e006800f004600045558003005a001454d805506760aec0a098c9014a04ea00dc60f14f9003e000800f005a014454f80050046014c2c7801515521af454b8035003e404450689fd14e62a643329174801f0aec19d80050046014cc6480210f7d001600287bb319200141678015001a006c0298477001e00f200dc00508ee045a002c0050023008c55240058046004454f80050b7e000c555805300660cec15d81b9008e4d0c00d82c48067004454f80050b5e00b454980232a3a000454a82af12da269c4a58a1112d628f40018aab00a6163c00a801300862a9c5548aa3271201843f8887f0ea212343128dd0802300b4011800d00022a5400880510c5e2aac1fc8e8106560cec5498f4d00aa0abc61d8c4700c900160029779153500160008a9515260abc31f8023005a5474260801520de2a5c5518a73154e0f54019858f155247ec3f88bc903ea33b421c85bb0b7a001440f89af142628a43a88469252500ce029804c805b00dc54d8023006e01140198041005a00f40258045153e16bc0008a9515260abc54f80151e9a1af44718aa5225e29aa019c03b004600dc0228a9f006616bc00a8667008233d40168001152a2a4c157804916022bd4c848afe809300340118041006e01140008a95153e00b454982af00ae00cc024803c80af2a7c0488a8880932a4c0008a950b5e00543338053055e2a948978a010e162aa2019c037008200540118045005a00f40298001152a2a4c1578a9f001a2c8c57b8a7f164e2c24b5193170f4e0124198917504860e0c1c383891402280c4fe8b2118c2234c50a897f1bfe252c3f789671eee037c2de8185267a1d440478032807b2aac01e8003262d00b601b803100ae008c01b8041007600b2024c665132e3e7a016c045153e00540068001152a00b4024403b806e090c017402d8d7a33d4333802d14fe) (q (ReplayFast.packedGroup 4 0x8455187ad098e28242468a9d002629ca010c0190006001400383450e6e247a004c00f0b1600140888aab0016001c0018001003200e454a874b0f52200c004873f003e22c48c98a9324de3a2c01f8519107e1a4c5284009801200140888aab1006003c3d4801d0016163c6e98b32803f001c36d8018801300140888aab1006003c3d4858b000e000454a88430e4a28c4753800915260e0c0eb865680330064552401d800a001c61880028037000c00280071862001400380030812546200cc005000e000c00c801b210e31d200dc01900162aa4002800700061024007801b153e1a347308a848037002c5548005000e003c63a8605225500660078005000e000c2048aa100162aa42c584c11ac2006445380bd0eee007442388df1c5229ac5368a6f144243d46ff8a050f0a006c44282451556099485a401980320046003800300222a7200dc00b000a001c0018409068a003c2608001152a3efc4da81a9003630fc3d0828b15262cd459683e70b16594a00ec6b7000a001c0018409068a0004a8c8c4102764b3200cc005000e000c204800f0bc61844a8c800b000a001c0018409001e37dc00c8b4a80370014003800308120fea00cc00b001e39845544017800a001c00184091541002e0058005000e0d146ac8aa48017000c00784c10002) (ReplayFast.packedGroup 3 0x4c54980050006002454f80070002006401c801d003610240078a9507ce238c5358cc9002a00440098a9300160014001800d1f7e006c0008a9507ce238c5378a051556002454f800f0cd62732009c01f001b004c0038003003200e400e800f0982005c006800b0b1e002454f801b1a220084555957b0cd61a5a010c0070006001420487051dcd004e0038019000a1eb44da4009800e000c00284091542002c554800502222aac001800f0982001c00c801d0016002400982bb003e3c142c7802100d2388c5978d111ba5004e004800f000e000c000801900720074260800d000a0d1454a8a9307ce))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h58 h59 h60 h61 h63 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z3760,Z939,Z939⟩,(R Z1582 u127 127),(R Z2221 u123 123)⟩,⟨⟨(R Z469 u66 66),(R Z2881 u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2345⟩,⟨⟨Z590,Z3339,Z590,Z590⟩,⟨Z1328,Z4096,Z1328,Z1328⟩,Z1869,(R Z2461 u64 64)⟩,⟨⟨Z739,Z3577,Z739,Z739⟩,(R Z1480 u125 125),Z2017,Z2610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2787,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3787,Z1035,Z1035⟩,Z1619,Z2253⟩,⟨⟨Z503,(R Z2909 u128 128),Z503,Z503⟩,⟨(R (R Z1214 u72 72) u84 84),(R (R Z4040 u20 20) u84 84),(R (R Z1214 u72 72) u84 84),(R (R Z1214 u72 72) u84 84)⟩,(R Z1772 u3 3),Z2368⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1370 u123 123),Z4116,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1903 u69 69),Z2488⟩,⟨⟨Z778,Z3616,Z778,Z778⟩,Z1499,Z2051,Z2647⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2807,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3830,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),Z2280⟩,⟨⟨Z529,Z3158,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4058,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1799,Z2387⟩,⟨⟨(R u70 Z667 70),Z3441,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u124 Z1411 124),Z4136,(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R u70 Z1941 70),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z811 1),Z3658,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2118,Z2700⟩⟩,⟨⟨⟨Z434,Z2833,Z434,Z434⟩,⟨Z1110,Z3878,Z1110,Z1110⟩,Z1704,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z561,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z561,Z561⟩,⟨(R Z1294 u58 58),Z4078,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1835,Z2419⟩,⟨⟨(R u7 Z701 7),Z3521,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1453 u61 61),Z4163,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u7 Z1976 7),Z2573⟩,⟨⟨Z876,Z3716,Z876,Z876⟩,(R u63 Z1544 63),(R Z2169 u122 122),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z948 u67 67) u84 84),Z3764,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R Z1586 u127 127),Z2225⟩,⟨⟨Z474,Z2886,Z474,Z474⟩,⟨Z1158,Z4026,Z1158,Z1158⟩,(R Z1744 u66 66),Z2353⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1344 u59 59),Z4102,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1880,Z2468⟩,⟨⟨Z752,Z3583,Z752,Z752⟩,Z1484,Z2025,(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2792,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1043,Z3803,Z1043,Z1043⟩,Z1630,(R u124 Z2259 124)⟩,⟨⟨Z510,(R u57 Z2927 57),Z510,Z510⟩,⟨(R u57 Z1223 57),(R (R Z4044 u20 20) u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1777,Z2374⟩,⟨⟨(R u6 Z638 6),Z3412,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1374 u123 123),Z4121,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1914 6),(R u57 Z2497 57)⟩,⟨⟨(R Z787 u72 72),Z3629,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,(R Z2061 u72 72),Z2659⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2812,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3839,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2289⟩,⟨⟨Z538,(R (R (R Z3181 u58 58) u61 61) u64 64),Z538,Z538⟩,⟨(R u121 Z1260 121),Z4064,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1810,(R u63 Z2392 63)⟩,⟨⟨(R u70 Z674 70),Z3456,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u124 Z1420 124),Z4142,(R u124 Z1420 124),(R u124 Z1420 124)⟩,(R u70 Z1949 70),Z2537⟩,⟨⟨(R u65 Z828 65),Z3666,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1529,(R Z2140 u58 58),Z2707⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2839,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z3882,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1715 u2 2),Z2331⟩,⟨⟨Z567,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z567,Z567⟩,⟨Z1301,Z4082,Z1301,Z1301⟩,Z1841,(R Z2432 u127 127)⟩,⟨⟨Z709,Z3548,Z709,Z709⟩,Z1457,(R u71 Z1991 71),Z2583⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z3722,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R u63 Z1549 63),(R Z2191 u59 59),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z2776,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1013,Z3775,Z1013,Z1013⟩,(R Z1610 u64 64),Z2232⟩,⟨⟨Z481,Z2892,Z481,Z481⟩,⟨(R (R Z1184 u8 8) u20 20),(R (R Z4032 u20 20) u84 84),(R (R Z1184 u8 8) u20 20),(R (R Z1184 u8 8) u20 20)⟩,Z1749,Z2359⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4106,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1886,Z2476⟩,⟨⟨(R Z761 u8 8),Z3596,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1488,(R Z2035 u8 8),Z2626⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2797,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1053 u69 69),Z3817,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1637 u128 128),Z2264⟩,⟨⟨Z519,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z519,Z519⟩,⟨(R u57 Z1231 57),Z4050,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1784,Z2379⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z4126,Z1381,Z1381⟩,(R u6 Z1921 6),(R u57 Z2505 57)⟩,⟨⟨Z792,Z3642,Z792,Z792⟩,Z1513,(R u57 Z2072 57),(R u124 Z2678 124)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u63 Z2817 63),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3861,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R Z2302 u61 61)⟩,⟨⟨Z550,(R (R (R Z3205 u122 122) u125 125) u128 128),Z550,Z550⟩,⟨Z1274,Z4068,Z1274,Z1274⟩,Z1821,(R u63 Z2399 63)⟩,⟨⟨Z682,Z3488,Z682,Z682⟩,⟨Z1431,Z4148,Z1431,Z1431⟩,Z1958,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z835 65),Z3689,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1533,Z2154,(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z453,(R Z2854 u127 127),Z453,Z453⟩,⟨(R u7 Z1129 7),Z3886,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,Z2335⟩,⟨⟨Z575,Z3320,Z575,Z575⟩,⟨Z1309,Z4086,Z1309,Z1309⟩,Z1848,Z2436⟩,⟨⟨(R u71 Z721 71),Z3564,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R u71 Z1999 71),(R Z2591 u122 122)⟩,⟨⟨Z898,Z3737,Z898,Z898⟩,Z1555,(R Z2196 u59 59),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2783,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3782,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,Z2241⟩,⟨⟨(R Z495 u3 3),Z2904,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1198,(R (R Z4036 u20 20) u84 84),Z1198,Z1198⟩,Z1760,Z2363⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨Z1354,Z4111,Z1354,Z1354⟩,Z1895,(R Z2484 u128 128)⟩,⟨⟨Z771,Z3610,Z771,Z771⟩,Z1493,Z2043,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2803,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3826,Z1057,Z1057⟩,(R u1 Z1644 1),(R u124 Z2268 124)⟩,⟨⟨(R Z525 u67 67),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1237,Z4054,Z1237,Z1237⟩,(R Z1795 u67 67),Z2383⟩,⟨⟨(R u6 Z653 6),Z3433,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1404,Z4132,Z1404,Z1404⟩,Z1926,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z804 1),Z3652,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R u57 Z2080 57),Z2685⟩⟩,⟨⟨⟨Z425,(R u63 Z2821 63),Z425,Z425⟩,⟨(R u70 Z1100 70),Z3874,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2317⟩,⟨⟨Z556,(R (R Z3209 u122 122) u125 125),Z556,Z556⟩,⟨Z1283,Z4072,Z1283,Z1283⟩,Z1827,Z2410⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1440,Z4154,Z1440,Z1440⟩,(R u7 Z1968 7),(R Z2567 u58 58)⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,Z1539,(R (R Z2164 u105 105) u122 122),Z2730⟩⟩,⟨⟨⟨Z460,Z2859,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4018,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2340⟩,⟨⟨Z579,Z3328,Z579,Z579⟩,⟨(R Z1319 u122 122),Z4092,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1852,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3570,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u71 Z2004 71),Z2598⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z3756,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,Z1565,Z2214,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z3761,Z942,Z942⟩,(R Z1583 u127 127),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z471 u66 66),(R Z2883 u64 64),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1153 71),Z4023,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u66 66),Z2346⟩,⟨⟨Z596,Z3341,Z596,Z596⟩,⟨Z1330,Z4097,Z1330,Z1330⟩,(R Z1874 u5 5),Z2462⟩,⟨⟨Z745,Z3578,Z745,Z745⟩,Z1481,Z2019,(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2788,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1037,Z3789,Z1037,Z1037⟩,Z1621,(R u124 Z2255 124)⟩,⟨⟨Z504,(R Z2910 u128 128),Z504,Z504⟩,⟨(R (R Z1215 u72 72) u84 84),(R (R Z4041 u20 20) u84 84),(R (R Z1215 u72 72) u84 84),(R (R Z1215 u72 72) u84 84)⟩,Z1773,Z2369⟩,⟨⟨(R Z631 u69 69),Z3390,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1371 u123 123),Z4117,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨Z781,Z3619,Z781,Z781⟩,Z1500,Z2054,Z2648⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u63 Z2808 63),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z3833,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1656 1),Z2281⟩,⟨⟨Z530,Z3178,Z530,Z530⟩,⟨(R u121 Z1255 121),Z4059,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1800,(R u63 Z2388 63)⟩,⟨⟨(R u70 Z668 70),Z3443,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1413,Z4138,Z1413,Z1413⟩,(R u70 Z1944 70),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z821 65),Z3661,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2124,Z2701⟩⟩,⟨⟨⟨Z437,Z2835,Z437,Z437⟩,⟨(R u7 Z1113 7),Z3879,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z563,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z563,Z563⟩,⟨(R Z1295 u58 58),Z4079,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1836,Z2421⟩,⟨⟨(R u7 Z703 7),Z3522,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R u7 Z1977 7),Z2577⟩,⟨⟨Z878,Z3718,Z878,Z878⟩,Z1545,Z2170,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2768,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z949 u67 67) u84 84),Z3769,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,Z1587,Z2227⟩,⟨⟨Z477,Z2888,Z477,Z477⟩,⟨Z1163,Z4027,Z1163,Z1163⟩,(R Z1745 u66 66),Z2356⟩,⟨⟨(R Z604 u5 5),Z3359,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1345 u59 59),Z4103,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1881,Z2470⟩,⟨⟨Z755,Z3589,Z755,Z755⟩,Z1485,Z2028,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2793,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3805,Z1045,Z1045⟩,Z1634,(R u124 Z2261 124)⟩,⟨⟨Z512,(R u57 Z2928 57),Z512,Z512⟩,⟨(R u57 Z1225 57),(R (R Z4046 u20 20) u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1778,Z2376⟩,⟨⟨(R u6 Z641 6),Z3415,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4123,Z1375,Z1375⟩,(R u6 Z1915 6),(R u57 Z2499 57)⟩,⟨⟨(R Z789 u72 72),Z3632,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,(R Z2063 u72 72),Z2674⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2813,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3840,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),(R Z2297 u61 61)⟩,⟨⟨Z539,(R (R Z3183 u58 58) u61 61),Z539,Z539⟩,⟨(R u121 Z1261 121),Z4065,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1811,(R u63 Z2394 63)⟩,⟨⟨(R u70 Z676 70),Z3465,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1422 u84 84),Z4143,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R u70 Z1950 70),Z2541⟩,⟨⟨(R u65 Z830 65),Z3668,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,(R Z2141 u58 58),Z2710⟩⟩,⟨⟨⟨Z448,Z2844,Z448,Z448⟩,⟨(R u7 Z1122 7),Z3883,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u2 2),Z2332⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨Z1303,Z4083,Z1303,Z1303⟩,Z1842,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3557,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R u71 Z1993 71),Z2586⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z3724,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R u63 Z1550 63),(R Z2193 u59 59),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z2780,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1015,Z3776,Z1015,Z1015⟩,(R Z1611 u64 64),Z2234⟩,⟨⟨Z484,Z2897,Z484,Z484⟩,⟨(R (R Z1186 u8 8) u20 20),(R (R Z4033 u20 20) u84 84),(R (R Z1186 u8 8) u20 20),(R (R Z1186 u8 8) u20 20)⟩,Z1751,Z2360⟩,⟨⟨Z613,Z3376,Z613,Z613⟩,⟨Z1350,Z4107,Z1350,Z1350⟩,Z1889,Z2479⟩,⟨⟨Z766,Z3602,Z766,Z766⟩,Z1490,Z2039,Z2630⟩⟩,⟨⟨⟨Z368,Z2800,Z368,Z368⟩,⟨(R Z1054 u69 69),Z3823,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1638 u128 128),(R u124 Z2265 124)⟩,⟨⟨(R Z521 u67 67),(R u124 Z3098 124),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u57 Z1232 57),Z4051,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1786,Z2380⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4127,Z1387,Z1387⟩,(R u6 Z1923 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z795 1),Z3644,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,(R u57 Z2074 57),Z2679⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2818,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z3866,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1685 65),Z2304⟩,⟨⟨Z551,(R (R (R Z3206 u122 122) u125 125) u128 128),Z551,Z551⟩,⟨Z1275,Z4069,Z1275,Z1275⟩,Z1824,(R u63 Z2401 63)⟩,⟨⟨Z686,Z3491,Z686,Z686⟩,⟨Z1433,Z4149,Z1433,Z1433⟩,(R u7 Z1962 7),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z837 65),Z3690,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2156,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z454,(R Z2856 u127 127),Z454,Z454⟩,⟨(R u7 Z1130 7),(R (R Z4015 u20 20) u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,Z2336⟩,⟨⟨Z576,Z3321,Z576,Z576⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,Z1849,Z2437⟩,⟨⟨(R u71 Z723 71),Z3566,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u71 Z2000 71),(R Z2592 u122 122)⟩,⟨⟨Z911,Z3739,Z911,Z911⟩,Z1561,Z2201,Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2784,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1027 u5 5),Z3783,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1615,Z2250⟩,⟨⟨(R Z496 u3 3),(R Z2906 u128 128),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1204,(R (R Z4037 u20 20) u84 84),Z1204,Z1204⟩,Z1763,Z2365⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨Z1356,Z4113,Z1356,Z1356⟩,(R Z1900 u69 69),(R Z2485 u128 128)⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,Z1494,Z2045,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2804,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3827,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u124 Z2269 124)⟩,⟨⟨(R Z526 u67 67),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u121 Z1246 121),Z4055,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1796 u67 67),Z2384⟩,⟨⟨Z656,Z3434,Z656,Z656⟩,⟨(R u124 Z1405 124),Z4133,(R u124 Z1405 124),(R u124 Z1405 124)⟩,(R u70 Z1935 70),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z806 1),Z3653,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,(R u57 Z2081 57),(R u124 Z2687 124)⟩⟩,⟨⟨⟨Z428,(R u63 Z2823 63),Z428,Z428⟩,⟨(R u70 Z1102 70),Z3875,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z557,(R (R Z3210 u122 122) u128 128),Z557,Z557⟩,⟨(R Z1291 u58 58),Z4073,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1828,Z2412⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1450 u61 61),Z4156,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1971 7),Z2568⟩,⟨⟨Z863,Z3710,Z863,Z863⟩,Z1540,(R (R Z2166 u105 105) u122 122),Z2733⟩⟩,⟨⟨⟨Z463,Z2862,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4019,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2341⟩,⟨⟨Z580,Z3333,Z580,Z580⟩,⟨(R Z1320 u122 122),Z4093,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1853,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3572,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),Z2005,Z2600⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z3757,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1566,(R (R Z2217 u105 105) u123 123),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2765,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z945 u67 67) u84 84),Z3762,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R Z1584 u127 127),Z2223⟩,⟨⟨(R Z472 u66 66),(R Z2884 u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),Z4024,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1742 u66 66),Z2348⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨Z1333,Z4098,Z1333,Z1333⟩,(R Z1875 u5 5),Z2465⟩,⟨⟨Z746,Z3579,Z746,Z746⟩,Z1482,Z2022,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2790,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z3791,Z1039,Z1039⟩,Z1624,(R u124 Z2257 124)⟩,⟨⟨Z506,(R Z2911 u128 128),Z506,Z506⟩,⟨Z1216,(R (R Z4042 u20 20) u84 84),Z1216,Z1216⟩,Z1774,Z2371⟩,⟨⟨Z633,Z3408,Z633,Z633⟩,⟨(R Z1372 u123 123),Z4118,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨Z784,Z3620,Z784,Z784⟩,Z1502,(R Z2059 u72 72),Z2650⟩⟩,⟨⟨⟨Z391,Z2810,Z391,Z391⟩,⟨(R u6 Z1073 6),Z3835,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),Z2283⟩,⟨⟨Z533,(R (R (R Z3179 u58 58) u61 61) u64 64),Z533,Z533⟩,⟨(R u121 Z1257 121),Z4061,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1801,Z2389⟩,⟨⟨(R u70 Z670 70),Z3445,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u124 Z1414 124),Z4140,(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u70 Z1946 70),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z824 65),Z3663,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2135,Z2704⟩⟩,⟨⟨⟨Z440,Z2836,Z440,Z440⟩,⟨(R u7 Z1116 7),Z3880,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2329⟩,⟨⟨Z565,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z565,Z565⟩,⟨Z1297,Z4080,Z1297,Z1297⟩,Z1837,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3524,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R u7 Z1978 7),Z2579⟩,⟨⟨Z880,Z3719,Z880,Z880⟩,Z1546,Z2177,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2770,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1004,Z3773,Z1004,Z1004⟩,Z1590,Z2228⟩,⟨⟨Z478,Z2889,Z478,Z478⟩,⟨Z1172,Z4028,Z1172,Z1172⟩,Z1746,Z2357⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4104,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1883,Z2472⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,Z1486,(R Z2033 u8 8),Z2623⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2794,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3806,Z1048,Z1048⟩,(R Z1635 u128 128),Z2262⟩,⟨⟨Z513,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z513,Z513⟩,⟨(R u57 Z1226 57),Z4048,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1780,Z2377⟩,⟨⟨(R u6 Z642 6),Z3417,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4124,Z1376,Z1376⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨(R Z790 u72 72),Z3635,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1511,(R u57 Z2067 57),(R u124 Z2675 124)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u63 Z2814 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3841,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),(R Z2299 u61 61)⟩,⟨⟨Z543,(R (R Z3184 u58 58) u64 64),Z543,Z543⟩,⟨Z1263,Z4066,Z1263,Z1263⟩,Z1812,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z677 70),Z3469,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4145,Z1428,Z1428⟩,(R u70 Z1951 70),Z2547⟩,⟨⟨(R u65 Z832 65),Z3670,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1531,(R Z2142 u58 58),Z2712⟩⟩,⟨⟨⟨Z450,Z2845,Z450,Z450⟩,⟨(R u7 Z1126 7),Z3884,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1718 u2 2),Z2333⟩,⟨⟨Z570,Z3318,Z570,Z570⟩,⟨Z1306,Z4084,Z1306,Z1306⟩,Z1846,(R Z2434 u127 127)⟩,⟨⟨(R u71 Z717 71),Z3559,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R u71 Z1994 71),(R Z2588 u122 122)⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z3733,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,(R u63 Z1552 63),(R Z2194 u59 59),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z2781,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1019,Z3778,Z1019,Z1019⟩,(R Z1612 u64 64),Z2236⟩,⟨⟨Z490,Z2898,Z490,Z490⟩,⟨Z1191,(R (R Z4034 u20 20) u84 84),Z1191,Z1191⟩,Z1752,Z2361⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨Z1351,Z4108,Z1351,Z1351⟩,Z1890,(R Z2482 u128 128)⟩,⟨⟨Z768,Z3603,Z768,Z768⟩,Z1491,Z2040,Z2636⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2801,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3824,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1639 u128 128),(R u124 Z2266 124)⟩,⟨⟨(R Z522 u67 67),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u57 Z1234 57),Z4052,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1789,Z2381⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1400 u20 20) u60 60),Z4128,(R (R Z1400 u20 20) u60 60),(R (R Z1400 u20 20) u60 60)⟩,(R u6 Z1924 6),Z2511⟩,⟨⟨(R u1 Z798 1),Z3645,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R u57 Z2076 57),(R u124 Z2681 124)⟩⟩,⟨⟨⟨Z421,Z2819,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3868,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u105 105),Z2306⟩,⟨⟨Z553,(R (R (R Z3207 u122 122) u125 125) u128 128),Z553,Z553⟩,⟨Z1277,Z4070,Z1277,Z1277⟩,Z1825,Z2404⟩,⟨⟨(R u7 Z688 7),Z3495,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1434,Z4151,Z1434,Z1434⟩,(R u7 Z1965 7),(R Z2565 u58 58)⟩,⟨⟨Z840,Z3696,Z840,Z840⟩,Z1535,Z2158,Z2727⟩⟩,⟨⟨⟨Z457,(R Z2857 u127 127),Z457,Z457⟩,⟨(R u71 Z1139 71),Z4016,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2337⟩,⟨⟨Z577,Z3323,Z577,Z577⟩,⟨(R Z1317 u122 122),Z4090,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1850,Z2444⟩,⟨⟨(R u71 Z726 71),Z3568,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u71 Z2002 71),(R Z2593 u122 122)⟩,⟨⟨Z913,Z3746,Z913,Z913⟩,Z1562,Z2203,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2785,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3784,Z1032,Z1032⟩,Z1616,Z2251⟩,⟨⟨(R Z500 u3 3),(R Z2907 u128 128),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R (R Z1210 u72 72) u84 84),(R (R Z4038 u20 20) u84 84),(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,(R Z1768 u3 3),Z2366⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨Z1360,Z4114,Z1360,Z1360⟩,(R Z1901 u69 69),(R Z2486 u128 128)⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,Z1496,Z2048,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2805,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3828,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2271⟩,⟨⟨Z527,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z527,Z527⟩,⟨(R u121 Z1249 121),Z4056,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1797 u67 67),(R u63 Z2385 63)⟩,⟨⟨(R u70 Z661 70),Z3437,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z4134,Z1407,Z1407⟩,(R u70 Z1938 70),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z808 1),Z3654,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1520,(R u57 Z2083 57),(R u124 Z2690 124)⟩⟩,⟨⟨⟨Z431,(R u63 Z2824 63),Z431,Z431⟩,⟨(R u70 Z1103 70),Z3876,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z559,(R u63 Z3231 63),Z559,Z559⟩,⟨(R Z1292 u58 58),Z4075,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1830,Z2413⟩,⟨⟨(R u7 Z697 7),Z3517,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1451 u61 61),Z4158,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u7 Z1973 7),Z2570⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z3712,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,(R u63 Z1541 63),(R (R Z2167 u105 105) u122 122),Z2736⟩⟩,⟨⟨⟨Z466,Z2872,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4020,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2342⟩,⟨⟨Z583,Z3335,Z583,Z583⟩,⟨(R Z1321 u122 122),Z4094,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1860,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3574,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2011,Z2606⟩,⟨⟨Z935,Z3758,Z935,Z935⟩,Z1571,(R (R Z2219 u105 105) u123 123),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2766,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z947 u67 67) u84 84),Z3763,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R Z1585 u127 127),Z2224⟩,⟨⟨(R Z473 u66 66),(R Z2885 u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z4025,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u66 66),Z2351⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1334,Z4100,Z1334,Z1334⟩,Z1879,Z2466⟩,⟨⟨Z749,Z3581,Z749,Z749⟩,Z1483,Z2023,(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2791,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z3801,Z1041,Z1041⟩,Z1625,Z2258⟩,⟨⟨Z507,(R u57 Z2926 57),Z507,Z507⟩,⟨(R u57 Z1220 57),(R (R Z4043 u20 20) u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1775,Z2372⟩,⟨⟨(R u6 Z635 6),Z3410,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),Z4119,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R Z786 u72 72),Z3623,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,(R Z2060 u72 72),Z2653⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u63 Z2811 63),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3837,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1661,Z2287⟩,⟨⟨Z535,(R (R (R Z3180 u58 58) u61 61) u64 64),Z535,Z535⟩,⟨(R u121 Z1258 121),Z4063,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1803,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z673 70),Z3446,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u124 Z1417 124),Z4141,(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u70 Z1947 70),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z826 65),Z3665,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1528,(R Z2138 u58 58),Z2706⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2838,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z3881,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2330⟩,⟨⟨Z566,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z566,Z566⟩,⟨Z1298,Z4081,Z1298,Z1298⟩,Z1839,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R u71 Z1988 71),Z2580⟩,⟨⟨Z889,Z3721,Z889,Z889⟩,(R u63 Z1547 63),Z2179,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z2771,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1006,Z3774,Z1006,Z1006⟩,(R Z1609 u64 64),Z2230⟩,⟨⟨Z480,Z2891,Z480,Z480⟩,⟨Z1178,Z4030,Z1178,Z1178⟩,Z1748,Z2358⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4105,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1884,Z2474⟩,⟨⟨(R Z760 u8 8),Z3593,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1487,(R Z2034 u8 8),Z2624⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2796,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3811,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1636 u128 128),(R u124 Z2263 124)⟩,⟨⟨Z516,(R u121 Z2943 121),Z516,Z516⟩,⟨(R u57 Z1229 57),Z4049,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1783,Z2378⟩,⟨⟨(R u6 Z644 6),Z3420,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,Z4125,Z1378,Z1378⟩,(R u6 Z1920 6),(R u57 Z2503 57)⟩,⟨⟨(R Z791 u72 72),Z3641,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1512,(R u57 Z2070 57),Z2676⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u63 Z2815 63),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3854,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),(R Z2301 u61 61)⟩,⟨⟨Z549,Z3204,Z549,Z549⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,Z1820,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z679 70),Z3472,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1430,Z4147,Z1430,Z1430⟩,Z1952,Z2551⟩,⟨⟨(R u65 Z834 65),Z3672,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1532,(R Z2143 u58 58),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z451,(R Z2853 u127 127),Z451,Z451⟩,⟨(R u7 Z1127 7),Z3885,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2334⟩,⟨⟨Z574,Z3319,Z574,Z574⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,Z1847,Z2435⟩,⟨⟨(R u71 Z720 71),Z3563,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R u71 Z1997 71),(R Z2589 u122 122)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z3735,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,(R u63 Z1553 63),(R Z2195 u59 59),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2782,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3780,Z1022,Z1022⟩,(R Z1613 u64 64),Z2238⟩,⟨⟨Z493,Z2901,Z493,Z493⟩,⟨Z1193,(R (R Z4035 u20 20) u84 84),Z1193,Z1193⟩,Z1754,Z2362⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨Z1353,Z4109,Z1353,Z1353⟩,Z1892,Z2483⟩,⟨⟨Z769,Z3606,Z769,Z769⟩,Z1492,Z2042,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2802,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3825,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2267⟩,⟨⟨(R Z524 u67 67),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u57 Z1235 57),Z4053,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1794 u67 67),Z2382⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1402,Z4130,Z1402,Z1402⟩,(R u6 Z1925 6),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z802 1),Z3651,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R u57 Z2078 57),(R u124 Z2684 124)⟩⟩,⟨⟨⟨Z424,(R u63 Z2820 63),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3873,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2311⟩,⟨⟨Z554,(R (R Z3208 u125 125) u128 128),Z554,Z554⟩,⟨Z1280,Z4071,Z1280,Z1280⟩,Z1826,Z2409⟩,⟨⟨(R u7 Z691 7),Z3498,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1439,Z4153,Z1439,Z1439⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩,⟨⟨Z845,Z3707,Z845,Z845⟩,(R u63 Z1538 63),Z2161,Z2729⟩⟩,⟨⟨⟨Z459,(R Z2858 u127 127),Z459,Z459⟩,⟨(R u71 Z1142 71),Z4017,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2339⟩,⟨⟨Z578,Z3327,Z578,Z578⟩,⟨(R Z1318 u122 122),Z4091,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1851,Z2448⟩,⟨⟨(R u71 Z727 71),Z3569,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R u71 Z2003 71),Z2594⟩,⟨⟨Z916,Z3749,Z916,Z916⟩,Z1563,Z2205,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2786,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3786,Z1034,Z1034⟩,Z1618,(R u124 Z2252 124)⟩,⟨⟨Z501,Z2908,Z501,Z501⟩,⟨(R (R Z1212 u72 72) u84 84),(R (R Z4039 u20 20) u84 84),(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,(R Z1769 u3 3),Z2367⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4115,Z1365,Z1365⟩,(R Z1902 u69 69),(R Z2487 u128 128)⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,Z1497,Z2049,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2806,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z3829,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2276⟩,⟨⟨Z528,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z528,Z528⟩,⟨(R u121 Z1251 121),Z4057,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1798 u67 67),Z2386⟩,⟨⟨(R u70 Z664 70),Z3439,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u124 Z1408 124),Z4135,(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u70 Z1940 70),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z809 1),Z3656,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1522,Z2117,(R Z2696 u84 84)⟩⟩,⟨⟨⟨Z433,Z2829,Z433,Z433⟩,⟨Z1105,Z3877,Z1105,Z1105⟩,Z1701,(R Z2326 u125 125)⟩,⟨⟨Z560,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z560,Z560⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1833,Z2415⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u7 Z1974 7),Z2571⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z3713,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,(R u63 Z1543 63),(R (R Z2168 u105 105) u122 122),Z2739⟩⟩,⟨⟨⟨(R Z468 u66 66),(R Z2880 u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2343⟩,⟨⟨Z584,Z3337,Z584,Z584⟩,⟨Z1322,Z4095,Z1322,Z1322⟩,Z1866,(R Z2460 u64 64)⟩,⟨⟨Z735,Z3575,Z735,Z735⟩,(R Z1479 u125 125),Z2016,Z2607⟩,⟨⟨Z937,Z3759,Z937,Z937⟩,Z1572,(R (R Z2220 u105 105) u123 123),Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
