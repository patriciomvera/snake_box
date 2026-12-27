import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652607492186) (lf 286739) (lf 286739)) (lf 11437260579666835947542) (lf 136903761928345) (lf 3326211)) (node (lf 87421443301523) (lf 69823216672799) (lf 123710025195735) (lf 3506491)) (node (lf 2214846491) (lf 114912455614661) (lf 130857387475110) (lf 3342701)) (node (lf 58827831894059) (lf 14027448521) (lf 16040960209) (lf 117659958689846))) (node (node (node (lf 13691617436) (lf 136355146301546) (lf 13691617436) (lf 13691617436)) (lf 3825639449) (lf 68725987057755) (lf 3162383)) (node (lf 18143619768329) (lf 6644392003) (lf 9371954918371161129118) (lf 3162443)) (node (lf 12819095703) (lf 12175328519692063694914) (lf 61030211084363) (lf 3506553)) (node (lf 12685025453) (lf 51132995624981) (lf 17181909208) (lf 128655343566906))) (node (node (lf 10134659219) (lf 34638576115739) (lf 123709890977997) (lf 3490073)) (node (lf 10404368998033204142098) (lf 117111478853827) (lf 123709622460577) (lf 3424599)) (node (lf 6644080675) (lf 13758980293) (lf 68726792429645) (lf 3506559)) (node (lf 16040452263) (lf 52232641470487) (lf 2072701) (lf 117661166649416))) (node (node (lf 99516339626131) (lf 103916399665309) (lf 1826911) (lf 3178801)) (node (lf 2214830101) (lf 12027736550504854511682) (lf 59930162520133) (lf 3490145)) (node (lf 98967590576290) (lf 7449862223) (lf 69826438324303) (lf 102266661453876)) (node (lf 33538661720085) (lf 119311441764505) (lf 17114587327) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 105015777091735) (lf 1794139) (lf 3482023)) (node (lf 118208171548823) (lf 140200551833775) (lf 123710025162959) (lf 3350935)) (node (lf 2080595991) (lf 972891882211819716) (lf 6913040457) (lf 3482023)) (node (lf 129204361715875) (lf 15101206729) (lf 140753462198480) (lf 128655075131446))) (node (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 101717107974297) (lf 51133398294557) (lf 3293455)) (node (lf 10330428900450345582600) (lf 111063963566275) (lf 53332690051105) (lf 3457357)) (node (lf 53328528793625) (lf 1053962173263995074) (lf 61030076801099) (lf 3375485)) (node (lf 15906349229) (lf 12544200348022960848916) (lf 140754200232120) (lf 1638472))) (node (node (lf 1220629) (lf 11584834533905444192282) (lf 139103053766869) (lf 3277083)) (node (lf 102814874558611) (lf 117111747322053) (lf 9445746397716005126304) (lf 3391835)) (node (lf 11208532131) (lf 15906480325) (lf 15906726117) (lf 1245208)) (node (lf 167129056133164) (lf 1540282755446259734) (lf 1711436585126035516) (lf 126457259802696))) (node (node (lf 117108525703317) (lf 139100905971885) (lf 53332690001999) (lf 3424565)) (node (lf 6241624093) (lf 127007486189767) (lf 15839568068) (lf 3309923)) (node (lf 6912598055) (lf 16040730831) (lf 13503516619794991923246) (lf 117659824472116)) (node (lf 11363464594523139899412) (lf 136903762043081) (lf 17249067233) (lf 125358687682646)))) (node (node (node (node (lf 145140366901257) (lf 128658162139236) (lf 145140366901257) (lf 145140366901257)) (lf 104465954168982) (lf 12765570287955624935450) (lf 3178761)) (node (lf 118209782145171) (lf 1144019321196298398) (lf 140202833862815) (lf 3227973)) (node (lf 6375858207) (lf 972891882211803272) (lf 843849) (lf 3506547)) (node (lf 7315267629) (lf 5704933443) (lf 140753461969072) (lf 1523770))) (node (node (lf 1204243) (lf 101717040857240) (lf 53332555767837) (lf 3227925)) (node (lf 7969822190145161576596) (lf 55531042021443) (lf 1585320401457250336) (lf 3375445)) (node (lf 88521357631641) (lf 6241755211) (lf 13355938164705535279146) (lf 3473789)) (node (lf 7449468967) (lf 119311307415701) (lf 2072763) (lf 1835104))) (node (node (lf 29139004497941) (lf 33539064504349) (lf 123709890928797) (lf 3326241)) (node (lf 837756402579759250) (lf 954875284611965122) (lf 6778806339) (lf 3195229)) (node (lf 1351717) (lf 5436465223) (lf 15906676941) (lf 119856968712216)) (node (lf 3557187619) (lf 122609976533143) (lf 2089087) (lf 139651399532616))) (node (node (lf 954848893111279762) (lf 1135011022027194524) (lf 69825498701855) (lf 3359031)) (node (lf 14832345243) (lf 127008023109831) (lf 129757741613220) (lf 3309929)) (node (lf 127005875298467) (lf 16040714439) (lf 16040911023) (lf 128654940913716)) (node (lf 101716973625493) (lf 136904298930389) (lf 17249018081) (lf 138552827412566)))) (node (node (node (node (lf 147339658756124) (lf 128658296356966) (lf 147339658756124) (lf 147339658756124)) (lf 3825655861) (lf 999920078253801626) (lf 3244301)) (node (lf 963870386419859607) (lf 6644342851) (lf 140202699579551) (lf 3227975)) (node (lf 14966595743) (lf 58829979639883) (lf 991305) (lf 3408249)) (node (lf 11879686315) (lf 5839151123) (lf 203416228479026) (lf 119859250413626))) (node (node (lf 5570207763) (lf 136351858458776) (lf 68725718556701) (lf 3227927)) (node (lf 50031738724379) (lf 11953940561512800755778) (lf 141302345490641) (lf 3490133)) (node (lf 88521290514584) (lf 7315497029) (lf 1941613) (lf 3383707)) (node (lf 16040468655) (lf 118761551593620) (lf 1925339) (lf 2031736))) (node (node (lf 10182836931263069331474) (lf 68723570810925) (lf 139103053717661) (lf 3162411)) (node (lf 2214830107) (lf 47833655337027) (lf 7181459523) (lf 3318163)) (node (lf 99517413499043) (lf 6375989323) (lf 139104127590605) (lf 128653061865496)) (node (lf 3691405331) (lf 122060220711062) (lf 210015244501054) (lf 125358553464916))) (node (node (lf 47832447000599) (lf 69823216705591) (lf 69825364451407) (lf 3522871)) (node (lf 14832345237) (lf 1035945575865442498) (lf 13208364209366475784230) (lf 3457387)) (node (lf 126456052433063) (lf 53331750412361) (lf 140203773452495) (lf 102266795671606)) (node (lf 101167217803412) (lf 136903762026649) (lf 3195139) (lf 126458467762266))))) (node (node (node (node (node (lf 548883) (lf 125359358771296) (lf 548883) (lf 548883)) (lf 11437233557518980268054) (lf 9150593986187843240136) (lf 3350935)) (node (lf 100615582834835) (lf 11732412989545260630046) (lf 123710025195727) (lf 3522875)) (node (lf 2214846487) (lf 119310502125765) (lf 15503769766) (lf 3285391)) (node (lf 58827831861283) (lf 15101206735) (lf 17248936145) (lf 119858981978166))) (node (node (node (lf 385055) (lf 138554169589866) (lf 385055) (lf 385055)) (lf 8120639541) (lf 53332555816989) (lf 3211535)) (node (lf 10330428900450345598996) (lf 13356277955) (lf 9371954918370892693662) (lf 3195211)) (node (lf 14966579351) (lf 981897982156300482) (lf 59930565173323) (lf 3539321)) (node (lf 15906250925) (lf 1531274456545771588) (lf 17181909176) (lf 136351925076026))) (node (node (lf 10403094675) (lf 11584834534455804051498) (lf 139103322218715) (lf 3162395)) (node (lf 87421711769747) (lf 125907571876035) (lf 9445746397716005191888) (lf 3490135)) (node (lf 2886000675) (lf 14027432133) (lf 68726792429613) (lf 3539327)) (node (lf 16040583343) (lf 1540282755446358086) (lf 208915598770268) (lf 119860189937736))) (node (node (lf 117108525670547) (lf 139100906021045) (lf 53332690034775) (lf 3309873)) (node (lf 4093911069) (lf 118210990497987) (lf 7315693637) (lf 3514795)) (node (lf 125355869642914) (lf 100949364644900102929465414) (lf 69826438324271) (lf 1474612)) (node (lf 11363464596172608782372) (lf 123709622509769) (lf 1153061708313116862) (lf 139652204838996)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 101717107859607) (lf 51133398278171) (lf 3514795)) (node (lf 118209782161559) (lf 140200551833759) (lf 140202833862871) (lf 3547567)) (node (lf 4228112411) (lf 936859236700815496) (lf 843877) (lf 3359091)) (node (lf 837765199746654370) (lf 1008921229322191048) (lf 140753462198448) (lf 136351656640566))) (node (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 136901614297269) (lf 68725718605901) (lf 3326223)) (node (lf 119307280507029) (lf 1613893) (lf 53332555735073) (lf 3457359)) (node (lf 53328528777241) (lf 1053962173398212802) (lf 61030076801067) (lf 3391869)) (node (lf 7449485359) (lf 1531274456545656852) (lf 2089213) (lf 1736788))) (node (node (lf 29138736029715) (lf 855787295844155546) (lf 121510733455517) (lf 3178785)) (node (lf 120407060603027) (lf 125907840344261) (lf 9445746396616225063072) (lf 3440987)) (node (lf 11476967587) (lf 15906611405) (lf 15906726093) (lf 109961363914776)) (node (lf 11879694508) (lf 122610110881991) (lf 1711436585126035516) (lf 128656283091016))) (node (node (lf 117110136316053) (lf 139100905971869) (lf 69825498701911) (lf 3473717)) (node (lf 10805813403) (lf 127008023060679) (lf 15839568036) (lf 3342691)) (node (lf 6912663591) (lf 13893198023) (lf 16040943847) (lf 123157382692916)) (node (lf 11363464596172608667668) (lf 119311441666201) (lf 17249050873) (lf 126458199326806)))) (node (node (node (node (lf 1245321) (lf 136354743648356) (lf 1245321) (lf 1245321)) (lf 101167352037526) (lf 12765561280206010400794) (lf 3227913)) (node (lf 118209782210711) (lf 1144019321196232862) (lf 122610245099727) (lf 3293509)) (node (lf 10805829787) (lf 1663051) (lf 8121000009) (lf 3539315)) (node (lf 7315234853) (lf 5704933395) (lf 140753327751344) (lf 109963645616186))) (node (node (lf 1543675923) (lf 136351858475188) (lf 68725987057741) (lf 3277077)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 1585320401323032608) (lf 3391829)) (node (lf 123705863954589) (lf 7315497035) (lf 13355929156955920744490) (lf 3506557)) (node (lf 7449600047) (lf 121510330671253) (lf 2089195) (lf 1867876))) (node (node (lf 46731190542357) (lf 68723570860085) (lf 139103322218701) (lf 3359011)) (node (lf 981871590655615122) (lf 1026932878649893058) (lf 6778806307) (lf 3277149)) (node (lf 3557072931) (lf 6376005711) (lf 15906676909) (lf 123155503644696)) (node (lf 3557187603) (lf 122060287959238) (lf 69826438225983) (lf 117661971955796))) (node (node (lf 1237015) (lf 1564735) (lf 52232909938767) (lf 3408183)) (node (lf 10805813397) (lf 963883583378350274) (lf 1892455) (lf 3359083)) (node (lf 127005875364007) (lf 16040845519) (lf 17114718415) (lf 136351522422836)) (node (lf 103915996881045) (lf 123709622493337) (lf 1157564759124410592) (lf 139652339056726)))) (node (node (node (node (lf 1417373) (lf 136354877866086) (lf 1417373) (lf 1417373)) (lf 31339772813337) (lf 1810525) (lf 3260685)) (node (lf 963870386419851410) (lf 5033746499) (lf 9371954918371161194702) (lf 3342663)) (node (lf 10671579287) (lf 58829979607107) (lf 1621361843396968520) (lf 3424633)) (node (lf 11611234469) (lf 6107586627) (lf 2039929) (lf 123157785346106))) (node (node (lf 1812127763) (lf 1531963) (lf 105180088500219139439820828) (lf 3277079)) (node (lf 50031738740763) (lf 11953940565910847266882) (lf 123709890961617) (lf 3539285)) (node (lf 123156108132508) (lf 7315628109) (lf 68726792478821) (lf 3408255)) (node (lf 11745452199) (lf 120960574849172) (lf 1925307) (lf 2064508))) (node (node (lf 10182981046451145187346) (lf 68723570810909) (lf 9298167940976811344076) (lf 3195179)) (node (lf 1946378261) (lf 47834058006599) (lf 7181459491) (lf 3375457)) (node (lf 125905692565667) (lf 7449731147) (lf 139104127590573) (lf 136349643374616)) (node (lf 3959840803) (lf 123709622509781) (lf 1720444884026638398) (lf 126458065109076))) (node (node (lf 47832446984211) (lf 69823216705583) (lf 69825364451359) (lf 3359035)) (node (lf 14832607389) (lf 1646665) (lf 131407143297191) (lf 3195245)) (node (lf 303113) (lf 53331750395977) (lf 140203773452463) (lf 1490998)) (node (lf 103366241058964) (lf 136904298930377) (lf 3219847) (lf 128657491050586))))) (node (node (node (node (node (lf 141841429446674) (lf 126458870415456) (lf 141841429446674) (lf 141841429446674)) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 3416479)) (node (lf 118207768879251) (lf 105015911309487) (lf 140202833862875) (lf 3277117)) (node (lf 4228128799) (lf 119311039013063) (lf 130857387475110) (lf 3309935)) (node (lf 10994736874783114616866) (lf 14027432137) (lf 17248919761) (lf 123157516910646))) (node (node (node (lf 647199) (lf 139653681234026) (lf 647199) (lf 647199)) (lf 66524279119897) (lf 51133398294605) (lf 3244303)) (node (lf 10330428896601853558792) (lf 13624713411) (lf 9371950412022486253726) (lf 3260747)) (node (lf 14966841503) (lf 1053955576194228418) (lf 59930565173291) (lf 3187075)) (node (lf 12684992677) (lf 1531274456545771540) (lf 140754200232120) (lf 138550948364346))) (node (node (lf 10403111059) (lf 11584834534455804051482) (lf 123709890977949) (lf 3195163)) (node (lf 102815008792731) (lf 125907840311491) (lf 8302034753247350751392) (lf 3539287)) (node (lf 6644129827) (lf 15906513101) (lf 13429788191944845590572) (lf 100065759117336)) (node (lf 8781505959783715651750) (lf 1540282755446358038) (lf 208915598770236) (lf 123158724870216))) (node (node (lf 117110136283283) (lf 139100906021037) (lf 53332690034767) (lf 3375413)) (node (lf 4093878293) (lf 127007083520195) (lf 13134568224772871192612) (lf 3195235)) (node (lf 1368103) (lf 14027448519) (lf 69826438291535) (lf 109963242962996)) (node (lf 11363464596172608782356) (lf 136904298930391) (lf 17249067257) (lf 119861129461846)))) (node (node (node (node (lf 13020446866) (lf 139653010145376) (lf 13020446866) (lf 13020446866)) (lf 105015642742935) (lf 12765570287955625001034) (lf 3547567)) (node (lf 100615985488019) (lf 860289795624386718) (lf 123710025162911) (lf 3178821)) (node (lf 6375596059) (lf 972888033719779464) (lf 8121016393) (lf 3391859)) (node (lf 1053937981860438178) (lf 5839167571) (lf 130857723101360) (lf 138550679928886))) (node (node (lf 1695919) (lf 136901614297241) (lf 53332555767885) (lf 3178773)) (node (lf 6789122479188201341064) (lf 46734143692867) (lf 1585320401457348688) (lf 3211601)) (node (lf 1297054836638056472) (lf 5436448843) (lf 13355938164705535475786) (lf 3416479)) (node (lf 4228243499) (lf 121510599237829) (lf 2072811) (lf 1753174))) (node (node (lf 46730922074131) (lf 1548349) (lf 123709890928845) (lf 3211553)) (node (lf 102815008776339) (lf 125908377215173) (lf 6913040483) (lf 3490139)) (node (lf 11476983971) (lf 1695823) (lf 15906726061) (lf 116558433779736)) (node (lf 3691421747) (lf 122610110881943) (lf 16980484285) (lf 136352864600136))) (node (node (lf 117110136348821) (lf 851282596235411612) (lf 53332690001951) (lf 3506485)) (node (lf 10537361557) (lf 127007486173379) (lf 15369535652) (lf 3424613)) (node (lf 100617059360931) (lf 16040714443) (lf 17114718439) (lf 125356405981236)) (node (lf 103916265447589) (lf 136903762043033) (lf 141304224751841) (lf 128657222615126)))) (node (node (node (node (lf 1638537) (lf 138553766936676) (lf 1638537) (lf 1638537)) (lf 104465886920854) (lf 12765570287405265141786) (lf 3178765)) (node (lf 819742003801809042) (lf 1144019320927797406) (lf 122610245099679) (lf 3342661)) (node (lf 10805829783) (lf 58829040083011) (lf 991333) (lf 3252619)) (node (lf 7315365933) (lf 6107619411) (lf 811091) (lf 116560715481146))) (node (node (lf 1812111379) (lf 1116994424628740248) (lf 68725987057693) (lf 3162391)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 141302345490653) (lf 3424597)) (node (lf 123705863954585) (lf 5436448837) (lf 13355938164155175485482) (lf 3539325)) (node (lf 11879702699) (lf 120960776315076) (lf 2089179) (lf 1884262))) (node (node (lf 46732801155093) (lf 68723570860077) (lf 139103322218653) (lf 3457315)) (node (lf 981886983818403986) (lf 1630279) (lf 7181492323) (lf 3293533)) (node (lf 3557138469) (lf 7449747535) (lf 16980484301) (lf 125354526933016)) (node (lf 3959873587) (lf 122060287959190) (lf 210015244632158) (lf 119860995244116))) (node (node (lf 47830433718291) (lf 34638576148527) (lf 69825364451415) (lf 3424567)) (node (lf 12684894365) (lf 1035941177416278210) (lf 7449927779) (lf 3391851)) (node (lf 100067236438178) (lf 8781650092566125297862) (lf 17114718383) (lf 138550545711156)) (node (lf 103366442524836) (lf 136903762026697) (lf 3162371) (lf 123159932829786)))) (node (node (node (node (lf 1679517) (lf 138553901154406) (lf 1679517) (lf 1679517)) (lf 3825655833) (lf 53332555817045) (lf 3293453)) (node (lf 1253401) (lf 5570617411) (lf 8265145767599913156766) (lf 3424585)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 1925227) (lf 3449251)) (node (lf 12684992683) (lf 6107586579) (lf 25233924152) (lf 125356808634426))) (node (node (lf 5570224147) (lf 34638710399019) (lf 105181121531399715726983196) (lf 3408153)) (node (lf 50031738707987) (lf 11953940565911115702338) (lf 141302345474257) (lf 3359063)) (node (lf 123156108132504) (lf 100344827939109294114947140) (lf 68726792478797) (lf 3441023)) (node (lf 16040452267) (lf 990910679573102740) (lf 1794235) (lf 2080894))) (node (node (lf 99516071190675) (lf 11658617006051033448476) (lf 9298167940976811344028) (lf 3309867)) (node (lf 4093878299) (lf 56630687899719) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 125906229436579) (lf 6375989319) (lf 1957999) (lf 139648178307096)) (node (lf 1482805) (lf 119311441764553) (lf 17249067247) (lf 128657088397396))) (node (node (lf 10256632915856673923090) (lf 69823216705567) (lf 69825364418639) (lf 3391803)) (node (lf 8117414157133615939732) (lf 44535120453701) (lf 15973802182) (lf 3244397)) (node (lf 10920724719606016802824) (lf 1513254010252525640) (lf 9372022478413690945710) (lf 109963377180726)) (node (lf 1499191) (lf 123709622395033) (lf 3227907) (lf 136354072559706))))) (node (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 105015777091751) (lf 9150593986187843141784) (lf 3449251)) (node (lf 100615985504407) (lf 105015911309471) (lf 123710025195679) (lf 3277119)) (node (lf 6375612447) (lf 119311039013061) (lf 8121016421) (lf 3342703)) (node (lf 102815948431523) (lf 15101206733) (lf 17248919729) (lf 126456051843126))) (node (node (node (lf 148439304618014) (lf 138555109113976) (lf 148439304618014) (lf 148439304618014)) (lf 8120639513) (lf 68725718605909) (lf 3260687)) (node (lf 10330428900450345598984) (lf 13624729795) (lf 1843297) (lf 3342667)) (node (lf 8191210140627843104918) (lf 1053962173398221003) (lf 59930564976683) (lf 3219847)) (node (lf 15906218149) (lf 1531270608053633044) (lf 16711876792) (lf 139650460008506))) (node (node (lf 84672462880915) (lf 11584825526706189451290) (lf 121510733455565) (lf 3244315)) (node (lf 120407194837147) (lf 125908377182403) (lf 9445746397716005191840) (lf 3359067)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 13429720636300764741676) (lf 102264782405656)) (node (lf 3288719405) (lf 1540278906820018198) (lf 208915598639164) (lf 125357748158536))) (node (node (lf 99516339658901) (lf 139100906021021) (lf 69825498701915) (lf 3391797)) (node (lf 6241361941) (lf 118211393167559) (lf 130307497435301) (lf 3228003)) (node (lf 6912532515) (lf 14966989007) (lf 69826438291503) (lf 116560312827956)) (node (lf 11363446580124630417428) (lf 123709622509721) (lf 141304358969569) (lf 123159664394326)))) (node (node (node (node (lf 4899151881) (lf 126459138850916) (lf 4899151881) (lf 4899151881)) (lf 104465954168998) (lf 12765570287955625000986) (lf 3383707)) (node (lf 118208171532435) (lf 1144019321196298414) (lf 140202833862863) (lf 3195205)) (node (lf 4228112407) (lf 972891882211819656) (lf 991335) (lf 3424627)) (node (lf 7315234859) (lf 6107603027) (lf 1153052362329948336) (lf 139650191573046))) (node (node (lf 13825851550) (lf 136901614280857) (lf 68725987057749) (lf 3195157)) (node (lf 7969714099905612644488) (lf 46734412128323) (lf 1585320401457348640) (lf 3342673)) (node (lf 1297089471455674396) (lf 5167996997) (lf 13355938164705535475754) (lf 3441021)) (node (lf 7449468971) (lf 121510599237781) (lf 2072795) (lf 1785946))) (node (node (lf 46732801122323) (lf 33539064504365) (lf 139103322218709) (lf 3277089)) (node (lf 120407194820755) (lf 125908377247941) (lf 7181475939) (lf 3178845)) (node (lf 93469629776035) (lf 5436465227) (lf 16980484325) (lf 117657945423896)) (node (lf 3959857203) (lf 119311441649815) (lf 1153060608667254972) (lf 138551887888456))) (node (node (lf 810733705035423890) (lf 1135011022429847708) (lf 69825498701903) (lf 3522869)) (node (lf 12684861595) (lf 127008023044291) (lf 129757741613220) (lf 3424615)) (node (lf 127005338427555) (lf 14966972615) (lf 16040911055) (lf 126455917625396)) (node (lf 103916265447573) (lf 123709622493385) (lf 17249050849) (lf 136353804124246)))) (node (node (node (node (lf 368669) (lf 139653278580836) (lf 368669) (lf 368669)) (lf 1515577) (lf 14967087323) (lf 3195149)) (node (lf 963857191877664914) (lf 5570601027) (lf 140202699579599) (lf 3162439)) (node (lf 12819112095) (lf 58829979623499) (lf 827465) (lf 3375481)) (node (lf 90673421238059478307651620) (lf 5839151171) (lf 679987) (lf 117660227125306))) (node (node (lf 3422724115) (lf 136351858475160) (lf 68725718556749) (lf 3211543)) (node (lf 1269787) (lf 55531042086981) (lf 123710025179345) (lf 3473749)) (node (lf 123705863938201) (lf 7315529805) (lf 1071986469458493610) (lf 3359103)) (node (lf 11879702695) (lf 120960776315028) (lf 2089147) (lf 1917034))) (node (node (lf 46732801187861) (lf 68723570860061) (lf 139103053717709) (lf 3457321)) (node (lf 1286173) (lf 43435608825923) (lf 6913024035) (lf 3342685)) (node (lf 6778429477) (lf 5302214727) (lf 16980484269) (lf 126454038577176)) (node (lf 3691405347) (lf 118761685827734) (lf 210015244632126) (lf 123159530176596))) (node (node (lf 47830836387863) (lf 34638576148511) (lf 52232909938719) (lf 3506487)) (node (lf 12684861589) (lf 1035945575462789314) (lf 61029808365639) (lf 3441003)) (node (lf 126455515504802) (lf 1712209) (lf 131407411994799) (lf 139650057355316)) (node (lf 103366442524820) (lf 119311307448473) (lf 3187075) (lf 125358956118106)))) (node (node (node (node (lf 1679533) (lf 139653412798566) (lf 1679533) (lf 1679533)) (lf 8120639543) (lf 53332555817037) (lf 3326221)) (node (lf 18143619768341) (lf 6644359235) (lf 9371954918371161194654) (lf 3457353)) (node (lf 14966579355) (lf 12175328513094859710530) (lf 61030211084387) (lf 3473785)) (node (lf 11879686309) (lf 1744981) (lf 141303956054201) (lf 126456320278586))) (node (node (lf 5570256915) (lf 34638710399003) (lf 123709890978005) (lf 3424537)) (node (lf 10404224882845128286226) (lf 112713432342723) (lf 141302345474209) (lf 3408215)) (node (lf 123156108116120) (lf 14027432139) (lf 68726792478765) (lf 3473791)) (node (lf 12819226791) (lf 1761367) (lf 1144052859522465978) (lf 116561655005256))) (node (node (lf 117108257235091) (lf 103916399665325) (lf 9298167940976811278492) (lf 3522861)) (node (lf 6241361947) (lf 12027736546106405347394) (lf 1876069) (lf 3440993)) (node (lf 125906229502117) (lf 7449731143) (lf 69826438324327) (lf 100067638165556)) (node (lf 33538661834773) (lf 136903762043093) (lf 17114718431) (lf 136353669906516))) (node (node (lf 10256777044239291965458) (lf 69823216672815) (lf 69825364418591) (lf 3440955)) (node (lf 1302559) (lf 12101424440460528091144) (lf 15973802150) (lf 3309933)) (node (lf 58827831877675) (lf 1513262256791076936) (lf 17248936173) (lf 116560447045686)) (node (lf 11437260579666835947558) (lf 136904298930329) (lf 3260675) (lf 138553095848026))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf6354833c832f197c0cb41478caa051a30fc653028d009e31480268c37189c01340198c3e006230cc6190031180630d8018800b180400245ff8bfe00122fec5fd000926a62ce880889f3135427c49638682258a431c01f04e11c36396870d10c50da62c583690b25269e10d88468df31c2437c472b8e5616724d0c7370ba91bd643a89248cd31c7433446238e5a1bd230bc9a30ac2009c31187270c2e268429f853d00311cae3958718934b0e543e9454d8096028a2a5c54b0a9a0082310c621004d268e21a825b0b8d26862e285c304b60964219801885030a044cfc4710bb10146028825b03c9267607381e48c3b006436c861c933711d44ccc3950785265e21087d4932b224435f45f98bf20012349c6d90d251a4638a86908d1f1c9c347499386ee0b5418749918aba263e16a84fc931b10842e1498b800e011412585bb03191cae396872b0b89262620085a6930f119c4c2c55f0ba9260e1ca87d493030b2c27448c38aa6230a34bc7250d2d25fe0ea8279048925f641c877a92f705c410a42918242049442a428f852200a414748df8e5e1b7c21a88df0b8d25e6140847f0bb125de179836506e216324bac24b0b7606f40c6445588b2115c010445388a611540104973803a007c1364971824a0a4a4b7c1f903ea03dc0384345868a0e2a4b6c70d0b3125ae3d787ab12d321143d447938f2a1e4c3cc8845871e21124b3c1a104d925960e781cd0ef124c61ef83b6922f245c49886bc8c431c943104963854a0c924b0c59912620f0a4afc1cf03c525762f285a092b714ec2e146b58e3a1ad2376c71d0dd918fe38e863e8d3b1c7434e495987ba20da46fc0e3095d19e634586788d83170c397871d0d820f0a43ec8df07451ae635c887d03c9255e15583a28c4b1894013495580f20b741e34953872a118c35e4951804e189c381864f02591b8637186e0929f0b1c2744947928e12ba4a6c53909d5252e12985c68c0b181439585c292931c6c2e14947919a1b6a4a2c5c3128723542ea4417882e12824a0c23300d608da432c865004d24fe17583e9061d24f61f485a6927701540f3493983fe24de39e86758e3a19d2377c71d0ddd24d63a0860b074524ce36186e30ced24c635f872d0e1924be1c682dd056a0f0c42083a2925b233438b46bd80f20f12307c6b100f2183c35e83c492570e341d14929871a0e92094c1290961249e0b88502924b11ac2ea492382a207e2490c06b03f5247e21785c2923b17bc2e7491b87220e4c41e49198bd6168a48bc1d50b3124562ae84fc8bf31c9c2fc483f907e009a489c079078d244629a852f06660c72487c05103c9185630a8018921b08942ce490b871a17de02a83a48beb17dc2fa490985ba0f0a483c7210c160e9238dc72f0c0f181c38d859c920b01540f24705804e15a431486d90e0905fe0bf8183081e103405c80bd06360c5c41e46a18e4a1a82481c149041607e2480c345068613a247fc57102de13fa472c2f111c923f617788fb09fa0f642b8856f012600ba47dc00b05de23e627e85030ae205d247bc8f70f8a0f943e048f787d20fec3f348f58ae21642479c7d10a2e205a054c221001e02a2478c50b0a2e1f22477c5ab0b5e20a423387fc91db0ba427e48eb8ada13f2474c2eb07ad239e2c981b90b111a7e384869e91cb15bc27e48e38a7213a2470c279116d237e43d871891bb059427f48db859a0ee246cc22f0b49235e2e188d58e6e1ca2469c3ed0b41234638e86c0919f08bc2d148cd8e721af2343c22f07da169a141c0270506189c3818686915b1524275462b8c6a1c94325435386a622b2301c0270c0618aa465c25304891ace359872d0db9232615182f4918f15942ea48c58456169a461c551004123060b28214917f153c45ec2cd09d122ae2aa88aa906320c433448bb90621ad245cc2170b4522de23585d8916b0bac27e48b3837e00ba458c46f115f12c4456c3550ba9199e39686669157155c01046418dc6190227cc55f09f122a616483b4914f181c38d46438e4a190a452c5d906c2175a451c3e507a9228601380c10c4619163938644913f0fd42d3489d87860d7c2ea489b8456168a44cc2cf0041195e11582108c13182432b48978b32199439c870a912b156c010489385de0f62448c72d0e55223e302872b0b8d22361ef85a091170f7c2d3488987d21682439c4670bb119c61ed848b07a919be43986708c1b183433748878cce1814442c7190b39182e30586b891070e9c440c1e710ff1ae443ec6e30cd921ee39686b290f3153c27547378e721cda43bc4210b8d21d639b88738c1e21c638b859c90df090c33dc60f0cf521b6175886090d70b34188486987ea16822edc3c30bb6219e360871d0e79219631286998e2a1a62431c4d50b3121861ee83d69097212c333485f8456084a42ec3e510b717c42d0485985d6140a42bc1cf04a6078a42ac3df07a9214e27684eb0692154c010485189da13ac1a482d0909b0dc4426484f899e14ec29646f38e521ce4379484d838600ba425c72d0e3120d641a8004909301241d2484780f20802422c2b50745210e0b581fe90831af430786b0907f188c2fdc0190bf6185a2fac5f5000920f600280190bea1c9430a483b8e7219c241cc2790bad20de17583d2906b009c2fc87270c4520ce31180269063181c397482f81160f5a416c21f0ef5) (ReplayFast.packedGroup 6 0x16242748377055612b435983a2856f107415b49dd8f7a1eb43b187af0f62073c2d6896d072a277436187b693bb0e544b689dd0b4210044f086bf10f6277a4f0c7b5072a0f0c16a84fd0aba175439e86b513bf1d241d687aa93bb08ec4ee86ab0e8216842d18405045a1c3a4eec39507860b543da84fd0a0616842d181c1080a08b44edc1750016052442843ad80aa10741d2414780fa051c3dd87bd0ec61ec44b687ad075a1eba4e9c0c100b618c4323479384f20802361c4d50abe1b2439d85d4875b1e4c36185a10b460fe41fa854f10f213a416383ad0b9e069411881610292249c27f896186e20bca361c6c30eeb13543da46c3872a073c1cf89610d92195435486bf0dba1cec33286c3078a1764211815110f1051e1cf807d09be25b40a387ff10161dd441387f110560e540e782230b3a1c6438b86670d8e1b2439b8350828f051c34bc7730a9e13a416685190ec9051e3de896d028e1fbc11188750baa15742d687ed0abe1a5c3f5414792da051c4eb89d293b3153c27449d78e7a229c4e687b893ab0b1c15449d393aa1b1c333859509be17542ae89d30446275c2d6859d0ff61c5c26a88cd0ff2263c1e149d78bb209ec13e85d50b2a0e7c1a885ad100e136426d85290ac2105431280bd0bf90d4611185d904f609f42ea85950b3a1c5c39088cd0dc20f0c1e2829f09ee0d7c211862502a60d443144147839e27543648395072e0e643fe82230b3a1c7c38b87370bb2175413e827b0aba16b43fd855f0ac21fe431285fd09fe054c0c18165028d275638c873b139a274e2ea855d1396157c40d86978a9e13a42c484fd059a0b3c1b2838a80fb01f43d943518bfa14a41a8407d84761a5c03e49d184fa273e13d883e939b088c2ce49cb8b5a208234bc96d0f5a1a5c3d749c98b4a08b43a446978d2e1ec24e3c3f9045a169234bc6970ec5271603982108f3302f441e46978d2e073c1ca87990d921cec2ec87bc938716b43ac469782ae073c1ca839f0f32195435486c912c21b6c33286ab0d861cec1e287bd0847043c13d85d506be186c31086330c9e108c20784af01721a5a211c1cf0846107c30a824f03d2257c01989bf8442016a3ccc7bb099e1e4e2d687b68d2f08fc096822112bd0d4601d8414863f09ec2ea835f10ca0b7a17ec223039e0e3420e859d0e321c5c390887b0d92233437083c3056f12b414f8351074a0e8c02782fd066a1a5a081c1cf0d9101f608185ab0fc21e943ff880b0eea1fc440a846300f9040e4b6831f0f361e543d3879d0ec21e643cb841d071e040c43d86c70f260e8c494840f081a0bec1588057009e0adc35588cd0e821b6c2ec85d5095e04141ad81b3135f26bc05f42b787860f144df81090d9202fc0e885fd0c8d040e3ca879b0f320e3c20e86bf0dba1cec1e183c5095a12bc2ec85d506a2040c0d986030c361abc32489c3081e1b2c35a879307460bec15b837c9387040c01d80d9017d270611685a2863f0c7c3b149bf899a134c1ab431f863e1eaa4dbc5ad0fb90c7e18f87b28d2f0ae434686970bea135c16f46a584f626c218fc31f0f5d1a6e384862b8d921cea18fc96d0f5a1ec403ec38f039e107418f86bf0dba0f0c1e284ad095e0d4408186a50432088403e840f0d961ad434d865e80fb040c05c80bd025a18ac03e46a586a2055c1c786a509a2134c34d86b10d761a2c306840f081a257c05c80bd065a26da34dc4d309a213341d18929056a013c34d46a582ae0e3c0e7865f0d521664365860b0c1a103c206892912be02e41968055049e0d3e09686010c9d0c7e20e838f039e21ec36386c9074624a4207840d099a134426984cf056a0adc02b8055009e02ec1ab83c3119a1b6c25684af069e04b418f86a50c9d0d5e1ab869b85be001434d49bd8b5a1fea4ddc1cf10f6199c36481e712be13442698057009e093c2fa8615085a0adc1d149b98ea626c43a849b7849e20f24dac5f5017626ce325812c93630e3c20e84ad095e0d4c30d864f025a0364070840f074a1ad436549af8c8a20ca458c4af116210b441f49ad84461d8a10fc21f04461d7a4b6c96d13561fd423a87e69357119c23587e492db20343f98463100123be47788088e7307540ff472d901210843fe472780f20f22392c21f044e1d1238ec80d0842200238ac16f0a091c4e3c587a30e1220a2387c70f0f211c4613c877a8e1f1c243bd470b904a14ec40b470984f2176224fc0290945126e24f802b09351c0e09180968df7200c21087f68dd71d4403c87828dd30ee407c83b48dcf024410846e3800e1b8a344c14b0d111b960ab88568dc7019436cc1f903ee06940b146898336058200cc6890031001634480048ca31a2432840278db2009a36ac6d90da9186e381861a8c031c0c30045ff8e0617fa352c7030d4918a638a86288bfb1c542fe46398e2a18e2318c7150c61184e38a861289bb1c9c26e46d18e4e1bea366c7270da11a8e39386a28cb71c9c32d462f8e4e18ba32cc7250cb118d639286348cbf1c7432f46c98e5a25b2363c72d0d9119f6396867c8cab1ce432a461f8e72187a345c7390d8d065e34581968d071a2c34146c38dc61b32355c6e30d850d8e3848362867b1c2419e41478e12051a2ccc7130b311aa638885988cbf1c3c2cc46558e16166226ec6e509b9194e37584dc8c531b9c26e46278dd213721b1c6ab06c5)) (q (ReplayFast.packedGroup 6 0x6c6178802e835726a409688b08023073c2ce87190cce079c02a804f05fa1adc39086e10e2e1cdc38f86090cfa175c2ec847108de06ac2b386211066184432586610c2a191431c812d018212cc124837b028600440e4817c835706ac0d781b102fa092406085190c8e184c00845ff8d920e9c14c86268acf167438c887b137107862ce87170e6e176423784710bae1c6433386b70cfa21ec0a981cf0bfe19f443d815502a6055c0e7842d0c72246c30e88330d92158c2b381af0c4e0a6412181e1074d17fe4d885ff07220e8c14c86c88bff17fc2fe86490c4a03040d782489377167438c86670d6e1c5c39b887b0baa175c238846f04f626e631086251066185431c82af136217f24dac59d0e32199c17e86b70e421b8443d81cf0bae25f413d86210c4a20cc32586150c720abc4d885fd02a6079c02a8749025a022c25983d506f60fac3d449b18726013c0f542af87220abc1d149a98c961934310863912ff0d4c256490780aa228615a83aa91031eb43a483ed13911f0e20085a08d770e341e246b7839e094402b81e4865f0cbc3f8469983ca036c122465b89da13a40a489dc8c7b191432d8185048e00d406043358aba157c429881d00c613fc2768171058e0032197c50f0a3220744ac87ce80fb01f42d787ba85c306bc45042b7806a274a03ec07d0ec507ae483859c82ff11ec23c89ed09b617e40bf883281770e3c2ce87190e2e21ec36387370746103c20685d90baa02ec197835b139d05fe13d85630bad05a62b584fc80fb1ec43de82b700fa05fc11181eb08ce11c423787d50ffe14543fb859d0e321c7c38b872110f6199c31186090e6e1b844dc88330c4a1884325866105c214d431c85f707460e9402b85fb066a05a231cc431085a17ea29ac22305fb073c17e42e18c261f5411181cf0b2a0e441c985fd02a6079c4af805700aa0e84127812d0bf612cc1bb837b065a00440e4817d0b5a26a40a187fb0aba14d20f5c2230f56167438b87210e6e1b842ea81eb0a2a1fdc3ff855d0b5a1fec2af89e10ff107ae2ec827b04fa0c644d841c78a2a1f620bfc7bb039e0efc0bf888108ce11c423787d50ffa18f44dc88330c4a188434786390d32234c3a8822100aa25fc0f581c70bee055435886b70d76195434f860d03ca094430a85a107d21f0c00782b306f60bfc288829f05c107ae02a8221039e12a4218842d0c2a093c0aa81eb0cca19b432a860b0c820e9c0548299057125fe2388467039e0e441c989b50bf2054c32281cf077e088402a81e70b42199433683e90cf6182c32087c3075602a400782b3025602942fd80c100fe093c4bf49b984f6175c2b189bc936b12a41d08431085a246c4e189f69237054c0aa891a8c7b119c0e78157136a18f40e389f68c7b26d423384a913ee055c1108055137618f44dc49b588ce073c4e589f702ae088402a81e70cda182c1d582b51369272e25483a1139627de46987509397055c4e1c22103ce19b432089b9815226d644487c291031ebc3dc85d50bb209ec13e81cf0f560e3c20e83190b420fb44dc85ad0dbe1b743ac865f0d8e14a42064319883a0e3c0e7822100aa17dc35886bb0d161834207823f03c9071e110819780aa22042fb417f8e761b1c39e81cf136a1f7c3fe838f083a119c32f840f081a02e405e80bb13960a8439d86c70e8605fc26d83170632148c2fc85f50c2a20cc1278155038e065a4dac73d136a119c3ea86690c7e1ad40e785a10b460fb41f482170ea21f0c02a81e703ca02a40a9815504a212a42fb83ab13f20acc30a49b5936a1f544e187f70e821b8439e86690d6a073c2d083ed07d21d443e1822100aa079c0f2815102a6055412889f70c2a27e41d382ab09d927e61c883930be927de21689e6938716841f485170f8526d639e86b5136a26dc1c7841d0bee16841f689c2936b1cf435a873b039e27b43a086e10d8e1eac1c7841d0cbe103c2fb84af09b602e405e89b493e316b440849e584fa176215bc2b700fa27c444688130a16145c3e689e5103527c634b85150a1e279440746978a2a14643e342b780fa0adc34b846113e220244fb895913d127de40485190f8927d61f089f381160f524f8c69708c20adc03e89f108ce1ff44f989590a1e1fe24f9c5190f8527c634b8461056e01f441489ef12b227aa4f7c5190fa127b626c839b0d9105a609684b282cf05a40b388348d2f1a5c3de49eb8a1e207a4f4c50f10091a5e15b807d0d2e209c4f4850f103927a628c89e50f9d278e28c87ce8d2f1a5c4f1850f13d214443e649e9859a0f741da84550ab613a24f3c37b0959278e4eb89e293cb256443688b506e6048c25049e38baa15743da89e1916a13f417886b31351277e27684e913bb069c0b049a98a9e1622359c90107151a96045821085fb093c0aa81e2856f223403e4147873a0e6c05d883480fb01f40a387bb09be25b44ee82b7105220343f987e310020bf43bb42b793ba25b415b87d30fde1f943b487e7071e1074111859d0e321c5c390887b0d8e1cdc37083a5081e176402a80bb0d490ade3b1896d13ba16b40e789df072a0adc404880704461b0c4d486b31009277e0e787d50ffa1fec1c682230d8616743fc86b38e2e233439b83c31322175215bc1cf09be1acc1ca873d0e821ad446888a70cbe1b841e189cd056e1f7a359c3950baa15743d5841d0a9e) (q (ReplayFast.packedGroup 6 0x86411182210142176439e873b0cd2234433e82450486224420481cf04a6252c4d185c50866063c3dc85a5007605f2050c46b014205f42d240a18f1602843ad410983920422012c0250393073c1298314821310240e7825302121cbc39486690cf61cdc0f282450bb200d423880c10c8e18c4170805a82131024012c1cf04a6252c2e2843303920b5c2ec873d0e761d0431f86690cfa1b840f282450bf6180401a89f90d5a18cc01281090202016c25880a7001e0df201dc6150c02186432186330076016c06081e90212054c1e483c5053a17f218ac9a30e5e1ca4334867b0d3101464d1883100a10b862378471039e094c16b872f0e5219a433d873703ca091412185d700960b8216bc46f08e2073c129894b0b8a10cc0e485fb0c3a20cc37f82d70bae1cf439d86690cfa27e412242d7839e094c2b181af0486151c33f86690dc907260e7886e8323073c12987190e2e2244333867d0e6e252c4d182450bb210cc23889f882f710cc4f340338a5601f401988b900fa14ac4de8032825b01241db40a188c211ac4fa87ee806700cc20480a1025a055612981cf0cd20794025805112be054c37282fd0b3609ec13e81550e621ca439986f90cf61cdc370817b0baa06444fc8615048e196450186208323175413d827d039e094c219897f095a009c419837b0de20b5c31e417b84f609f40e7825308de174c31288330bfa17ec31e83150a7a1364296415584a6073c33481e50096014437282fd12be09ec13c827d1296171421989f90c2a18741cc86210dfe11bc0aa82470d061d0c2ea86170a8d0556334805108661854310846f0cb2180431d81530c7e050c0c2865f0c2e149c1cb829d0baa01fc39f8363095605ec053412d8cd2094c0e781e50b3610240aa87330dc204b421a80e1095e11ac440417d87be0fe43a7412d82aa1ccc37087290e6e19ec33482fd04f609f4096846f12fe0d4c219834f096104b6129866912be054c37281cf03ca0bf430d8027106618cc32786f10bf618f402d812d086600e4259865f06f6135428d415584a619a44af8153039e079417e827b04fa252c4d185c5086627e430a85fb0c0219643268633025a016c01c86210cbe11bc0a182470d021a0c3708743115d050e29281848143102433f86df0e5e1cf4502866b0cca19b4304864109ea252c21982530b8a268c20484a90baa233412985c5129610cc4d1827b04f209f42048617007e0d4c1af84b10a9a02842dc8788814309ec13e827304a6050c0aa8191111a1eb41e48073014223040be4143839e185430e86190c86198c37f81c90a8e055c44687ad07920f0c03a80a1072e03040be85fd0286091a2a6c5b90fb900fe13d827d0c3620cc324803e895309ec13c827d039e11bc23584a90c3620cc324863b0bf6063c12380c10cc2153227ac409140a1994397894b0866094c2e289a30e7a19fc13d827d0c9628244e985d5007f252c21982530b8a268c13d827d039e17ec30b818f0a86091c060803f0002000c32a84f509b9282613d827d08de20cc2fd853f140f16e43db4a058e5e2802019c0330e471cbc4538722940715840c247238b3a1ee216bc55f0a3500ce4a589a3083610cc39186690d3a234445381cf05fa1804319825303ca01242fd86e504f609f42ce87df102620cc23783b707760aac16687cd06f200cc025800f07320b5c17f40338fbe016c3ad803900660f841e287ee8e471024500860d0e461cf412985c5129610cc4d1827b04fa167450185d50c2e27da501c27b04fa11bc41985fb0a7e27da500c73d0cfe252c21989a304f609f40e7825312be0bf44fc81530bf6187412388330cba11bc0c286170ba927f613d827d13f927fe16683b48733257c17e8153107900ee1cc803b078927f62ce87190cce0bf42fd883308de274a4fdc2c7076927e60e782fd03ca180401a8649018127de2dc882093a71cf436f864d13a620ca29ac8870a69192e39e86df0c92190c30d864b08de274e1a9812d096114ae29587bc90130414257452b80fa20244e987b0802f073c39787290cd2197c33d8245048605142958185002e0554060804f03d127760e782530c36188432489dd1296171421b84390c2a21be17e818f10de19924eec1cf0e5e1ca4334867b13ba09124f0c9e10f59274e217894b0e521cdc12981cf0cf6090c122872f0d6a270c2ec846f08e2175c0d786690812073c4e949f380ae07a24e9c61b106619244e949e187da27ca4eec1cf0d6e079402780c093a7030402b89cf83d20e940a988b093870e4c02783a4901301f440489c30f61227623e889c93970d7c1e149c3855e088438889c10e9122064408710901309ec13e8409138620244e4c2230b3a088c0e782530e321c5c44886670cfa252c2e2853512be1adc0f2833b02a6013c1d086150c3217f432a86430cb213640608185048d270e15789bd84461ee2157c42f12961ccc37087290e6e1cbc33486b504f609f40e7825312be1adc17e81e502a6013c157897f88de25fa157c621055e20ca4ddc4cf0ee126e631088330c7226e445881ea9373014c02682af8c2a0abc2fc49a989a613442fc48e988d61aea458c391072617e2330c03b00fd184e27e82ef10a118462ce87190cce0bf435b87210dc21c5c39b815303c226ec13e827b0ba606aa2b3c38d0fe50fae0d883d9092600ba124c3eb11d1) (ReplayFast.packedGroup 6 0x21fc1d343938c9a04ba1bdc3fb0b410d8e2ac8894869b16b42d787fa866b0fbc18cc44f076d0016002865285fb1c644e642e18f6a25643d642d7887e27fa15bc3e3106d095e21a82570b8d027e46886b50d76027c49442af84aa17120e4c16b0e7101460288762835f0a941a082d2828b16bc4004143855604361c783a280a300443de403f87ba0ed2013c3e1076d004600887b0804b05140a14017912219ca008c33504a600440e78025007e0abc3d5842f12961ca433d8737048a176445285d7021a073c394867b048606bc122872f0cd2009c30d88330cba192400b8393116203040a989f2807f094c0e7827d04f61eac388842f12961cbc39487330d6a19a439b86e100661d244bf843b139e0d8c230846b13c100ce1108904804b0cd41298011039e00cc1cf803f08c2119c238846b05ae014417081c9004a1cbc39486690cf6079415b824485c3086418c4051839e0884028846705c10b5e38887af0f5a0f7c4fa83d30e920d34110841b0896252c39786690dca215c3d9815110a500fe1cf803f05ae0abc2ec873b11221d241fc8025042e169a16bc7110e9204261fc80a1845a169a01fc39f044200fc157837a807f073c110805104a609f413d803f0f5e108416b894a807f08841cf8253039e1024259803f0baa1cf439d8669112207944a580490836227c49887a901421eb201fc1cf044201441cf82530b4e0f7c1fa87ad0f5200fc39787330cd2234437081e505fa05ec02589d107320d7c1cb83c2807f003c12985c50a72028433586650d3e19ec01f81090a2e0aac27487b28143252c21982530b8a003c13d827d039e08840288a0505fa107c34e88d1014112ce12981cf0b3e12cc0f288570dca01240a887b3076e112c42944b38cca268413d827d0c1a1cd430b8a06869b2154498804106990b5e39787290e6619a434587370dc2079442b82fd0096054c16b449b87f2169a216c38d0785108e1f48836883f088428d82fd0bf50cd6019833500210d461fa89fe869b0f7c49883b509c601bc1518419003a16e41b58324866b17ac3dd432f8a9213a2008c033002217042f9401193ae0042196c8a71399004600887b0863f103c198841480231ee401980110be505b608f8046828f01240f3815102ae0cd440a401180220cbc0b681470b5e1ebc11185d904f609f44e687190e42229c33386e1096627f420f84af12fe25420a3c2230bb209ec48684ab0e321c8433386c70dc2146c2d787af063e10ec2fd841f095a0cb42068411047e051c0a9895e863f126c1a688c70942048c28c87a910da1ed214fc0750bf20e5c364829f078505b6111832f0bb200441cf81cf0b5e05b421687af0b3a0e5438c87170e421b2433386c7119a1b841a883c3078a055c211416d8f5e05b4171c5190f5105b638485d90ef60274139839f05f60c7c3d683dd07a60f5417382e3012602440068239005e05b4107431f921a1c5c46687190d8e199c2ec827d0baa073c1ca86c907860d4426884f7063d138e076804300dd12ce2ec827b04fa073c12881e106c60792197c32f11de209a197c46b08c200441978467095316bc3d741e1839e0782216c27906331dec3a489f50f5900463d880110356138c3d585d90632149c3fe8431085a12ca0d5c4670f5d0046254801103561eac218842d0f7212ce02a82210bb209ec13e85d5039e2434255871910f6199c0f3815702a613d430e88c70ac2246c2ff41ab83561eaa0f0c251133906ae21887b90bb209ec13e84ab035500460f087ab08121ee423784ab0c7210ec00844a9847612a429a87090e261dfc29684b28a6b07843d584090f721c4400844a989520784296c7ab0a4f176413d827d0a4e1ee2295c15303cd149e48684f50e421b844bf41e183c21eaa28dc1cf04a2243a0f0c4090a361ee402a8221039e243438c866703c2079a28dc27b08de11c43dc84f580aa08840e7890d09561c6443d866703ce054c4dc44a98952138e3d587b90967176413d827d095612c40d5c9cd0e421b840d544a98f5612a420487b90023088c30880108963088c2ce884b0d6d12ae1118534895311ac3d684a9042e174c237847108c226d43dc44a984e61a943a4446984aa17140c78242887709f413d883285ff07543c9403380661d8a14ec5d904f609f42e385c3095a25fc12a8337107d06462878568806700cc3de41559122252a019c033042e168c4de803280fb10bc4cb40338f6200cc03e8155055e06442ce87fd055e072414e839f05fe1d44170837b8bb21cec448802485ff0abc17f87290e6e22dc46987e485ff0abc1cf802482ab0554306873512960af621087ae8143186434880a082ab0a7415e827b04fa073c129895f05fa07940a981550842119c4a587290e661a2c39b86e105fe252c39986e10e521cdc1b1c97f095e0c5631080e11365055613c8783140a271c0aa8750857b0af4210872312950bfe028804b05af119c4bf84ad106617ec2fc832d0736103215ec7fd0e36221c3038a00853b073c129829d055e1f54217894b0e5219ec39b82430bae176445281af08e22772157c42108ce252c46a85d8853b0abc3d5429780321a9a0bec71b129500ce01987bc8143028441982db02120f0c2718297057904261bc82db05fd02860888469106500ce01987b0807710ec30086d2806714ac03e8033039e094c3d58109042e)))) (q (q (ReplayFast.packedGroup 6 0xf122b2c2dd0a9b0e5423183c28a8b01dc23b86ba86430c8439545358126085223ec47d118d14b61ca852c8a67157c2eb452d88ea0f12295c4750bb113d61ca84630789041e217892a820b041408385d889e306fc0bb44e1855a20f226ec1650409134603c86ba8963109c2e344ab8bd61682236c38f084e0e9216dc47d05b60f0a221c2b10bf910f61c7890b08ea183a21dc5610c41107e2ce892d078d1046236880884bb1804342825c875b09f44cf439b91220e6c2e1439d8ad622d21cdc87b0d9213841d1437f89a2134c2fa43558caa1ca21a6c38d0d7a21042fb433d87b60eda196c06b03ed0c8612681fa863f09a4135802085fb19e42cc42f9871e0eb216bc38d00aa1ae41d342bb85460be214fc11902710a66269827983a2197a128c2590a86171211fc4d303a21b2211ec22b041d074e129842703ca21fc1d24191823602520bec39705b20f1a0a9c04b03a60792054c3b7077203ec44c403f859200fa051c5b90ff900ce05187b9044600cc13d827d1392109c0be40a3806601440a9819101460fbc05441918f721eac1f981910e91079e2b584fe8323088412989cd0e32224433385c502ff137442b4153806601444de87b90f5614543d982e3059a27fc20d84511296230c39784f10cd2054442b40a98d2e02a43e640a3838e1f7a01ec3d706de2322019c051007a1eec0e78153049a028c42d83ff07ca0fec3a487ad0f520154019838d0cda182c1d382ab056a27643d941678a2e23da0a9c1cf0146216c1ff83e507f61d243d687a9044201541c681530f66055c27a41538be2153c2e784bb08a604be2c9819f09d5028e42d83f10f5500f6028803d01461eec0b387b881770b3c27440a38f76028c3dc40a98a2e204a051c0a3095612c411181cf139a1c6438b87370152106c22189b10f5e0e3c05d85ad0d9205fc3db40a98a2a17bc2e7854f0f65028e2f787ab07e6113c2d787490b9e153c11181cf139a1c6433387170e6e2334051851503c61f643fb80a902a60f6c2ea812f0fd1028e11f80a30a2a02a63ec87f707b611d43f440a38446273438c86670a361c5c39b88cd0d8e12ac2ea85150fb21fdc1ed80a90fd100f6028803d0f72028c3dd81678a2a1ecc2a781cf044609340b340a3814614543dd87b3039e088c2a7816785fa199c0f1812d82a213aa051c7bb0a2a04b43d982fd0bde153c2e7841b0b5a08fc12782510d8e059c1c784790826028c3db416788861eba096c9cd0bde08fc12782510e321c5c36387370baa04b420d84430f5e051e1c7840e825b173c2d785ad0a9e1fdc408838f0ac20c7c4e8403d807a1ee203fc04100dd00f6028803d0f56118428a812d0a32143c3e7807f103a11d44ac87f0825b17bc22784c307120b8a01ec051007a1eac1118051025a1eec2f7844f0b9a181c1db873d01ee17542ae858b0b1206841c38020825b14540a387bb089e04b20a3c9cd013a088c28a81cf0e32199c0f280490632205400989e3071221aa097c395078a0f0c14f835f087500f6196803c825b17bc2e7854f11560edc034875481470c5c4e8403d939a093401e87ab0e7a1754365823f049e094411181cf0e32199c051812d08762744317831f073a0e6c02d852b0bf104b6111856106b6104420d812f02ae04b2097c7bb0bde173c2a789f081471c643338279049a1eac39e85d50446073c097854d02ce14542d280a3028e1e320b3c27b04fa180c38381910ba904be2ea8561069a1eea01ec9cd0e7a175437b86cb047a08fc127825104f609f40e787190e2e1c8433388cd0c8200f4054812f087627443018707063e16541ce839b0bf2054c30f81670ad20c5c299833b082104be39e85d50d9608fc13c827d0ac20d6c20a8411073a0e6c20d812f00920edc4db87e0825f094411181cf094e079c0a985f90c1102a61ca83c3082a103c1af833113a100f62ea824f04a209ec13e84a70a5a14d414c843b13a2180c30d868f0d461b3436886af0c76193c21e812f0bfe1754127822304f209f40e784a70079028e2f785cf0b5e153c3fb407f8ffe205416b87ce807b1c6433381e702ae1c84320871f0152028c1bf807f000600f415d86c90642147c294833c86431514190833c853314d42ff85610c1a0d6c1aa85610aca1c64111827904fa073c2538519083e0a64364460d869a1f8220fc4a70a9a107a14cc7190cce073c0f3815702a61c7c12782510532000c31386290d261b5430e86fd0576184214cc7190cce073c0f3815702a61c8432082510c120a64306441f8e32199c0e781e702ae1c84320871f049e09441da82ab0c1a00f4051812f0c9a1b34368841f0c2310f4308460d8e32199c0e781e702ae1c84320871f049e0944306843d0c121b4420f86118a8a0cf2304c6370c9a1822306c6cf0dae18d4328860980fe04bc051452d849e0944111827b04fa073c253852d0876186c327812f0c1201242d285348c131c843208717119a1c6433381e70146054c14f452d8e2e23342ea856106aa0d6c1af851907920f0c03a83970a5a14d63f085af0fa914b638c86670e3e088c253852d0a6a079c2ffc0490b4b0edc2a6c44f087e1ffa29ac15302ae17f42fa86fd0c321a342a282bb067914b638c8667083610f436785f502a604b609681e689bb05444a6429985321372293c7290d16103227bc60b0d5113d615a88828967) (ReplayFast.packedGroup 6 0x244c03c821d0d5e1b1250bc149001924be3d587ad085e24ba4d9c7b70abe26ca497c46b125d1fb63f9855f0fd91b3636687769023204440b421984321dca49dc7ab0ec624ec3a4428d80560a3250ac1a501de00822bac575005d284e11186e48fbb1f744114a11935e1f643ee87ab0e0e1ec24b7c96f0b89111e00d8446941f021400645978b2e0e92506c0f301ea07da317c3f70c5d282e0e786548d5f19e4102454385ba1c9a157c543055d0df61288614825300642fd86af10660df40944a098342072a1cdc25b073504e621985410b85044e08980eb0271020e041800c888f01b42234a0584a6073c1214a03850e0a1401748d791ae175a223c4470775101e1da83bb00d6101a500c15f12c127fe0d28270900f1c443de44c98be213223eec7dd100d27f62ea855f0f6d246e48d85d489a313443a449f9871a24221b3c36706e6163a4fac187029d27ce3d9853b0f6d1f7621787dc93a7274c04b449f805a127a327c64f11de07d24f8c73d0d6a0e9a068c0d107a925064a087f093cf171c4f1c96f0f212786043802e93bb0fcc31749d786de0bd2022c0450019274e091811b0831159e2b387e28993121c20c81130991273e0348836939b20dc11b49cb8fd61af43ab49c98fda1af43ac4185848e09140d68184938f1df4484878692831f9c21787d28ef325043bc49b9808200324dbc2370db126d6067800c93671ef44b2c7ad124a1ec234ec9650d3926c63dd89af8f66256c3db49a18fc20e343f840f981f226824d3c79700f21d1a4d0c0fb03f5267e11481f8933b048408e8997808e00324b7c2530ec5258612f81fa92a324c41ef804107ad0346068841892870184023494191721e5c35e87468c5713543158532925b1edc29987b4851b00b414646cd8d9a1dba48dc7b70abe1ed2487c2a305e524362da87bc91ef01443c848ef803a007c13748e387960bca469c125023a1062465c1cf1195231e3ee84d50fb522e63cb838d0f291f6645c87d8902320442af880e918320ac3f8846b101522ee3f9880d020e1f8a45cc42f100522562e187ab085e1ec23ccc3070f1b0d0c1684715889624c219fc27504ee20ca15fc2bf06160cfc15446d587de1bc224cc08f07b102e605c8798892f126424b802e8bc316ac3c6457b8bc615ec10a88951105177e24c84970bc2177c0178173042a1b541e887148a0b083428248a581160f9c1ea46cf87ba1b3a037c3b90dd201ba0e9c0550f22074c3dd457b812615ea36ac8b90daa15ec452800c91730a2c29a48af802a02ba452c2ef0a0922762b788998ae200ba0d1c5910b12068c0e548958932024c27d83d8910f230c2c6488382e606c41ec488180420b3c1da487f92de01c400d816290df22444c6486b89fe05cc342484b86ca0bca420c1cb12ed20de1f986f7076d15ee2bc857b005d10ee2b1843a9063019c0fb4413884e104a404c9310c3603dc1a480208ffb0f7c1e9429f89960a7c26147e987ea25723eac173041d1f3627f89610a0506260c4802e84cf0734386426584ce0994010479383ea25040fd47718a2a143c40747618a2a20523a1c19504b91cfe2a48536888f112c2238020828b16ac0a24735834e07ea391c8750a551c7e0d2871381f609ba383c42f12b51a4e10985030d2613fa37fc04101291bf61db83bb07de0b4a37bc44d08a20082378c2cd13fe13a427686e90696069c01046d786d60a9c19146d581220852068c11b01a11616263858509890dd6178838306e91b4e07981388da3109c2e146cf85ce0f4a366c55f0ee11b06047800c8d77020400646b980a21d8235bc19903951ab60b984fe8d4f250c4ad469f8e6e1a2c2ec85d5081a06cc1ad87048d3b1d840ea875e86ab0d542e140d1808a034203ec07d0fae109c3fa469981120f52349c12110991a460e0802e8d1f024c1ea403383ba00ca0e9c38f03a500460ee801088bb03b4010445b88b6007422e41d3839e074a008c5d10021184e45a86128177154405d435785360d5a346c3db063100960c780248317052c0c54191808a0642342c8ed005d1a0e233842109591a0643d892a8cff022c11482128cf71ad439785c28cd7094c2e2466380d60eea330c1cd040519662b684fe8ca707344d3465188d60e3421786c08c9f05240b146058bb2043e08783c48873181435f439b8872171a159c43705660e8a15cc39b057118f631e83a286c30d844e5464d919a1cdc44e464b82ba07ea31fc73d0e761ad44488635074518f615588e28c7722ec236463983f201044b74521881a14842ea4637872a18ac29540b3816a02cc020809a8c6b0aac47185c28c5f01ac1db42bb861e0aec18844f1842613c4108435f83f207d407b835e8c5307d412fc25f04c20082313c1f903ea13ac27680f706920d7e0d4802085bf11ac2ea83c306be0b7a30fc22f0025186e1ef83b48c330d2c07d802086eb15bc2448374828f1b1c20681470bb20d6c085803501b606cc30d8625106619242fe89a9017e076c36440df882a103408580df135d18462e783798776139c0fd417b87120fbc26140e382f612b4257837901c620fa307c95910da048c04a460d89fe13f417281710019182600c87010a8d07260e481ff040205ac03c875683931fac0e487968c070d2416945ff88ea17522d2c3410645062e0cd818a8b2b058c0fd456988d612b21aec3c706ba)) (q (ReplayFast.packedGroup 6 0x140c2ae856d0ae206c4047885f02da0b4446184e9027e0aac53942d18186250a0b6c48d114504fe27482eb11ca1a1c24286b311c217ac09f816d0b4d04fe04783df0b3e0f2c168801d027e049c06688ee94e7023c139828f0522049408e85b10b7a0f5402383e500fa29ca53ac63f0bad29ce02487bd0bae1cf435a83ab0f55126604784fb02ea29d424c4a7189d215c42b7848505460b0c162802f0a0600540108175118a08ac5068a7314e223f40498a75824a195a539c08714e504c6043813114e7019c0564a71929e0b0c20240cf811a033c32b804711a601841a3802094df168451fc5f10f6105b627588e502ba07c4006816d06da00bc175857110c628fa0b6c08f02da0f52261c48b09851b2e39786cb0e1210841ca840f081a170c2e3833301ba1d0a536c42114d716f43d74a6387ae0f4c0918a6294d325f43c8403d87be00f442a4a678056048c532c8c90ff9298e37f8095076e002422b82d280df0ee403780410012275e42a89d707ad29860af802094bf17ac0dc86b914bb067c0e54a5b801629660a487cc80fb01f43ff880b083a1f8252bc37f09b2151a0e8c23f03a2151c52ac4db0d9126061b5832486170b94161830a894700841b18980893b12742da84a294a70e3c1c687e4857f0b9415f4a4f90c616320dcca5109d200b40dc8a4f0b11294627483690b26293e18386b2949b0f54044802e91ab1c3c46a89e682f717bc0bd42fd8ef61ecc3a481d505f9292e0af84ea844f089c3a441ff91ba07fa33dc7ab0cf60e8a17ec7ad0f6e211c26782fc9493154c2c64a47829a05d20cdc19b031928f60438a3c948b10bc4f34a0b94161c5a521c9ad0b3929060b986588e6b186439a46f38de6213a154c823099e20520dac2e50551062e0da818a947f1acc2c64a3d8452084251dc015015928de0ad84ea94431c942ce4a1985ca0c22503c5e50b4527e61fc822f0b4d27de179836c90ff21fc36c447d88fa1eaa09dca0d027527462bc893985da13f2497c8ff005d23c61b7837309f9218e0dc81b709fd213625b84b90b4106f60dd81bd09fd194e3f987770f1e194c3ae481b8fc6206c3f9480f89761682268c01d10c50dc61b688b3109a13fa1b6c5030d2213f21b5c36d06d613f215dc4ff06e2140a0c1c2dd057612042de818288fb1eb4268877a85770b742cd85bd08fa0aea3e3c8f10f8e144440748b18bb223542e246ef8342164a351c0790e9113e600589de892713b40d384e885bb16d42de818308c20b7424985b90f6a1a8c10b8a3307d222c403983d705aa1ef4387873d0dde1edc27c816b0ef5241e49b870e8927239c16e85bd03061254249822b0d360f342d348e78b7a23da447c24d111d23862c985890372072a46cc51110091aa648387b28d37217c45986568c7324e42eb44f789ee17da221c6b50cbe0e8c0ec81d7088516a6143808d0cad020602e8081008d13362a88980890b006c0af88528863097c31481f702be019c01042dd8b3616f4266412b886204ac25742bb8f221d8c0c18485090617c446c82dd0be20fec1c485a90c3e0aea299c1d50d351426217887b112218d408344cd8f721ed428484d51442142435484cd030616d424f89710ec616bc3d587b30a6608ac0bb823c8a6713343d987b111c21eea284c7b50f221aa43d581830b6a16bc24f89710ec614cc32b823d045618e43d48509125e05de51c81768c73169c2008639029205da299c46111ce28b43d68a190a65239e3a487ad071a245c3bd46a98f7211f623e87b509aa281a23ec7b50f2216bc23e4533871a1aa435589f90f5111f623e85330906121c23087ab0f5a0e340e781dd0f761aa432a86ab0e5227e44b7802f0a721ea42f8838911cd24be40a8817125e200a4e5c591068b0d142c5481b92161d723d1c40112b914ce3c881dd146d11f60c1881b139616bc0c188270b72060c3ef87a3039e1fbc1c6865f0e7a1954394881b104216d441482530b8a0e6c299847d0a7e14f44e849cb89aa27da0a3c38f028d185e2b1861688270e3c20948098c322022019c5d100650fae0b983ea901306a440448e382e606c22d2c36f11c50a9615285a48c3306a430c49b3806a061249ec05503d51be64e587868d73164c1b4838a830716bc4d9885d13661be435c859f0b7217941ea8073030608ac10b88b18f221ef4388877b125a1cc649b82fe8d7326cc2d083e91469060e2dc84090b6a1eec3de86b90022060c3ca46f98f6a26cc351c93d1465060e3da87b10f7a10bc4f387310e521ccc37c87370dc225fc48d87b708e213542af87630f221cdc2eb8a0b04f60e4441986a31162060c4884a3982ba189a51bc5b500a10b7644d87bd0e221ed43d587ad0ef61d2416e87a891b30ffc46c40a187fe02824d9c9b3146228d63da8a338a221ea2518c5f106f526ce3dd89b30f6928be386873a942b057442849b3942a16d43d587b1085e16e43d687bd071a18fc4d948e1885e1eb43bd87bd071a18fc4704a2d845e2622515c2d506ee0c22514c21b0e91289e2f885a2942b1ed428587b291df01c40fb81f911de2852512c42f0f5501c602180ed00e1212642481f6920f1ea4483874894470e343d64a218b721e82497c7a9125e1eca50fc4f707451e763ce876d0022205a16ec2dd071a05ac3574a1d93721b6250dc19f034207ea50cc1d50ef50b5e11082d68d5f) (q (ReplayFast.packedGroup 6 0x1b41dd859500160b4a083c3c7020e059c0d885af0f5610743d74107878e041c0b3c5b50b5601f2083c3c7002e200c08381b1077e059c25542d1820e06c425583e9002e16c42d787b30ef61eac3d787910f520e3c0ea82b505a2287c0b484cf0f6d06c6083843903621eec3de83c700fa005c3d9877b0f561ebc233838f05a205a43db84cf0e0e1a9c2b1872f0e521584221873705021892168c2eb05a106c600b81070d0e16f40d885b9080a1cbc4d844058f2219d43a487b30ef60874023816510b20b420d8c439144a1eea083c3c70f6210140d885bd002e16c41e3896d03ba1eec3a487b30ef61ef43d587ad0f5e28b43d482b5020e1ac435a87370d9510160d885bd0b620f1c4b681dd013a10e43dd877b0f7a1eb43d7847d0553234439e86ca83630aa40d88a2d080a10e61e387b0880b05343d687bd08d604cc45b42a994461eaa0d8c3c7002e06c411789190f7a1eb43d8814d08d622dc39e873b11a222441e182d502d21dec50882a90a661e920d8c3c7002e101453785a7042e1eb40a687b308720b540b4877b11e611ac45b873d11a21de44e484cf036110e63d5814d0f7a11ac45b886708590f3e23a842c8793159c2da8204878f17c42d083fb0763005c191c7b305a3145c3d4413d85e6212c016813c840b0f1c52987d2836305340ea85990cbe19e439e813b02ca14040c8c55d14d10536403879082771ce44d38204819f1c2c41540b78fee1ffc29d87fa80e31f3c15a8814802f005c005815d09d6033c27e857f0b4201c41fd83f110a101c606784fd0ada005c51c822b00160574275857f029a16842a785490aba15444c088530a7208bc07c84ed0f6204ec05b819100e206c42308419135506c609985d4832325843d58a690e76224448f87ba829b2234444885082770ec43de81fb12c229a4126873b112204ea067c2d5029a17c4067414d802e057427688ff001616841818851111a212c179813d8ade068a067c01702ba13ac2a78539147208bc115821710a603e447f800b0bca167c2bf84ff02ca0534067861300da24c2067c0f9019e01b41db413b8b8a1eea067c4ed10a21a1405b87b1019e16f4062896d04c209cc2ec81338e7a234423e40b7855620ac40687e30ace10bc33d4017802e002409985f1032202dc462822b027613f427f860d05de0a8c1768173080a0054274802f0262230a09dc1330be2005c2bf8a70816f005c47c82ef002e23e4151813309d215fc27f817500520594461853909da17ac2f282d5032217c409d85a7042e08bc0f681f1027a02dc2de81b1019f033c3dd41b1947e04ca067c7ab123e1dec067872e816f116c0d880fd016e0b4209dc1330be2005c1918191080a002427488c30afe019c27f81750052026c09d43c794a6260a191c2e511f106460998017090a02ec163802109d21ba4036859f02db0eec30c81f68267005c44d85a1119e23ec47c82d505460b9417684e9118604cc1f884470d6604fc0d1855d0ada1ef44b685d50e7a23443d683c307920e543754133802e226c47c85a3054613b427488c30a9e14e40f681f1065e0bb415382e505aa168447d88cf090a10140b684ff0ada15c42c0802f02660f1c2df80c501fa106c191882b0f1e1fcc2b381910eb90c8e19187ae878f111426443238aba10242df80c512ea03f4139841b064611d41ca85da86471fc43e98a5314e905b600b889b11f20b9446785a111f610142d182a309da13a4461854f0a7207b40f882d5042e05940ba84fb037e04fc42684bb0982178c07e80b702da16f40d882d18f5a1ebc23a839507861afc363840f05971eec21387aa836320ac400878f0fc61fcc2b3875d084e064621c891282db1ef43d6877b019e1cf4534870f0ba605b439c86770d56064435183c683230e343d5416d8e8e1e5c45c86ae819f19d446880470e8e1e5c45c8912808f201c39c4017802e011c44d85a111f205b41fa83fb06062764067416d90960bcc09f81750575033e0068047113623e416a85a3042e16844678017090a1014266802106060ba418284ed09d207b429c813f005e05d40d186590aba0b44039812113161ef43bd89650e7a19d417f80cf0f3504fe43188f4827708bc516813b1475033e3cb87950ca21e92023c5f10bca005c0068485008e00ac01480cf01860b440398121011a05d427f85030aba15ac2bf82f3031a13a445e826106061eac53785a7042e1dec3de89650e7a19d446882ff11d21e5a067c047005200ac2f285eb002e003424288c3004213a4165834105e605a428181750b52033c2df4047802e12140478099008e230c01084e90596243c4bb80ef805a072a04cc4ff05762262047c4fd0ade0db2023c00d00c200742f285eb002e13ec047822b045e05d404c802d037a011c06480cb06461cfc2df408f89f6018400e85e50bd612142d381f704be03bc3898047011e28b43428099037e1f52047c2f30b4a00b41b58419039616fc2a48976802f0034472813f011e0db401783710d220bac43181bd02da14e42a788c30a92018442e89cb0bca005c2cf83cf03ee03bc023401790ba018447186870b4e085c0d88073032209842df87150ef61ef43dd87b10f221eac17f8017123d0986130824a8363011c1ea80cb094105b62c6858b0be21aca047c8e5090a00a404781cb093205b416888b50d66221a09fc00d09fe) (ReplayFast.packedGroup 6 0x1edc0ea86c913da1c3426d87b50ada13f416a859d083e1c5c03d883b119a17e40ff83c308e60cfa0ecc39506ee1b1c416877b08ea0e5c11d85bb0f6e0eac39e852b12f217fc48d82d10aba158431281d90d9227b426d84fd0bfa0b5403d841e83b3075c0ec85fd0636037a1d5c82d0c0d0e5e23a882d10ea1c3a1bbc82d11090d460a48174869315b409f81a2868b0fcc18c43438a1a1ed219bc7bd062b16d43d74313872a0e3c3d683dd0f550b462ea81b30bb10af644f82cd10d2187c18884bd06a10ae62f385a0856b0a2c01742a983ba1ecc3d58157071a225c49d42a78bda203a14ec349076909660168294849314fc12c85c4847b14f42e14197883a0e3c0cb41d180d204dc05741b1872e136436441ab87720d1c49840cf9396033c0d1408985de0f54042c089010a24bc0064147827e218c2b8834482770f44091836c825723c41b6812307ad01c60a385d480b30104038822b05a100de12488b50112227200cc89110f60e3c25885c30746065407283390c2a180400c86330d2a1c0409d803700b2077c0958a570d9100de0018037057104ee43d838f07460ce436382b5055a151c0958059006e00d43648523082504ae43d83a30672270c0e885f4816f24c41dc82cf08bd027e1e387b1016e118404f804104560f1c2f2895d0ada178c47585b7051a0dc401481a3060a272c067c38b003e072a04fc09f0f7902de04f87bd002e01c405b80cf0b6626ba067c5e50b6a1cbc35a87ad111222344b587b2816f027c020822f00e202dc3ae85b50bca15b43a88395019e1cbc39988d10dc20f0c25682d506ee14040d181b70b21033e020822f013e1d7400b875500e2256c2d98758816f027c020822b00e2005c3de877b0b6a17942b68079016e1ebc27a84ad0d7e0ddc44885890a72263205bc6dd11221b7c46885c10e4e254c16a85c302d2033c2da80b6813f1704020822b002e17440d883b1087204ac04f87b2825713cc230846b05c1027e020822b0ef61744020822b013e10e42e081b107620fd430f822f042e01c4095895b047a1cf433a87b70ad613fc0b281ab029a04ea12ec01b08bd08f638781ab8b761eda095c72f0e66234437087490f5a15a44c98726813f010411585c10ba206c41d8861f045e0f1c49f895905d621b430783810246105c4a84041878e281c02087b1013e06ac3de409f9232027c3dd40d18302090a04fc12b0b7201c406880170b4e0fa43d589af0e5e1bb435a87b30f521edc15a88a1099e14ec04f412b940e0f1c02087b10f5a11ac3de409f8092248c272404181a21eac1e387b1140e1ef403889190f76077402086b110f61ad439b86dd0e5e020646f84ad0b86171c19b8195053a0972020c0410f5a005c03885a7123203443dd83e9013e0eac04080490e76223c0fb409f8f660ad43d440818d0e0e8c1d5838f009217641398a6b0e1e195c11e86e7120621fa020c9190f76281c3de83c700e2034402087b1013a020439787290e661ad439b86e112fe249445b81b30f56104425783151251020600b807101a2010451689af02d20b543d487b30f5610b415a86810d7d01061e387b1002e0f1c0388a071232034404087bb03ba1d243d9877b0f7a1eac02084af0256027c397873d0b86171c14e85410e85084e0b881af8d26083a020c6db0e6e1b7444885c7116e093413981f5047a195c0a48040810307f41df81dd0f621ef423e80810f5e23442de873d0e1d034600b889f064502061ca87bb0e921dec15486bc80e30f1c00b841b01a223141158a07123201c424d83df0dc602040d785b904260c4c153855d0f7a0f7c15e42a789fe13f40b882a700190af64b2873b0c461edc3dd884f0f65084e4e988d30cad06be068822b12320f1c3d787b102cf10843dd411d8e3a20aa055c7e70fe210843f2408181a208ac00b80710dc623141ef849b012e1a6c109856f02e224e4006407181a208ac48c8a07078e005c0b3807d0b7a08ac46280810156084c32b807102e604741494081945a23141f6822b03f2296c36c4071918a0fb44a08a2d00fa16f4115841b0426195c0b9817104e625c414986d90832020402485b90626003415384fd0aba06bc40587e11056268403889f1116d06be3ee87d90de628420b3c3c701a208ac48c807d0b7a281c4628017035e059c1e6849507d6084a0d7c3c708360344115891900fa16f44778017083216e41b581af042605c443f80091302007c32741af8456005c020892f02e2048411e40418db2010443f41678456127c4b8823d0cae05c450e80090e05041e53687ba81a3106c1e3810702ce03443dd87b10b6a0af2068c41b020e059c3dd843908421ebc20d810708b610e421080d1035e169c30f822f0b4216f41a182d5029a1ef43d688b708d61cf446884430ef50d0e27e8583061d06be3d783b7076a06bc0328405001906be2d3822f042e005c00588ff0f9a05941da860305a6007c1a181cb0b1a15742de814d121a29a439e867502761dea068c41b020e116c21c84210b4e08bc00b88fb1262186c032806d001a183c0d788e5125e1ebc2de849501a1116e1e3841b020e059c3dd87b10f7a10841ef83f90e921dec3d687af043a01e423585bd0e1e1cc43c844438e4e1d22202c2a311f1059e00b8919095617ac1fa816704d207bc2e6831f11c20d0c1dd41678bd6173c2ab88ab0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x113c03489fb06c60ca4239ca3700bd0efe04680c3132d05ee1f983b713f6017a06ac3bf08e5034e2cd8032808f07f40234065889e05ea006c06500190326064800c8187030c00640cd819a0032048c0910019017e02f800c80bb0174006404380860032018c0310019002600480d2800f001c06a448f800e034a04ac0070129026e003809a88fb0b2c3d7417784b6022c33f828b0512125c4418176887b109c21e40af80d20fe405744738df2271c1e2890900f21d2a211c749043a1dea1f4c52b0f59032e065800c80c328e403081f6879b0e3443e859c85870b0c50c437b80d6267a1b4c42107990c1e49b8842824b04941b842ff913a14020e1c1c30ef50bf621188b485530bbc27e42a781ee06940f9826c82f306fc0bc42218e9208843b142058f5617dc3a441d38f561d243b181d30f5d070e5148762832f1eec3d58a450f61055e23a87ac828b0f4c1eb8a6302461bfc1dc40978b5e16ac2f585a1012e0f7c1f8896d07f2168c2d8814504561ebc3d687bd0ef61e441ca82ff0e9105162f585a1012e0fc42d885ab11ed025e2f585a10b4616c42d5809707fe08bc47b4097828a1ea404b85170f6505162f585a10b46085c2d685b10b5e16ac04b83e9040a0514115814d054d05162f5837b0b420fa42d182170b5a16c42d58097032e05143bb8817101a070c3ae81570fc5065e10b879d05fa1d8c3d68791039e0aa20abc157032d0bf60f184cf00221e82153c2fd0f21078e4dd876c83871e9c0e78776811b023400641c18fd611d43fc40978bd6168404b854f0bd606e204bc0970a9e13ac0cf84e90bd60fc4239816111c2002c3cc40978a9e17ac2d685930b160a9c0148571038607042d784e909d60aac0a885b108e6168c2d0821714a221741f883ff097608143cc85cf0012093404b82150d3a1d8c0f186650cda195430588c7074e01543a442a78a9e17ac1b4858b0b2616b427485ab08e616842be830714a212ec15341b7838206dc2c541b994a206e4275442387d20bac2118373068511ee227891c85ff01e410e86bd12660bfa23cc00b14290a9e2f585a10a9e13ac2d885cf12e60a9c52f41b983722972239c54f0bd61684242845314a206e40e544658396163222dc06708b5114e2f7845311c2173c1c3831e88b708a40fb406180c20032221c55b149510e648088e0883f0c043c6441786a20aea153c54f09d6099c2f5837b10ba0f1c48c8231057605c40b081a5033e173c15385928827123c20941f594c207d2209c491005d10461f8885a854b0fd4378418b8b12162c1c182a5031614da15dc2bb0a061f3448784f8880b002c0038a1709d50fb608b811504290966015825887d701a407d83b687a30bc447887fc852700ac0168292869b1eb43b1877b069a1d221e6c46712890f0e078802080c7018c00643c18c761b421d8c8050a221f121d4c38f08da0e8c1598053009a13821cbc4210a4e2632184c5b90dae14da0e2c2e505820c220c4c02f02de06242bb81c486ef0bbc1bac3d309120d0e1eb813b07a50ca637b888086370454262427780da11441db4275834e058a133c3ff10b5096e11486a483ff0ed41db82c903b301b401040e5905a1dec13a80e50f5e16d42dc85bd0f7a1edc3c8814d03aa18ac3da8397008e05940ec8a690aba13fa0ecc82d10e903963bd80e50f7616c43c881d50b561ef40a685ad0f6e09d40ec87b5145e24b20ecc77b01ca1eec2d887910b561ef441681d90aba21d441c41d9905a16743bd80e50f7616c43c885ab105a1c5c41d81fe81cb20b43bd80e50f6e16cc2dd879103b21ea41a183970ad607fe46e804683b303943db81d90f5a143c1ce87b481cb20b40ff871b01c907fe28e85c1081207643d6841b059610843d883db076a14643d482c905820ca41d8886d12b20dd409d40e592b6171c2e187b301ca1ef4171877b0b6e1e440ea827503b21eb413b81ff0f6a1c3438c40e58a7a14e428e85c1081209d40ec87ad0ef617442df823b04b61ea445e87ab09d20aac0ff8719062621ec230846707521ec407282b70e86099c3da42e18a1e1ed2044c8e501120f4a12dc539105a0d0c27482ab0a7a14fc13a81d90f5a1dec2ce87190e2e1c8443d873710761b841d187ab01760b843d883db0626118423c847b07aa01cc18d85d704fe20cc2fd80d704b600842428762863715742e984dd09fd0c4e38b87370e321b1c29042e188ce0a04071c2d101c509d613a87910b7a1ebc0ec82e3071e1eac3d6831306ee1ed4170886d11e204ea13ac1d90f5a0c6c3de85b50f5e0e3c3d582750f520c4c13b83b18f6a0dde28386f10f6509de2b688b484eb0c6c3de85b30f6e16ac3dd85b50f5e07643d6882d0ef60ddc139827704ea14343da856d07561ec4210859d0e321c8444886e1131a095c43b853f0a7a038c2fd8465067d0eae2f4848b0bc50dde1cb837706850e5e416866e86ef0c6c3de856d105a1dec46e8738863707643d6882d0ef6174438881ff0e2e1cdc41d897d0e12011c17f855d08c2059403983d506361ea427f834286370c4c45a87af0b7224b20ffc82d0b390766416877b03b21ebc2da85bd0f7a1e440ff88710e6e20ec38483c105fd07fe3bd81d90f5e16f43c881d50b6a05342dc87b70f7a20b431587b50b3a1c5c39b883b12fa15740ff41d986ee20b43bd839503b21ef42db85b30f22) (ReplayFast.packedGroup 6 0x103c0ca833301ba182202dc42d0b7a29a2025c4ed0546214201dc3f3063100e616083b480671524197856b0b7214dc1a086d702d1008e01086f7115100464618553139d000603e80010f79001622888528003000400287b8800300442538001112219ac0c982530b8e0cec33e8667039e284c0698223119607940f0860900660e840114025815a02c41fe80148047102c01d40018cce073c12981e912be19f4448866b0b8e0cec073800109be009401c86010c121924319804b044a1b242928243048e042c01a80230181012e03e80051052224412985c70cd60cec33381cf03d2039c01c800109be18240128033912219ac002867d039e1b240198525140900e6333825312be088c0e7867d112211a403e8005006620a2012c667039e094c0f488910b8e039c335895f000a19f41d08039004a14fc0c78469048e042c20580c10c8e18c402d822501462082012c0390742039c19d86010c6626fa000c667039e094c0f488910b8e039c4af8001074200e44df889104a6171c335833b00fa19f40e7862d0c66190c3008251031e11a440b824704fa102c06040018cce073c12981e91122171c073866b0676257c00286c900020894025881306fe0df2000c1cf112219ac4f9851d0cce094c0f4895f000a00041118812804712c402d40019122094c2e380e70cd60cec33e81cf04a208fc300861d0c9218cc32e8001030a109c448839b04a6171c335867d039e0e8402786c90182042c50288cb0046009203ec07d1122094c2e3866b067616d40e787af0d9202ac2d987b68157136c29f80aa80fb224412985c7083601f42f485b50cfa17040e7847d0f5e0e5420587ad048a122c1ed867104e6130c26383ab070604542ba40b987ce1a6203ec5b5000a224412985c70e5a01f437d8223025902ae33e89ed0a4a02e4123407d89be02aa002c07d000a02ae448866b0b6627ca03ec1970f7900160cb890d1122252c00284ad0f06094c0cb817f023a003c3fa86670b82073c03e843508660f7c1fc80ab0ea2086c0a98399036216cc3fd40d191e20492002c253032e05fc08e800f095a17040aa807d08420f7c1fa83f90f0a1f9c3a987c511b20e540e786c90cce086c42b814102a2094c0a9807902fe0fd41ef84df0cfa13cc27682c70f9a059433086770d560d741e2817d01a2001208ec89110f61704400811d07e20f941ff87e3084e206a256c17f032e224412985c1095a200408e84b107e21f8a256c00f0bca168c4e082170f62199c42b8151115a073c0bf889104a617040ee823b02ce1edc0e987490b9614f41ef851b02a61eb40d8839882ff199c44885a7042e05fc3354197802210440cb4023804603020cbc8910b82077411d81970f56199c12981cf0be2168c1338217120a1d2223bc95709d104b6448866b0a72199c096885683bf077c2cb446b814e198a1b1c5cf0c2201b41b141db89a6076c32a411d823a171c41544638faa27841084459834a03dc010442d8baa055c3d743fb8b761e421e4c92b055612b4515842c861b0b5418643a98396007c184439380d602a21c3c5a7002e08c21bcc387089a0a7a1b6c1cd0d8501de03b807510690cde466852c83f30b544cd416782ce1eba054c1f902be02a40fb42b988c611ac19b400180b600044d9420190da0bac187820b0b061402023c18307ea011c462877a808f060c3da85b503fa080439e867513f2108c0b5804709b908062da87bd0b72246a0a3c1bd0d6e163209fc9df09da13a40a4857f09fd038607080a788aa09a405340e181c20d8c036826b06f1038627480e100da0b3c221802081c30edc1dd82cf059a0c7c3d481f70b9e167c28c87b8814f11540af81fb08aa057c22c8363076613ba052c147019d003e15c800f078e16dc1ff83f10b6a16ac11081d2801f0f9400783fb009b1f0428887ea801f04fc0078289051600bc2f383830ae6068a007c5b7027e09cc1f283fb07fe003c339804d0f22075421181c8809b1df42888786801f0f942db87910ba20fc41e483fb07fe003c3bf877d0e8a1e1c02685b30f1101362da878307521782007c3e50b6e1e4409f82730ba20fc41e483fb07fe075410087c90fb61d5c36485b3103206c426d80790b6a1fe40ea84a7001e087442386770c821aac05380a50a8a038402685f9072508062db8791027e09cc2e883e507e20f241fd83ff0b66075436484d508ee1d6436280790cf20874100416f857612dc016802902de27dc1b682a313bd12de4ed82ba82371ab408d44778f961d644aa87888753109c43d88910e1a076c1d482550a7e172a09fc4770f6a179c2b6811b0bc612dc09f447787f628ca1aac421072a0e5c2948354878b0e5423b80770789139624486ce89c31234347432d84520cb21a3c01d070e0d1c14f44dd8b7a1e42267c3f90b41132611885a289831224246802e897715bc47644ab819a092a020c22b0081127e21380188937060c02c88e6893303344da85be83af075c52a408585de0bc40424497913a1632209c47f0c09046e20985e28013002408d848e8013011408d8008892b0f9c417449182920582239c03d077110de23189470ac90f362ce8719112210dc1e683390b8511c62388105095d006643d801908d90dd6034836309d20b3c163847300410cfe1ee86f081a307542fe85f90c4a0cfc068432985d60f8c1ba43198632)) (q (ReplayFast.packedGroup 6 0x249c1bb809107ad016e18b84250819016639086e10e2e1cdc238404f946a00c43da800f0f561fa43de85c10f62077402887910b761edc083804f0e521cdc4c38a6a809f0a944d7404d886608f2018c41100331eac007c04d073e006400787bd0be20f1c0c187af071e109c018885b07ca226c31f805b0aba028c48d84750fda0702018c031009a00641e387c6809b016405087af084e013c026803100fa1cbc35a86a880fb1ebc213807d135d0166026803100b1028600c85f1009a00c42de85a30f22085c2dc89f312de1cbc33480590dca1eca03ec94b07f5013e02780a1003101663b685170ec9013e00c8267003208c4513404d80b201f402787af084e0e3c018839f0032003c3de816f10b60ffc026847501aa1afc46888910d8e1cf425880dd0b8501361cf803100fa05bc026407d80b2006405081fd009e08843b187af084e0e3c00c800f0f7a01f43a487ad08ea242c01a86b080fb0e7c2e0823b03a5013e018839f0032060c2de879113c6013c05080590576196c1558763039e1d2416b87ac80b3217400c404f803200c41cf818310ba05ba018ca31003300642db80190bca016444481530f46013c01885b50f5e0e3c3c885b30f5a1dec3a487b70eea245a02cca35009f027c0278031003208c4503404f80321e8c02780190bca15b414485e311e2091c067404f8032179401880190f8616dc2b6828d0149012e178850507b100c601885e5003100c62d1822b042e0064018839f0b6a17042db81d2806300641168a0680330e7c07187b10f7a10bc1c78467003208ec01887370d1617642ea82d1075a1034207835b017a090441986550a520a8434f84d70bf100c601887b1085e1ac439485c713ce093402540198f621ef4233838f006207f421780350d621ca42e3824d00321d8c025c22b109100663d8842f0f7a1ca42e1839f0b8e065436d86b108ce0e3c01882f9040a268c11689890f520acc00c84af0e7604141a740358e6e1a2c2ec85d505a21034207810b06b60a0a018c39f01c600c439e86b50e760e3c03e87b1085e0e8c21788910c6900c63d887bd08ce0e3c03e842f020200c41d182ab065e246a018c7b1009e01f408087bd08ce0e3c1cf842f0baa157427e84ff05aa012c0a4863d0f7a119c16885d50bb20e3c217898d072e1944397872906b61a2c207810b106619140188709074a00d406d80be8063157427987bd08ce0e3c1cf877d0f020aa41d1869f00620ab402c85290bf209e43af41018f7a119c1c7842f0d621ad4345872f0b86171c06ec195081e037420683330bb21754168810b06b620fa03ec7b1073e013c03e80e389361eba03ec07d0f7a10bc1c784670f661ea442286b110f61ad434586dd0e5e103c25785c30b8e04040ca80e280fb10bc39d8891026601f43d74133873e171c0c185bd00b2278a03ec42f0f7a1cec44889af0a3a171c2e181950d8e1cf435a838f08ce1034207833301ba25a4304407180aa127a027c0710f62013c3de839f03061ebc233807d02aa0e7c099415585321c3a03ec7bd073e060c3d78467085e100451688d50f5a055414c40718f62013c3de839f03061ebc233842f00e2137c10e868711aa0a64233838f0e762244363877b0f6a1d8c1b6807c843b1dec03887b1009e0ad43de839f03061ebc23382e90f221c3c0a687b503aa1cf43a4867504390ba6233842f04760a6439d88910b8612c439e86b5071e0ba41d183390e850a662dd891a80e31ecc027850b0f69013e3d887bd073e10bc027805900e2054c3d688d5071a14242de863f0d7e1ebc2ea8991079d01c644482eb116a23e4281857f0809013e17e82fb0f62054c27987bd073e10bc02c87ad0f6623541c685bd0f5e01c41e782d502d227cc4d783970ec60f04397804f05320d5a15ac4df0f621ef41cf842f061e0ad43d7838f08ce1d24102877b00aa1ac435a81cd07821cdc345872f09ee175428f807c861f07743d8842f02a60d32177c5b10f750ac604b87ba80e31afc468887b0e7a24ac1d282b100e1055639e81550e810ba639d86c70e7a1ad421483a501b6103a15cc99b132217fa15ac2fd05b906ee0dd8a46854f1794007856d11d61ab406782ed02790a262f2856d0b42178c1e588ea80af013c02b883c84bb0ba41c0830e84a716ec4f941558d6a23440aa42518e86171a047c3df0c361ba422f4017854a005c2758689006616fc047824502e20f440cb8a030a69023e00b84eb0d1205840d2819f011e0a1c255408f811e065c4bb4247805a00a424e424594b213aa10ec21d108504ee45a895910da15bc09d424388c210644b6423f94ce00f2117c3f9045e0e4a112c4a114c9088e016857308c9087e00f825c843700341db4219805a00a44fb420b8462222a0ffc2ef13a903be47086b901de0e2a0f4c7a90ec6144400b87b483c3082c4cb41d9803629240cf8852815301ac11483e1015106c614482b4834f0a9c277419791ca2274356802e832701a407e4163834e002c0b1418f87ee0ef20c5c71b135d061629f853d0c2905fe10f82190f1505f60ae84ec82ab1b841e44047808e054e3d882b90f59050607287b8825b1bdc0ec86fc81cf039c1da41258dee0fbc0ff411d8dee0cf2073c34705a5034e41880208183227443540ad89122292055c3dd11b5028e2f88549065e22b42dd818a80fb10844c685c7081a) (q (ReplayFast.packedGroup 6 0x2411b404f801208e2023c0090f7101160048232808300243c5403d801217ca01ac009104d00c600487ee805700243ef401f80121dca00cc0090eb5005e1fb86f0801f029c1b14009812e1eec00787ab003200242f287e9111a0a9c00485e5002e0552004c0090f22005c0158050803300ac00c8017001223da00cc0410fd228d200bc03d006a005c0ee81e90f8d005e01a87b50032005c3d74019808a00d401580090f2216d416e87bd113e085c115877b029a07543db855f02d618e200bc017008e010200bc409006a025c00c801f002e00c2022c0450b5a0062022c04f006a011401e806f003f1fa40158153003d01be01e8035009e005c2dc8031801205343de87910ef6075421180310f5e119c3da83070e1d013e02280478456227a022c0351469010e2dc87ae803f1ef4004814d0846241c00f4041812e006201ec0970f76003c4fc87aa806b025c04f40318f6200ae01882b0803f00243c8877b03aa072200bc3df12b900260048035009e0ac2004c0090562003c3d583f10ec600d43da85110f52142c15e87b28013002404b87bb02a6003c01a85bb002e1dec3d687b50ec61eac00f85b5008e1ef44fc87a913fa1d2439e88d10a85007e3d880350f6a16ec3db80090f5a025c3dd815304761ebc0b38395003e1ea42b284370d7e2244363886f081e14f406c8250803f025c3dd800f0f561ec401a87b50b761edc3f483f50f7a157c1b486f113e5006e0a5819a801300243d9850b006a1ed2004c1c10012002c163801b045e277a00dc009058e00d4152806e801300d400b801f054a00244fc801b012a00ac09182f50ff9006e1ef89d68013007c00d815b13ea061c0048035002e05e412581a909d5006e00d83df00420b3c04784e88037007c2de87af0b621eec01a80170b6e0a9400483df00361ba401e823f012a0fac034811d044a0964125814b129a00d43de85bb009e1b341b4876a803f00241ef80350b76005c00f89b90d8202ac1dc83b70082006c22580fb08a216dc112802d031a0a541254041803e26e402080211402007c50780170415007e1ef803510aa0f5c1b782a505e900261ef80350012010c02280ab08e5002600f85bd0012123c08f8854806b005c0e080ed010a14e401a809b013213a427582cf058e1a2405783df01ba092c05b8a3708ba0f0c1db40b7806a03b40428539013607042758689002e026427482c7015e037412585b1111a16f406480b681bb0f441488370816f0f7c004804310aa02dc25a83b6815f091415d821902e9026e04285bb013500d604285bb006a026e4f982ee806b021429c80ed0382026427484eb059e0b1c22c81a502c209941228035126102162de85b7012e07040788099002a074c076801701360f7c1e883870686021404480d10942046408f80af03e2214a04dc1c101e203b400b8155027e0b1c3d780970f7616dc04c801503a60aec10c8165037605d41a8824510a615fc27e82f30056096404d80dd015e03ac07a824a81bb037408440f181e229aa0aac4cf099103c62db87bd03a61ec400b877b01da025c3dd836908ce03c40e085bb04621d8c3db888b039a0d543d640f18b7603b404b87bb03a6070400b877b07f225743de87b70f661ec43b1846706d207342ae83550a2e1eb445a87a881db16c404fc09f0f7503763978675002e070c3bd80dd039a1d8a06ec2030d461eb2047c34b053901061ef81aa802f16f42db8016806b03ec1384017802e0bba00fc0ed01e224c200bc01f03a61ef400b87af0b7600d423387af0f7a27cc437873b0baa20443db87af08421ef44ad87290e6e26143da40359006142c402401f83820a9451a801783a617043d787bd0382007c04c85bb008200d415d81710cb60b1c00b85390aa6230c03180c90f6207844cb842100e6036c071824d0b921cbc468852d0f5900d60e085bb01760374047819703fe14d400b81710aa6202406680e2803f16ec3d787bd03a6094c02085c102121ca40fe823b003e054c3d884210f5a0e5401a4109931a1ec200fc1c107be023c00f889d0ade14d427d8342811f07044458287050a081c0aa802e803f0aa40e0810900260f7c446888b0402065c27f8171019a023c169801f03e9023e0e0861b011e087c0fac4d101c507c634489ff0495074e20881c18b62006600c87ba832b0f741db418384520c7c22d81f482df1c6438b88910e6e185c2ea40bf85a202fa0aac2f105fd05261f98229072505064e681f682670e242f48348807300e410d410b8b1612e42c641078a5e14c426c833106b20a5c18e41018b3a1c5c32683cd107d038e082824a81bb0dac19340998de20fdc1fa82cd09da026406e815d046a038a06ec0990de20fd41fb82cd13be22f4461806d0776186411b81f6813322f446182cd01ba0264080856d1482277c27e88ed005e01b417283be813322f42a488c30a9e0b3424980dd0202277c0368447077616fc078810504c2081c1438098820b06f40c641018de20fdc1fa82cd09da057411c40e3913e050206ec1af059a124c27688bd02e2124437883f7002605b4036800d057e008206dc20d0d2503562b5858c819f048c18d40bf8e421b8402c897f050501be44583df00de0ee40f884ec817b0dd41db40818dbe1cbc39e8080814b0b3c23540a38a9e21e40af845280fb0f8c03e40a1806615ac0a3407d85d6) (ReplayFast.packedGroup 6 0x1eea02bc0790a590156287879e807f0fbc188403b81ca017200ec38f1349001e2d58047007612a4024854f000e1eac01f841d00aa167400e82e280ab0e3c38c887b08ed00ee25480490a9e00ec00385b10f7a05343d584e905561ec41c78873083a24d2024c027008d00fe3d8803b808e16b43de802701560b842d8854f0bde001c43c84e9014605440e682ab095226b43d587b70f221d8c1c781cf00761eb405c874912760154259403b8ec613a4155815108ea00ec35f899b05aa249c0b08519025e0e243d4403b871e21ec33386c702060e9c4af805b049e015a013c5150f6500764d682270886060c00e84a2800f16ac2d88007004e23da001c0030536037a013c5ab004e113c2f7803f0d1a0f6c270803b00920c8c369854f032e06fc263403b8d1a113c03e803b09ca01fc03488aa80930f6c22783b5105e02b415181c105e900fe227803f07e6012405e8322809312a41f985ef089e01941c484cb026e04d4455817908f600b41b9819a807f16c42d68027000e00ec191854f08f6070c2548047135a00fc3bb87f30f4e209440f859d072a1354505403f8b3a1c5c39b8157123500ee2f7844f07de01d2013c5ab089e001c01f83f3004e17bc2d880650712132c09b8135115611ec0f4826d12ce06740d282c1068a0d9c2c7805f0d22053a013c047007e009c3e885130076205a013c03f089e01dc1f980bd000e113c01380490eda144c3b240778b62053401f87bd07e6113c05e80070b621a7425485ad07e6113c03b83b7009316c4003869d0bde027c0248069115611ec126896703ca19942c58737032101de0f186370ed100fe227803f07de17bc03ac389053e132c07983b6807f16c403a803f008d01d62f7844f0d1a0f6c07580750a9e173c22c887880eb0f6c22783b50bde039c1518144807f0534003809f0b3a1c5c39b883b0ca60fa42544007800e0c7c22b8047007e04b40888696807f16ac003831f08ae04441318047014a0244070803f09521ecc3de87490f621e443d681530b3a1c8c13e827b072a1c6438b81db0c9a1b1c46688330a9a13d403a807713520a6c32a824108290246003826b04d2008c003831f08ae04441318047014a17bc25480eb07b6167438b8737119a02443d987a90f7a1d243c887ad04f60e54326852d1336076c16c807681230fa43de400f8b3a1c5c39b87bd02a61c3a003c5ad0b56038402380a5000e01ac19683f7066a248445f800f028211540ac83b9058202440b18a0f10da1dc20b1c7bd013721d40b140918b620532007c0070c5e0382003c0e1000e0cd445f81650282115400783dd07720b040fd809b02b2024443083d5132e0b9c08f8166801f05940a080e1000e0cd402380a50f7a167438b8737119a05543d6855d1336263c0074165800e03840ca80e1000e0cd445f8047014a12a41db83bb06061ef43b884fd0aba21d40aac5ff0baa119c3f3400781c222fc003804702761dc2007c18f0f61001e0708047014a001c0a083b3075e004c3de859d0e2e23343d6830d1335001e00785b10156038402380a50952167438b8737000e1ef40a9891a800f233439b806d0976004c0aa81b5001a001c0b88927048613fc16a855d133217543f9415582aa0afc0b2409b83f6056404d418f88ce246a070c04701c21a5a0b1c8730a561f9a096c06b031d044618f82630ab20b3c0d383ba801f17bc23d800f0aae22ac2aa806d025a058c0fd40a5808e089c088845700d6063c02380a50d2d063e164818e8223011c088831f065a089a088c82d008d043e088810e836b0b040da412b82560f4a0f8ca0d118507a61fb83b483ab0f9c2608a4c83a70e542ff82d108260b7c1b0886483a3271429641bf891201fa0cdc389037d01fe2f785cf07b61a341da80f700fe232401183890ddd01fe34680f707b617bc1eb8495033601fa0e6c89d0d5a00bc1c18a5d0b19072644e84fd0d5a1a1448782ed1081070e36a80bb129e13ac0d284590042047452d8219077e072c017889d070616320e0c3db09c2065a0dfca090b1d06ee1148430835712f42c540f581ea03ec010405789b2015a0d4c27f0c41031e06380a680af136c02b419b81d60c7a0bac4eb0cb215b4274815d02ea13f40cd88630b1a0c04359414b89d628dc0a5892f0042031412540e5858a13a206cc28502e6013c107408f811e007a025c7630b6616ac0d4804b01ca177406c804b0a7222d41d58659033605cc24286b308c906a62d585b30a721d8c0d480d9033715e40cd84fc835316cc2d581a901b327cc06c41a98ec614e42b684fd0d5a13a4242890f060211920cdc3650335012e0d885790bbe012a0cdc485044501ee03d85f8831b143c3b741878cfe06fc12d417f826e03ec26240db8412036a098c229026105e620484a482d710242df416788121282003c409000d0596204832682ab102419540cb81961eba063c0c70f5d050622487ae827f121c3d7413d89061eba08cc4810f5d03ee22287ae81eb11043d740f1887e1eba050c5490141002e005824481db04f417b40eb803a0de2044c3e1011103962ef857a80470fbc011405b871e016a06ec3f303a100fe22b803e8173123405c40d98ec200d205bc2a3083d02ae0728046814f10643d740098012050204fc00902fd026e00489b6812f0024203409580121e4a047c00913790216004840280df)))) (q (q (ReplayFast.packedGroup 6 0x12ec010832500be007407585c30a7213a4155806387461eaa02fc0f5027e031a02cc2e1001e01142ce8719112201f402c89f3135e03ac3db800b8f7a1cac074859d0e321c5c39b86230f2209543d687ab00160e3408082d10ac606040834059808a0e242b581690d5a010c07585c30a72035403f83a8809f0004170800f07120ff411480c1042600a409a8a3d010e09cc4b880b1098a017420d82e5058605a427e89f30aba012646b87bc808b0fbc022804900260974081804e80a30fbc1c4802b02e224bc1f680cf098a03444bd404f87de0e2407880b9005604fc497404980020e241f781c503ce03040b8802b001a0efc37b854b14360352007c00105c2003c18a85b30092013c018853902ea27ca027c00f0b660c541708099009b27cc020403180621672024c01f05c2003c18a804b00831c6c084400f8082003c0248041001e04ec1704041800200f41708041009a167438c871710f6224439b88950a72013c50884e9090a0aac47088bb060224544b2404f8ad605a4356858b0b12072c1c28199061101360208049807a0b84175839d0b3a1c644488a11112a14e40dc812a808300f417082fb013204ec2ce87190e2e1c8444887370dc201140208049135e27cc2e287b701d21e4412a87bd0f62054c4b2843305a215840944049800215ac0f381690d5a05c417281a3001a0c1418083b8808b000404c806b0452084c36c404185c204ec2ce8717119a1cdc38c889101321d743a387550ea61d3c00582af0272095c03a86f50c2a10ec3ac403993ba000201ac00104520dec196806b02ba03cc27883bb058e020a019c49f0f5500c638c8891002100ae00083ef0071007e0ee800080370bb40414011931a170c21387d6801711fc4f240018002023c4d680018002011a002c56d09fa17a408d813301da27440d8400180b600042db80bd0ec5000e21087d680031ef402380110476002c002801b013e13cc000805b0006006604e80690f55000e0018035003e00640158031087a0102001c01d0066167423a87190e2e1b1c39b88cd0c9a02ac209852b05a214b44cd800305060164419400b800a006c000800b0066013c3de804714861c8c38b8273119a0742019c01d0062037c3b4874f0fa6109c49e400b813e001400d8001013a1ef40238a430e321c5c39b88cd00160ae406f400b80ee0142002c01b0092027c2798001009a02640058045000a00cc06b805e806700cc3de405f8132230c4a780ae800b026400a80048067011c51087190e2e22443b1805b0f5201e4124807b01221eb2002c033026a0012019c0bb113a0fcc05981371186214c0108a37033e07640d5817a8017012400d809f009a002c0088033050e013c109821113be0b1c04640338092027c026801b0016004406c85bb0176000444e802f09fe13f41c1817105da07644ef81050042072406480630a72265c03980db049609343de8033006a00c42e289950a5900ce521872b0e2e0cdc06f40118092027c00080330205002e04c83f30022253c275800b0106073402f8135115d00160148099002a105c1f98853000a048c06e401b808e0124026809f0002006c3b1859d0e3201c402d401b91ca02ec1ed8377011200a424681d507aa048408a86c10066001400d815b0dee0474010810301ee0442002c4eb000a1612044c3db06ee239444e802f06e224bc019810301120384461855300c60472070c1bd10c613fc0db84eb0b1a05840d284bd02210226472802f10c62274008810b0111027e170804680ef01dc3d5407180e21eaa040c093050e0842038c87b00e211b2000ca6b008e16743b1800100b50136023804d0f61014624f8766809b1ef402d804d00a213cc02a859c80a30144535879080f7061430a842b0b8501de213838f0b3a01dc0f5405983ae01ea02ac4210e421b8438b8737114e119c2ea82d100b225fc382816f010100ce01986891159013602387bd0f6201543d5805100b61e442ce87630e32224421785c70e2e1cdc39086e112fe016443d86230476077c3da85bb0f6e24b426a855f130e1c3404f804d05060e4435081ad1221015602a8046809b268c0268118813f1c6438b88910e6e268c087405593d603842ce87170e6e014402a809f0b76039204fc09f01cf143c28c87c8813f27a40c68049059a0cbc028859d00aa1c5c39b8719112204bc0fe809e81c306344f5805101ce143c07040e780920cfc1d8859d00aa039c2dd87190e2e224439b812f8a1e268c40c8787021f0924026810f0c29039e0fe859d013f29ac38b873708ce108404f40e581c2039c4c280e48233092430a41138a7222c2088c24b09c60cf2087c2810c2e17542eb846f0351001e00384988207001c0b540f3800e1c7a075c0070595039e00388c081cb001c411403d800e00f201ac00700690386003881c81bf001c3f840bf800e09ba052c87308ce0e54052854c817b1674000c71900021e4205cc0f1098a044c053804306d6258c1da40ad8d061ec203cc7a900f21eb2055c8cd0e6e0e5423a85ff0c9a104c1688704814b000c0e940a38e2e0e5423a83130d3d02464668737072a0244087852a813f02fc439403f871200fa048c73700f210ec2ff407f8712051a03cc8cd0e6e0e5429585ff08260b6c0d9870480ef01c438c40758ad6010c0fc84fc80d3167424f871880cb046415b405b800e) (ReplayFast.packedGroup 5 0x18c27e872f05aa23442a687b08037002c416800f042e006c170402782ee000200ac001001620b40128035002e0dec1968149015200540af80f3017e025c09884e70391009634b800b001e20b410b87710037030425d828b08c5003e005882d00020b840058217044e003c013802d147200f400a801b08c60dc406d813502620094461803b0041006e0008a390ade0a4c27e801b042100f60008a3907120ff406082c3026a021c02e80b0801f0004170800b042e003c11387bd007a009c01686270092005402288c303e2139c03380b502da0212024c001042e189c016805b044e13340d784bb0182034c0b98463010e045c12681f3039609cc058815302262942007c00105c2002c10b82270d4a061c14989710116224c007400b80b6002c1714045807a10e407740438a321efa017c0a30fa500a63f180550fad000e2138002801f000412d867f02e222cc02e899c80170b840078133001e0e241708045009200a429c800b002601bc2ce872b0e32093444885c300861edc030802f009d018600088c306160182021c0290a7201242ce87191122170c0758042801700a429c80490016167438c889100c703ac2e1400b8002003c1c4804500920b84014803707fa018c29c800b11860b0c09b806701f61cac12680fd0c96032a031c539029a018c07580690b85018e000854b00ce04dc2a48539051e0b840bf80fb027e04f42658587031209d4190402985c2003c02c8103005100be44880eb135d00a600082e1009200a42ce87170e6e01140378013001e01641c4806500161ef4266802d061628e4387802101ea032c2308981014d00a6170800f00b20124022814d006e00a4038802d890a0002014c001001e0ff4170803700b20124022838900e6133427484eb05860084155815d005e0074014841b0b3a1c6443d80628053000409b805d098a00a40e5858d113a1aec06180b103da03f2014c02d005205e2017c17f027e04f444e8a4f005d01ce0a68071801603ac4d780698e521ef439b83e8801727cc2ce87190f6e224400585c280b30e242b580d502d201fc43183a8809f0b84024800f00ca002a024c2e1001e0114027810300b100ae1c4805f0b1a157444e813500e200ac20d8048805700041f7802b098a05642308069124101c6000813507de1bdc09684c50042118408f819300d3093445887bc80bf00040358a1b106d0166000838907de03c413b802b13ba0ed4011815900de02e4164809506be04fc0d08496809f00041c4804f01aa04940d0819f0129013e00083ef04ee152a022c001001e0e24170807d008a013c009859d0e3221ec448805901421214266830b0182)) (q (ReplayFast.packedGroup 4 0x1a5c00982e100820fbc12e803500a101060058009044e003c02640358836062a00dc01f0b85001e016819700fa0a1c0498081091a00d410a88fd000e078400d80e2807b0264171403b8ad6028419780b709f900e600487d30e9a015c3bf401f8672007a01bc4270015002600285b7001100060be8000801b0034000403588f20002019c0f90001007e00f87428057097c00040278c520002012c06d0001006e0f78000803307dc000401782b2000200ac15d0001002602d8017000a006c04e80e700320054004882d0b3a1c640198a6a8033000400d8005002e00b402285390aa229ac2188217008100260008015090a01ac05d825f0011005600082290376189c2a880150399005e002801b14d6009441680170031009600084cd0375006e02d8697004a002c00d802b105a1dc40758027129100ae3b8800100d600941c483fd000a017c0e280390dee113439a896100b216342c9815913e6227425f84b50056033435d8273024d009e29c805913e5009634b87bd0016006c41682fb000a08ec3b884f3006e026c2ce87190e2e1c843638737119a1b840aa80ad03660d4c3d880a50f59006e00080050ee2030400ac2871479003e2dd8004801729ac002c00b044e007c0058015042e003c012882d004e1eb402d83150036039c02580050ada) (q (ReplayFast.packedGroup 3 0x4392800f05c2003427980310006167429c8719005213a443d814280030034170802d001e00242798005007629ac11385b70b3a1c6443d8891000227bc00880070026170c29c84e903920aac07f810d005d004e00780ea80230004006800f000a16dc004822714d600b4018853900890006004800d05c2003c11380050076167438c889114d600b426680c1097600ac0108287018a038c00a89270002052c4bd803306020c0c29c80cf0021003e170803d001b0024007800d038e089c01b818a801b1a5c004801305c2001401a806f00820fbc1c4803f038a0b240158027003200940068017004500d60048227001e) (ReplayFast.packedGroup 2 0x8e016c00180070012000439280050476167438c887b1122002c213838f093e11b436883a30962014c00f4007801e010a001c0050b6e0034170802d099a008406b80010016000c194800f003a002439280050476167438c871710f622444668007084e0e8c00d84b0800f00e43f140038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h64 h84 h96 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u120 := (R (R (R Z4098 u32 32) u56 56) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1345 u59 59),Z2269,Z3327⟩,⟨Z501,Z1553,Z2409,Z3595⟩,⟨(R u7 Z688 7),Z1826,(R (R Z2643 u113 113) u116 116),Z3817⟩,⟨Z1019,(R u120 Z2043 120),(R u120 Z2888 120),Z4067⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4159,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u20 Z1389 20),Z2332,Z3382⟩,⟨Z532,(R u1 Z1659 1),Z2432,Z3661⟩,⟨(R u71 Z729 71),(R Z1878 u5 5),Z2703,Z3863⟩,⟨(R u70 Z1097 70),Z2124,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4085⟩⟩,⟨⟨(R u65 Z396 65),Z1440,Z2357,Z3437⟩,⟨(R Z602 u5 5),Z1721,Z2479,Z3719⟩,⟨(R u1 Z802 1),(R u70 Z1938 70),Z2770,Z3885⟩,⟨(R u71 Z1155 71),Z2183,Z3158,Z4103⟩⟩,⟨⟨Z453,Z1513,Z2382,Z3545⟩,⟨(R u6 Z644 6),(R Z1772 u3 3),Z2547,Z3762⟩,⟨(R (R Z892 u66 66) u84 84),(R u7 Z1978 7),Z2820,Z4049⟩,⟨Z1286,Z2253,(R u125 Z3253 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1354,Z2276,Z3335⟩,⟨Z507,Z1578,Z2413,Z3613⟩,⟨(R u7 Z697 7),(R Z1846 u116 116),(R u52 Z2650 52),Z3830⟩,⟨Z1043,(R u120 Z2054 120),(R u120 (R Z2906 u116 116) 120),Z4072⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1404,Z2336,Z3388⟩,⟨(R Z553 u44 44),(R (R Z1687 u105 105) u113 113),Z2439,Z3675⟩,⟨Z746,(R Z1903 u69 69),Z2712,Z3873⟩,⟨(R u70 Z1103 70),(R Z2142 u58 58),(R (R Z3104 u116 116) u122 122),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨Z421,(R Z1454 u61 61),Z2361,Z3446⟩,⟨Z612,Z1730,Z2485,Z3735⟩,⟨(R u65 Z821 65),(R u70 Z1950 70),(R u120 Z2780 120),(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R Z2195 u44 44) u59 59),(R (R Z3182 u61 61) u64 64),Z4107⟩⟩,⟨⟨Z460,Z1525,Z2387,Z3566⟩,⟨(R u6 Z653 6),Z1778,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3773⟩,⟨(R u20 Z905 20),(R u71 Z1994 71),(R Z2829 u56 56),Z4053⟩,⟨(R Z1294 u58 58),Z2257,(R u120 Z3298 120),Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4148,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1371 u89 89) u123 123),(R Z2300 u61 61),Z3351⟩,⟨Z516,(R Z1583 u96 96),Z2418,Z3635⟩,⟨(R u7 Z706 7),(R Z1851 u116 116),(R u52 (R u20 Z2657 20) 52),Z3840⟩,⟨(R u6 Z1073 6),(R u57 Z2072 57),(R u120 (R Z2910 u116 116) 120),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z368,(R (R Z1422 u84 84) u96 96),Z2342,Z3415⟩,⟨Z576,Z1701,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨Z766,(R u6 Z1914 6),(R Z2724 u61 61),Z3877⟩,⟨(R u7 Z1129 7),Z2158,(R u125 (R u121 Z3138 121) 125),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨Z433,Z1487,Z2368,Z3475⟩,⟨(R Z627 u69 69),(R Z1741 u66 66),(R u57 Z2496 57),Z3743⟩,⟨Z845,(R u7 Z1965 7),(R u120 Z2791 120),Z4023⟩,⟨(R u57 Z1225 57),Z2214,Z3211,Z4112⟩⟩,⟨⟨(R Z469 u66 66),(R Z1533 u96 96),Z2392,Z3572⟩,⟨(R u70 Z668 70),Z1789,(R (R Z2593 u116 116) u122 122),Z3799⟩,⟨Z939,(R u71 Z2003 71),(R u120 Z2839 120),Z4058⟩,⟨Z1309,Z2261,(R u120 Z3307 120),Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4153,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u20 Z1377 20),(R Z2324 u105 105),Z3375⟩,⟨(R Z525 u67 67),(R u1 Z1650 1),Z2427,Z3645⟩,⟨(R u71 Z721 71),Z1866,(R u52 (R u20 Z2667 20) 52),Z3859⟩,⟨(R u70 Z1086 70),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4081⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1427 u84 84) u96 96),Z2348,Z3425⟩,⟨Z590,(R Z1716 u2 2),Z2469,Z3713⟩,⟨(R (R Z786 u72 72) u96 96),(R u6 Z1924 6),Z2753,Z3881⟩,⟨(R u71 Z1146 71),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3148 121) 125),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R Z442 u2 2),Z1499,Z2374,Z3517⟩,⟨(R u6 Z635 6),Z1748,(R u57 Z2505 57),Z3756⟩,⟨Z876,(R u7 Z1973 7),Z2796,Z4027⟩,⟨(R u57 Z1232 57),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4116⟩⟩,⟨⟨Z484,Z1547,Z2396,Z3579⟩,⟨(R u70 Z677 70),(R Z1798 u67 67),(R Z2620 u59 59),Z3806⟩,⟨(R (R Z949 u67 67) u84 84),Z2016,Z2849,Z4063⟩,⟨(R (R Z1319 u89 89) u122 122),Z2265,Z3319,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4140,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1346 u59 59),Z2270,Z3328⟩,⟨Z503,(R Z1555 u32 32),Z2410,Z3596⟩,⟨(R u7 Z691 7),Z1827,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3823⟩,⟨Z1022,(R u120 Z2045 120),(R u120 Z2893 120),Z4068⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4160,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u20 Z1390 20),Z2333,Z3384⟩,⟨(R Z550 u44 44),(R u65 Z1670 65),Z2433,Z3663⟩,⟨(R u71 Z730 71),(R Z1900 u69 69),Z2706,Z3864⟩,⟨(R u70 Z1099 70),(R (R Z2138 u44 44) u58 58),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4087⟩⟩,⟨⟨(R u65 Z399 65),(R Z1450 u61 61),Z2358,Z3441⟩,⟨Z607,Z1722,Z2482,Z3722⟩,⟨(R u1 Z804 1),(R u70 Z1944 70),Z2771,Z3886⟩,⟨(R u71 Z1156 71),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4104⟩⟩,⟨⟨Z454,Z1514,Z2383,Z3550⟩,⟨(R u6 Z647 6),Z1774,(R u52 Z2553 52),Z3763⟩,⟨(R (R Z894 u66 66) u84 84),Z1979,Z2821,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z1291 u58 58),Z2254,(R Z3262 u123 123),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4145,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1356,Z2283,Z3337⟩,⟨Z510,Z1579,Z2414,Z3620⟩,⟨(R u7 Z700 7),(R Z1848 u116 116),(R u52 (R u20 Z2651 20) 52),Z3833⟩,⟨(R Z1051 u69 69),(R Z2059 u72 72),(R u120 (R Z2907 u116 116) 120),Z4074⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1405,Z2337,Z3390⟩,⟨Z557,Z1693,Z2450,Z3684⟩,⟨Z752,(R Z1904 u69 69),Z2713,Z3874⟩,⟨(R u7 Z1120 7),(R (R Z2143 u44 44) u58 58),(R u125 (R u121 Z3132 121) 125),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z424,(R Z1475 u89 89),Z2362,Z3469⟩,⟨Z613,Z1731,Z2487,Z3737⟩,⟨(R u65 Z824 65),(R u70 Z1951 70),(R u120 Z2782 120),Z4020⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2201,(R (R Z3183 u58 58) u61 61),Z4108⟩⟩,⟨⟨Z463,Z1526,Z2388,Z3568⟩,⟨(R u70 Z661 70),Z1780,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3774⟩,⟨(R u20 Z907 20),(R u71 Z1997 71),(R u120 Z2833 120),Z4055⟩,⟨(R Z1295 u58 58),Z2258,(R u120 Z3301 120),Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4150,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1372 u89 89) u123 123),(R Z2301 u61 61),Z3353⟩,⟨Z519,(R Z1584 u96 96),Z2419,Z3639⟩,⟨(R u71 Z714 71),Z1852,(R u52 Z2661 52),Z3841⟩,⟨(R u6 Z1076 6),(R u57 Z2074 57),(R u120 (R Z2911 u116 116) 120),Z4078⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1423 u84 84) u96 96),Z2343,Z3417⟩,⟨Z578,Z1704,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨Z769,(R u6 Z1915 6),(R Z2725 u61 61),Z3878⟩,⟨(R u7 Z1130 7),Z2161,(R u125 (R u121 Z3142 121) 125),(R (R Z4095 u32 32) u96 96)⟩⟩,⟨⟨Z434,Z1488,Z2369,Z3477⟩,⟨(R Z628 u69 69),(R Z1742 u66 66),(R u57 Z2497 57),Z3746⟩,⟨(R u20 Z847 20),(R u7 Z1967 7),(R u120 Z2792 120),Z4024⟩,⟨(R u57 Z1226 57),(R (R Z2217 u105 105) u123 123),Z3231,Z4113⟩⟩,⟨⟨Z474,Z1534,Z2393,Z3574⟩,⟨(R u70 Z670 70),(R Z1794 u67 67),Z2594,Z3801⟩,⟨Z942,(R u71 Z2004 71),(R u120 Z2840 120),Z4060⟩,⟨Z1312,Z2262,(R Z3313 u96 96),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4155,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1378,Z2329,Z3376⟩,⟨(R Z526 u67 67),(R u1 Z1653 1),Z2429,Z3651⟩,⟨(R u71 Z723 71),Z1869,(R (R u52 Z2668 52) u56 56),Z3860⟩,⟨(R u70 Z1089 70),(R u57 Z2081 57),Z3052,Z4082⟩⟩,⟨⟨(R u1 Z379 1),Z1428,Z2351,Z3427⟩,⟨Z596,(R Z1717 u2 2),Z2472,Z3715⟩,⟨(R (R Z789 u72 72) u96 96),(R u6 Z1925 6),Z2758,Z3882⟩,⟨(R u71 Z1148 71),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),Z1500,Z2376,Z3519⟩,⟨(R u6 Z638 6),Z1751,(R u57 Z2506 57),Z3758⟩,⟨Z878,(R u7 Z1974 7),Z2797,Z4029⟩,⟨(R u57 Z1234 57),Z2250,(R (R Z3237 u59 59) u61 61),Z4117⟩⟩,⟨⟨Z490,Z1549,Z2398,Z3589⟩,⟨(R u70 Z679 70),Z1799,Z2639,Z3811⟩,⟨(R u52 (R u20 Z967 20) 52),Z2022,Z2850,(R (R Z4064 u32 32) u96 96)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2266,Z3320,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4141,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1347 u59 59),Z2271,Z3331⟩,⟨Z504,Z1571,Z2411,Z3602⟩,⟨(R u7 Z694 7),Z1830,(R (R Z2646 u113 113) u123 123),Z3824⟩,⟨(R Z1027 u5 5),(R u120 Z2049 120),(R u120 Z2899 120),Z4069⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4161,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1391,Z2334,Z3385⟩,⟨(R Z551 u44 44),(R u65 Z1673 65),Z2434,Z3666⟩,⟨(R u71 Z732 71),(R Z1901 u69 69),Z2707,Z3866⟩,⟨(R u70 Z1100 70),(R (R Z2140 u44 44) u58 58),(R (R Z3101 u122 122) u123 123),Z4088⟩⟩,⟨⟨(R u65 Z405 65),(R Z1451 u61 61),Z2359,Z3443⟩,⟨Z609,Z1725,Z2483,Z3724⟩,⟨(R u1 Z811 1),(R u70 Z1947 70),(R Z2775 u56 56),Z4017⟩,⟨Z1158,(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4105⟩⟩,⟨⟨Z457,Z1516,Z2384,Z3563⟩,⟨(R u6 Z650 6),Z1775,(R Z2566 u58 58),Z3767⟩,⟨Z898,(R u71 Z1991 71),Z2823,Z4051⟩,⟨(R Z1292 u58 58),Z2255,(R u120 Z3295 120),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4146,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1365,(R Z2297 u61 61),Z3339⟩,⟨Z512,(R Z1581 u96 96),Z2415,Z3632⟩,⟨(R u7 Z701 7),(R Z1849 u116 116),(R u52 Z2655 52),Z3835⟩,⟨(R Z1053 u69 69),(R u57 Z2067 57),(R u120 (R Z2908 u116 116) 120),Z4075⟩⟩,⟨⟨(R u71 Z313 71),Z1411,Z2340,Z3412⟩,⟨Z574,Z1695,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨(R (R Z760 u8 8) u32 32),(R u6 Z1909 6),(R Z2721 u61 61),Z3875⟩,⟨(R u7 Z1124 7),Z2154,(R u125 (R u121 Z3136 121) 125),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z425,Z1481,Z2366,Z3470⟩,⟨Z618,Z1733,(R u57 Z2490 57),Z3739⟩,⟨(R u65 Z830 65),Z1958,(R u120 Z2783 120),Z4021⟩,⟨(R u57 Z1220 57),Z2203,(R u125 Z3193 125),Z4110⟩⟩,⟨⟨Z466,(R Z1528 u96 96),Z2389,Z3569⟩,⟨(R u70 Z664 70),Z1784,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3778⟩,⟨Z935,(R u71 Z2000 71),(R u120 Z2837 120),Z4056⟩,⟨Z1306,Z2259,Z3302,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4151,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1374 u89 89) u123 123),(R Z2302 u61 61),Z3372⟩,⟨(R Z521 u67 67),(R Z1585 u96 96),Z2421,Z3641⟩,⟨(R u71 Z717 71),Z1858,(R u52 (R u20 Z2662 20) 52),Z3854⟩,⟨(R u6 Z1077 6),(R u57 Z2076 57),(R u57 Z2926 57),Z4079⟩⟩,⟨⟨(R u1 Z373 1),(R Z1425 u84 84),Z2345,Z3422⟩,⟨Z579,Z1707,Z2464,Z3710⟩,⟨Z772,(R u6 Z1918 6),(R Z2726 u61 61),Z3879⟩,⟨(R u71 Z1139 71),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3143 121) 125),(R (R Z4096 u32 32) u96 96)⟩⟩,⟨⟨Z437,Z1490,Z2371,Z3483⟩,⟨(R Z631 u69 69),Z1746,(R u57 Z2499 57),Z3747⟩,⟨(R u20 Z856 20),(R u7 Z1968 7),(R u120 Z2793 120),Z4025⟩,⟨(R u57 Z1229 57),(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4114⟩⟩,⟨⟨Z478,Z1545,Z2394,Z3575⟩,⟨(R u70 Z673 70),(R Z1795 u67 67),(R u52 Z2595 52),Z3803⟩,⟨(R (R Z945 u67 67) u84 84),Z2005,(R u120 Z2841 120),Z4061⟩,⟨(R (R Z1317 u89 89) u122 122),Z2263,Z3317,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4156,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u20 Z1383 20),Z2330,Z3378⟩,⟨Z527,(R u1 Z1655 1),Z2430,Z3654⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),Z2700,Z3861⟩,⟨(R u70 Z1091 70),(R u57 Z2083 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z383 1),Z1430,Z2352,Z3433⟩,⟨Z599,(R Z1718 u2 2),Z2475,Z3716⟩,⟨(R (R Z790 u72 72) u96 96),Z1926,Z2761,Z3883⟩,⟨(R u71 Z1152 71),(R Z2169 u122 122),(R u125 (R u121 Z3150 121) 125),(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z450,(R Z1502 u32 32),Z2378,Z3524⟩,⟨(R u6 Z641 6),Z1754,Z2511,Z3759⟩,⟨Z880,(R u7 Z1976 7),Z2806,Z4031⟩,⟨Z1269,Z2251,(R u125 Z3239 125),Z4118⟩⟩,⟨⟨(R Z495 u3 3),Z1550,Z2399,Z3591⟩,⟨Z682,Z1800,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3813⟩,⟨(R u20 Z972 20),(R (R Z2034 u8 8) u56 56),Z2858,Z4065⟩,⟨Z1322,Z2267,Z3321,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1353,Z2274,Z3333⟩,⟨Z506,Z1572,Z2412,Z3610⟩,⟨(R u7 Z695 7),Z1836,(R u52 Z2649 52),Z3825⟩,⟨Z1035,(R u120 Z2051 120),(R u120 Z2900 120),Z4071⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4165,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u20 Z1395 20),Z2335,Z3386⟩,⟨(R Z552 u44 44),(R u65 Z1679 65),Z2435,Z3670⟩,⟨Z735,(R Z1902 u69 69),Z2710,Z3868⟩,⟨(R u70 Z1102 70),(R (R Z2141 u44 44) u58 58),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4089⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1453 u61 61),Z2360,Z3445⟩,⟨Z610,Z1727,Z2484,Z3733⟩,⟨Z814,(R u70 Z1949 70),(R Z2776 u56 56),Z4018⟩,⟨(R u20 Z1164 20),(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4106⟩⟩,⟨⟨Z459,Z1517,Z2385,Z3564⟩,⟨(R u6 Z651 6),Z1777,Z2586,Z3769⟩,⟨(R u20 Z902 20),(R u71 Z1993 71),Z2824,Z4052⟩,⟨(R Z1293 u58 58),Z2256,Z3296,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4147,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1370 u89 89) u123 123),(R Z2299 u61 61),Z3341⟩,⟨Z513,(R Z1582 u96 96),Z2416,Z3633⟩,⟨(R u7 Z703 7),(R Z1850 u116 116),(R u52 (R u20 Z2656 20) 52),Z3837⟩,⟨(R u6 Z1067 6),(R u57 Z2070 57),(R u120 Z2909 120),Z4076⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1417,Z2341,Z3413⟩,⟨Z575,Z1698,(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨(R (R Z763 u8 8) u32 32),(R u6 Z1912 6),(R Z2722 u61 61),Z3876⟩,⟨(R u7 Z1126 7),Z2156,(R u125 (R u121 Z3137 121) 125),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z431,Z1486,Z2367,Z3472⟩,⟨Z619,Z1736,(R u57 Z2493 57),Z3742⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1962 7),(R u120 Z2790 120),Z4022⟩,⟨(R u57 Z1223 57),Z2205,(R Z3210 u122 122),Z4111⟩⟩,⟨⟨(R Z468 u66 66),(R Z1531 u96 96),Z2390,Z3570⟩,⟨(R u70 Z667 70),Z1786,(R (R Z2592 u113 113) u122 122),Z3787⟩,⟨Z937,(R u71 Z2002 71),(R u120 Z2838 120),Z4057⟩,⟨Z1307,Z2260,(R u120 Z3304 120),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4152,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1375,(R u125 Z2305 125),Z3373⟩,⟨(R Z522 u67 67),(R u1 Z1649 1),Z2425,Z3642⟩,⟨(R u71 Z720 71),Z1860,(R u52 (R u20 Z2663 20) 52),Z3858⟩,⟨Z1079,(R u57 Z2078 57),(R u57 Z2928 57),Z4080⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1426 u84 84) u96 96),Z2346,Z3424⟩,⟨Z580,Z1710,Z2466,Z3712⟩,⟨Z778,(R u6 Z1921 6),(R Z2749 u113 113),Z3880⟩,⟨(R u71 Z1142 71),(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3144 121) 125),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨Z440,Z1491,Z2372,Z3512⟩,⟨Z633,Z1747,(R u57 Z2503 57),Z3749⟩,⟨(R u20 Z860 20),(R u7 Z1971 7),(R u120 Z2794 120),Z4026⟩,⟨(R u57 Z1231 57),(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4115⟩⟩,⟨⟨Z481,Z1546,Z2395,Z3578⟩,⟨(R u70 Z676 70),(R Z1796 u67 67),Z2606,Z3805⟩,⟨(R (R Z947 u67 67) u84 84),Z2011,Z2845,Z4062⟩,⟨(R (R Z1318 u89 89) u122 122),Z2264,Z3318,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4157,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u20 Z1384 20),Z2331,Z3380⟩,⟨Z528,(R u1 Z1656 1),Z2431,Z3656⟩,⟨(R u71 Z727 71),(R Z1875 u5 5),Z2701,Z3862⟩,⟨(R u70 Z1095 70),Z2117,Z3097,Z4084⟩⟩,⟨⟨(R u1 Z386 1),Z1431,Z2356,Z3434⟩,⟨(R Z601 u5 5),Z1720,Z2477,Z3718⟩,⟨(R (R Z791 u72 72) u96 96),(R u70 Z1935 70),Z2762,Z3884⟩,⟨(R u71 Z1153 71),Z2170,(R u125 Z3155 125),Z4102⟩⟩,⟨⟨Z451,Z1512,Z2379,Z3534⟩,⟨(R u6 Z642 6),(R Z1769 u3 3),Z2541,Z3760⟩,⟨Z889,(R u7 Z1977 7),Z2817,Z4048⟩,⟨Z1275,Z2252,(R u125 Z3251 125),Z4120⟩⟩,⟨⟨(R Z500 u3 3),Z1552,Z2401,Z3593⟩,⟨Z686,(R Z1821 u44 44),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3816⟩,⟨Z1013,(R (R Z2036 u8 8) u56 56),(R u120 Z2887 120),Z4066⟩,⟨(R Z1344 u59 59),Z2268,Z3323,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
