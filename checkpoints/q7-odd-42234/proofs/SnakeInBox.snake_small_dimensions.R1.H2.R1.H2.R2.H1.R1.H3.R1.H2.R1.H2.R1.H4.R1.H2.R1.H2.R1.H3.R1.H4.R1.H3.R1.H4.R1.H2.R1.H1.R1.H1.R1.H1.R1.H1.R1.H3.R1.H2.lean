import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754468831420) (lf 286725) (lf 286725)) (node (lf 1342130966160048171) (lf 15301910628) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 48933703852041) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 16107044881) (lf 106114751766697) (lf 106114751766697)) (lf 5436465227) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362575901) (lf 125358687682646) (lf 4362575901) (lf 4362575901)) (lf 120960776315076) (lf 62129722662989)) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (lf 6644392003) (lf 12765570287955625001034) (lf 9372026984762366017742))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 10200743943) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 14832771233)) (node (node (lf 1677893651) (lf 3408153) (lf 1677893651) (lf 1677893651)) (node (lf 4228325415) (lf 128653061865496) (lf 4228325415) (lf 4228325415)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 4093878299) (lf 3375433) (lf 4093878299) (lf 4093878299)) (node (lf 4362592303) (lf 131956697071716) (lf 4362592303) (lf 4362592303)) (lf 122610110881991) (lf 139104127639725)) (node (node (lf 6778363941) (lf 3457393) (lf 6778363941) (lf 6778363941)) (lf 97926681079912863791333380) (lf 51133398294557) (lf 141303419363565))) (node (node (node (lf 6198790635083801870468) (lf 141304224686273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228243499) (lf 15435874311) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 6913024035)) (node (node (lf 47830836387863) (lf 3309861) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 139649252048936) (lf 3825541145) (lf 3825541145)) (lf 132505178579145) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3424597) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (lf 48933972287513) (lf 69826572574827)) (node (node (lf 127005338443943) (lf 3473789) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 14832804045) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62125695688745) (lf 12885426193) (lf 62125695688745) (lf 62125695688745)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 84626873552489231146975240) (lf 3178801) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261800) (lf 126457259802696) (lf 136352328261800) (lf 136352328261800)) (lf 48933972369429) (lf 131407411765419)) (node (node (lf 12819095707) (lf 3277149) (lf 12819095707) (lf 12819095707)) (lf 106115557105825) (lf 14564368537) (lf 132507192090855)) (node (node (lf 101716705222823) (lf 1187973) (lf 101716705222823) (lf 101716705222823)) (lf 118211393151171) (lf 12913148743045081579550) (lf 136904835801273)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15772016811) (lf 15704563818) (lf 15772016811) (lf 15772016811)) (lf 12101460469257547055112) (lf 17248805085)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 16912449553) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5302214727) (lf 130857454854310)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 136353804124246) (lf 8389107757) (lf 8389107757)) (lf 120960574849172) (lf 68726792429645)) (node (node (lf 7084274890716363292816) (lf 3359083) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 111063963566275) (lf 122610379350219) (lf 9372026984762097385646))) (node (node (node (lf 319495) (lf 17249067261) (lf 319495) (lf 319495)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 1153043565163249872)) (node (node (lf 1946361877) (lf 3162395) (lf 1946361877) (lf 1946361877)) (node (lf 170428463513622) (lf 139648178307096) (lf 170428463513622) (lf 170428463513622)) (lf 8781650092566125297862) (lf 132506789388489)) (node (node (lf 4093878293) (lf 3490121) (lf 4093878293) (lf 4093878293)) (node (lf 69823350956063) (lf 128658296356966) (lf 69823350956063) (lf 69823350956063)) (lf 122060287959190) (lf 139104396091597)) (node (node (lf 125355601207428) (lf 3424627) (lf 125355601207428) (lf 125355601207428)) (lf 117111747289283) (lf 68725718556701) (lf 132507192074449))) (node (node (node (lf 368657) (lf 17249018049) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 16107044871) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 1876069)) (node (node (lf 5838725143) (lf 3309863) (lf 5838725143) (lf 5838725143)) (node (lf 4362543129) (lf 119859653066816) (lf 4362543129) (lf 4362543129)) (lf 5839167571) (lf 61030211084387)) (node (node (lf 6375612447) (lf 3359063) (lf 6375612447) (lf 6375612447)) (lf 35738356162593) (lf 14564384981) (lf 62129856897103)) (node (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 16980353181) (lf 9445818464106941382832))) (node (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 14227767313) (lf 62126769446957) (lf 62126769446957)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210760) (lf 3375413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819341483) (lf 138551887888456) (lf 12819341483) (lf 12819341483)) (lf 51133264076869) (lf 129758144315562)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 9445602264933595545760) (lf 16711885001) (lf 140203907735783)) (node (node (lf 128104984289445) (lf 11275378728) (lf 128104984289445) (lf 128104984289445)) (lf 7896134315035445444742) (lf 17114587355) (lf 136904768684216)))) (node (node (node (node (lf 1089541) (lf 210015244501054) (lf 1089541) (lf 1089541)) (node (lf 4094009387) (lf 16644087928) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 14967054497)) (node (node (lf 1450129) (lf 3473683) (lf 1450129) (lf 1450129)) (node (lf 8855301943827363070096) (lf 92369177608216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7449731143) (lf 130857387475110)) (node (node (lf 10671595675) (lf 3547567) (lf 10671595675) (lf 10671595675)) (node (lf 12953559197) (lf 126458467762266) (lf 12953559197) (lf 12953559197)) (lf 52232775720983) (lf 132507057873125)) (node (node (lf 6644097059) (lf 3539307) (lf 6644097059) (lf 6644097059)) (lf 46734412128323) (lf 122060556427466) (lf 62129856946225))) (node (node (node (lf 1368199) (lf 141304358969537) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 14227767303) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 1153043564894748832)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 128108474212521)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (node (lf 12953575599) (lf 139653412798566) (lf 12953575599) (lf 12953575599)) (lf 1777753) (lf 9298240007368016167116)) (node (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (lf 125907840344261) (lf 14832853197) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 11745452199) (lf 16912449543) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 117657945956486) (lf 3457321) (lf 117657945956486) (lf 117657945956486)) (node (lf 8120639513) (lf 131954281152576) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3490135) (lf 4228112407) (lf 4228112407)) (lf 11806208974138999439392) (lf 14564384969) (lf 69826438324327)) (node (node (lf 10920724719606218145828) (lf 3506559) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 98530627489893313900199942) (lf 1826911) (lf 2039929))) (node (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 14630469649) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 101715631349911) (lf 3506485) (lf 101715631349911) (lf 101715631349911)) (node (lf 12684976283) (lf 125358553464916) (lf 12684976283) (lf 12684976283)) (lf 12544200349672429731908) (lf 68727060930667)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (lf 1597507) (lf 9150562459341049888920) (lf 140203907735727)) (node (node (lf 6789194545579406164104) (lf 13422862408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 14967038111) (lf 68726792364093)))) (node (node (node (node (lf 565253) (lf 140754603065566) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 17046741118) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 14832836817)) (node (node (lf 5570207763) (lf 3227925) (lf 5570207763) (lf 5570207763)) (node (lf 169328817668132) (lf 117657945423896) (lf 169328817668132) (lf 169328817668132)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 119857371906203) (lf 3342661) (lf 119857371906203) (lf 119857371906203)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (lf 12617996333166656897046) (lf 139104127639781)) (node (node (lf 6778298403) (lf 3342703) (lf 6778298403) (lf 6778298403)) (lf 55530505183301) (lf 122060489179290) (lf 13577312605488510795824))) (node (node (node (lf 79790579942186610048679940) (lf 141304224751857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 14630469639) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 116558702747780) (lf 3391779) (lf 116558702747780) (lf 116558702747780)) (node (lf 991289) (lf 128654135607336) (lf 991289) (lf 991289)) (lf 14027448521) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (node (lf 140200686117023) (lf 139653681234026) (lf 140200686117023) (lf 140200686117023)) (lf 66526426882121) (lf 9298226494919463764140)) (node (node (lf 56628003266595) (lf 3375485) (lf 56628003266595) (lf 56628003266595)) (lf 8412634141899923931268) (lf 139103053766869) (lf 132507057660081))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 10200743953) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (lf 6107586579) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 3391835) (lf 10805829783) (lf 10805829783)) (lf 106115691323553) (lf 119311441666201) (lf 69826438324271)) (node (node (lf 10920724719606218129416) (lf 1089543) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007083520195) (lf 69825364451407) (lf 8120893496))) (node (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 15435874321) (lf 132503030849709) (lf 132503030849709)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 101715631349897) (lf 3424567) (lf 101715631349897) (lf 101715631349897)) (node (lf 1400987) (lf 136353669906516) (lf 1400987) (lf 1400987)) (lf 12544200349672429617172) (lf 59930565189677)) (node (node (lf 10805829789) (lf 3506533) (lf 10805829789) (lf 10805829789)) (lf 6644342851) (lf 52233044189211) (lf 140203773485263)) (node (node (lf 8560118009301034123400) (lf 14362386518) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40136939708425) (lf 140202699612375) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286739) (lf 140754468700348) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 15435874309) (lf 11745468587) (lf 11745468587)) (lf 12101460473106039095364) (lf 9371950412022486253726)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 16107315312) (lf 132503030833321) (lf 132503030833321)) (lf 5436465223) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389140541) (lf 126458199326806) (lf 8389140541) (lf 8389140541)) (lf 990910679573102740) (lf 62129722662957)) (node (node (lf 10805813401) (lf 3457383) (lf 10805813401) (lf 10805813401)) (lf 13356277955) (lf 12765570287955625000986) (lf 9372026984762366017710))) (node (node (node (lf 1105927) (lf 140203706269886) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 10201653272) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 17248788641)) (node (node (lf 46730922074131) (lf 3424537) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228325399) (lf 131951596797976) (lf 4228325399) (lf 4228325399)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 2214830101) (lf 3408201) (lf 2214830101) (lf 2214830101)) (node (lf 4362592287) (lf 136354743648356) (lf 4362592287) (lf 4362592287)) (lf 119311441649815) (lf 139104396091621)) (node (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 112713432342723) (lf 68725718605901) (lf 132507192107217))) (node (node (node (lf 7379382255801213173892) (lf 17249050817) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 15436144742) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 7181459523)) (node (node (lf 5838675991) (lf 3162407) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 109964048269376) (lf 8120639529) (lf 8120639529)) (lf 16174948557) (lf 9150666052579047833768)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 139654620758136) (lf 35738356260913) (lf 35738356260913)) (lf 66526426865689) (lf 62129856929871)) (node (node (lf 95668787273862) (lf 3506557) (lf 95668787273862) (lf 95668787273862)) (lf 47833655337027) (lf 16980353237) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 12886089792) (lf 62126769446959) (lf 62126769446959)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 84628054144109948558278664) (lf 3211569) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136352328261784) (lf 128656283091016) (lf 136352328261784) (lf 136352328261784)) (lf 51132995625029) (lf 130857723322570)) (node (node (lf 14966579355) (lf 3342685) (lf 14966579355) (lf 14966579355)) (lf 141300197728433) (lf 136903762026697) (lf 140203907735787)) (node (node (lf 97318121824393) (lf 10200743941) (lf 97318121824393) (lf 97318121824393)) (lf 127007486173379) (lf 12913288357382577569822) (lf 140754200363224)))) (node (node (node (node (lf 1597573) (lf 69826438225983) (lf 1597573) (lf 1597573)) (node (lf 128654538801323) (lf 16107044869) (lf 128654538801323) (lf 128654538801323)) (lf 12101460473106039095304) (lf 14967087265)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 16912621692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6375989323) (lf 1071984270166769830)) (node (node (lf 50029859676187) (lf 3440961) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (lf 990910679573102740) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3391851) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 122610379350171) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 141304359002305) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 12886007872) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 999920078052524192)) (node (node (lf 46731190542357) (lf 3195163) (lf 46731190542357) (lf 46731190542357)) (node (lf 170428060712982) (lf 105564391079976) (lf 170428060712982) (lf 170428060712982)) (lf 1712209) (lf 132506789388457)) (node (node (lf 6241361941) (lf 3539273) (lf 6241361941) (lf 6241361941)) (node (lf 8523341871) (lf 131956831289446) (lf 8523341871) (lf 8523341871)) (lf 118761685827734) (lf 139104396091565)) (node (node (lf 125355869642884) (lf 3473779) (lf 125355869642884) (lf 125355869642884)) (lf 125907840311491) (lf 12839352759550854397980) (lf 132507192074417))) (node (node (node (lf 630801) (lf 17248952513) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 16107233392) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 59930162520133)) (node (node (lf 84023517438318590189256710) (lf 3375401) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120705081) (lf 125357211287616) (lf 8120705081) (lf 8120705081)) (lf 6107603027) (lf 61030211084363)) (node (node (lf 2080595991) (lf 3408215) (lf 2080595991) (lf 2080595991)) (lf 11806208975238779568176) (lf 119311441764553) (lf 62129856897071)) (node (node (lf 26940786663461) (lf 3408255) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 139103053717709) (lf 9445818463007429755056))) (node (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 14228267092) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 127558718357668)) (node (node (lf 84628054252200188107194376) (lf 3391797) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819341467) (lf 139651399532616) (lf 12819341467) (lf 12819341467)) (lf 51133264076821) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595480224) (lf 14564270233) (lf 132507192058063)) (node (node (lf 128105521160357) (lf 12885426181) (lf 128105521160357) (lf 128105521160357)) (lf 8486430125394151096454) (lf 14967070879) (lf 1153058409375531192)))) (node (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 16912449541) (lf 3288703013) (lf 3288703013)) (lf 119310502125705) (lf 17248805073)) (node (node (lf 1712273) (lf 3490067) (lf 1712273) (lf 1712273)) (node (lf 4094107685) (lf 105563317338136) (lf 4094107685) (lf 4094107685)) (lf 7449862223) (lf 132506789404901)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980123837) (lf 128657491050586) (lf 16980123837) (lf 16980123837)) (lf 48934106488855) (lf 139104396091627)) (node (node (lf 10699552938607316860963) (lf 3342701) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 55530505150531) (lf 999920078253801626) (lf 1657386792662171728))) (node (node (node (lf 1630343) (lf 17249067249) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 14228185172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 1153042465383121056)) (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (node (lf 532537) (lf 119858042454056) (lf 532537) (lf 532537)) (lf 12396716465226540220432) (lf 136905372803273)) (node (node (lf 12684861595) (lf 3293515) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 131957099724906) (lf 12953575583) (lf 12953575583)) (lf 48934106603593) (lf 9298240007368016167084)) (node (node (lf 3154452519) (lf 3449251) (lf 3154452519) (lf 3154452519)) (lf 125908377215173) (lf 16980353243) (lf 132507057856689))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 12819226795) (lf 16912539772) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 1603340847750594628)) (node (node (lf 117658348609670) (lf 3506473) (lf 117658348609670) (lf 117658348609670)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (lf 5839151171) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3539287) (lf 6375596055) (lf 6375596055)) (lf 106115691421873) (lf 16711885015) (lf 61030076833871)) (node (node (lf 10920688686960707141640) (lf 3539327) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217785703672605851654) (lf 52232909938767) (lf 991320))) (node (node (node (lf 1695889) (lf 3293449) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645356941328) (lf 14630920282) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14832771277) (lf 56631493189671)) (node (node (lf 101715094462601) (lf 3522869) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 126458065109076) (lf 1564843) (lf 1564843)) (lf 12544200349672429731860) (lf 62129722712141)) (node (node (lf 10625473221738958618640) (lf 3391845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4765294659) (lf 1794139) (lf 140203773485287)) (node (node (lf 8560118009301034123428) (lf 14227767301) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 17114587343) (lf 208915598770268)))) (node (node (node (node (lf 1122437) (lf 140754603065534) (lf 1122437) (lf 1122437)) (node (lf 7315234853) (lf 1187847) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 17248788697)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 169328817668116) (lf 119856968712216) (lf 169328817668116) (lf 169328817668116)) (lf 16040730831) (lf 136905372803303)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 139652607492186) (lf 139101174472861) (lf 139101174472861)) (lf 12617969311018801217558) (lf 130307900350669)) (node (node (lf 3020234789) (lf 3375473) (lf 3020234789) (lf 3020234789)) (lf 55531042054213) (lf 1810525) (lf 1657386792661942320))) (node (node (node (lf 79791760533807327459983364) (lf 17249050873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 14630838362) (lf 4228259887) (lf 4228259887)) (lf 113813212455107) (lf 6778806307)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 131952670539816) (lf 4362543145) (lf 4362543145)) (lf 132505178595529) (lf 9150666052579048063176)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 136355548954736) (lf 17114325167) (lf 17114325167)) (lf 48934106505241) (lf 9298240007367613317292)) (node (node (lf 6912532515) (lf 3391869) (lf 6912532515) (lf 6912532515)) (lf 8412670170696942895236) (lf 121510733455517) (lf 141303419314385))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 10201735192) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 48930482233367) (lf 3244331) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184537) (lf 117661166649416) (lf 136902151184537) (lf 136902151184537)) (lf 1744981) (lf 131407546245323)) (node (node (lf 12819112095) (lf 3440987) (lf 12819112095) (lf 12819112095)) (lf 106115557171377) (lf 136903762043033) (lf 69826438291535)) (node (node (lf 97318121824421) (lf 1106053) (lf 97318121824421) (lf 97318121824421)) (lf 118211393167559) (lf 69825364451359) (lf 141303956185305))) (node (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 106114751783081) (lf 15436226662) (lf 106114751783081) (lf 106114751783081)) (lf 15906611405) (lf 1612345298024710182)) (node (node (lf 119309428007049) (lf 3473719) (lf 119309428007049) (lf 119309428007049)) (node (lf 104466222497946) (lf 138552693194836) (lf 104466222497946) (lf 104466222497946)) (lf 121510599237829) (lf 68726792478797)) (node (node (lf 106113677910169) (lf 3539301) (lf 106113677910169) (lf 106113677910169)) (lf 5033746499) (lf 51133398278219) (lf 140203773485231)) (node (node (lf 8560118009301034107016) (lf 14630469637) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 48933703852103) (lf 140202699612367) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 15436128358) (lf 129204361732267) (lf 129204361732267)) (lf 99135164195684672269221896) (lf 14967087321)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 16643981329) (lf 132504104607917) (lf 132504104607917)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 68723839311917) (lf 128657222615126) (lf 68723839311917) (lf 68723839311917)) (lf 120960776315028) (lf 68727060930637)) (node (node (lf 12953329821) (lf 3506535) (lf 12953329821) (lf 12953329821)) (lf 13624713411) (lf 12765561280206010400794) (lf 8855513644349823500462))) (node (node (node (lf 73735) (lf 141304359002361) (lf 73735) (lf 73735)) (node (lf 15906218155) (lf 11274616839) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 14564335777)) (node (node (lf 1946329107) (lf 3490073) (lf 1946329107) (lf 1946329107)) (node (lf 4228177943) (lf 136349643374616) (lf 4228177943) (lf 4228177943)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 4093911069) (lf 3424585) (lf 4093911069) (lf 4093911069)) (node (lf 8523358271) (lf 138553766936676) (lf 8523358271) (lf 8523358271)) (lf 122609976533143) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 3359091) (lf 125905692598437) (lf 125905692598437)) (lf 117111478853827) (lf 68725718605853) (lf 132507192107185))) (node (node (node (lf 7379454313395251101828) (lf 17249018097) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 15704342535) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 7181459491)) (node (node (lf 2080563219) (lf 3211559) (lf 2080563219) (lf 2080563219)) (node (lf 8120639513) (lf 116561118134336) (lf 8120639513) (lf 8120639513)) (lf 16174948553) (lf 9150666052578913616040)) (node (node (lf 2214846487) (lf 3490133) (lf 2214846487) (lf 2214846487)) (node (lf 35738356260897) (lf 139654889193596) (lf 35738356260897) (lf 35738356260897)) (lf 66526426767385) (lf 62129856929839)) (node (node (lf 126455112851590) (lf 3539325) (lf 126455112851590) (lf 126455112851590)) (lf 56629748359235) (lf 14832803997) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 13422362641) (lf 35737416605737) (lf 35737416605737)) (lf 7315628109) (lf 129757943210180)) (node (node (lf 84628054252200188107210772) (lf 3244337) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136351858360472) (lf 131954818023496) (lf 136351858360472) (lf 136351858360472)) (lf 51132995624981) (lf 130857723322538)) (node (node (lf 12819095703) (lf 3162463) (lf 12819095703) (lf 12819095703)) (lf 7121298999747529801888) (lf 119311307448473) (lf 132507192090831)) (node (node (lf 101716168335497) (lf 10201636888) (lf 101716168335497) (lf 101716168335497)) (lf 127008023044291) (lf 14967070935) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 210015244632158) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 16107217008) (lf 1417261) (lf 1417261)) (lf 12101460473106039078920) (lf 14967054545)) (node (node (lf 1187977) (lf 3358995) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 17046683665) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449731147) (lf 127558852591782)) (node (node (lf 1270031589472165906) (lf 3473729) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11658900736126696652828) (lf 139652339056726) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 1761367) (lf 110016382146554406048989228)) (node (node (lf 6644080675) (lf 3441003) (lf 6644080675) (lf 6644080675)) (lf 46734143692867) (lf 121510733373595) (lf 1974385))) (node (node (node (lf 1122439) (lf 141304358969585) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 13422362631) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 1153043565163249824)) (node (node (lf 5704458261) (lf 3244315) (lf 5704458261) (lf 5704458261)) (node (lf 1396149973103722518) (lf 109962437656616) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 62127843434569) (lf 136904835899593)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 136354877866086) (lf 8523341855) (lf 8523341855)) (lf 999917878962077846) (lf 139104127590605)) (node (node (lf 1368103) (lf 3506547) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 12839492372788972978204) (lf 141303419363537))) (node (node (node (lf 368669) (lf 9482770506747171700928) (lf 368669) (lf 368669)) (node (lf 12819243183) (lf 16643981319) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 118208171548823) (lf 3408169) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 126456722931776) (lf 3825541145) (lf 3825541145)) (lf 5704933443) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3424599) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779568160) (lf 136903762043093) (lf 69826572574799)) (node (node (lf 31338833174565) (lf 3441023) (lf 31338833174565) (lf 31338833174565)) (lf 56630687883331) (lf 139103053717661) (lf 811091))) (node (node (node (lf 9961593105864873607174) (lf 3178761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 91880723694654925561987088) (lf 14362001425) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738507) (lf 129757741613220)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (lf 48933972254741) (lf 1941613)) (node (node (lf 1318945) (lf 3309923) (lf 1318945) (lf 1318945)) (lf 9445602264933327044768) (lf 16711884953) (lf 132507192058031)) (node (node (lf 101716705222793) (lf 12885991488) (lf 101716705222793) (lf 101716705222793)) (lf 8486466154191170060422) (lf 14967038159) (lf 1153058409375531192)))) (node (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 16912523388) (lf 4094042157) (lf 4094042157)) (lf 128106595147913) (lf 14966988961)) (node (node (lf 1543675923) (lf 3522835) (lf 1543675923) (lf 1543675923)) (node (lf 4094107669) (lf 109961363914776) (lf 4094107669) (lf 4094107669)) (lf 14027448523) (lf 136904835916005)) (node (node (lf 14698127515) (lf 3195205) (lf 14698127515) (lf 14698127515)) (node (lf 16980091053) (lf 131956025983066) (lf 16980091053) (lf 16980091053)) (lf 52232641470535) (lf 132507057873101)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 55531042021443) (lf 122060556427418) (lf 1657386792662171696))) (node (node (node (lf 1122313) (lf 141304358904001) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 14362001415) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 6913040483)) (node (node (lf 85772108734596) (lf 3244321) (lf 85772108734596) (lf 85772108734596)) (node (lf 466985) (lf 125355600674856) (lf 466985) (lf 466985)) (lf 114912858317001) (lf 136905372803241)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 136355146301546) (lf 17114341567) (lf 17114341567)) (lf 66526426882133) (lf 8855504637150434525356)) (node (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 14832853149) (lf 141303419347153))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 16040452267) (lf 17046683655) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 1603340847750594596)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (lf 5839151123) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 3277145) (lf 6375858207) (lf 6375858207)) (lf 106115691389089) (lf 14564384921) (lf 61030076833839)) (node (node (lf 10920724715757726105608) (lf 57349) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 113812943986883) (lf 69825364451415) (lf 991288))) (node (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 97318524526761) (lf 15301640209) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 1612349146651181126)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564827) (lf 128657088397396) (lf 1564827) (lf 1564827)) (lf 12544182333624451366932) (lf 62129722712109)) (node (node (lf 10625612834976808796176) (lf 3424613) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5033730115) (lf 52233044189267) (lf 131407411994831)) (node (node (lf 8560081976655523119240) (lf 14228168788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 17114587295) (lf 208915598770236)))) (node (node (node (node (lf 1220741) (lf 140754602934462) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 1105937) (lf 7315365933) (lf 7315365933)) (lf 128106595131529) (lf 14832836769)) (node (node (lf 10109185061857406386195) (lf 3227927) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 169328549068820) (lf 125354526933016) (lf 169328549068820) (lf 169328549068820)) (lf 13893198023) (lf 132506789404873)) (node (node (lf 2214830107) (lf 3211591) (lf 2214830107) (lf 2214830107)) (node (lf 1135012671898615964) (lf 126459138850916) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 12617996333166656798742) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 3408241) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 51133398294605) (lf 1657386792527724592))) (node (node (node (lf 79791760605864921497911300) (lf 141304224751809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 15301640199) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 7181492323)) (node (node (lf 1677910035) (lf 3195173) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 136350717116456) (lf 4362543129) (lf 4362543129)) (lf 16174948559) (lf 9150666052579048063144)) (node (node (lf 14832345237) (lf 3375445) (lf 14832345237) (lf 14832345237)) (node (lf 17114325151) (lf 138554572243056) (lf 17114325151) (lf 17114325151)) (lf 66526426882073) (lf 1957999)) (node (node (lf 6912598055) (lf 3416479) (lf 6912598055) (lf 6912598055)) (lf 8412670172895966150788) (lf 139103053766861) (lf 141303419314353))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 11274616849) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 48932092846103) (lf 3309867) (lf 48932092846103) (lf 48932092846103)) (node (lf 136901614182553) (lf 119860189937736) (lf 136901614182553) (lf 136901614182553)) (lf 51133264076883) (lf 131407546245291)) (node (node (lf 14966595743) (lf 3490139) (lf 14966595743) (lf 14966595743)) (lf 106115557171361) (lf 14564368585) (lf 69826438291503)) (node (node (lf 101716168335525) (lf 1187845) (lf 101716168335525) (lf 101716168335525)) (lf 127007486189767) (lf 69825364418639) (lf 141303956185273))) (node (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 15704342545) (lf 132503030849705) (lf 132503030849705)) (lf 8707854109071898132676) (lf 1612349146650951718)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 68726792478765)) (node (node (lf 10805829785) (lf 3359079) (lf 10805829785) (lf 10805829785)) (lf 5570617411) (lf 51133398212635) (lf 140203773452495)) (node (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 48933703852101) (lf 140202699612319) (lf 139104127525053))))) (node (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 15772000427) (lf 15704342533) (lf 15772000427) (lf 15772000427)) (lf 12101424440460528091144) (lf 14967087313)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 16644186232) (lf 132504104607913) (lf 132504104607913)) (lf 7449747535) (lf 130857454854342)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 68723839311901) (lf 131955757547606) (lf 68723839311901) (lf 68723839311901)) (lf 118761551593620) (lf 68727060930605)) (node (node (lf 12953329817) (lf 3539303) (lf 12953329817) (lf 12953329817)) (lf 13624729795) (lf 12765570287405265141786) (lf 9372026984762365821102))) (node (node (node (lf 188423) (lf 141304359002353) (lf 188423) (lf 188423)) (node (lf 11879686309) (lf 11275395112) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 17248690337)) (node (node (lf 5704425491) (lf 3522841) (lf 5704425491) (lf 5704425491)) (node (lf 170428463513638) (lf 138548666662936) (lf 170428463513638) (lf 170428463513638)) (lf 16040845519) (lf 136905372803301)) (node (node (lf 6241394717) (lf 3457353) (lf 6241394717) (lf 6241394717)) (node (lf 69823350956079) (lf 139653278580836) (lf 69823350956079) (lf 69823350956079)) (lf 122060287959238) (lf 132507057823917)) (node (node (lf 94569275629700) (lf 3391859) (lf 94569275629700) (lf 94569275629700)) (lf 125907571876035) (lf 68725718556749) (lf 141303419363561))) (node (node (node (lf 237585) (lf 141303956250817) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 15704580202) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 106993846205060452603936802)) (node (node (lf 5838659603) (lf 3227943) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 117660629778496) (lf 4362543145) (lf 4362543145)) (lf 8855378520966094717072) (lf 1925227)) (node (node (lf 4228128799) (lf 3539285) (lf 4228128799) (lf 4228128799)) (lf 35738356228145) (lf 12691900403601495359512) (lf 69826572574823)) (node (node (lf 126455515504774) (lf 3359103) (lf 126455515504774) (lf 126455515504774)) (lf 47834058006599) (lf 16980353229) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 13422960712) (lf 62125695672361) (lf 62125695672361)) (lf 100344827939109294114947140) (lf 129757943210148)) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564861) (lf 136352864600136) (lf 1564861) (lf 1564861)) (lf 46734814781461) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 9445602264933595545776) (lf 136903762026649) (lf 132507192090799)) (node (node (lf 101716705222821) (lf 11274616837) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 14967070927) (lf 140754200232120)))) (node (node (node (node (lf 13020217476) (lf 210015244632126) (lf 13020217476) (lf 13020217476)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 17248805081)) (node (node (lf 1319057) (lf 3391763) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 17046839422) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 1270064574955225115) (lf 3522881) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12953559213) (lf 125358956118106) (lf 12953559213) (lf 12953559213)) (lf 52232775721031) (lf 110016824881924623630434348)) (node (node (lf 2886000675) (lf 3457387) (lf 2886000675) (lf 2886000675)) (lf 55530236715075) (lf 122610245001371) (lf 62129856946257))) (node (node (node (lf 1237127) (lf 17249067257) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 13422878792) (lf 15906218149) (lf 15906218149)) (lf 50033081294923) (lf 1153043565163184288)) (node (node (lf 5704491029) (lf 3277083) (lf 5704491029) (lf 5704491029)) (node (lf 170428463366166) (lf 116559507521576) (lf 170428463366166) (lf 170428463366166)) (lf 62127843418185) (lf 136904835899561)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 11732696719620923834398) (lf 138553901154406) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 122060220711062) (lf 139104127590573)) (node (node (lf 2751782947) (lf 3539315) (lf 2751782947) (lf 2751782947)) (lf 117111747322053) (lf 14832853205) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040468655) (lf 16644104312) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 86871620378758) (lf 3424553) (lf 86871620378758) (lf 86871620378758)) (node (lf 8120639529) (lf 128655746220096) (lf 8120639529) (lf 8120639529)) (lf 5704933395) (lf 61030076801099)) (node (node (lf 6375596059) (lf 3473751) (lf 6375596059) (lf 6375596059)) (lf 11806208975238511067168) (lf 119311441764505) (lf 69826572574767)) (node (node (lf 89462576903014139050622984) (lf 3473791) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687948871) (lf 9298154428528259072156) (lf 24831082578))) (node (node (node (lf 1302673) (lf 3211529) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 14362484822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906480331) (lf 1892455)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 119860995244116) (lf 1548443) (lf 1548443)) (lf 51132995510293) (lf 62129722712165)) (node (node (lf 35736342749209) (lf 3342691) (lf 35736342749209) (lf 35736342749209)) (lf 9445602263833815416992) (lf 136903761928345) (lf 140203907735759)) (node (node (lf 128104984289417) (lf 13422362629) (lf 128104984289417) (lf 128104984289417)) (lf 8486466157489772093574) (lf 17114587351) (lf 2072701)))) (node (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 17046683653) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 17248805025)) (node (node (lf 1812111379) (lf 3178773) (lf 1812111379) (lf 1812111379)) (node (lf 1387141674337337364) (lf 116558433779736) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 14698143899) (lf 3227973) (lf 14698143899) (lf 14698143899)) (node (lf 16980091037) (lf 136354072559706) (lf 16980091037) (lf 16980091037)) (lf 12617996333166656897094) (lf 132507057873069)) (node (node (lf 2751766563) (lf 3309935) (lf 2751766563) (lf 2751766563)) (lf 46734412161093) (lf 120960977551514) (lf 13577312605488510795824))) (node (node (node (lf 40134926082057) (lf 17249067201) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 14362402902) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 116558434312324) (lf 3277089) (lf 116558434312324) (lf 116558434312324)) (node (lf 466969) (lf 126455112319016) (lf 466969) (lf 466969)) (lf 14027448525) (lf 132506789159081)) (node (node (lf 10805813397) (lf 3375437) (lf 10805813397) (lf 10805813397)) (node (lf 140200686117039) (lf 138554169589866) (lf 140200686117039) (lf 140200686117039)) (lf 48934106603545) (lf 9298240007368015970476)) (node (node (lf 6912548903) (lf 3219847) (lf 6912548903) (lf 6912548903)) (lf 7822338331541218279556) (lf 121510733455565) (lf 141303419347121))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 17046757502) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 1603336999258325028)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288604825) (lf 139650862661696) (lf 106115288604825) (lf 106115288604825)) (lf 6107586627) (lf 13355929156955920744490)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (lf 141300197744825) (lf 136903762043081) (lf 69826438324303)) (node (node (lf 10920724719606218145800) (lf 1105925) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118210990497987) (lf 52232909938719) (lf 8120893496))) (node (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 15302008932) (lf 106114751783085) (lf 106114751783085)) (lf 14832738501) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819194011) (lf 131955623329876) (lf 12819194011) (lf 12819194011)) (lf 12544200348022960848916) (lf 68726792478821)) (node (node (lf 88521357631641) (lf 3457381) (lf 88521357631641) (lf 88521357631641)) (lf 5570601027) (lf 52233044189259) (lf 131407411994799)) (node (node (lf 8560118005452542083208) (lf 14362001413) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 48933166964805) (lf 122610245099727) (lf 208915598639164)))) (node (node (node (node (lf 1351813) (lf 1153061708313116862) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 1187975) (lf 11879686315) (lf 11879686315)) (lf 128107668971721) (lf 17248788689)) (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 169328817504276) (lf 126454038577176) (lf 169328817504276) (lf 169328817504276)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 128658162139236) (lf 1564735) (lf 1564735)) (lf 12617996332616565440534) (lf 139104127639757)) (node (node (lf 6778331173) (lf 3441009) (lf 6778331173) (lf 6778331173)) (lf 97926090784102505085681668) (lf 68725718605909) (lf 132507192107241))) (node (node (node (lf 110512261243017) (lf 17249050865) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154468903) (lf 15301927012) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 2080579607) (lf 3227941) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 138549740404776) (lf 8120705081) (lf 8120705081)) (lf 14027432137) (lf 8855486620552901755048)) (node (node (lf 14832607389) (lf 3391829) (lf 14832607389) (lf 14832607389)) (node (lf 1144019871287591070) (lf 139654083887216) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 66526426865737) (lf 62129856929895)) (node (node (lf 88859811084653856798556166) (lf 3441021) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172896167501956) (lf 139103053766813) (lf 132506789224625))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 11275477032) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3326251) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532782744) (lf 125357748158536) (lf 105565532782744) (lf 105565532782744)) (lf 48933972369477) (lf 130307900137643)) (node (node (lf 10671579287) (lf 3178845) (lf 10671579287) (lf 10671579287)) (lf 141300197728441) (lf 16711885013) (lf 110620845065368920025317422)) (node (node (lf 128104447402149) (lf 1089553) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 69825364418591) (lf 141303956054201))) (node (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 15704662122) (lf 132504104607919) (lf 132504104607919)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575917) (lf 119861129461846) (lf 4362575917) (lf 4362575917)) (lf 121510330671253) (lf 68727060930661)) (node (node (lf 12953329823) (lf 3408231) (lf 12953329823) (lf 12953329823)) (lf 6644359235) (lf 52232909905995) (lf 140203773452463)) (node (node (lf 1342097980676988962) (lf 15301640197) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 48933166948361) (lf 140202699579599) (lf 140754468831452))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31565e489709207221c4ca890297c318f4468c3cb0ce9036e4688a0f05a2036c4688be09843121462a4965936a2592445c96910bf01b442f888a91a3030c4fb88d11842154c635c2b10fcd308615e8c3091a327dc2a988d0979f0c4c40148d1984227dc06d80bb11a221944778bec91a31f8c29583c10032004c4688927081227bc5e78c8c98b30e0c1f54c21986232e41928c2098771d6c4064c31909227aa610c9f70aa632e44fb80db017630844f98c3118de24f2610c9f701b602ec5de852b0ba20f0461089ef0032004c40889c710d624842044c218ba2006400b83df140620444e3886b12e220ec42286091426282c28083b313fe18d437f865881b7030c06d49018d720b7a06dc0db141e150c2a289f3120227ba4ebc72500c1240605d89f717b20f5c46ac9d70022003a06ec86911a9036e4fb80dd01b627ac4248c21054a2402610c531017603744248c211905233e4d988ce83a72fdc4b840db93ee036c0e9831f064a318450b41d38a6202ec61d8a1718d631fc6128a0313e615044f787e30bde1acc35686b90a5a282c4ff89e7078218d40e94c3b81ba14c405d8c590a6231f463c89ef0a8227ca06dc0dd01b630ec1928cb9905e285a65bcca90fed074e00b801304d6074c5cf867a9877005c00a8cb71876285a65bc83b108a284c6288a0a996b302c5e34cb387be14aa658c019002e2fc2657c3b30cc932b639287ca99571ca46424ca9969223b2653cb49128132963a38ca38c6a19d2650c6350cf5327e62989f2993b321c4664c9b8bfe32663be8818992f0f7c3434c179036305c40e4c9584ae0202649cb7b138d324634d87e2991f0f0433a4c55890e2032480c017002a315460988cc861b24041864c558a62005c00987e705b23152646c01700261ae462a4c8b937a23aa618cc3113f631b62f28528979f155c5e74c219842285c6368c6b141d30862988c2099132fdc4074c21984214a263fc531184a31fa643c9bd12e5321639580609907005c00987e705b2279c0ea82a719032d7c46548a592d6229263fc9f30a8227bc2f78c7698fb1f8c35986a118e6282c5018747101d31ee35987e298f32ef42e88c73102131de1ef852c98eb1d4433f4c73939a218c47c82a698e323d44e4890698b331644f9854113de2f3e5e787e298b32ef4610c5d118b23082635c5310fc62f3c4f7854118d52f3e0d68bcf18e122a64da88a898e3280c35c81b713cd31be43589c7184e204261dc82914260c0c1a68c3b121131b62a18c6b984a27ca634c8110926203a633c59b05fa200a632c59b0b29318e19282a698c317bc40e48ab936e22aa62fc017002606dc0ec8a0304d61a6c5054c5d8a2e12444064c5b8e9a203262cc86b138e204262bc28706d931560ea89e698a3005c00a8303052e23a44758c5111d9314e00c8015189d3146435886110c6271c48489bf101e0d2c3c887f4989f132427a4c4d91de0754625c86511a131263e788e913922692623c5e50b293116397806098871a8c620c2d90fc930fe143836a987b26f44dd4c3b90c223ac14b4c398aa630de42487e2986b15343f44c338a9a1f9a618c019002a2f6a617c54d0fc5308e2a98c22985b15342954c2b96be23a2614c86112fd309e2e88528984b1524611c5ef0a5130864748bec983f16bc2ca48f390d223ca60ec2d9050e07e260dc55317a130663b48818982f18043b88080982b0c640304c13937a23ac14e4c1190ce2512607c83d0fcd30361e0852a981713d4604c9771346250a603c945180b25ac4784c03924630064de893e97ff2e0c4774bfd875a14025fdc3b30b8614025fcc3c10a5d2fde4e489c697eb17e42974bf3879219d25f8c6350cad231e4d888c697df0ecc21548d397d2234a5f6c017002a0a725f5c6950fc52fa6433892897cf1c644004be58ac61f8a5f1c94d136627325f0c7d9141d2f7e26885d3079e145a5eec3c10d192f6e26584f497b3152c2954bd78ed21f225eac55317a71a6c5e8c8450fc52f3e1ef86a10d192f3615a81b7053a2f2e33d88e9179327244be4bc78736195a5e2c6350ca92f0e4178bc18ada1f9a5dfc4cb0f9d2e6e2368b9a977b15342944bbb938e2734435886311d2241c47c829b069a035c1544bb9846e07fa5dbc66b0cce11e43938060976b19ac3338479076d2ea62528ba8976718dc37786d297631d843754baf8c6e1bdc3684bad8c6e1bdc5ab86d1175726e44c4c9c913112ea612d8080974f20b440c4ba588de165a5d1c2ef0b2d2e860e88b9f92fa27244654b9d894216425cdc46f0ffd2e661778594972f080c17d4b95867a0cec0404b938ede209c40c4b918192031c5c44b8f854e19dc5c6c8fb1717268c4c14b89837606f45a7cb4f00112e1e19e860110452e1604f829c970721944bb4b8181860aa25bfc1b7054d2df65bd894890ab2154053885300112dee435893c96f319b433286af034d2d8e00481a116c52dde2de806096eb0c5c5ae4b738dca1bac118846f00c1220e4418b71809e21de42a887696df1cfc33b4b6d90a2029c5b5c84f00112da622586e896cf029c0578b6580122d8e027884f136a21d25b0c9b5109d2d7e4e488f496bb1c8438f806096b711242fd859096b31bfc5abc3030fe92d561ef852696a70f545a8c44507112d3e0368853136e220a5a6c88300d92d2e3f98b4990c626fa5a3c3850dc5) (q (ReplayFast.packedGroup 6 0x157c52d80ad14d5353639e880c9a970bf414c4d1f9a9a347c54787db0cf229fc31b86490a62015402985690abe299c53584c907362f1c4b8897710d621944be89431a9613c439a859b0ffd353668f8a8f14fe1f6c33c86370126023c54586f70caa25c44ba886b10c625f44e389bf1a9a2a0c3a0880d0fe617442cd862e9a3f347c2b48a669a3f29fc31b86791a3e2a2c37b865512ee21944a187db0a62024c047855f14d613241cd84f10b36167c53985e90c5d35363598d5914cd347e33c8a7f0c6e353432a86ef15061acc5338bc71a3d3536298897110d635c4359869b14ce29ec6af84c909a229ac6a68a729ae325dc43289430fb61924298805500a61cd43ff859b0ad2157c5338a6b073635be26484f0996b15a465a4d6d8e7a19d26b5cc7911d135a63a0880c996b19e453f853114ce32d468f4d4d8ace296c5338d4d0cf219242988a7f00aa014c4f0882d1ad21ce42dc850910060ee41c28ba29ad318dc04980910f961f1c35a869b0e7a297c53d8037079619d44be886b124225c4204865507161bdc28485b91515359e06185189acb19546b1c9711ac321ac6ae4d5f879620b453f8637129225f428b86750ba21cf440c4d5d934a1f3a65ac6371969353653f86791a9a296c2b08a6b013e18dc29885550ad629bc5338cb589920e6c65a4d5b899213ca6acc05500a6192439c8a7f0c6e024c0488cdb0f8e1a6c39e88d114f5352e34d8d4b14f5355e60484f89aab16cc4014d53904e20026a8c8270ffd353e684839b1815353606a8d4c921f274c1a6886990d2243a6a6c05113c202d26a5c3cb1a571d4433a467994fe18dc0ca867910c225fc6938a871a9634ac5318d27150e19e443088f714fe1f843ef82b1032a18dc2988091011a067c52f82dd03ea296c0d682ab054e030c18f832514de2a3c2a68d3d14d6207405685f914e62dee2658bbf09ea2dec4d24d2b9a4e2a1c6a682d91a5535366938a870cf221844bf819514fe18dc6a5cd2b012202340f881fb035a1ad43518a8316de29ea5a4cb4912e9352615c87d89a8f1d4433b4d4585861f626a1c3990ca5350637b87f49a7f06dc33d4d3b899a133c5b246798cf234ae0cf8a5e97af03a4428c8f51392227a33cc9a7032a29fc31b853114362774048808d010619e453d8d27150e1a8c0fa81fb035a0ac43ef82d905ba298c52d819903422f5c54186ef1a7634f453780c30f9e0aac1bb84c909aa23d4535800910d6158c427889f14ce2144695839910e934f62ab854d14ce0e6c5354d3b92e6194a5ebc649012602445eb87c9151e1cf469cc3251a6f0a9c69ac8f910c627344074d338e7a1a1a698c6371a5f1bbc3294d2d8a360fe40734d2b82e202a40724d2980122314429c9b710a5220e441806c9a4f14c43e94d258186146a5ebc09301220154029876917ae1ce43e24d238432084c1a84d1581860aaa33cca7f0c6e19e454186ef1a29348618988009a2b25cc0ca85310ca6345c3378d1514ce0e6c68fc55f14d53456048808d00e2287c35c8d149a370c8c06482a88cf3065429886791a361f7c68b4d1d8ea2219a68dc531012202340fd87db1a2f1f4c54346798cde06540498091011a19e437687cb0d6a345c543853105621f62627c0ad189d19e63378973032a29fc31b8091011a194c33c82b11a2f07c40388a1f038d19e653f8637032a345c533839b14d619e45438d198a621f6233cc093012202342a685670d6a29bc52d87c903ea07ec1e5873d035a0ac433c89830186219447d82aa9a2f19bc048808d00e2287c35b8d15838e07d25ebc0930122209c5eb4d138d4a1a1a43ac875009d34462e8862e9a1f2a3c3a08a829a1b1324685c0ad09e534261cd86529a0f302c3294b6b90a22daa682c3cb0a2d340e16287d89a030c0c3fb4cff815a0a6a67ec65319f72d2c4ba4cf98736194c60484f0932f01b43af888912ce265a496c9b5125933de1c2846b077933d640188010b9a32aa656c4c31959305618d8c1499e711d4238866499df33bc678c5c70e5a1ffa677cc4519db1ffc40085c9182933ae5cd844c998b0f9c6624ce988ee0eda673c553160133962b4855315b5338e23b83bc99c31db43e44cdf811e024c53785530c61337601780330a5e28da66dc05300aa024c39c87ca99b33364396872f19b51ca666c872b0e52336e5bb80610636200a66cc7ff10020c645bb4cd7859a00dc0754cd582b205941b54b778b7e2dda669c33710431dc44104cd185ae333e0c38104999b15ac3184ccb87ba1a1a475ccbb11d533262a7852a990b04e423d8c84998f1f2c12787c0924f268c4934cc58ed61a1a661c6ed0cc9330630b8104997f06b41534cbd940e1bdc4ff4c31845a0182433c325101d036e50788671862036a635cc0109f1036e06d89e30ada31aa618c867141e0acc6184c9f8ab61fa262fc7f318a32fdc4dc4867941e314406d89e3197a27dc5e08017002a0b6c16e89eb13ce0a7447588f110c2219c466894518be1f8c2988567193d2e9e3b18ba6997b036c4f1855b0fce036c4f1855b002e005416d82dd13d6279c14e88eb10c223343f18c5f802e004c62f4c51941e212441d8845105e27ac5098a0b142e0c946284cbb937a233265cc9c912e13236192881099072f8c28b494d9366253263fc1b703a931f65be851698f327244a44c5f98be0752637c26b03b1) (ReplayFast.packedGroup 6 0x1d1c1e58e0599062032701c0c3057a359c1928d83055137fe6938a870abe15b452d8a6b14e61344298859b1bfe2a3c700c5d51af137fe6938a870ada296c2af8a6b0c3614c4041859b103a0c7c15b80c3015a356c1548df996be24f26fbc6a90f95379e31b86549b8f1a643324885910a01b26e0c11f021935f6349866499b70c7c17d4cbb879632de28b894f1307268c4c1867497570cd440e4b618d62297a50dcd9b0551277637887f2934b20bc47a497397561b4a47acd95150d21ae05d82a890c3112c5b4811d85f21662041c6091b2a2a1c4b98dfb023a166c2e88dc114de371c5458d95150e23d45318cdb15060c0c159808314be09ac4308863996e0a62041ca1b13ba020c35786a30d7229dc53d8a670dfe0f2c31a87fb137221ac4a4897d0a2e147433d867509a61d245c84861833e32ec53b8a670d2a29ec0db83cb10c2145c4a4886b13721fda430c7cd0fee378c33d411d8b3617444b98dc114de371c5458d95150e23d45318cdb150614c43f187e7056235f452d82dd14be0c0c13585af14e61fdc4dc89bb137e21ac430886312ae269448488ed06960d4414c829b09a2286c4ee80830b0616043e7814d0702063408e809700122d840b94cbb8d421ab453d8a77036e1bfc0cf87fb03a232ec4dd4d7d8a6237045378d95150e336c5418dc7151625cc2e8859b01260234061853b14ce1a8435685af14f629dc53986ff0c6a13443f989b9137e21ac431894912ea147c6be865291eb379c19a8dc114de379c6ca8a871062336c5418091011e0db41b582b105b20b6c17e8a5f14b6206c061873d1bee26e44dd89bf10d6218443188f5133a23b41558299036e06540cf81cb14f629dc3ca86950dda199a6fbc2fd1b8e2a2c6fac59b0fed37ce17686e89b13166c6804cdb8c12336a6aec6ed1b11336e2cd89731b8229bc6f38dc71aba298c04980911be62a1c66d8df50f91378643089bb1a01336e3b18df5057e024c048808d19b61f5c29885391bc137ce5458df70e7a1da43b18df314f629fc6fc8a5f1bfb1ad46fd4df9836e37e46fdc55f0fc537e6353867714ee25f437b886b13721fca6fbc09301221f2434d86a70d6a1acc53d8a7714be299c0db863505760f2c40d867b063e21926fac7d30faa14e41618a670d6e297a6aec33515160244047836d06d60ac417e87f7137235744358a8711ea0b6416d881b14be296c3b480c314f637b60db82aa9abb26e44358d5d0bd229ca6aec4d11aba37b46f9c7690ec629ec31e8a7e9bdb0ac404980910f9237b45338df18a721f626f7c86113761fca6f6c69d0d5229ec31a8a769bd725fc6f4c861134e1f3a5b0cb611161379e6e0897300e601bc2d786029b8325cc3048dc11b2a30cc5434dc18c1217bc6e38a8b151e25cc2e8859b056237046f2c7d5150d37865f78a669b8315343f18dc10a560f046f08a770d4e1a543578a8314f6297c3a381b7101a363c33e4de19bc2271c4e6886b10c626e44c087f30dfe2a0c35a869b14be29ec6e9c6351a7d37066e082db1ba5378e5e489b89bc30ac4048808f1022323418f8a6306d60b6417e8a5f0fee067c6efc9c511e60a626eec7931bb7271c6ecc9c91335375e3c486e29bab2a3c6e9ca63191a37464e38dcf90d626e46804dcd98a21fda6e5c7f31b9331444064dc78b8625ca6e2c73f1b8718f433a4dc180de287c0674c0d817630326dbc31f1b6e19f26dfc2fd0dda20026dec31f103535b61e08d6c9b77027c6da4db9863e36de39e881a9b6b0e2c2834db3833e2f12432c98310ca23ec1534db1866a206a65cccb911e935de1c5842292e735dc2f789729b5f0afc3eb4dad8126024441c869b0f9136ae0e587949b531a543c44da78dda194a6d2cbc91279368e049808d07be1a842ab84289b43155c3f44d9d832a365e056829c9b0f06dc33b4973951e361c6bb8a6b0ba2166c30286090bca29cc2658d95150e1f9c3f1897314f6365c53b8d9d14be0b7416c86b914b6298c53380ad0a820e6c27c8c931919367653d8a770c6a067c6ce8a830d66299c6cfcd63178d367653d8a770c6a1d1c614c1b70f9e19dc61489a69b2f1ab435786a714ce297c54187470562132c0db8c7314c60b6c52d80ad0a8213cc49e886b12fa365c33b4c73864a31cc6464d9b939a36664d988f89b1f27344bbc9b3130125ce26587e70fc61a84533869b15061a8c52f869514ee25cc376880105fa0ac44bb8d57833e0a645ff8bc692ef1bb43f382b10c9a200417e829911d221ac6c749738562355c531826b033e0e6c32d897312ee218443288cd133a250c0ec84018f3a10042784d5787360b6c52d819f015a15046ab865a9b2f18d431e8a7714fe1c646904d9585721f526c9c29d09da195a6c8c5430fb1363e4ab89a5138e16043e7880d085a1b3c6c6c73d1b11362e16587d49b131b8c53f4d879aee015402885e50b9d361602989e1034d360e4a88d8192d623f26bdc94b137a269a5bec4c907960e6c28b8b7d09e135de3028d7714de29ac2e8859b011e023402889e11b0235ea63ecc7d1ab5360626485371af135fe13581d69afb0e2c1e084229af7296c05c80fe9af302b46ba8d5a9aef01bc50f80d29aeb24f46b9c0c310d6252428c4d6b9ad60a6a6b8c09301221d8c38987c69abf09ac3ca4d598a62024c047882f0ad218bc533859b073613c265accb50ada))) (q (q (ReplayFast.packedGroup 6 0x28bc51d8d511465399667a8e63803a00842834dad8aae31ea616c02f006628ac5178a27058e355c6168a329ae315342824d51873634f65df8653170626aa33cc82d0a1a360440182fd1aa21bb46ff8a771ae229fc31b831314c636b43cf87e50fc60ac42a6855b1a7a19e45358a5b0cb202b44bd88f3053536b66ff8a77012602444168dad0f9229ec35a8a5f0566397a730c081172a180440e4e5f833e395c6d94e5d949e020272dc6350c6e2ca272ccc9d03a922064da88809caf2ffc14c4e55870a113a71dc67518aa194a6bdc7cf1af6145a6e7c01d00421422692c11d150e36044d285af14d632d629a87d297df066c17f829896c313c46048656943f0bd42cc49c79c26145a4a4c825103104764d285b30239250641687e2927f1bdc3f942a584d61e7208ec9a50b5e2a2c6c0811d14f6020c049808f0b3629ac26482a50c6214c42b6856914b6299c1e58941127e342a4a0c9bd12963492152cd81023a29ec2868093011a287c039859b0c3620bc4248845151e298c54182a514ce250453b86350dfe390c3f983c1137e108c4d9838b12ea194a4a0c6ad085610a41d383f0854b047453d8a8f15061d1c6c084c90b360f2c2998dcf129225f44e3851b0cfa0a9440748f98ac62fba08ece3b196a26946c080830126023c04689e100aa166c2d985af151629ac2648e51151e04745338569085210ac1ec863107160ef4424884514c62a0c3f48d01056226fc4d9894109e213dc29b809f14b603fc05d88f8823b36040418cb5134a394454785b3151616bc53584c91c76143450f80730b360fcc299811d0e7a2d844248a631a0235664dc89c91ab12d860498091011e18c42b68a5b1a1624f44a089c91366271c4df880f0fee0c7c17e836b16c1382e37f8e0a9ca726cc4a0411d8d0e0fa4225811d0dd539464178e309c7726946c0859b0d2a1a6c3508a771506299c66f8a8b0dfe16bc53584c90a66382e1cd8d1f89e22d2e5a58940996b269453f8cb50d2a1a8c34d8a7714be2a0c2d986ef0c6e166c545819f1a3d32d665a87e3108a29fc66f8a8b15061bc42cd87f3105e21244dc8a8f14c627243a08d59938e219a68fcd590fe532d66c08d1f0c3632d26accb490ca932d666f8a7f0106014c02a87e51c762a0c39b8cb510322a2c6c0808300a6278402a8e5114d613242b48d5914ee199433383b70706069c0ee868c9ab3382c6048d589ca3166c27d866514ee27745a48e0a9c9326cc4ba4cb580aa014c66f873700e201cc3c386871b02143450f80730ad20fa41c18665196a29da71dca8b0a6236044d2859b1c7616bc2b68a6b14b613243f989bf136625046854d1f8d2a347c53b48a39366228a6c0c9a50b6639224c1c983139d24a66c089289c9339246ca8a870aa629ba727c8310fcd393616f87e89c9709ac1a74e49810629bc6ca8a870a5202ec5458093011e166c318882f10922a3c5318e47864a391668082b31c71390e37f8ca51bc61fca492c9b3124939062a58b549c7f16bc5354e3b8126024437687c70f961d843498e3b14fd38f629f87d69c771bdc53b4e39937e366415448ff922223fa71bcd0314b538d618f836a9c670f94067852e9c631dcc40c4e2d8c6a1bfc6844e238e7a1b9266fc5b3134b020c049808f00a2015466f89a50b9e18c47118e2b90862a1c6c58a62934b170c4d24c19833e0a72413c8271831384e5c5894e9b1b363c40649a5934a29dc66f8a730106024c047859b151618c470982b11c322a0c37f87f3137e26cc4c08e2b150e20bc4248d8d151e298c53785270fd20f046528a7b0d460b1c52f4e2b8572384a70cc84b108a298c15f8a869c27020c0498cdf011e18c453989a50b36384c5378de51b1b13445458a7700a60154422882f15061cec54786ff0baa1fcc4dc89c912ae271c2c0880d1ad210b46c64e138106024c66f808f0c622a2c4d28a770b361f545438845105e2a0c54785270dfe0f043f989bf136626046528e2b14f52d866808a62934b337c0418093011e18c44d28cdf1c26014402a85cf15162d84041859b1c3223d2715c3e51c4f278450f800e9c33024c0478631108a21245de8a631a0202ec54189b91392271c19288f9101e0ac43a387e90d2a29ea47cc9b91392271c4df89b311f20c94156880f035a1cf43a38a7b1bab1a543444b618106024c66f808f0c622d844d2c9a5151d2fbe3568bee96c329bc041809319be023c02880551c2618c42e78dd514c6212454387d50fa614e45338bef059e2d826eaca6f14e617544048e131516166c1a08dd49c27337c0418093011e38647098a829c3338ac7138a8719be29cc2cd8e2d14ce386454785c3108629ac5318e2f099629bc1928e310d62297c16ac2d50fa938c6049808f011a10a421583df071629ec3a387d30a86296c40789cd1366250427b87d5013e0ac40834e2f8a6a36ba716ce27150e170c70e8a6a9c57337c0418e298126023c3184bef812602345f74e2799be020c049808f1c4538964d189a09c4720ec3184e2190761f8a70fca671c3b14fc3e94e1b8d2e32ba70cccdf011e024c04188290c61385e5c285069c2b1aa46574e13907e18c26ffc7230126024441c86a70f95337e041861b1bfe29bc66f8a870a9229ac2aa8e119c1a296a707c4f3180b2514602829a9c1b0b146c84e0b8ed21dcc5418a7f0cf238263778de69c0f) (ReplayFast.packedGroup 6 0x26b43e7489393521f3a448c9ab0f9d191e4b78646911f25b43234467926e119a0c9c8b903250276447809c911b225404e488991260272443c88d013921fe448809c80db2224036487b910e01b2027c87f009d21e643c804e90bb21ec027400990ba002242dc85b0011216642c800890af215c0044f0b8c6e35425ddc2b717750cbe3a3832e9c7718d471d4b91804e2e425c4c029171138ce0068e328e532104394484f802e213a757c73f17c131d631e8c7499a70b7475744b1906a334a065c027019509c6044827084df02241374273811209ca0bac08702e905ce043817281630054058426d811209b20d1c017034506fe01481be87a300ac1e843d380560f4a1d0c01907410e7e00c839e8077022c2584013802600ea01cc013007112ce04584b2807b004c01e4f05907a348262cc03318b133a60108ce899c7008467143f180660fc21f4c03307d10fb601983ec87df00cc1f743eb80660faa1ddc021077501160168044898f024c26340b5803a02d205bc01d016d02e600e80b885170244145428981220a22147c091051d0a4604882908313023c0c44041805a0102021c02d00852ee61078bb8975300cc5d440cf805e033a068c02f01a1070e01881c281a700bc06943b780420eda146c0910519071601881c4838f00c40e343bd80420ef21dcc02107710efe01083be8357007c0d541a9803e06a20d3c01f034d3ace00e8eb29cab11ac72a4cf7804233da427c6350c7e190400481a3109e26d445d4ed3807e0412746c3131aa925d64ba8e8c9d6f0f9c3484e838c5e18a40c3857092eb25d47828c42972b376c40749a7937a269c5ca497592ea3c147468c8585b23b4a4d1c313190a0dba4d0c18106dd260625384990f9125f63e1849b0f9525d65798af71d1a3c1416c89751d6e2b624bacf0505b239fc5788e830c6a25f419a8afd0e8e0c7c40789cd139e26cc4d18975130226843298ca51e130fd43c94f07835a34da782c8491d193c0e22484a89e030f6c2934eff840e1ba277ec2b71701263e4d1898e9df70f7c2a884209df317443154ef7822a165277ac03f020d2f760d68bdc9de70b6473f4ef197ee35a2777c29911db26cc4764eed8baa2bba4c5c9bd13153bae101825c9dd313445764ee7898618ba642c801190a200a772c7150e2e0182771cb5d10012206440806c9dc308941054edf8bd2207273ac3cb1ce93b7618587f69db7091c12282a69db302a4185829a90fb013c4b3887c9daf14e43e94ed18baa3b3626885169d2b04f4315497d92fa3a3273cc6f10fe9310631287ca93771f0c23a87c892fb25f44248c4092fb27d453582d910923b3457d8ed115da39e456c86af0d461ad45788af315ee0f2c76b8afd194a25fc4be89bd139226ec4cd8e949daf0f2c31a89f514d63b3457d86ff1036207439e8e3b0cea25f44e4899b0f2617441e583fd196e17a473b4ed581860adc1558d830a393b4e35a87e49da3212416c8ecf8aa61f9a766c3131002200c1b38369045611ec09c80609d97156c3f34e6b9cd61e4a764cd6918a22772763c0bb05553b1635787e89d8706141b54ec18bca149a689c3df1a253afe14386b71ce5214e42980089cf339e416c8af91d7b0ac43ea487784da013c43b88e2922f26c448b4ebb847608e41534e89813e0a6a48ac9b712293a0e37686ff1a422bea73cce891cf22a5c74182b71d6e2be475cc53d0fb13ade35c87e49cf33a0c01f89f50ad6061c0838e7906d13ad62b787ea9d6704c405c4eb19bb61e52757c03f0ade0412753c0c3152d3a0e7538e890a1a212457c8e830fa53ab662887f49d4f28cc744850d01a23a9c746856f0fd13aae3b988229d5314f43e94ea78d723a32752c1ad05553a8e30b83649d4306ec3208676920712fc315432f8e921d2c0368903065d3a7e35c85570fd53a763a8880c9d370f5c2954e998d721fa274bc19505313a563a386ff0f2a1fd412f8e9385fa0d9a748c2c50fa93a3e2e885269d133a24746cd9515f13a2e41b8c609d132bb4743c6b91b413a061e08e809d0b05fc08b816a9d072be457685310a7a2a5c01f8cd09ceb39d433a4e818956108a73fc6af0fc939f637f87f49bb337644be4e7b8d721faa73cc311017139de2688aee9ceb1f3428d4e73909613143e44e718e2a1b8a737c9cd101939b63ca8e6b8fea399e61e899c93af1bb437247338e4e275a398c73100be1cca48dc9b51235399632a865b0c720e7a730c6350e8e19da6a9c05d00b61cd267cc591046204cc5cd806099bb05940b48bbc992b0cb42ef8810982f030c29d851a90cb219433e4bbf8b9a172c0304bb58b8e17240304b958c7a1f3a5c9cbb5171f008433549458c6a33e2347c63d171d19e60db88650ce914865c9882d0cf2143429085f9103a33745ca45218a4220b45df89450d1e28fc35388278aa61f8a347cb930cf220b460b8b930cf22e52290cb930cf220b43b4882719221a6c40d86010a421a3c616c03119292efe5c98679105a1c4c3b18d5310360ba45ca86e7001a33aa4a2cb93105a36b433c8e5b128a15343f18e650d6a0bf41898e69185a39824a2ce5b172620b46d686791cce1bb43ff8d530b360bf41898e691cc228bc51d8a33185a0e6c26586b50fc614c42788945177e25ac4d64e67972620b46d686791cce39a63b8833b1035399e7338e60972717fc5c94e679cb6)) (q (ReplayFast.packedGroup 6 0xdaa81cc59d09e140de16782c715a540d605684f4a0671e6c17e825f06c940c62ae85af1fa52d562a88b54a05f0f2c33a87cd0a2d40b634d87e8a0571c1c3fa4dab9cc21bfc6d58bc4848b08f412281d6a05319040d88676a04f1404812c38508d60ee2811cff10a11408635683b30cd5407e04f85089fe73fcc0b9501d91da0a6a80dc56f13f940662358596a02f30f447b50158cce19b435683b6a02732a414d49838eb60f244c18c3aa023099c3838794924331e4490500f8992145a515c91d07a10f4e2b78a2a86ff0dfc1e9500d8aae2d52805c5631fa540266b890079fe216527facff50b2140163888664a00719b4800c9c90dd13ffe59a863716453ff604f8c189ff712bc37987929ff3160c22b85869fef00dc2044ff582c6165a7f9c87b116d3fc609880b49fdf04c42844fed8d2e325a7f5c71910093fa62328b709fcf1c6433649b78e1626da7f2cc5110213f8e2d5885d12c1226644c80b09fc32d243fa4fdf812a135428c4fdd850a1f2a7edc75116593f6604f8d709faf0ecc3344fd591e222940734fd3876614027e8c19716c93f3e26780a709e53f366f58e609f9718d46ab4c5d8bba3172641c5dd190630ea7e4c80310021cbc5bb4fc7873610227e2c69d192d3f0e31d863910a53f0626684cf10a5309e47b89cb0552204405d8c269f7f15bc7d14fbd89922c327ddcc051ab53ee65c18654996715646594fb7810a02240ec4fb58f9a2f1a7d9c23d048a07421c8c4cd072213c244ec2a91db622740654fb18736196a7d7c55719d93eb63a38acc9f572c843a08b1e9f532b3c3a08ad09f4f18dc5824fa5873613e27d1c6ad0fc53e862ad89e49f3f02b47cec9f913ca3b2e16d8eca9f3715bc6764f99899a190c4494f97899214627cac4c911253e4e057829a9f2305741b54f8f801a00c27c6c7111f113e2e01b840c9f131a4c3334f73833e18d46d9875d1ee53e1e0cf865a99f3200c3ff8cf90b293e1624f8e549f0718fc7c0c641169d3dfe3b0868689cf0a743e684e70cad34ee0cb819b1a753df65ff829c9ef713342678b6a9ef32b2c34a8acc9eef174405d8bbc9eeb136442b4f738cae2d342318b708e1f1c3c02789929ee329e452088829edf321c64586571b7736ec14e4f6d813e141a7b5c6431ed3135c6f44f678a9e14027b2c1950ccd3d8e3358665045e069a7afc7191ebe2efc3ff4f61836e351a7afc72f100208b4111866d0dca1ba41d684a119d53d7649688749eb70e2c0ca866a9eb32f8c4064f5790d2274a7aac6a70ccd3d4e34a86ad15c11fb616d87ec9ea318f43a88de9139620327a7c6950d0d3d361d683889e971a6c3f24f498ace3d0a44cc89910f13d1e50c8a8f1672172c56b4ced8d421f8a2e5cf410b9a172c5ae8cec94e729cc00689569e8b0e84004891892270dfc24184f309e2029c1fa845b12253d0e16d87e69e831ffc401831b16b9244e1d0891312362dac32083d2913b22744424f3f9bd2272a79ecb9b071211e423b87fe9e7700ac24483d30012247a79cc39d09e13cde31a8de89e6b134428c4f3385960b3c5554205840a1b9a798c3830a553cbe24c84a308513cb63998061076a19b2795cee50dc53ca6251849f07113c9e019802f0a553c9629d8d669e47128c1f84d478c7a351a790c07d09463c7e067852a9e2f3c5c78ecb390dee2c9a78dcb39167e2cc478cc73f0da13c5e59c8f0f164d3c5672d8f138dee194a788c96f12ba3c3e31b865294a7294c59986f716412e3e00f8b8e9ba72c9c5608dd316613c366c182aa99df0ebc2114b7d82ce034a022c08d0089295e15d82bd1521294e37886ff163d28465088a8700c1293e0618a9a9497141c09e8500948f087c3724a43870a0ea451d4a3f806600c43484a3b8dc6276c39d4a37939219b2519c44b088616241dc8500945f158c515c6a10fd1289e1638a23833e0a6250ec44b071128562b189fd8d5a1fa24edc6e3044a1baa4e4c221034d26f6638834a936f06745e249a39082268a4dac84319dd26ce2998b7c801f283400749b193f226c24d7c9f5135d26b64f689ac935728544d549a9942226a24caca19132925be504896e92db27c44b6496b93ca25aa4b3ca0512cd2576500895c92b327a44ac495793fa255a040c9e1010124164ef8904805b006c016402393b2008a022c01b0089010600d80408087006c0214013810a004a01cc085007100f6042803c802700940094039804a00e201ec025007902064ed8080801b0034040400f9496003a4d8ca37001d26be519800e935b28ac00749ab94a6003a4d4ca4f001d265652b800e92df291c007496d945e003a4b5ca23001d259e521800e92bb28fc0074959944e003a4abca3b001d241650e800e80ef01dc007407580ea003a019c033001d00c6018800e805b00b400740238046003a03cc079001d00be017800e809f24140274009920a002246fc90511bd01b64b3806c90b7259c42d493392ce24ca439c96710e521ee4ca887a90bb265442e4859932a216242bc9b110ad22fe4d888be913b26c444e489993622262438c9b110e124be4db892e91b326dc46c48bd936e22f246bc9b511ad230e4da88c2912726cc4494193937a064a04ec9bd013925464de8958910f272444349119392255a446c9111119229e48888a6911325ac444493792d6257245cc96b12a11f3e4d787ce912b) (ReplayFast.packedGroup 6 0x2c16e82d912d627b402b8537143217547014e51907627e400585c30b6627d44ab91150cf22804728896d0ad21f8c67686b30d72259c00789591f9a008400d800b0c0e3c8c2114fcd899218d40db80571f9a2862728c5c313ea27e441d800b0b66255c88a867914020ac4264859b0a660e6c278893d16be31e472887e30ada18144b591110baa286440e831f170139464fc85c313ea14cc41d800b0b66255c88a86791402166c00e801b0fc239442e8860b222627945be80fe9ca344542cd89f90b8627d426485331076002c2d989570cf228041cd84f1127a2fdc8838a050d462564885863712de394450c85d52226279416d8c8d13d9441e2648533073613c449e8bc90c6a0f2c4d986750baa441a33cc2b113ea1324010800b00b2007c80a866b0d5a1a5435786a70e3227c44b38959001e282429983cb0c7a1cfc65b85d10baa286440e831f0cf144564fc85c313ea132400585b312ae166c41d8059003e1f943f385310ada15a4302896b13e2445450090150d2a1c644b38a090c7a41bc68651158fce14c488985d500ae2862889c4c9073635d427851118a62359a887c19f12b144361cd910b833e2d824a4c7731035015e412881d066a27b44a4825b063e1cf402b80210016016400f833d05ce020440082b30efa1dbc3bc896714121cd431e866b0d5a1abc4f88959079619e2884c33510622072883c73d10322862882c6ff001d440e60384f0a203002c34d86b50d66259c4ac8fcb13e143fe1ce839516c943f66b089b8a1f720f45e750f9893e165a87bc54d1cc543d639f8674a1e715242824de78342379a878c71d0e360182877c1b70c7e0aac0638856a1db017402d8738a1d7146c709867a869306dc06183cb006e305c4a789531896229c47f81d701d20d2415650e98d6610aa490c3cb0a7600dc60b89210815439e1e683cf169d30c640087ff0cce04fc61850e5862a0c5c5df806108f21ffa871c5b910061ffc18a831708f20182870c4c90a6e40d286fc1150b2d437604f8504a1b7132429b80ad180a13d286cc4c508510fc61c183f0a1af1344449432f8c6a36cc72f81b712e20c0c5e48b5f0cee0aac1538151065d43565e48676847f08fc0c781fea1a709ac3cd50d186060b1c867c19f1ddd38e61928e3916ad433631b87410ca6432e6af90c9990e2672863c637218b358c70450c3855242bc1918880946741942d78ff10b2a28cc2cb50818b861ffc40182312102018423a86290c660d7485ec15d0311420609d9044873f11541cf4f099ac6194a721c63b11252d8e0cc8b629b570c2438587f4922b18ec6f443738dfe18d43a38dab101e42f41b986751c76390c4bf8977003211846438c3d133e2f143fa904b0f2a04b410c887d0686239c6d9826c86e71d1c6d5880d0c6a1bfc0158f09091e42044cf899d1c9225dc61e8bc50ca632c473087f306e6245448e83d10a2a224a48ac46103162454429839f099e224a859c02b216542063a38dab101a123c784802b101e42f40aa86350dfe412c3c98881127242043298b8313821fcc22e803aa103123c22d803a9b571d1c31a86ff139a272c4e78e4912ee30f47128bc50ca632c47308dab0fe61fd482587950432118411c812d16e2238c5ab826c9e131d1c31a86ff210220344e689cf1c9238947848652a1030f2c1e087470c6a1bfc2e89081209629b44cf8e490ca638b41fb8a690fa62a1485fc54d0a4d42062e883cb0e8e1bfc86187930f2a42fc25583fb196227dc4b88b8317ee270440787d30fe61fd41a18a0f0b3627ac2a99080a18700ac3a386350dfe267c4ce899b1c9230f45fb8bc50ca632c43f987f5101e08641cc812d217a42ce5b890b2a183152428050bf80561d1c31a86ff0f261e5425783f50ca625c45c18bf71382203c3f987f5217a42cc096821516e142f63a386ff048608ec73090bb9bb21e5285ccb5f1ac20aa4153863f017a02fc5c450b790623b2a85ac15f019d42ce24790b182aa2d32857c2a904860aaa856c4d30786146a855c0a1053542a618182c91ddd429e358803f084d2dbe31e8b6e8cbf197c330847ca14b170c31450a3801a00ba850c187020d427e2ec8c3aa13b1d84344509b8a56128c62c50998a8a14ec58450978716140284ac29d17fe2fc2849c3b51af942460458085081a2992847c5d9101942362ea8b00a117130c3195089850a0daa843c4cb0b05421614287c69c0b1d341e38e04a10706340d14c89991226e2840c8490c5141fe4248f48a0fb03a483dc8a712a541e631f8892a0ef063c0e848559f32191442a50758dfe1e4a839c9b912221602469c8d3080d41c627a906f98222252836c637112541ae0c3862c99ff0b2467f506989922aba833c41107060ee2832c5af0a09222e44585e0a0c73cfc4075061870e12741f4505f8b92200a24cc62d0c661264263502f92ee253429d902e9c13067c704505d980e13d282dc80d1ad21d1c59450599092415e2b48fa29e83157c3f343199e82172418c50559a62414e0e98d68a0a312ac318504f804a00a451e904d833e0752825c08b01121e6a824c08f0126360431750478e9e203a622c72d188938a67db819f14e9020e714808f0126020c31950458b86141218ccf411dc60c645da5043910221b4009504183b2075411c8270a07f16cc2f2862c96db2db443a503d873a1c047c3503b82fe)))) (q (q (ReplayFast.packedGroup 6 0x2b42a089e10ca61bb43ff88010b360bf44f2cc0509f127864bc897b182223cc14d8c6709f119e62ad840185ba1f9a0ecc78d13da00844f8801d21ee27d41cd86490016006c4d589590d7e067c135867912f225ec6438c1101ba23cc4ce81d905320bf440188010b361bb42d989570996100233cc39b001601647c38e090dda25bc3ff880105da1b9437487750b661132010c00b003626ac00e85570d5a1ae435086b30fce28044ac8967001e0ac40cf802112f636cc376880105fa0a6418988ef036e27b4625805784d60742010c2b1003a43dc4fa850d01ba23cc14e80ad1f3a27b413581b703a1006e00e90f713ea1434005801b0042015c4b686ad0d721a843598a0112b2259c007819f06e61bfc5e28a191cbe25ec18188f3135a0a744188f9e80af006c4f08a0100ae002c424882f108a27b450c800f06e61bfc5ab8a05137e1a8c868895880af007487b89f513c228041cd86790042006c286800b0fce279418189ad1f3a0b64056854112b2015c0cf87f11efa196a4f2c01d21ee27d44f08a010736008400d800b2202003c37f89e50d4625640cf89f99cae3e1a4f2c00b001e007487b89f513c228041cd83f30036259c35f8e2d05ba25e44b58c11015a398a4f0c3f30cf2006c00e90f70016016400f90150d2a1abc35386ed12ce256400789f90fce278400e800b1d9627942948527019e01f41f549e580163c842f883eb1e3d2786005895913c227b4181826b13ca286463085ef0a52149c40c82df019a2ea24fcc849105e27b450c830304d627963a38e6c8cf3154c00e405780160e6c27c8943128e2e0c479829d033e27a435a86a3001e38b44b3402180420ac400d801d00161f9c02b89e505660ad44d689e9216e211c35786a31432373c0074057859a015c4f486af1401015e00582c9059a26b44f48831108e1a8c50c8679001d008600e800b0041006e00e800b00360ac43f480218ab60adc4b5401b971e280400e90f713ea008400d800b00ae155c21387e907820f7c4b3863513f202b44f282dd05b625644f6819f060606dc5e5829893f318d400589f912b2067c5e649f9803a43dc4fa800b05ba0b644f68303053623b44df8d010b36167c4ab85e50b2a42d46364057971e280400e90f713ea27c41cd805711de23c45c18c1113f239444f48e63221f154c3f44e63803a43dc4fa800b05ba25ac2a084f90b36167c4ab85e50b2a154c85a85289ca32e3c500801d21ee27d44f8839b001607240cf8f8717e21bb437f86f7140a28344b787610dca1a24511c251038527e64f8805711da26fc4778b83171e280400e90f713ea0e6c4ef89d90016004405680a7015e27942ad87e905b60b744f68959060634047c38d570b4e1c2c040c6390c762d9202bcb8f1402007487b89f50016015c05689e50ab61fa416d82dd13da25641818a2280af0074005829b060630e44d6401d801627e402b89ab1ca2398c4fa84c9003a25ac29b80ad223e28040408a0d108a44643f187e50ad227c41cd90db09ea0c0c4a389ad11e60b64887829ca23302b4005869b0d661ad44b389f112b2067c88c829ca23f002c73189f5003a25ac05689f90a6e13247288021003e19ac35686950d5e27c44b38959006e0f2c0618c17223b41ec0735119879600dc0568537099223bc47488f1124e31e460888a5081634142798cd7095617442cd816d222f18bc3ed862a8103002c73189f5003a25ac05680571356394437f8081222b0a6c4768b7d937e1fd2040cb7d0016015c4d586ff1cc627d400e896b015a39441818081135a28144248c430fc625642b4819f13e20a741cd88ef17063e1a5bec00b00ae26ac37f8e6313ea00744b580ad13f214dc7288b7d0186020450286a30d4225644f8819f006e3f567ea829c8103002c02b89ab060626b442482fd0dfe39444ef89d906e60cbc50c89e922120cd416c85f50be60d9c13d808096fb002c86d839b12da1ae435089591cbe259a00ec00b1cc627d472880571356007400d80590ada445416d89ed0606445c3f1911b001e44640b680ff16fa034c318807d02ca131c40e8fbf0d42373c50c511b8d4e44045005119a22a002c02b89ab05b627b418182dd12b2398c7288059003e09ac1a8890b121223b461e8299033e280480a86ed0fe9445e00580571356445416d89ed06060b744ac8e51105e21143ee8a19001e2e3c1929111140144562b6801d0036444e083810302fa034a731c55f1cc53c8e45c8c169ca30ac400580571356007400d82b713ca2f0c2b6810714321f9c3f48187108a27b400782c713d21abc3518dcf940219e61b9896680af27e4005883b1ca219e43f3856d12d6200c18989ed057a0bf46e789f5001635ac2e88b9900ae255c2ea8a188cf320ec728880305fa1ffc3768dcf13ea27e400582b11e46174488989570cf228046b589e50ada0b744ac819f1cbe0a6450288ef19da2e0c4f8839b1f0d35ae2648537015a35ac6b351139e46174441d8e5110060bbc18989ed1b9e27d400582b113f2132417e87ff00b217a42cb85e71432113c19287130e32003c500911113d20b744b58e038a6e380a888c19f221709ac883ceef12160d2a791c83b1ca2200c0058f231732255a791c2b1001620ec728880305fa373c4fa89f90cf228047918959033e0a644748bf7062627b402b8a191f9b17546464f238992) (q (ReplayFast.packedGroup 6 0x296c006896aa3770acc15350f1883233a2872c091011a07d43f081f0a1c709a4441400b8016438a851c00b21c9420600590a2988b002c6224fc9801643c2771c00b1dc5172e00585ca9863002c6184f8f8016420267cc00b19f13d7e0058fc89e5b002c7c74f2b80163cb2793c00b1ebd01de00580769dcb002c7954075801601d2017c00b005d01e600580788063002c0184d2780163c9a019c00b006528fe0058a3e9347002c4d14bbf80162efa399c00b0e652ed60058bb499eb002c7724cd9801633d2655c00b195530560058cd8936b002c4da4bb780163052394c00b0e512dde0058b7696f3002c5db4b7580162de2030c00b00c12dce0058b7296bb002c5ae4a1180162dd2029c05500a601446938a10a37304fc09a82faa36f3d2405a432f856a0cba1d7c3af236e349c1d751b58fa626a28d6c509201704ec05a4ea988f20ee21d7c00b2016170c8d68e270a0211e41dc8ea919562d741d791b510053aa600585c31e4e26c428280b3027625ac4018ea9107626a28dac83b236336544d4500b8016170c8d680791c4e1c8c622872d236226a480584c7237214148da81370c5546e68d891b78abe26a28d8d1b11a4e46d60058079235a1c64396844f1c4e31142e180751e4e1414098813b0b2e200c4148602a363002c2e1802f006614bc4d891b1236715747e951b19dae25b28d7c5d510190ebe11887351aa60ebc28085090aca02d28d6c5c32359469e00591a6a35b1ffc41d8805062626b46c589a8a35711ac22651a98ac202d28d3c54d1e4d46962e1883f0ffd468e37f8bc4a33b002c8ce51a1826e0daa858c48521612ee646e8bb8a33f1dcc348519d8e7a1d1c51f89668633002c18c519b8bbe0ca4409519990521ffa8cbc3030ff52d8e1ce839516c5465628d848f0a3134460da8fb30ced039628c8d1101c90c664218318a327030c07251918d66463e2b487e2a31b15a4676518b815a46028c4c569223d461e35a87eaa30b1ddc4f051838baa35a23d1c7a30c5d46061cd8c0b0cf145fe17f81a1052d45f61f5852e833b09940ce81d0a2f70c2c0548296a2f30dcc007517589a245d28bbc38f0c72195a8bac5d50a3145ce25e87c0a2e3157c41787e6a2df0ca4441516d8baa20428b5c83d0fc945a6264851aa2cf16448b2c4a70dc5458e0a381491021458641187a71039457e29a87d6a2bb384c28d515b84d60c0c73651598fea455e61e8908a2ab05fc3155151848645428a9c18b0531454611c834aa29f133c6f44b65812a2d928a6c38d16c934460b68d10a29720b464851498a6e359a8a3c59f0fed4516265859f09e534a669481bea2870bfc14c821306952236053888ca2831a7c344513f891e19d289ecde1121144ee46381bea2730824375513784b60cfa89ac303064a0acc4e689d3226723b46cc886905320a9c0e58fd0a263167c2ea8fe51a013f46181834a9a370acc68d419b83363f427c9c3011f2544be2ee83c70a2d44b63a0880ea2571a8c3f45129902231a444551278c7a2252696c4c90a6e02b486d829b11d223c463c88a51a59449635a82de980b02b429b8c051a19448e3f387e30d5e0b7a7d2c5411f49380626585371c0121460738851055544860db83cb1da9447e42386b30fd519e60cf8678a237070c344511983861a42880c757110143de19682a902a6204286ac7091f0e11843f950bb812e0432815c309205542de19680bf0551428631a8d7aa12b169c3f94c2b98560a6a82ec56d21413e861ba84369f3f23fc1554f239e4623f27cec3550c593c8616d8bc29e3f2d7c1554edb8796305a731c2c30fa9395e2a780ce9ca31cfc31e8c289c0b093c1454dcf8e9a17744094125869e04941a54d3b90522062690c45b08ba35ba635cc67069a049c0918d5a98cf04b40948d5a979715642944b8f83320a7250cc843100128365fb880c9413098c76d8794940b17747024a01838227d613d825c93e30cd441b8ede93db155429449e986563b6c40749e184121b924efc64d0531016661e80590fe52766277829c83b31d847e24059980237a432584f08023061c1b7400b801600444d487d50016004415c89a8803f05a40b182fa803718e431d8b6a8023002c00d89ab1076004200ec19f2129004600e88270016076450086af12b21a9c007801113da007434a8967003626ac00f805921ee405438c8a090e7e18f4376802184d606dc85d867680230074286800b03b22804357895913c21a9c007869512ce006c4d5801f00b243dc80a871914121cfc31e802113e227d47ce89e9072e150405689df13b2004418981b7100619dc2cd897f130a300464588a509e60a6c14e8cd7024a34ea4f4c02113e2007487b89f50a1a3e742a080ad0016076450086a7001e1a544b3801b1356007c02c90150e32282439f863d0d5e256418981b7100619dc2cd8c6b12fd278600582c7059a3e744d641d9803a14340ec8f9d056e00844f8801d21ee27d428681d91f3a1504056839b0016006c4d589e10cf2067c4f486a312ce18d432986ed1a4119e61cd8bc7053a1f3482e41d9804227c400e90f713ea0e6c005801b135627b433c81d9141a148488d869b0d6a286417e896712b2200431a819f0e262fc450489710ea206dc86a4679803a0ac41648fa10fcd076601089f1003a43dc4fa839b0016006c4d581d90d46259c31a867912d6) (ReplayFast.packedGroup 6 0x7ea02ac38707d5014e38987fe80a3024c0478053151601445358d2500aa01bc533855d0c5617446ca8a87105e212442288f9151e298c5418a77191a272c61e8b5880df01bc5478a4300aa20bc76b8a8680df23d4159884d150e23d40478d2501260144535855f0c5617446468053151601cc037805114d60c0c0478d250126157c3158809139a23b4537850d0c063a248324a6f80a229ac6928a6f1d1235c2426c0531516213447a8d2500a229ac049808f1dae29bc2a482bf0c56174440689cd11da43cc04f8a7f86060a6a426c055109a29fc6bc8a87105e21146874d799b1623d26bbcc3d16ad35ce3788b56909b01544268e19109a01544228de49a2f13442ea8d04909b23d41a08055109a2a3c4178a871dae290e0288a6b14de1524708484d8e7a0154692805114d6014c404884d0abe290a47ac05514c6212447a4a438a02389c041c3ad148501c63c486e480ab014453580830abe2a1c2b08d7280a301c402a8dd100a129ee40889a582a21462046cdef12950146038805114c6020c4248d1680e301445318053151635e454780550126023c038806f00e614c4041884910962a1c54191f1134a14fc537862b2422299c2e88a730b3e132c75e808d127a394c5fb89bf101a412439e874714ee3fb453d408d8126023c0468107020a027c2928d7709ed37462b68d169b030c1c08ec5a90fed014608e853100a2345a52fc5a7072e13c208ecd79151e01445438093011e47c46c0862b0ba232340298a8b00a22a1c8f88d8100de01c4039921114e6167c6e84051811e01542b680531516136c6bc8a8f023a024c31585d100a20b7452f9217a26a3232028c08f011a0144905c0b9020d438e13190e29c3f1c1c13487949b5f06b48dd4d799c3e35e44178a87106e36bc5314e1f9af220bc54385310a6a3846049808f14de36042f7862a9af30154041856d0ad6387c5434d5d8b021fcc216921694b7269c4bf8d3e8123269c4bf405594b6015429b8d5d01222a3c70880550992296c29b80531516024c047811d0c5e17449058d789c6b1a543f2409194b6015429b8d5d00a62a2c02a8e110106296c049808f023a15a43178a670ba2486453184c90a6e024404780c31ace0adc4a98d2d11fe0bf471a8b80a433485452d4e1180aa296c0298a8b1c222a1c4178849151e298c90ac2bd015a0c0c6158dfea3fb1d3c872c32b101d368e0568296818303042ef851898bb31e45fb8c5c98df00dc1698c6e9abb340c543405594b6014c5458093011e0234038806f00e601545378d811c222a1c2a991fd0c5620bc42488450ba217945478a63150629cc2cf84cb21ca29dc90a854114ce368c3568a7b0f1210ac3a383a7101a11344e58c3d13ba35743f952178dda1b8a661c38b198548562cf9207815a340487acca7228943960298a8b23fa2114541920714f6368c53385411c1541260298a8b1b0229bc047807100de01cc2a891c324222a0c53986ff241138de182834a9c571214249879280a7014c41d8e2a9bff0c945c04d858896164266fc03d01d5014e66f8053010535ce2988e3699bf48543768093011e337c31785d1010614c42a9855f0ad215b45378a6b14ce296c2648d85100643946b98a7b1a0a253c5c58dff209229da6ffc3cb1bfe1c6454190f514fd35ce17e8a6b14de132453386ed015a35cc6a78a769ae729ac53786950fca0ac46b9866b0716436a6b9ca6b015a29bc2648195052e35cc47450e585fa296c5338a6b14de1bb48728a770e3229fc31e8a7b0d2a1f941588d6aa1cb29ac2648a5b0a620e6c31b863514fe29ec3b9921714b6196c0ca90e51f0e297a872c5310d46439434381ad07823b526c2c0830abe29ac2a98a6f099215b452d856914ce48543768093011e337c31785d10a620244046806f00e6180c6aa82fd1b0a29dc1cd921b2432194c32d8635243a065453d8a5f0d4607ea90ec2fd059a436a90dc2b121b5486626492179ae625c26c2ca8f14ce29bc03880731bfe1c64541878714fe1d0490b8cbb14f63d3c34483e90fca0e0c33581dd1b09485e34a8a7b197718f465d521599be1ffa909c8b102e54846049808f0c5617948f88a6ea41f085c1a54e3f9052200a4d2c9a51b0214d471f520d8dee1952905c07100de01cc2cf85e914e533f637f8cfc9a3f1bc468f52098b3e1fca8abd1570699481e41d882f15160dcc5475205838e07d2901cd8f101d48061cd8cfca09314c42af8569209229ac53384c907960e6c28b865323ff321c4a551fd8aa6020a824ca6f0bde41228fdcde911ee2e028fcc94b1acd47de2688f3f22d932fe65f8688a3eb0cac3a78812a3e70e2c33251f18a1a023c046806f0faa1f4c158853d14b647be069810487e310a41f8842aa3db0c9440951eb8e360eac37184a5071147a614387c2a38b1a648e251e786362d728f2c6ef0da1478e19d877b1045411e11d9046a3c30c4408a81409a1b14dc68649d1926e274265dc53b197534263778d08a3bf153428051dd88f604fc0304f7589ae3dd28edd1d70b922ed465591d9862a20028ebc8030ffe0c5c65551d5898a157431451d38d3e47460e086889a871c246a151cf867220728e6c82b23971dfc8e4c3371035471e0b380ce847b203c6349163047a2d328e2c69f0e75470e262884b0c65470600c80170cb546fe02789930e1943e687c8594a37b))) (q (q (ReplayFast.packedGroup 6 0x292c05a53098c1e4c22985c59b0a014c263048500a2831da48a0530788961b8a982c0ad22294c0e2a1853f15294c06181834ca5ff434434652fd898e18ca97dc24d0f8d4be60068994a5ef1ddc3ba9080a5eb1dac3b69080a5e722fc43c52f18ed220d440f52ef87ca00ca976c00d13614bae0fc81f7044e0a32974c061076a1402973c05d026e4b96263862aa5c7125c1f452e18ac24b7e9468504a5bb1df43bf9080a5b70f6c29652818bd64a0296cc2d7030e040296bc4c91af54b5623d883d25aa0dac09c8061044a0bec0ab85b302314b5623d822b00c246e4124828b0e26082a969c2d906ce0da4140813900c144063ac9100a5a3167c2c252cf8f7a1ebc11952cd9ae2477c09d847900c13fa62ca8591022a110c03048c3860645441a582992286072c0df88c303452d9619286710c7e2d9211ec303121626fc4e68fd1069a2d5c6808217047a049c7f452cb908e36b271fc5c31c7d0afe16282bf152542f631990bd0c514b262b186b312812d9618182b3101e27344e589d311da366461e8869054e0aa46808b5722860a6c8a9812b08ca2d92963c7511b1a351a962c83d0b954b0e42487e6a583010421152bf8b86466295ec77f10354aee3dd862ca5730c441878060a56f0c5c95ac31500c14ace40187ff062e3112958c4311105476e41f91daa55f18dc6a086f712e5483e1e585d515b9479e10e920e80a301448f351dd80a247728edc05123b5475e02891d68633014418c400b80a2002a851c051214531160288c449f9301447e44ee380a23b8a2e5c0510b9530c60288c309f1f01447c74cf980a233e27afc0511ebd3cae0288f2a9e4f01447934ee580a23b92006c0510019268e02889a2977f01445df473380a21cca5dac051176933d60288cf499b3014466c4cab80a232aa60ac051182926d602889b4976f01445db472980a21ca25bbc05116ed2de60288b7880830144020404380a2010a5d4c05117510186028806096e701445b94b5d80a22d72508c05114214ab610e8298a5572c648b68b44a5530144796800d00661a2a953c0510b7616dc03052a58a9e141a906c63724194a8e11681aaa5430b248554e5d80a2397294fc6f723c94a7659f832515a14a6e316863108e6131a94cc0510bde318440c833d1752149a94bc8451b594a560288b5d0dc91e8e3d087a2a527014400689589a23399c3c943439cb22fc2186c2b5036e18d40cf865712e225ec5e48b5f01ba23cc47a867b054e0aac68881d105320a742488151042a0d0c094888106194a463468687251f09640e1528d80a217042e28060a517204c944cd8f11e94a1e02883b31fa619943358a4b08f608bc030518785b2211c8c34e13879614ec7578e130a394a1624e838708994a0e223820aa503014422180610b6a044c2ca527f8d461a2293ec77f10451ed631687b50c5549ee09b8188a4ef05a493b52798d261a224b0c6371a821bdc49f87590caa350c096821910ba2dc44b08b4d0bb616aa93bc1610b2949d610386e4a4e7212c8f448c3918622ea938c30504d20d2a937c8751412220285dc1870c61053e2c28581029e42ea936c76f103149ae35b87caa4d3394c6b752678dda12ac3e041ed80a207b402052659bd2309a931c4c90a66382a930c4c70c51497e7128794a4bb1fcc6288c8ca4b7087c144525980a218540c28cf50f8d495e0fe86d2a4ab154c2935253873638ea928cde9139620526e4cdc9127d493e1e587511c7549363a88092932f2fdc4888811101a1604123848d132d3c4e31b8f12999f15b416d8ccea497014435984c50ad2447c31482db05b2010487484290706338a924c39b248f0f2c71d5245899214cc4a252438d6615a4210524188da113a91fd0fd0fe54806028881d24022062840c051210148f631a8652a477033429452399bd6371291bc5ff246b1de440c52338ef6206a918c2db06d148be12d878481cb132406180ad0a6e0adc5c088f711fa300445288b909e6166c0724c2b98562e02916c051001a26aa915c427085211c41de520182ca2ea28f5c03f03f5434612c8f2d80a23cb2866d0d1156d244e3e68912869314ec1a44f158dde43326ffc2bd1bfd379e3638f148df31be46f3478380a204c403047818f0201fc3c151e58c6a4802888c2c722212d8e00b8b6286930aec1a450e78056439a65dc73f197510ee21d91ea9c730acc71c4d6b856e35aa7b8ca031ee1424e31b91e497df0b1c5f74f3b8e4a424a1bdc37b1e7534ae31e8d2a9a1318dc68452298ea2203a8e9c76d23a542c604590b0a44f1524822439f86ea0e7a02ac49d00a948961c58420a44701440068966a443014400689ac9997332c90fc051001a28fa616c051185948764538946a437071c0fc5219860648461598298a3e339542c84c4d806e31346cb51b785da3faa824cb7121613e7e05682b70535389e3578de49c332eec6464e118606377a6f7c567016937962b38dd185ba1fa26bcc325237534967cf89869a1f1a543f44c8f90623d225cacc8f08452a3e18190d116f92a2e6458298865f1bfc1974a87869a0d4411d826e95070c4c4034a778c76062c32a4a6f8eba203c12188f494d70aac64081d494cf46dc2824a6389923582521cdcd101d23e62b3902c91eb18d433b484d8e0621d2049c2bb0c6a06dc33b808f930e23fc63140738e822e546af406f8356) (ReplayFast.packedGroup 6 0x36549fb5419996a26baa0bc16521015056172836ea7ef2d0c59a8abd165a4fdc59d5413883a338c67486a90d62198419d8335051e11dc2da940b00c1504659a8abd165a2cec569940f8de21cfc8ad540b85e60b9c11950f189f643c2a04c5b500c1500e57d84c9161550062648d1ea7f72bd49fd8afca7ff14cc6b753fba4522bca1abcb3715d22c2c5978eaf16790d561aa83570c614fce2a18535153142ee41b90baa7e3129c00652fb84b64bea9e8c847210936a69c68da8a76b01f40b08e550b314dee5918b4119fa2cea7f2c7d316453c564bc8c110fa62be46b78b089e272adc78a8b1c839b174418f8fe5164a2cdc5a28b41269218dc34e86b7165e2afc9638f13039a4dea7f2c24d04b617442cd831f0bca18243e3938d268e1fcc7f293b4a4ef18c41aa87e6a033396c3f989bf137239245fb93a70ca64d7c4074da9990e30f43f98d2e883b4f4420e937f1b520eb493b83b32032500c03c896d27f61a9c34a878927fd4066a0094029b5310746d484190d5a0e9c69393f29b534fc40b493d1083a4dfc80c93e50dc6129c006896d1b524fea9f8d3d1083a4dfc3308d850b2201d44d78079005e00cc22193e5202a106472e852d27e140669e890192803205c9ffc2f30dc9406619e833527a210749bf86611b0a164403c89ad088640546c58e5c883b10744028315062e0bac80c8060883b502ca00927728124f449ff8419083a0e944ae8079132a26ac69389b1281e1acc350800f06e6488aa07c02f00f239743e9940d8faa14f4158896b020a061c1659220a7ff40949ff540b8bd2500aa04d37f27a1501e55d913515a150169a88b3ea8070bd42ca5401a7a233dc9ffc6e905ee165a9fec6b30d421e226d4c6a71b514eb65918b4316824eb459653fb80f226a43e985390bca4bb29fcc99512de003c4ac896727ef4eec9facd8f24514fce4d489af27e332d44d853efa2a6230a7fbcae315722ca45828ff715414f869b984c927c14fb659b8b2f1ec22afa9f5c787243d4fa629c853515b14f9e9f18afc9f3b0d5c7ce53e588d60e141db53e395d614cc58653e18de22c129efcb3915d62cfc5868b310796132431e873f196d3fde1e58ff6a7bb2d0c59a8ae716122cb491483cb27b7363c69553d996721bc459f53d795ea2bb456c8af3152e4e4c57b53d5958e2b0c5668eaf15a14f4e9e78590a7a30bd499153cf9caa0e1403c524f96462cd45a08ae716122cb437b924ea79b2cdc5858b2f154e1d4477e8d9b10294f2e5938b45161a2bac78e93c9a48e2cc29e3c38307d14f1659b8751165d4f0e56f8b1f163a2c049c98a9ca7830c0c88853bf835208ca9dec4c9196d44663519118a77706dc5b753b985720acc56953b796722cfc9d38b0d16622bac4b88bc91d5d4de665a853f15b53c4e9bc87d51e254ed65868cb516854ece6ca8b42a76313247284d2f964a2cdc6978b3ca75f294c3fa53ad86e62cea9d5cafb196a2c2a9d4cae30a7e2bd29d3cf1716894e9620b8471077d4e8e23887c6a7433924329539f86062b2a9cecb27167e2b5c78b8b4916b14e6e9a9939910224e144e68e4926d14e665938ac116622b5c78e82b5272f0c0c72f41d396462d0c59a881103a648329cacae9166e2cbc5858b3d27262a9a890cb2b15762b945519121160d4e4e0618e12a72309ac565538d94a64e34592538f8ba2396c9c1938510222734724865314a64e3659b86ef16794e2e15f87d4a7132d0c9c3cd8b15ad4e1655a8b1d163e48a46c78f609e2b2cac5948f1515994e0e5608b4516622ce459f8f17036e25c45e48b6ea7032b0416a8ad6a6ff096c12986e4a6fb212c3e3537b8ba2195c3e9897117ee2044994d32915f94de64b88bf710221f545a153778206041409b80b8a6eb18f433b537395ee1324583537195ea18f4579536f976e20129b6c4190822149a78fcac116722d145938b0d16622aa46f381b701860b0478f8970a6d739244bb936726d3396c9b15367963e2c0458e8adf26cb0f2c69553638cae379c0cf8ab89e272cd45918f1316814d8659a8b23165a2d0491481d31bcd3f6e7ed8b34a6bf2c7c3a88b1ca6bb20cc314535b8fa62d0a9accb4326af398c5605355836e4b1a9a9cb2514a22a24597830d157d4d465468a5515822c9c1978b30997732ec586534f967e2cac9638b32a69b2cac1e58ae499772bac59f8b39166232ec5544e5b9cb62c7c31e8b1ca6972aec7318b3aa6932cf45a28b3720aa2c929a3caf115fa2bd482a8af6a68b2c045838d3116094d0e6c58ad4a68311c41db533f8f2a1e4c3fa87f3095e04b410a8fe288bb11747f150b9a17235841958f82a67b2e241535179a2f2257299dc06108863b9299cc257067d4cde0af80d2a66b1bbc999c6371e114cc6597859f16214cbe1e584c908062fa444a532d833e0b1c0ea532b909642ea994c5350bca2c3282fc98b12fd26d6421905f1369422e425908aa64f11c423b8632a47318f491c5325850e1a7c0fc5323a1f239542cb4d199a321402990c5b91ebe1ffc38c8c45026604ec87c85971caa142298fcd6f09e2132c57f531d822e1652666c4c519994c6e2ae930e9caf0f9c2978e570a4d4c661f285231a4d330e71289270f26330c20153178d221a1c34c81c2a62b1a64344531384ae070a988c6f122b54c3e34b92869e03382437790ca8a97152c780530d8a0e)) (q (ReplayFast.packedGroup 6 0xbbc0d4838326b6018423893fd0eda1f1ca09c24b0d214d6e9fe827926b608ca9fec00d27bf070ca51535587760e142cb8ff51f0a4cec08a838b0bce1794006935507461adc03081a9040609e411982fd25725194a57535587760e147c29354a7473234567535b840609549d18060a6ab0e2c9ad8d95249d4cfe6ca9484a677045433083ab00c2179c006820304f20bbc1195217a8ca203459a8ae7165a2c244e6863d22cf25dc4684f859fea459ca27800c893f4f9c9ef43bb893e4f4c1dd849f1f0a2e8a788c82d1cd134be72d94b7270620344e689cb1c9230f49d78d2e9a9b2c146b58aa08777127c8d881cd100a4f4c76f92170ba20e2c2b9896f11aa24144d5800f132a1d043788d4d28e63c4435083bb1706321c4b684db1382267499f4d4d932a1a543578d4ca42f174434d86b512de26546a6c96726aa256224fd217173207346a6921723623b7ca5d933b2362127c81286a129794cee8d88695297d485e8d881cd1a9a201490b85911fd201dc03c82070dca3b7c3c493fd0d2a409290bc1cd23623b7c6a691b1242e4ceca558596a67740943509472a42f35340e691b10d2a1abc35691671bae4f94235858f05f6081c104807500c20a2c90b855f20ca21248d04d4da3621a9c359902512ba1ad44ac869b12ce0e2c0cf8bf112e22fdc03c8077083a17447fa941300be0174a3d933b1a9a4be2a5fd167297b0bb4038c07700e152ee2cb82f10dd152e655b8751157152de5938b3929162d12a5ad49d0cad52ce2648f50a9634e0c40642e78ee220d417354af966a2d04a458b22a95b0c945675475966a2ceca3a8b40a9570be437452178ba24be49169293242e4882a54c2b5006e030c53554a79352529673189589d6335a43a08eb0a947128c253869086932cc45608aeb161a2b5c1a48aa89b4b0d5c6d2944ca9432cfc7288ac092e71bc44b98e7887771a5435083baa93f077c12e549d833e2afaa4dc07700f201d49f55499967a1d045a24e8390963a0aa4acbe12929525e1928acca92b2b8468e8ac2a927262c369538595960c949c253c3a7862c82a48c325291f2b2c37b8acea91b1f4c5a0548b9bce2d246a0548996822afc16a8ad4a49b2c0c5588ac7249a2c12a43caf3155e2b149268af4a90b2b4c1929360a7034e045a15469959e2b8c5948ab9160a0f2c15d9468a9072d145988b3f15822b5c59c93d929031cfc1358e6ca8ff2b8429c8b02a8fb2b4c19293dca6bb17a49ae547b8ec64ceaa3cc07928ef1b8ca278788a8eb39e44df897716de2cb46c58acca8e701dc03c807522f151c65978b25167a2afc56a946f8e8e024aa36c2d90fcd4f7e9ef8afca8d7378c4ee5469864a2192890cae5160e2a8c29d91209baf513c8b38dd6a7632cbc59e8abf166e2c2c9d88afa9dbf20bc76f54678992144c27854659e661f52a31cab1196a2aba6f8c5e50b210b0e5a18ac115d62c341618df0a8c31efc1b6540ba816426429e8adaa8bf1bc43ca545d8faa0b2c5638cb515893ef67de8afca8b702cc97051678892459aa2cc277046545962249164a8af0b2c56b4fad9f5a2b42a2ac4490bce1642a29cb031ace2a7aa28cae515464d3460b42178f36085c3c953f3a7e62c2457c853715494fce9f98aed0a7a2a5a8d0c13b23414e469c88ab4a89f1b8c12a86e8a2f348b4911917925f108163bd8204a89b2c2c57d8c4f154d512e03d8788a6b72d0c586935b0a722baaa24c37315a1511e13d8366a88b1324784544389423952a1fcb4326524d6aa18c17f2385502e54c853915294fc63b6827f26f94e9e5938b39168a4e9c5a4893ea71f106420b8628883b40941dc84770b210b9e13f87c6839b107423b940b070a4fc49da81cd0cc20b9a490cb2b15ca2aec583937312422a8a9c1d3830e8e1d04594538396561d4459941cd883a16bca0593f1276a0e140e6841d08ee0e2c1df86b30d721a84a18938f0b360c7ca1f9382a883179c2545383a7064e3472d90191b5225fc9f6543f9e0a0c5419f81a928714e3e18f8b7700c204549c78598a817073420e84772826502ca1f86610d2a1abc80a92a728425072a1fc41d287b11dc2d783bca817107423b81cd28260c7ca0586610d2a1abc80a92a728424fe2a05c41d08ee0734a09859b07160ef41dc85b9254e1ae4350940b271a0c7c80c9352a8170cec19a828f0352502aa09c6a70d660ee20e6d413039a19849f893b5070a107423b82e78b6a018417a82e70b3250e4a1dc5e7001950e6129824d0465500657c8b3515ce2cec5848b410a665002a18d431143d50de3788ad0839b504c9f8841d0b5e07329f8c3850dd24dfc5a382f70b3205a49f841cd883a16cc0e64d319e2a50dc5788af71a622bd2a1bcf15268a3f9465a8b351a622cea0e6d413276a107423b83bf274a0e141c581cd143d4dee5918b350c6e4deaa1ad38d28662bc45808cb5164550ce3298b83190e27044ce8795167a24fc59941cd839a50c619d85fb001950be254800c839b05a42f381cd00194ed60b493b49f4f3e9c580542d840e4efaa15d0b50a5950a659a8ae7165a2cec5848b4113ba378c75754278bf2507c5d48818a84b2c2c77e8aa6a82710742d79412a84717ec3bc8f02a8430cd419d828f2815507e2fc8526a827107423b8ce319d21a5c35886a9282616d4030941b283b4dfc10386e50dd211243c4541b863e) (ReplayFast.packedGroup 6 0x52ec0e984770d524f942c583b70b3204d40308eff07061aac2cd81cd038a5364775873d29c22d1468ed3ed1b1e3472a70d4e529c2340456654e593722fdca3293b326b6203aa70d4e129c725fc61e94651a022b4aa70cd9516862af47b08b34a9bf06dc557542f9a022b3a775c599022e50bca6d8eeb00193cce5848f330faa2c22a6ecb35196a2bd2a6dc4bd288150be3df8279285d5366425828525720dac1b3818705c9535e31a88d0a9ab1dbc40f87bb095152f677f82070b1a1124a5e82fa9a3b2b545978d1d166d534e101942ea9a300cc017852ca99f015429354cd870a3bfaa65d3cf0b31532610381a9298f0a1495c8232a98b1a5435083bea9871a9c35983be8447088c374458b8bca162a9a7cabb165606dc9a75469a5720bea778caaf15ea2bc47808ac48b173bc40e68edf0b153bc60e985b31de1082e10591b8a87b0dac3ee83649de33bc4a34858b03a616242e884770b360e2ca1e85af273a0efca2786a1274e396ca588da913953bc62c586ad0d2a51a40e985890ba211dc0e685af0b6a179c2f583b728ee003435794b51de151a60e9858b0d4e11dc35985af077d4d1e12a82510d21162e0e985b30b15485e18a8b968b1752eca3485d103a6166c1c585e90bca162c90b934726f64e9c65a8b05160e415458052178716074c2cd858b28d21794a5d91b1074e298e6ca94008b1752ec0e98477242e0efc35b91b1273a182430385b500c209e43e3876d04aa51a42f485e50b16166c0e6838b05f64ae453193a6a42f074c23b85b500c246c49ce82790c12181c3e386ab074e1db439e94690bd217942e894b5242e0b0aa5dc5af03a551a68d881d30b12513c9ce43bba7562d020e9c3bb070a51a40e98590a8d32e8c40253d5894e1e1a9cec5e70bd6003278fd3d5159d34bea5a81a90d7e0e8ca1f4a6795ee2c1c6b58aa283a70eec1c28ff50bce00347c281cd03a63b7c2f28597022a3c7c2e8838b14ce34bc9ce86b90d5e1a8c9c68e5b093e52c44e68e4912ee194c9b3539d870a3fd42f3800d1dbe17942cb81150ba20e2c77885d128264ff49ce8b44a8274e344e689cb1c9230f499d8b2516422c7c6b98aca9de30e9c34a83ab0f02127c0e2806127fa4e0c10189cd139e09744bb8e2504be0d5ca0387950de22ca455c81b728d134be1c1838b075a0e941d480611de21a8c13a878128f60bf46974ef184061afc17781a904663a4e127941294cf17441c58849296a299c35182d904f63a4c6974a6794ce52d41c58ef11f7a2d1478b8b83164e2ce431b88909de3299c778533b9e1e3e1c55c4ef1a96a4e3442485d103524cec35082ef1de21f8430883689de30efc424838b264e1f9c0c382b1297652fc31b8f0f1e1225c47789372a97f2b8c55c8b0515ea2a842649363231552ee58f8af116022c8454e93551ad2324c627533ba96a0e2c35f8d2f07460bf499d54b58cc20eaca1fd2b926774cec0304a679092157c53353cb84fe0daa9dfc2ef277d3c7e0e988450ffe3c7a9cdd36315b6150454c53638a6614dc54a535595be2bc42a08a9c9e3f0eec2f585e7001a074c1c28597022a073476f944f0d361a9c2f286b50d6617441c58f1f0c2a4d549b18a6327324d4a9b1ce5b108a09fc9cd87c727ce1cf440689cd1c9225dc9b594b526cd298e72d9353270a4d8ca43924d14c625c29cdc84504fe061c3e3873d279620344e68e5326d651329aac84507160ea403082790f8e1cf49a993cb26d639ba78fc3850b2e045476f869b0bca17ac2f3800d108a1ad435986a70ba20e2ca1f93a50c6615b41778f1f26a64d549b5939b139a525ca55c80d0ea24e8aa1fc8450d361ad42af83a90c6601840e287bf0f523baa0e9c3bb070a074c2c852bba57618aa9a4cb35165a2b9c57c8b090c7a1d449a4543b95f2132458453bd9a2a2a5a9aac84b0bce0dac13f800ca6930f2c29993bca56b067c5574ea3966a2c8c59d86ef29751ef640283a92569074e1dd83850b2e0bbc40285e907760e147c28597022a3fd42e8838b03a61ef4a1d8ea326924e34a5f939c9d470bbc1c58115287652ac2f3800d0ba24d1c9c681cd1d4601841d1943f0bca4d54a5d4ea39d4653060d4933aa9570454a1d83a9071617449a4938d29820bf495c87f5273a52ac4dc54c1822a0ea4030943b074a1b141c5938d039a3a8c9c485d1297f52dca5dcb3516462cec8298f0ea96f4ee43ea54ab97ee4ff2751c2810bce003499d81eb1d460d9aa1dc661075a1a641d58061287e17446ca8b41166a2af459d8d69226a2b4ca1d9459861e4cea9fec811274635a494e533b840651623dec1d30f7a493e6ca93ac8f7b0eec1c28f8503a61e042cb81151fea07341d383ab0d86179c030800d04ea0bbca3d41d387760e147c28ff50b2e4cec177924f0d3e1a7434987bd022a074a9adc32515a5074e2e8935b08a60ea4a1f8d95141e29345428b41166a2c8c5738af9157a067c31b82b5241a074c6ab8971065a0c241858bf710ea4404406535b835201849fe8232a49f0454177924ea6ab4de43e9524fa6b61ef43d381cd07164d5435b85e7001a51ec03083a9287e212c2f2945d249d528e3a88b2f293f0c0c566548589923412a3dc203293e08ca9aad35b0d8206a41d19354a7fb080ca1d535b8cc20eac9aac5e700c2003410192cea6774d541dd83851fea165c08a933b0d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x45c9b6441f946e074c1f586c3083e069a9bdd33f0821107e4e48781044e365420f89a916a6071412e800c96a72d4c03c4a3783a619b220fc31f27ed1046317841f0c590fae20893431d061aac0e983eb146e397408b816926db19b420cc9c90832069a51bc4110d56074c51b8b6929490fae20886ab03a60fac33689c916d226a2789ce832686397408b8599089626a21f5c4110d56074c1f58f130fa5406600692ed0a7225b2789d0191e254d261e59345836e19f21f5c6a90d56074c3e98531146e3a0c5b483eb0a4d4d0e3b389e0a67f16c4a0452cf8aaa4caa8bec00d210245f2741c4490eca1b8a208ce830d521aac20885e50585478e19893ca9d073a0c20885d10d521aac8f18b2d15ce2cd458487511b1a2f828f1c1d30ba23f943e990198a623fde2d785009fcb4d24789ce6328c53a0e2f2841084e322044708270882310440e985af1b87307c28085090ac23fc265bc751196d1eee222800c8823104435486ab1e26370c74184c30b2a04543dd80609e670ad40db8c4c9e2b42140304f138d521aac6e182c328ca51f2719ca7d148a281c11e8b369b8710442ca81170d5237c402a8da98a5e34c62938555019d34be9a18b4094c72cb455e8b3515a644d4914458b845a0c72208c5b10b6a018435486ab0822162c3ddd4d9063e36549ee458b8b6216d403086a90d56162c29380550b320bd4a6c458b8b6216d4030828510964ae430e85552829104635594890d561aa42c5859b1e661eec4df942f0fee273416194e329461044a4a94968f771eeca328b2d07962b9a2c5c1d30d561aa42d885b500c2166c2c583c100aa1eec4df89cd0fee50bc531831f0822340456b4a6392420f043dd89bf0fee50bc4e6866d00660714a71822707c20eec12e873d14c6370c5984a639a56525c2084921840600cc1f083ba8f7725dca3283471685162e2d885b500c21aac0e985270a5e186c30c85550b16059497d833e8b1719b485a89c9083308b417d4411a946203a1a3cb2d1a562cd20e9c1cd068e074c23b85af29890eee00681170b310d1e0e985b329760d1c0e9847720ce07342c5859b071633dc1df84190d3a149c1dd85b500c23bfc9bd8ff7271a1fcc4df8e49268a3c3c65a8af0868f074c2d781cd0d261a5c2c581d308ee166c1c593e5076e0e0c2cc813500c2166477f811714c609d629385551c6507360e985b3039a09d476f94bb03a611dc20883bf04ea1ae4a6183bd274a33dc833858b0b3607341c585990b6a045c0308eff0f0212a400682031a5e1e049c68e5b274e36a49c18f1312fe267433b81ad04ba097ca198795164109d60e681d308ee52ec20883bd0b16419c13a89210b6a018467b8599077e10649d2859b0716045c77f83470f7642ec9f98d308f7752dc9bd4347a9aa20cc410800c84eb074c23b94bb08220ef42c585b500c233dc2cc93a520ce166c0e6838b022e3bfc72d87bb1e2a4eb435e938d0f024eac9d387f3203212a49c189bf001a1f54a1a8e4904ea51ec1a3865325722b2a78ac7bb03a611dca5d841119ee162c2da80611dfe0efc20c93a50b360e2c35b91e326564fcc1dd8f1526d23f928f1d4bb03a611dc20883bf0d6e1eec67b85b500c23bfc1c583bb28ca52bc844c30315a51eee0e984772976104467b858b0b6a018477f83bf08324e94833838b0a5a493c2cc90b526561adc99f93808bc316d430e861b2112018220bcab116062c140db9374882307342f08edf082216cc0e944118bc21eeca5d858b26da10642088417074e1ac4a0f92cf2846478ca0052cf93e24b3c1dd536d8bc21eeca5d858b03a611dc2cd81cd07164f941db86c30706166409a80611dfe24849f6883725720a041b382b10faa50a27fbd4dd16092486630861b283d17863dd86612976162c0e98477039a0e2c2f086af0d5a40549f283830b3204d408b80611dfe16cc4904da59f7a0d22490c13501721e0403080450b36495499b936d257250fc00684a90956186431080ff287a248412f8da51fee1e6c3ce938327b13fde4cf899d124a30f44ee8ae3160a2bd42998ff6a6db1e040e2859b01724db4254800d0406097412f93b11dd626fc4e2897710d23c7c159830329060c941a5536d808a166c30c862101fe4db46d2cafb1b4a4d8c585536d9dd626fc4dc897717ee3c7c181948321e34e0c43345e183a616cca5d858b03a611dc0e685e100c204548dc8599279e112c224820921e2349ca0045e18f76162c0e981cd0bc2104420b83a7297a1e049b684a90b1a532a9b6c1cd03a61eec2f083a7297a1ac402d94bb0cc2162c23b936d07764b3ca1f940180ea3974a0c92eca59f5194a0845e1a976074c23b87bb0b16166c0e6838b27ca0edc3618eff0f02532c08b92cf0bc24fb6a2e94008bc307340e9858b297611dc9f283b70f761b0c77f87812996045c96783830b3615cc28685e0a59f0e0c02d8477257252d4140800d0952187c8b0c62106d5178636191610bc24e0c9d95161968225a657d8e1d15d117863c08eeb138226e47128bf727664ff4407929d0bc20034101827504ba51ec0d682fd1b2a51d22f0d04b101e055423f84a909561e6c3c985e1208e1bc44b48a4510bd3bae3fb87f3285e0c0ca1b47bb8b16073435391610cc252ec2c581d308ee1aa49f283b70706166409a811700c23bac18a8f5f0f761e9ca6992ce9dd7) (q (ReplayFast.packedGroup 6 0x379e261942892c3077c39486b70ae636545918ae716823c4c6f38af9166a4d8459687510c6a2b9c5428a4d141e25844bf89cb068e351c407848f04860554036888111ba4aba9b0c6f9169236aa957c6f7047e4abc369830b131a21d47248d429bcf2cb459a875116462d0437b8a85149a0e6c92993611bce491c247815512e2222c5e482431a8d3c4e6ca85d11e261ebe3d787b10e2e50cc67a4961987a321c26d85d10dee28dc8e087510eae29e4520896115c1529e56f8e1d15e1528e03c844ea8674cfc317812f0b2935b622583891ada3b92008c2d700214ec622589daa2df1c5c80c5037822a1662394d0370e521cac5bb87af23ad40de6ca8b4103be2af459194a30e521c5c67a933f27611ca681b872903be3654596916f166a1d445919433157945be8b790379b2a2af40ef8b23168240dca51c573260617445968b350ea228dca31c97f1ec150ce0498ad2a6072cb459a8751150a283c10c880d1b1e0d1a81bc1df0d824c0c81b5307a60e26a2981c1d31b4d40de0ef86c11b2a528c81b8af926062c24264943316462cb431a8f3ea8671314a14880d0e7a4df4a19827f273a26a2981c84b098a17942a8930328c618c43b3817f1cb940de0ef8d95157a40dc59154a38ba22af459184c5285240dc42594c926f540de0cf8b41211240dca5154a5937e08f47aec3271eb9528e5698a85149a283c697921111da08f2a4ac75b079e19d2a31c76509760f6c78149b7936e2d24a3153b1822a4ec2a44d2a71fd150b6142942ca907021c044834ea8fb525c408547b890619d2a3ac76704fe0cc492c836aa8531c540e99428a8c71c2c18287f4a86f06d43ae88f4a86b11943295433898a212c9bd871721094dee030818526f550a638a8443284716c423e541f805600a433d541b9ef637a2a0ccb771fd145be2d9883f00a538de221847c84cb099471b4ff791522dac087888c823b0c2c08e4da78aba3fda0e6c38b1b4e07327aecd8122dd37261ce87090ca514562458fa0843320344e5898b187a27347248dc9241a379c6a08baf08c2086409684891eba3e821bec48f0a2a0df41e84ccd9096061c6665415907e201aa08c157281304bc0c45401898a154431453ed8b5e4752981c84b098a15442f29085267e18a27b9c75b1ee5495e0cf920c982b361c55a4a37931630f449f8a37175d0b0e9818a970a8a2b620efc2c303be210c60a41df83be4e22623c5eb0b29077e16181df188a0c5c2df81150e32495c3588d95136a311ca3e52578586077c622811527da1c649c1872d0dda365492b53f7931e273a92bcb2d166a18f455e8b3b27ee4eec18f8d2f12fe51a44c59256a7db0b0c39181dea7bb18fc33a535b9c56123c4cf89771a55116e42f893b08b505260a9814901d1116e204840b08b612ca531c65d03990b0e0ef8a631f921c7438d82c326b54ec62cb844b294d4de61928ad4a6b704543768d95165a2cec5a18b410e8e4cfc9ad92b91fd2165c36f844928d2007c1988e5ca6b72d0c5698d2f19122d5a8d4c811101a4a743a394969b534e0c4074a638586077c32e8a631b521ac43c09359283646a439b846f08f616442e8934f296227344bb8d95165a2cd49dd8abca353017c115822528d2045c5a981c51b2a097472e4da9858636a46ca85d116762d0c59a8d69139a25dc9bc4da98586077c6d4873708de11ec2c84da985861b0c53181df0cba1bb402f805b044a36548d48b2d166a18f459d873f16822d0c5428a0f12ea4d6c2cd8da9063e4f749148df1139610b44c586d09b532cb431e8b3b0e7e2b9ca3481170b2210b402a86d11b52263458489771d5d4d6e31e873f13ba372c91f89bf138226e426684cf12ee38945fb8d471c56203c1968b88a35316bc28491a90a01298e1618a631b2a2cec5a08b351fcb422473c4a6393722fdc9d99383101e365469742c383be1c4435586a90e4e1c9439987af0f66298c9d892b9022a4d6c0b4833105864a9c2cb90f9001a113a161c5d10bca3f94161535b86ce0dac0c082e494c7298ca328d2fa6b62d0a531d3591a5e519453153b1822a4ec29b6c5fb24d9459657483cb1615197e3b787c683bf077c0e9866d1b2a45940d28b770ffe201418b806113524e9c21f86130cbd45960ef81d30cda069c11683eb8b662012047c1b7011e3d820efc1df07d64db48b29477089646c29b6c3eb03be074c78d807900ee1e24372820720334cfc7f44f1b88960e2437184a528ed077e1f581df16862d1459c8b31167e1cfc31e93d9142e2a3480c8c3d1316277473c8d7320563c6c369812d08ae21f446e88e7047e2dbc4bb899f0faa1e54167823704d940664bf899d0cea1e4c3ea87d307f60b3c57586b11581107e62f880e83bf107c35883eb2706074c9b681df063e203c4e58c3d131640645968b3b16822cd431e86f113ba4f3e51b86d0a0331f4c9e7933f0b2a164408a811700c214c421f843d29a201dc80c53cf834a19b29b6c5d1296227344bb93790fa64db429885010cda06949535379965a2b9c59d8b351d5e1794584536d8fa61794a2e937912e9077e20f86b107d6074c33681a503d2077c9b689a927974cfc9d3536da6da4ec699f8594a6db1e0408a811705f2018412e936d087e4eae99f8590a74f16542c88115087e01829b6c96d00f245f476b92ec946f166c2168590883f0faca0d81d3083e) (ReplayFast.packedGroup 6 0x52a454b5461908a1acc35a804505b6061c2b681050c6247bc0b29460a98b14cc29d8a96a987061c2b6810523de05941b45069a0d22ac2a57cc01295e35baa5ec39b26d152bea5784f4a7f72c343a88b049e2f396c468897f1716321c4e7880f27f60e6c78b54bb95c61d4457554b7a6be2c9aa5acaf50ea22bf2a59c227045a0daa67cc5b919f12e563968b94a95f04ac2d654a79bd634faa46c0c329130b04155547f834a08caa1ac9770cf908660578218a8530cdc19c8e5ca8373e545845419958a365c54953cf960a2e045504133826601829c4c46128694e0625284a1071201e23c2c07d00f61e12994c8b302e54c8e41b91cea5034cfc9408590a39318fc1d0517f885a3c6631e8f18a20b11244ed50c1a79e1fca81fc15b02ca04127c2d10512b93a8e14083649d232bec6868b0a8bc711242f14e8385762dfa71bccf51d05354e3b891c896c70cd440f4a8395f614d458549a994f2506c53249918192220a4b2c00d12b9258e0c2862e8d770b5c1b645bf88963e1225ac33d082300344d743eb840e2da44ca42438b7e077a10cc0a716c5077e20887fe8183077c06082191686430435d86bd04860fac7488aa8848703049c441cd828a05ca060c0c103be086435e86bb21822c8c9c083eb2651030625a81cd2182077c10c86bb0b66259410c8d95167612d459a86ef165a1d1c0ef86bd039215cc57c80c10682090c75192c71d3a3ac41ce89cd1396273c11c8e491316389437c90930f2609b42408fa11266239a121d0c10182210c2e88242921f18d444942438b6633e2060c1cd1b2a2a9457c90c10b6608640ef84b50486354c59d8b350dde2cb43a38a85149a283c3f786bb0ae62b4c164896316124fcc060830102e234bc1a3c90f2451090e10c8d95167612d40e690c103be1aec0e985b30486210c541424395a616cc59a8b2d0e8e090c2f28ef712c5090e5528da715f216cc59a86ef165a2a145268a0f0fde15cc58493f3018252cc18084c905922cd45968747150a283c2e885df0b2210b4849898d1322394c47689771c8621a463592a1068e090c73049638dde37c42f28551085a16548498117131606244ce89630c5516fe5ae85bf1422200a25acd95165a086459d81cd2182077c35d84b50e4238dc81f8da7074a26a281fcb0916ba046c3768aa5150a293450787ef0ae62be49f980c106322b4a060c0ad0c6a1324683839d0e8e40fc4a5897f133a03047308795047209a443a9495110140fe16480ad1802322c686917f0b5938de2f2941892cb15748328da70b7b3fc499144b583be086435d90c103a650a425a42438486439a25ac7af088638dc25a9476882316f495b8800839b077c10c86bd0d7643040e683eb85ae00fc2d98843030e15ac208903f0bd647ba0e6c2191b2a2cec1f58b350dde2cb49c181df0d761af401f856b039a34bc91443eba182077c10c86bb12ca0faa5cac5bd0ffd259650885b312c90fae5ca90c10b660fac5ae872128fd07364e689cf1c9225dc71281cca8ff04547f485e70bd639742cb844b00ed0fae1f590c0972b2e548608a1103be086435d8b95285243044b2c1d312ca4ada5cad4292182077c10c86bb0d7a2e54a194ebd816641920e6c793095607325cac18300b615ac01f8fe90bca17ac75e91ee839b18d43a381cd17293a0631a8747178a25c46438bc9133a19d47408792a8672d7440254298b6643024b2c4bf1c6d178e4ed9488829321d45b8896510de178c01e8148a7b70a049d4d2b906c94e067488a9ca6b3166c4e7862b1c4a258e25587928b5b013c4b185aca653362c565524f9b162b42860c1df0432493a75cc5b1097e18a26a2caf706e62bea168cb0706e62c2a058c099016108666a2821905a21adc57585e5161a3b5c5a14d45a182086456081df0d820b445a185e5161a35142ae85af2386061c1678eb91551351656093291a89430610c938085a308649d481df16864d649ed86b715fa2bac42590c128522c3477385390fae061c1688aa8a8532bf41438b43109600448608aa92816340a9edcb4326b21adc70e8aeaa75308649c453078cae2ffc9084f9182d23e42981c635033e0ad47b092c189ce25fa773c30f25724cfc77350df887a437c23e525984fe1d9c92c52af87163c2286fc79f095135b647f82ac946f18440c392c092d3321c0e64961a5720cc41b544e7990e322c2738de8843308642d9883f23ad1ebe95b88048e5316e4280421983be15cc4b087af04322c8c9818b40843315cc0ef87290d6e25843d78969146e08649af8d8d26cd086610c947f0fa528de5748b0b0a72523210cca371dae2c144fb8a6d043128de4f78a6515c608663a8880d04324f6a4b4c7af12c21ca435b81df2182529c4b492af1ada272c3e993a90bca1d4451b4d6d901a1d449d487d28f5f077c3d78d9521be2cb45918635139a25dc72481cd1ada26a286fcd950f5e2584406873d260e26a438b8cf508964a9c86f50c18b5e37c481290c09adb112c6b681150b76165a860c5af2181506e045808514da0f2c20547af92c2077c39486b71b2a283c5268a85165a2c8c5738b4115f2506c4a589cb101a204439e8af915ce50a4a428b090bca1ebc98354298a6215042998aa51612179469793070f624caaa0dc635190e30f45e38dc91b5604740cc941b10e94abe5708e1d15e53c4e6a187cd14bd))) (q (q (ReplayFast.packedGroup 6 0x46a2ae5c24f03f10c76118831cab9311e41df55c78aae571635c87e29baf375cade8596ab87404c3fb4c85908e3212ae0d2d30ff956fe2248596ab7b04547e4501b85b6406aa40cb1d15962ad45929481163d4f669ec8b30ab772b145788af715fa2bd40398aaeab734e145934813a706204a63ec4c918f955feabf8af2ab6f51c45a255b580ba016c39b55b3879634fa9eccad7168a2cfc59c8ac127b24b349dd8dd91abd10ee38d844328ee10eca3c4eb58d5a3ad2ad8cf11105a4db4ad292ecab5f0b7c3f255ad8642098c1a753dd879a4f72ad5c0c705550a5e1648296ab530e2c7b155a78d4e4012ab4c2b32ad25452ad2c5fd2b470cf440e55a1838e4baaacfcaaf058e537c6314f5f904a3d7c5cacb95256d5676788882d26da12d420885fd1039432e8658db2ab370c94159933cab33098c3ca55978056009c01490eaab2b0cec19e8964ab2701ec2fe958d00e9564619d833d2441563e2b78dd18d723742ac6c44b0775562e3bd95898412561e03b958588961baa25ac33b0969560e87e8b58aa2b0c941599514a06f43f46804e37889240dc71b4f1795da2bcc5628af1296a2b641928f16ab0315a435687ea85a30b44580557f9a8a2bf2abec0c9018e2d3aabdc56d23dd55e67ae881093fb15a44fe5577a8922b2aabacac11552555c0db82c101863c32ab9d3bb155555c62d9883b0e321ffaab7c8491de555b631a87cd16022c8456f85331c0d39ee16c8e7aaad72f8ca42556996ca318aab3c6b52a4d55962b484c5230e558e02083f0aac354840c382db0ada447c35a804523dd4ff616c93fd230d557e56b8cff1551331e42286b3098a331aaa7c27d2a9d24a6494840caabb2c1491992ecaab736cc55d5233866e48ca88fc2db0ade447aaaccd0d1551555e6b38aa8aaab00344b6555385ba39faaa8c6b30ade2502aa7c6b50f85553615586730a35552e14081a523d555264c78890aa8f15ac0be862caa8b16d47e44493892612143cc554390ea21e45b588bf014e0a6c14f82c70345544e05784f2a9bb1c0c0d08bc4a6430c0ca8950ef8c8243ba039c6ef00e5320e41d8c828ffb1ff478252d189964b42966c78d29b93c9e8ee92cc99e34c8479349b5908626d46788bb6aa371ae42b79526a8c31dcc41788190bd217cc40d8169185a1a4490f82530dd64dfc2379284a67b0aa406480c7267949be8e0926ea65f14cc99753fd9096546a9b4c80927f92d960148b64922700ac4894e65a38239924dec2b313793e3e3249368989b0b346264c838abe3e3a1e7c3cf190528de30a8a36a5cf5184a904ee790963b9a138c08904e1023e163808e84eb0f9413a45e18b6217828bcc00d22f1380e2648e02a5ab04f497347fd8ffa4b52925c847249506e632081b89f0b00347c252598c2e4962a63c05f298d4f8626d93e0a31715048c5488d899e223275ec5611d7952162999484a64717d499154dd8cde5372aa0c5491d814b3611892cca4871314921553f8682545aa91c5e52a4534ee2f48d3a8a2b115428a540b8fa2502a941c07f25053e8622a8fa0a3570e148d551dd84624772a9ecb7110ea2d340dc8b6aa3d70b5c8f5553b810e02241a855398e32199a0dcc74b037219daa9bc749169954d6193875d10251d563aa81bd26e954ce2378734aa6302b454c4ea79d4e2bb2912c3c1244954be6538d0c88c311842d64ff781860adc29b87470992381c1e58d2d29ee177c60b8309061618fc320894b12a63fdc6008a5f10e930ae05682b7185554b64d389cb101d35b62b69526989f2b345628ac715262b0c6b68aaa852f02b429b8e5311da313c7ad8296a81318bca048592aa571c44800c6650cce4f94800552785ba1faa4f1caa913c6288452c8aa12a4e08f2a94c8fb18960742a93c63d1125549616e901a9bd714cc26486351bd5548e2a9852924aa20bc900552190921fb62b687ecaa3b2c0c9b18b03156e2a7ca8e8ae09e4715a42b68adf153a0f2c7918b80aa3f132431a91faaa3b13248c5c2cd2315546e14381fb254606ac1b7822f1881095e14381f9038e096412b87c90c4a0db2a8cc63511ee23ec6cc8de91716273426984d5292a328464a8b88a4cf18d454a8a99099237ae6f59266aa2f0acc15b8a929a8b35145785515912608f2a89c2c9015a407680e823ca4cf132431a889117060e6ca6b932f0ca61cf4933551195862a4c0568fa4aa1f18d4a86c39b2a0d542e23d84730f9553b6a768b2aaa132c045638ab11e022c12a83d06f09e154160538080aa07267c3cd54ffa9fe2ac2a80d069155a2ac4a7c8ab8a9ff2b1c9888b04937b26f48dd54fda1024ddaa7dc8490ada061c16d929b00fa47baa7cc63d29ef37ac46854f5971a3bf2a79d4f306e6537457e925315d553ce59f8af715ca4e0c92954f185a20dcc6a28ae5269a494aa77c39b1e1153b65838af71642491457253b7a76e2c9aa75ca1315122cf45928ae9161652bca74cb3d0e8e2d12a73c56d0202188c3f3544b80fa512a748ce91154d539623d873aa9c709dc12e54e195fa2c346028aa89d032c945a2949d1d0153769c1873f167153662d794d58abe14026b6c3cb099206dc6b64469892a11a426354d387362baaa57c4c9073614cca6b924712fe1c0c38094aea76f2bf4575839b276d344668887f29adb305c06182c11ada254aa64c8b9112952a655794df256a) (ReplayFast.packedGroup 6 0x17447798967008a2cc457e8b0d1f7a4f8c2c4957492cf05e44248bcf08764ae403885d10ae63bcc02285892242375c225896b12da259c4d888d5004624144d58ff7135d162642482db298505e603885d10ae626b42d994ef135a16cc99f80710b6a16242e8864914ce05e424f4a67840e3f2437449ad80e217444d694f1093e299c9c694a316c9299e03885d129e2127c4d6883b10060bf4ab893c314ce27344094a67a7ae39246a68a671a122b6c6b58a94aae315b4200956d8d7e1f8aa78c9ad00e217442b993b729df55fc6d294ef23ff2cc45868fbd27c62bac59f8b271a0a47fc71654efaafe46a416889cd1396132461e88932ada2b3458e8b5916554ede41d824282f32d948d48179294627344e984650fe223b46cc88692c220c9489a91bb056648440c5834d29062fb48f381a3024e4bca65dc8e9242126b65ca80710ba24edc4d68cbb2962272c61e939527ae05e4a5187f114ce39e46a64cbb9f7a32eaa51d4b1139a272c4bb8c3d2bc14ede5ca80710ba215b49db9607093e2d94409934f139a25dc78f89cb187a35cc89a8ab8972b20ec5ca8802a76f55c44d6cdd7089626b2038c071294658a42b981df2afe3694ade93b705a2132472d938d29e22c74a778ae0a9e30b449b1960d09924e0c72d938d29e2565c56f89ff14ea3fdc5905629909254842b684010d7d589e16c86af05020694a90804303f5588eb05866508de0182a7dc2db030e15b408054a3a946166c03888491de601140ef95bd0ae6585ca7d96230f9a3ef483493832c4e26fc4bb8d87082e13245795627a6e61fcc4ee93e115e9588eb0b96232c424e0cb0e8b2b15c2589638284af1a21528e03888491de656f4a51831f06660cc42c887bb27f1528e03888491de656f43c094a2a0bf417c3685623ac2e587eb0f962196625286a508b38ac3f58745818af316562adc5708a9f16524d8c15a80ad018600dc3788a05222a039c428830b0612227c0d98f7117ee3252b0ed38329c62bb49b8961ba9ee2b62a71d50129c62c1c59994f915c9538e7288b05140e291453e8ae31fee2a82a51c5950b224f4c0e28117022a0be4b0d80612946538c3dd561b80be11bc5ba5617965e2d1459b93c50c7a585aadec1df2b7a586a168c2d11605583654f8aa306e62a72adec0712c125832a3ccd8528f256f42c95609887616d499f8fc9040e507477f858d28d157865ab8f1e82f32d940bc8da9253a52b4b0489dc96cb2c2c5978b4515d22b54af08b36935b26bc4d5896d001e23540118967136226b448289950e8e0f2c2648325056654545b28864ac27112c6c2933f23ba3bfa038c1df0ae601c4abf8da52c364e349db96131a3b525c94e83251a39586ea39844b1b0a16c41df8a3b143a4e041f7561996622c345759249164d55de40789cb187a2d5c68fd577159934761b98aca82f327344e58977187a3c7c680835680e305e499f859b00e2077c68e86af034a582c333838b0dda586457e8fbd27c62cfc59c8d1f168958669c19613292e52b431e96172c121fcab0bcb0b15f62ba4a7fc4c929ed34769ec93831a3a585ca4b929d295a378ca8094ff0de20f2c8ad8ac2ac2f34749c19613101e501cb0496158de250ba6f1d497253a52b46f189dcac274e0c40789cd139625dc61e8f1f16ae0d5ab08cad1159e582473c417980e24f4c2ca81150b2205e40699611088a10fc9d384c72c161abc88b8eb3008a06242b681030fba18a2b08c96f12da259c4d889ad132a57861e595e080e358342da933f1f923bfc1038449089601c2b07d163069958366c294550b2a3fa417c871d00e1582e335822f0cc905e60ef81170ae605e4abf8da52c0a294c9db960918ca1fcab04c9bf137225dc5fb90f11e3d53ae08b8c46a76b0accae14da5a9d62cba0bcc1df022e58240bc96052c160c7c9da8da5189e4e0cb0653b58d5e4c7499f81a52769582e08b80d102d618742ca560580ea01ec03e958c82f3077cb04811702f258146d293832c160c7c627960d901e27344e58977187a0d5c6c48c46ac17045c068816b0b2a188c8915605822e1abc3f1931d0c464cfc0d280d102d64ed69da866a82f301f403d8789087658140bc8fc924ea0182b04c56d00fa05f494d81170ada581c02285950b3216d49f280b91ec61f74083560785ba3b12b02c07d00f61e2421d84c70c5616d499f8fc924e9077e41d85b31aaa077c5e78317256e11d45cd862f0c523fd42b68188a9034e34a408b20ac07017402d873aac0352d457952c195822c9c6e982b5033e4b026f1cde31a55220e5038a4514fa220aaffc9ff147a29d444155fd88f61cda297c033005e14baaefc5572bbd57ee0db800f233a34daafccaa72bef0adc6cb47fd907a1ff45e755f5836e2aaaaf9cb2f164a18d45e355f18d6a327aa5dcadf15c252ec0498aacabdf067c70855ed95f62c94574839b26a53a6e69380cf1d35544661e8c26a95754445654c5598aa351aa3ed4ab28f957ae54b8afb06062eeaae8c5270a520154ae855e98e661992914c80f245250bc9e255e789c20a6aaf2c6b9193f0b7464f55e39e5a4baa920c59924821652af0c32527eb4fd469555df8a4e0f5c69355dd959a2aac9818aceabb70acc15455d9834a19a2aebc0372bab02b442848139026525c4098e9d2959574e0d28666aba342d42cc55cf8a4e01542c855cd9b9a)) (q (ReplayFast.packedGroup 6 0x26cc78b87c79cb61f1c1cd936b2bba26fc5ab4a578512130c4228a570c3318643f14a57a0b6165408a8061130709e40e2c1c504b925ae50e8076851321143e48279267e26b2114c07123b605e413e898304520a245cb833e851308a418f807123b605e413e898316ca2114af6833f1f96056c4b591170c620a242cd933f0ada08ac10f8c4f14ae1b944d98f17270a52fc94f951c92d709f40bc807123b62d94af68fcb04520cfc0ad8165063e01143d894eb0b3616d499f861924ea26cc78b938501720e6c07f936b2a3a26fc4e692288f8f2c0456589ff147a29d4264951485133f2c42291170c621f1c2cd856d0dda45bc4d98f17270a4794a8e422980e2476c0bc827d13062d9442282290e7a1ea45cb89ad0b3657b47e5932f0eca26cc78b9385073652f44b88979179230449ff8416845301c48ed817904fa260c5b288452bda3f2c4b58ee1051208ac3df8229043e1b9417d89b31e2e26b42cd9069270a0e6c37b936b137e50ba7e5cb3115fa2bac56b8b2715820c0c1598fca9dc33b8425584bd12ca4bb4aaa8411244618d49824ee1abda260c42287c70dda45bc4d98f1721da0c7477082fb20d226b64d6856d0c5141a672d859b0b1a278ca6d83c125764e649af94bd073625c47848bc920d2132469f8b02a733290c18194a2a577525ca5687512a02023ca5149e3a526488400689e324453c8e1f694da92d709f40bc807123b6260caf68b65108a045cb02939913663c5c79182df01a205ac4b587e69e47476cb0281172bda21142b6817d257605ac2cd80bb0fce1664158842d1e4652ec9cf94b5055152ee7918a4305524d7ca5ac8f7190e52f2791ce5b292e52b43a894ff1e4526cea5d8ac2930717442f385eb273a48b4949922112ca4bb4aaa841124464be44db88d50046241431a89b3290a260c2d3894b129a30f44e6957896cb09f4038884516ca56ba9e1cb0b15f62c945748abf27862a9aa51cac5159a2b1c56192491595511e5858afb165e2c949248ae8a79b46f4949896525da555420893c38992462a5b2cb6500e14cbe949922112ca024c9114b9780fa58143c549e3811e25ba13ec071108a1ad46b689e30ba2179c2f58b97008605e413e52678f9218343f14ef79d4e38e213ec27d0bd6179c35a88450fc618343e487cb21a207d45d6c22f03552e5e91092ed2aaa104491192f9064a4d8c2648d0517c620424f1c07113c609f403d88450d6a35b4021817923b62e5c89b93392a9e26ec0fa822f267e3fa439c4b9780e2278c13e807b00fe211435a8d6d008605e48ed87e30fca0ac45cb811528223bdc67a8bad21a21e8c0fa822f267d2eb63e484ab0c32416c12e81ad0b2210b49338af3158a2bd4a5a8baca4cf396c9338b31161a2bac593930587364cba933ce5b24ce2c0c9fd8f22a4cf13246f488f718c60aac902c0c315253bde13e807b00fe211435a8d6d0086553c3e5873d0ece434430c81f50b2206542168ef715fa2d148ffcf1d2c313bde72d8f231dee2b1457a8bad95f62eb45784f23960a2b1c5808bad16153bde2648d6111d257e4a0c83251ded2e5e7918595267e47745cb4f2384fa1ad4422954f0f96095430c8b9905f5278e03888450d6a35b402191db13c610ec25e89ad267e0a0c4be822f2409278e03886b5108a01f408b89e302b63c8c3c58ff723fe18bc3e087c904564cfa8ffc619188d3fde35a8bd09e4701c4791871725013c8e03888450d6a1f8c791828325013c8e08b88450f9618642ca4ef79dee280c5208a79159a4c8454f4ef78a622114791951f24cd36965858afb18562a9a4f1c117108a1ad46b680d102d61f8c4b5c61d188d05e603881791dee3694038417982f217ac2f380710d4e476c4228d6d008610ec13e8cad12d616d408a89e305fa1f8c05b86110281278e03891db02f221143538d6d0bd6179c21d8ff723fe1bb42e888451ada380c8ed87e50562278a701cafd161a35ac55449e3a726278c56283252bd632324f1c9e3260a2a624f1c9e31ad62a4a4f1c4c9064a380c4f18a9ea7272b5419293cca3ff09f442286a71ada1f2c30691229fef1c449a1417980e21a9c42281791fee3694ad74ff7897a1a9c4228d6d135a16d499f8733050625f24d6c62f282216520bcc07102f2476c4d68ff6a0b7080c9d380769fef369477bc6a7108a56ba6d2c6a716cb21142b687e2935b1a9c4228d6d008610ec13e8cad12d616d477b496b84fa1a9c39980612a9e069486881f48877488491692ed08224be490a91bc82f31a9c422807d00f61f8cb02931d0f1616d430c87330f8101c62b980710bce17ac0bc88490876182c2d885b3267e127c8bc922d25da104491192f92c1225b4b1384c92c39127e13b8960887701c42f385eb02f221241f785d10ae62f3c21d91792afe0cc46d291ff05a2132424f960d2292252c6008c8b21c202b415b838b1bd20a7432793c3143a257224fc8492a420b6c0c3856d23de1afc0f7836c887705e44248bcf00e217ac2e88573087625b44d6833112da4f5c24f93831092585c4b58b652242416c4e6894d12ee105c264936329c6514a5b2c2d9288d26b62f585e70ba24e749769555244646f4007939312dd25b6a9082db030e15b48f786af008925ae17e92b908a655bc24f804512ce4f5cb0f912127c23ab482d496785b6061cabd443b82f210ec95c80711092) (ReplayFast.packedGroup 6 0x27344e58b69129a30f4376914912da2a9a0a4cb31161a285c5468b3f15ae2c9c5a28aa92a7e1bfc18190db0a6e30147cf8d6b073a16a447788f11706389445294dd1c56052250ec071038a0fbc1ac856905a251cc6c288610fd2166c37682b1172a2b545538e910c4f37e46ff458985a255fc5b2960d1a3a30aa0e2c28f00f601fc1ac8071038a55fc14895b7280a347416884c9087617441788b52887756dc68e91a9139a501c6cc83d50dfe0dcca4f896a87ab2b2c58e89ff147a29d4ab442f1841251cc2258d8510c21bac2cd86ed0e7a107a148c5690d7200fc6b682dd07e2189c8f741c5851e0d64038883b0b66200c3ff82432a360c543c0953305220bc40e2428f86b201c421d83ef2afe0f5435c95b7280a583468e82d1051e56e490a95dc87ab01c421d83ef06b228743c0858922f20f54a394b6595aa0c946d243d589720f543dd9440943b01c421d83ef06b208a48bc94730892179c03883ef06b215a41ea8d85143a166c99f838b1dfe1bb43f482b116ca2e5456b830329c12e56168960d1a3a1fcc80b8b8096cb2cbc5928e910c6a3024329443b86b201c421d957f2b1e56dca028d1d05a213241478b539cb6295e79f8da8851f0a3c11491790972179ca3981a907aa361478196130b364cfc39e82070466203c3768c5e887720ec0ef82432a36179c2f589e325f10fbe2b4883b0b66200c18b92b7097e42f20bcc17904ba0fba1acc17904ba01c4356835908760c1603b8573074e1994b0586ed267e4e9c39b85d108a60c1456b8b45135b0c0c7014305a3524e4c4e689cb129a30f43fa87f3025a25b44f98a69158a0c147f1496d96ae1f1e5638a930c4713248a4443b80ee112c1d38f1b2a8a375a1acc07102f20974311835908750c76ada831c86b30d645a946238d5a16262b485eb022e03440b587e30c46311a1f7c2290876179c1f742298bd658120bcc0710d5a05e411483ed9ec60e9c03b425d8b662e52114c6ad04520fb412e43ef889251e42da8a67267d0fb67b18359874e01e212ec00d25f2488c94992210566003c19281b70e8e34da114c5eb022e5814a75933f2996582a0bcc6ad0ad200fc16e95a100f6034c9bb407182f201c48ed884504ba0c7c199833104520a2402295ed1b124f3452b8ead097a0fbc3b2916f07da0d621f7ce5b1a9a0fbc62a8b0501ca2a82114c8450d4e25b402182290f8e179c1ac84a10b1225f43938733267e06143d147c78bc210421acc4bd0bce1f241428359267e18ba2f0d1bd25da55549119293018614dc05682b7006e09f60db885084bb01c48ed817904fa01ecab085e105124f0c756825d0e7a1d9c72d8d4d07df396c6f38c4f2a3a52f44b88bc911a2105a12ec07102f209f42f0828900fe01ecab091db1d5a4f0c1f7827f108a1f1c72d8b650dda35346208367056238dc62a8b97135a06b40fe825c98ab4d7c3a8951c9883396c6a686ed05fa4ae48ee846f05e209740d685910ba22e5c620935e972f379c72d8b97189e547462a94bc9a9b2cc45868aeb07964b02620d51d0ea235325cbcb29160a492458f42f185e2165a5b2c27f26fa130c4b081850c2a1884030905b1dcd178613f88450d4e32b44b081850e6631043f1427d80e2476c0bc884504fa1cf45b28289008a57b46c48a57172e4f3425e84a10eca17843cf87ab03a6508c95c943d06ce061415880611c6e3b9c0fe8ead23fe26b672d89ad1bce263477086d29dcf06a4a634ee19cb61bdc627cb0129fe2c722f0c07104fa05e45b28845051201146c48a57172e4f342508c4f0b2217843f149ad935a379a71bd4bf163d313e4228ee706ba1f925b2c8450d4e548402182292a561e2c2f384a10b1232b44be92b91d861cca2c4c285275509f60388179108a09f4144804516ca162472d8d8914ae034474293cd07da1bb43d98c4f25720d9c15880790f76536c1e08ead1c6e4b02756caed15e62b64a548af09c6f396c6f38e3716022c74a5b94fe9c6f5474a5f875124a5379e5708ae315be4c0c5564c4f80be16c462743ed897a21149e881d3267e4e9c31783ed030a437c0304d89a5ce17ac4b34589851201146f392b90b12295c71b960527992d9613e828923b62114a908a5716ca034474293cd097a1f243e08285267e1ce4627d3a7087a3c8a5b2ca572c0a4f3425e916f0f81295e2f385eb27990a2642286b527fa35b4021427d908a1a9ca908043045209f414487c31eaa0a140d3428989864ae439387330f724cfc0c281152342050213ec7c90f820a143928733267e4ae40c2811504af02dc0a04229908a0b6412b918682f308a413e807123b605e4144873d0ece57b47e589b31e2e4e144d689cd101e4934a4b94912491260e422926692d73ab4408428985121744114807f07de09f403891db02f21f1caf68fcb13663c5ca3e89ad13991f1e10486e50e2a0efc4b54289845209f403891db02f221141448983063e094caf68fcb14ae1ec437289b31e2e4e144d687c72bba242c4e6870b0dee1c24159948318d2281c52294a494af3f2c97d86ed22de2d924c1c289045201fc1f7827d00e2476c0bc89830f7e4e944b595ed1f9626cc78b9385135a26fcaee8d8920b607124d6ce4912ee52f49b34983908a26b499f820313050a26114807f07de09f403891db02f22114af68fcb0512130c1df8a57049a1f0c376896b16cb)))) (q (q (q (ReplayFast.packedGroup 6 0x4a746a68afd1f7a4f8c7058aea9a9b202c9b4496d9f562c9a0e2cad5064a0712114c22912da2cfc56b9111158125b640789cb280e30f473e422995962c9c62a8ab4829302dc4b686a10d2a1a8c0ef81492032016c11480b91a9a35d43bb868125ee4954a7d93cc9aeb353439e8777245a488400692931f0a456c0074d4d947e112c51d496d83be02dc0a49019045225b4615871d089600343bb8a3a98bf1a143e24c55a26a203a1e9c2db07a5313e31b87411881311e2778c2d17521a22620c6d127ee203a615c03100661a325d2c5910b2a045c2778b97870e00ca5a8c3e316a1298e3fe883d188514be006852e946f54fc69c4a1f84d626f250ec3e30065275e57e8aeb15822aa48c58b2692db58148c28861801a2182490c68d0d0e09643c3486180664bfc51f47b18f0e4462288c74115e913be34690d10d0d0bde250849d0d0d0bae34484a50d1902de05b85e91dbe0cf4417881917521cf488481df05d615a43f187e70d5a1ae4359802109721de431486310e6216d40e9818901f2108a010c33d067656440068965244648b4949800f0c6a1bfc01042eb816e17a40ef882f10321cf476f833d0676548c27782eb2b3a4db45d395b12aaa00344b29223245a25bc37b924885d702dc2f481df09de20bc76f91092a4655c42f488190e7a0cf428887790942126c9c687312812528ca23859b267e0c0c8cb89bf138a23b4434953f0b320c7c17b82eb0696097c1198789832a4842277c0b70bd2077c8848edf105e548c277936d0d4e14442b6894089df02dc2f481df1dbe442441788192a4613bc2b685110b13128450f4511867a0cec18f84b52b2248b49768a1d237913be2f481df1dbe442441788190fc61abc531938108c30cf419d831f2b220034911922d2526118400743ef892e18c21f6c3cb21410d5695c8368867f211435a8d6c8293017c2d88fe8816f01c42f28553016e212476595df2ba102de03880b70bca154c2949255108a4a5c3f187e72b9e015435386b5267e166449095d101e218c43d887bf277d02de03885e524aa052403885e503be02dc92a83c10aa6573c2cd8355271a55fc19f83ed166253cc59343ed9a3a25b219fcb45278a0cfa1aac0710bca495402a85532b9e4cfc49081df016e55fc1e0947316d21bac376873d067e0d545988aeb24a62c9a1aacd1d2aed0cfe5748b2f24a62c9205bc5e524aa02dc0a4c3d7006502de2f281df24aa0f042a995cf00aa166c2da933f14ce53441c1960b0d5e08649ec8de312d901c60388149016e447c35995650bce416492540b78292212474680710ad202dc1998331067e45e42f384b924ed0cfe1988333063e21242b48e7b2b020ac419f85e7273a4be494995fb24450cfe1988333063e0d547ce84b92c1200349fc4179909215a473d95212ac502de19f84ef0bd6052442480710ad239ec3fe85e722f20fbc398938d0fc61f9c0e982db07da166c0d480b728e605e4a1f818523c113be0a480710ad2212475c92b91cf61ff419f83ef0e624e343f187e726f60b6c1f680d10b363a1431484b9298245e221dd60d154d0fbe0a4884900e215a473d87fd067e08a41f785e722f2082421d86ed0ba20f54abf87e705620b6c1f6859b28e6112c2cb86eb05de093ca1e816d09de0f0451b838b26a65014b0682d10a6e13246ba90e089df13bca02960d05a2030c29b80ad0992147c83d919289df2cbc5929353157e527431a84ef179910ee5b4947287df01c40a48569109239ec3fe833f28e61f9c6c2886105b6166c37683edaafe01041f6940505a25834a9787f287db2cbc59e935307163a021eac849231d0cfe0a4884920ae01c20a4c0710ad20524148c84518f50a3e0ad863084bb43c414742538c7a1b4a10ccb2f168a2cf456a8abf166e43c46c793ba838b2d145928b3d15aa2afc0398b3682f312fc21f847c829301c40a4831f02f2094c148821904ba2d4c0e2940484bb20ec2d988030ffe4adc1758ba4843301c40a48253052205e418f93b72afe2d4ca0282d1099210ec10c825d2aee3eb45ab8303137e23b46cc889324220f5431a819f156d0976376937e843317442649405063e0cfc03e8789263a166c99f820713ae55dc3f98fad137e271472382b30606394c4768d9910d2445414c80270a2235bc1ea94830431094e0bc8149063e01c42b983ef06b2295c178858882f3052418f80710d5a09740bc8b53172a094c4b6859b29d60fb419f4b9596622cfc56b8ac108c30c0c13581b71379094e129846096a72cbc5a28ad5157e53a41598305836e34da0bcc25d00e21ab40a4831f0ae60a441ac817914ae25b42cd94eb060a0cfa52bcafd161a2b5c5548a1d860630aa4b6cda9139630f47754179829205e4129c25b04a6561a230c33f0bd6118438e928088c3507499f94ea86b32c2c57d8a13168a2a2456a8aa716ca3bf429b830105fe23dc6008e9108c25132148c569007e0b7481f833f00fe0a420e2d38d270655dc0e242f1a73e0c0c147d449159907165978b25167a2b548658abe829301c41ac828f038a0fbcabf81492b6e5014b068d1d05a2132421d85d105e236a44e68d991df905261ac8071038a0fbcabf83f30ae607240a482d1099225b472d8a1d1a3a295a50ecad51e7e43c24b6c359038a01c41f7857307e655fc0e4814905a2132435c828f041228742e891a928e6) (ReplayFast.packedGroup 6 0x488c8de9555001a45f44d880c30a763bf447d88fd171622e473a42439dbe16241218ba71d023bac40c877908c13bae2fd84609dcf159c16f4ba78b1217a45d34eb9a04a1baa2c4ceb90bf620742c488189dc3159c2004c71855231c49804eb98b5e53642f491f09d5b002c3944e93a0160bea2dcc5b91006002c8d64e918ac65712742c5fb19312f963568be49d0316bc2af85e91dbe3e748b84e7d9c060f2c3e68c169c070f2c0db82c10186349469f4ba58d362e926fcc77723a1375e1f484ee9b9b2e4c7b181a700be0eda6d2c741160a498c5714d5585ee0e1c27747c78f8e2b126a6c7770dd52e8e0698ba3067a3b7a5d1c0d3016e2e8c34d882d1e224db45d2c76925512e8e0ef80d3066a3b7a531c33b2579163e19d927c896b1df41f1868683bf034c05b9461105e17a476f88191932077c19d873d096a5644916800d12de003c378858f0d461a5435092932b2a55546af90c91a11163e0698edf016e17a44178c99067621820a4cd992bb5034e0a480b70b1e1a6c42380d31b4a1db413f8ce1137618544b04a579b9a2032306c6ff0fe5163e06985eb01a605242c780b70bca179c30686a30d2a1a846a680450c23259c9e6460d8bce13bc6eb8da48b1f052406980b70b1e298c19893eb27aa128c88c83588b1f02dc30886a30d2a06a4398814901a6179c9f5945929364cfc0a480b701a6179c9f583311092179430886950e62074c9c686a10d4601142e8858f070e165c08a806108fa183430a82ef0fce259c1b582b10c32097c71b8eb113073ef44eb458f86624d1c1c4858f087e51a2308c0b701a60d6462393eb1b1e13bc0a48033070e21244c1836b0c221f8a4c1c149257216c45d14149816e052406985eb0d3630ac34d8359001a1db46c7898286b3128c2538686829305249db80b7293620ec2d98d55256e0bbc21f8596829302dc1ac86950d4605240698a57174a35363bb9588974b17ac9ce9221243e48b4949800f0e7a3e148ad4a5781a602dc1ac86a10d2a1a8c2e88a5680e70c940394a57838a35349d7939f271a2d5c5628ad714ae4da24d6c7f30fee1bfc9cf4359816e052406985730bca17ac2778da51bae2e9401983831ec619ac33281950dda26b41ac8de78ada581a4d6c5d11bce15b430789ad0fc9379e7629607135b0ac44d64dd78eee0824375844b006536969ce8c2a974b02dc0a480d30bd613bc9f58cd500660e0c1ec83871b1e2e940d48731271a034c2e88d4d038a1fcc9d7859b05fa165c119811500c235d423e4d8f849e092c3444d758c1a184c3f14d4d937e26e47248bf726d22bf459f8b39164e34245754cd584a209543444ba581a61794398938d016e17ac0a493eb09de17442b981c124fe093c12a803307060f641c38ba50b2e04541778d4d0fca35b4158804306b233540fa4d4d8bca17442b9860f0c261fa4a1182b105ba01841ac823319ab06544d6ccd5135a2b5a66ad369139a272c4768c3d16ae50625d2c6050c121f8a0a4c0b701a6128c253868700fe4462069c0b70292034c34d88450ed612f417b87c90f8208ac9d54b99961a3bf45544b51aa122c1a52bd38d1396504c61e839b146f2d5c561461995ee4dcc288cb2115462aec8c58ae4877f144457b41e587362b6c6868a9481a702dc0a4861903be034c0f2807f016e0bac17b85910b624cfc03c83e307121a1c24d8a37077e589c0e14a37aa4221242b484291cf60102069c0b7029218640ef80d303cb1a5439881d316a2526a069c1df016e052403f807d0ae60bac17b85910b3216c499f8eb300f22e641f183890d0e126c0e186870e7a0e2c2cd81ad01a6375c1ac81e500860efc0d286670dda08ac3f981fb137e0ac47298d9914ae2d945868a37158d2d969b18d6e94af4ef457641e58ad210a40f287e88f632bf4aac8b0c8c3311243ba91052755052605b8149108a1a6c6158ba5279616c43d892b9050a1864006833319aa3a123d8c0b702921a6c61593cb174a18641dd83870f611866422869b04f2186467047b1816e052434d8ba51732077c42285730d0e13bc346873d0eda045c0d681c30fca1f8c19f82b10c3a0d64068816b063e34dc52b4229840e1c5c372414983be052405b8b650d2a1cc435181a929362e6411493cb28b20c3c9f581170f612e6697792548453077c05b814929362d94351869503521cc49c686a1045207143d8811705f24fac5cc859b267e1fcc11989c504be21a46a6929d15a22aec15d8fd09a9b1fcc4dc8bf7138238944df8e490f2a25b499d8d4d2b760e6c6ba8aea97334e9c2c88233070e3a4a3d8d49b0d461a540d481df0e6216642ca8387267e1ec4101943905f508a60ef80b702921a549c686a10d460bf41778b990b32166c21681c50fee26fc4e089b91c9238944c78bf70452363c4b6422984524a743ca9391175e52b459c41c5838a2d126c7d33b1a9a363cadd4b658292077c05b892125de00cc5d28383070e0f642d885b5267e0eec2cc80b900f6311c6d2960b0e622d94424945925724b4c0d44b6583be1cc49c680b70d12093c39e933f0406166c2b982ef046606540d493371bae010c0fc82b116ca0d643f989bf11da0c0ca0c4359968a2b54192835896cb53845b287f7148626fc4768de3864a50626ebc2dd29cd3696101824b03823d8c39893be9b1f0e6c5758d8995ca35d63a08ae29a9b)) (q (ReplayFast.packedGroup 6 0x1eb435d836f02ca04ec07e47ad8f5a4c5a260c05d00be13040d583b10e66317c21251b185ae00fc90d513d83023bd25b7cb3b165a2dbc59a40c181ea0302899c4cb09922bfa860c1c104f607e2836c9bf1ca64c7a82cc07f00f609ec0fc8c2d06c940661688b0c9a83321c90681990df230f431b893f1a824e241858de910f23dd47f14fcb8d2e199278bc7ff08ea18ca746c49b094e18c25d0c2bb036e2e846c34e8589962c6a69dc2dd225514be29480cd0a5d34c60698b1b05ba0b6415887e315fa2aa40568ad710762d14181859f2b853196181826b227a0d2a602c303064a340411e913313892fd616483030b3e30125cec2c9064a37fc523cd9904791a2e0d6868a828b051c0a282a893e3210c7464483824a1e6c2418ff28f0b2b1c29a8ac4896b2bf4a698b2684cb444457c40f581ea2e8c13244119c923422132c265096a1044132958b20b1104613284b5082117a638b8a470f85104613289f1082112d63bc85e9220a4062208c0f52b16564c208800d210248840198bf51c5e4bb2132c2650f0a365425a936d167512d63c2826500fa17a425a8c611a76206225acd9501ea2be459a878504ca2e745a08e85096a2c22132cd311b2a03d457c8b3510662cec4148b411612099425ac4b51659264646e81fe896b1cfc31e84c90de2224c4c689bf218109961328785096a46c2132cd95161231946ca883715a62af415d85e90f0a1df4411831f166a20a45a0883316761bc407a847f15f22a145268a0f04ca18dc591869715ce14cc4c889bf138a394c6cc886905520a9c5c08c6b01923fca4c8cd95106e2b4c59a8829168220cc6b98b3a84cb0aec26488931bd248fc485899f11ee16a42d38265055228244c84c659b2a03d457c8b0909922cd44148b4110662cec37886990d4a2c8c88893328f0b36547e58e5d2b4a3f2c6ca8e5d18ca045c3c24c6581ea365457c8b09099247c46ca8829168203d47e58e5d10662cec59a8c65137e17a419e81170de220dc5698af910461cf49148f1720da2c8a914c9c11c4a26fc7248d5f157a1a643528b231a122b9a90fc6fb0dfa21e2860c5e9218134c62f48fcb0f0a045c297917d1a6125be006896ea12b1c1484a51ff82e60d3a8e8caf50a6a2c12632c1170bd231944ee4d3b97521284a138bf50b32155485a4b9d8bd216cc5ce8d3a9e2f17a441488331e2e16627f9c26b03663fcc1a74fe58efe20627e5cfe50bd23f2a3c2c5e90b2a1e1430d85269fcb36544198b3b10522d0459a91d1106e01ec2f4858f165a34c41e08fe51b8b26fc4bb8dc49a6317a46988bf4a3a347448f8d1f1166a20cc59d8829168220dc56980f515f22cb431e941b137e35ca8f8c83723e2362c56351f181ea20dc65a91e19b162b128e8c5e90b1d1aee0bd86ba87d30e1c1f451b59172146a8d6c7270f89465e3498686a2fb0f8403c4bcb819a2f2a8a5c74b229545be0db81d68ff70c243fd514190f221d442b9141018e42ba8b4c1bd06420a9a629d04b18a61e543c98d2121c5452e0de88f4a29300ac0139169146945064408b6b018e465288bccb514694446573839b164543b65618d091595437e72a9622a1932de485ec1a500c1428634a84eea0f74ae41b34da78992269a5adc7d715f128fe7048aca883b2bb457b8ad91d5e2bca07ac41d01ea17a441993ec8f6f1edc12486e48f0b1e142cc49b1807e07d2121ce2914b903d607a85e9083a16bc5ad8d852b16090c2ae959321023974612802d136250348da449d964a328c597412f85c607ca07ac41d0b5e17a42ae8c1f206228fc2c887311b4e39540e9807d09721274314862b085220dc097818901ea41926d3cda7083941ae0d281f28f0b12741c3924082c31e140b088229da70b5c769506983fe1b5246fc8df12313a4e7f88e92a0bf2cdc31b8b24a0b7010421245e3866e1dec40f441d9b2a1074121958b0bc64166ac98e5c8f7706b4650441d8bd210742d7859100aa55043dd50138ac241aa805c83717551eee4f885e90b5e16442168a3f083a090c6ca8ae7166a2cb45a08b091cea1eec59d4e758c7a1cfc378905f1d5d20861e580c3182e42b473a87cd09aa1d2433d8b8106462e223ddcc1f022e16bc2c888332016130c25e844f0f760cec410500b9066307c2d7935d0c5e1584a084fe99b162b0a7e5c33b10393d7e5948b0515c656cc55c4e57a146200a5c3c58f170e395c90f4f1785ee395433295b52c450afe15f87d69b870a041b281dd046533e632e81d2947f20a467c441d883a17a42d793d31b8509de187827706c917f659a8b230dee2d021ddc1c12629090e1dd856304861a842fdc82f0fc517e61ec842087770eec12185f9217e0f948d343bb8776090c20ec7732b16178c51f8f172b190eee8b883bb04861a547af8c2b075a582c33586651ec64a9c0ee8e270a124504ada80b48777090c7f4914b29b240948b88243001617ec2c7841d096a0eea2fdd17129b2002c12185fb0bfa3f2a005c7dd03a6002c3984fe9848653648b887df0fc23a14ad28fcba78e13ba7cec3ad18553c8e0e0927e9d030c0c7404f1b858e2a4278bc5fb0bfa0032121c82f04853c0e18193b49dd7158c35692869dbf4e7ca4045e38bf61de42f14e81a026465a5d3c00d001d162631a8e0288c3578c86895ca84873b7c2c4958b2b4a090c7708e91063e17a440c873d0ef2) (ReplayFast.packedGroup 6 0x46f47a4922106064a4c1359081005a4e9c3f1878d0cde0f2c0db9571137a33e418f8a730232134491c896f08323f2433683b52356299c0304a2f884e5554298800d1a4e4bb429d91bd1cba20bc97c87dd001a30ac9118849244220ec91682dd252606dc50fc3250606287a213c78d1b263974298800d006600b45178bd90fba109c71083b3105e30ac8bc4bd99b2639745f28bd9245a14c467692231d224a4c006895d120a008c1974bd99b2614c40068033005a2f6467792b71c7d2f662988d931cba3ab400687e3210200cc5ec86030b864e3c2804a2f8f1a39746c98531145e28549d592211c9e303c8bc53b5a78248b29d5c00d1cba364c50a895d145e488c29887e90d724a4c9d5946f25f14eae6c991711cb9364e298800d005a26bc9d592ed0a6e46f4a7e800d005a00cc2988e5d135e4eac97685332aaa43640078537237a0ac416d82dd24424a4c13593b50d5a1a844ae9223033e06dc31a81d1119a321c6458d92a76f13b414e53b59cba00344d793ab25da14dc8de82dd25260b6c91082b1005a00cc29885332aaa48ac94780b7244629cc0db93b325f220bc82b53b38baa31ca86cc6b321b14eae2989388a74f02cc0c180fea74b38fc2e18231233133be25f8ceea73b4c9c2804e5d9b2a39725fdc55d17f54e6602d8207252949d638e9274a727134c3218de8a713003401990810a553e060678dba98ef154463b4b91818e2e447c04c67987a300426487f30fee1c1c633887910ae4e063208de89f0319f433d874b1f014dee09f85cea5eb11c423b862e9207170448145258a4a059c2774b6d858e09ac0cf8325191a31cc4e69107035e3924476889305fe0c0481e829d0c722db2947cf4f251e1a327e2ccb31f8a033497a536d87e201f4797936b8c5218c480ec13903111d4e21987530da1265642485691cf5088e8ee813f0445264e8ee813f0cda088e23b838504460182386c5bf13290e8653880f51519016661e8c010996451c3f984f1043a04a42318875009e24644c9936b00b240743868de880b3001402c83a0a6d7300426584f1071a407660084f108c63f3c80e8b6aa6bb001404b92d1210e122c21c4cf999f253625a4c7f316923e1a5beceef16f94cce2af9064a65f17548074fbd9f7a03d473bce7722662bb278ecf1d16894c965878b190dee2c4a98eca4f15fd4c168a284f526072ba41cd8b24a5cf0c945644e77a26639da96dcad50b3e2b12670cd8f19c1465e8cb876b21414b062f885530a514aee6dd8c5900fa033a1e4c1b707921d2433e4e578b86395a954ccd503854a066468325029305244e6522995ae29fc5a24f4790763d1a8e3c52b238e149a84dd29d2bb62b427dac59b23bd31fe63f8dbb8a9a36ea7a3c54d1d2230bc77086a3261a31fc6ddd09b177931fe067807d02ce316485f408195520adc47688cf1c922b0416f82e5033e0d046cb8299053a2bf404f80a1025231fc59f8081107a2d1437f8db51f0d0206704819f151a295450b92291e8e2cc45a28ced06121bfc5758f870caa0e640404c7fa436211c5758c91006e31fc5984cd9a7662c9c5a288ed19b236ec15983030532067c56086b50fd136ee66c8a270ace25dc56b8dbb167e23e48c388471662374c76583cb161936ee5a28b270dfe2b5c66c8e491f6a36ec5988db3158221247708a269f6b289c15a8ac11dc2212456b4f13a1ae2c6a66cca27164e23b472482dd05b62b0456b819f24220bf41818b451e26200466c8803167e2efc704872116713c4e4768b2705ba2b0416d8ad7033e48441818f129b77289c2b38b2711f244ac3f38b3f158236ec789c83b168936ee724819f11da1bfc6dd8f86944f2bf45138e1d16852136380884c9c5b2bf42658b6797462c6a513ca2707e612d457e8b271c924a049548ad716620a2434d8ac12a42067c7da89d6944f38b41f984b515fa2c9c7298e49151a295450b8b3f144e2d1478986ff0ca6196c3e6863b0c7206845b384f4944f392457e8b271a122ce471683f3096a23b4729883b06322b5c96092bb0ada1f8c5139211161a067c6b78ac10b361a8c3ff8b310dda48f2716ce4925b64b9c7168b44a5cf2bf42a08aa907e64f9c2988b2711da20ec5138ecb25822b5a96dcafd0a822aa41f984b5164e4a049548ad716621a6ca904e2d95fa1504554853107e612d45938b3f1c5a1bfc5988f871a762b02513c83b1d9610045138ad6a5832c9c57e834125822d0c72482fd06062d149408b3f1a122ce441d91eb25a7200c3908bb4a58314fca2b87d8a5034a0457e8b27068223b495d833f144f289c56052bb91da557a954cafd1ca639243378635016e2f1c58d819f09962b0419f8aa9253f02b42a084f4a5030c0c8ed8b44a4fb25dc4a68d99104314ec4104ded9bda2cc2933c55f1c41494e35086ad16622c9c0cf91a2a49b23b467f8afca4830f141e48b4e81b325c44bd8b5f01ba23cc15581d501b20a72914c19f1c12468c7a38b44a437211c63d4415882a01128f8c5ed25b547ae41d90c190021ffc18a8bb48e1b006c321870ca03b24543868dc38c8a37a262fcf7511091eb6181901c89831a8c3f2442587b200ca0fcc1f903ee0a040d540fd87b20e9c2124031807e0b5c8608287264a47ac796817b006208bc110822d0666370a018c03f050e0b5c99291eb098205ec8608061035600c41ec83a7084a))) (q (q (ReplayFast.packedGroup 6 0x146c8de82dd1dc24dda28dd2210a424bb407a8a7309a20ffc00687e30d5e1ae4351895d2aaa488c06186350796146c4a78953171623fc4688db92bb520e60068053001e20e4911852125da002c910826b01ea29cc268882f07fe241446a82bb036e255c06380c912ca46ec18f83211036207439e85d1138e439c32081971741271e4e3867c92cb148497680c9036e0034029800f01ea29cc41783ff120a235401188fb11fa312c5c588b903a22f7c0cf896520ae55541e58d3f0c7e2e424abc839244606dc005922105760034029800f0a424bb413580f514e6134441783ff12ae22e428c85d1055623ec6cc8e251216207440c831f0e7a0d3c3cd816d20a1255e0db82bb11fa0aaa0fcc8a5117203a428c816d0ba24a6a005c1f9001630dc4ab86a310724a4a4abcc370a424bb491189570d5a1abc79095552526278c8de49578a42488c0068053001e00b44ae8957132a4a4c0cf8967056a06dc8de80d9234638244d5831912dd255e006895d244630dc29092ed01ea29cc2688053005a4204aaa86bf0796334416c91bd22e2305c4d7894b07363004870400b83f221243f1852125da4be40fc8849001a014c00783ff0066467496182b105b20b6c94991bd01862d94aaa89e3244642849e68ba512ae5364519800a974b45d42ea8f5896cb003467686ad24462574517c1b71a4a23d22f0c4d10bc107e6290800d0066157c2b6856903f22d9497c8ba5145d2d960fc852125da00342af89af099215a4aaa856d237a014c00783ff120a235401180f514e62e9c91183cb182e252c4a78c0117163abc4b78319245a167c8a28a5f16ca028c1c68c66974f00342908033174b428435193cc83f300342af89af0ad215b442481f8945f1484976800d0abe26bc26485692aaa014c00783ff244602dc53985e18baa381a0fcc521001a00b479688610bc23bcc16c81f89283067c7b748398a424bb4006803321422574029800f1e5a03d48cf8a7312de134486345898ba22eaa290c5532711014e0068033005a2e9c00680531282259451791bd0a42389c4ac452180a600348d392ed006625044b2919724460f2c35385212442162497c8325036e20e40db82bb07960ffc006890511aa008c3e686410c7a18fc631896f11f623f43888c4b171622e4333867d0a3644bc0ca8fb32af928be0068053234e28bc9764941801a014c8d392ed128246f4517c00d145e476c4d54a2f8b124be42909221001a241446a80231739250642280530ace32449118635001a014c2b38d2725da324491183cb0a4248842c492f9064a3b8494981b7107334fc5c691ba8b13014c2c489650d4e157c4a0458981ea29cc5d29223001a014c8d392ed0796134441686350b12256477091bd0fdb532460b4589974a488c0068053234e4bb41e580f514e61344a53405387fe00344d7805312ba162434d9223016e29cc26587ed001a014c4ae85890d36488c35a9293135e0e6c482802306191fb62cf950e8b132114006805312ba26bc43092231bd6306c976405387e600340199197016e29cc4d780530b36167c4d5883923ad014e00689af0066465c05b8a730996488c35383ff0b1226ac41c872300a647cca8340538e46003431e866512de33a40294589801a26bc0199197016e29cc26592230d4e148491083ff0606162431e8b9312de0654ad392110716440a2c4c521206e4882290c3ff001a00b479688470c22162407a8ba514e6488c51787ed25da30bc29089af245a132c2cf92cb2aaa543c6e689648fdb0034019802d0fda2e9e21395548fdb16245178ba524463cb4006802d0c224a4c42389e30fda46f2517cf2d001a00b430892930b122e9491181b701ea29cc1ff86b30d4e55544ae8635145e4bb41e584d121d6030c4b391bc945f16245d29223001a1a9c4ae86350d66555407a8a7307fe14848d3922d135e132c2cf950c8b133cb4006802d0b12184635a8c1c8b1300342c48a2f19de18445d389648c23003401686490c2133be5179555001a16244d780d314e6132c949802d210233bc4ae918b237a0b6c2ad937699df00345d3c6a71b9928be0068033005a109a4f1c1b7056a030c7868e7c8b134a4c423800d234e3d2497691bd137a55542af87e319221a9c911858912b926f62b1921a884f15a486c43ff937a46f42138ba7001a14c472e8d931a4e4bb4517922113c64be45d292c9105a250420092232aaa1a9c94981b707962574650819f0c6a25fc4c38c8701ba195c1ff932c945f26f48de800d0a623974693802d12cd278e72e8a2f137a46f416e929305624884192800d0a62364c2138ba7120a235401188451922488c4f181b7054e366411e89ab0b86014a517d221137a46f42138ba71cba364c298800d205a33bc4d5883f0b860cfc02989e2937b109c5d3800d0a62397469392ed006600b429d90d92aa9109e00685311cba364c69392ed084e55544de8a2f0a7646f48b8883b10924be4916922119df14c40068905005a23540119081020630ae04f8bd9864a0acc3d64a2f937a397429887e6937b28bc21395550f1a364c298800d1a4e4bb429d91bd137a26ac2e190450a0203dc99392fc937b28bc6c98e5d084e555400685311a4e4bb429d91bd1e92488416e929305621e340198303137a488c850895d1f0a067c5be49bd9b2639742139555001a14c469392ed0a76) (ReplayFast.packedGroup 6 0x17409c9260a78b207419c8022a787061c425836e866f0cdc1b653c195721bdc55a53bf830e15ac319486190c22a5a9dac5c328294eae41d8d6c827f4ed409f5341904a3efa947c5530bf527464e88580806b00d4211440f881e4d0280ac1c30f4d3e8e2f993aa9f373d8c3f282df1f364a3c6e683e3278d3d560d687a697cf155c7d149938e223d52126c36906de0934145413f8e322f9c3ff813f00c208b44c99014a77b1a8c64f53b58e3e1ffc5cd847705194eae2fa8022a71f0eac03b53898d2a588a8dad1b511294d5e2af8bd0a0e721144248b3f18de2b5a66cc563250d32e68d584a10dc932de5938bad164e389c609c0770abe32da5d6cf63149f0eb403b47a785d61a349e38f6282bb1ea43d3863302ba18a23b2c7650ece008a3d1c19f18251d8e83987f28e271d24a3d8792883718d431d81be87272a8c58380c30a6e226216aca4f1c722b220f9c2b5083504be429839316e103ee38887130dda0c7c39e87670eca1d843cf87a10f4a1b6c3b1802301f62c94597833315aa0acc0e38bad083601dc55f81f3025e0b5220dcdb319722dfa07dc41b0e261c443b387610f3e1e843d287630eca008c36d87a305622cc459386ed06662b5c0e38bad00ee0c0c72f8ac101f604be20987e281f707d456b82e3025e2d5c07d8aeb19b226fa3d1c1c70fca2eb45a181f326ad106e3b387650046056c0b4873d0dda0c7c20f859b0f45104e16e81f50086104c20d838885ab18d456a8b451682203c4e68e4912ee2f1433b82d50faa06540d68abf056207ca9bbd1dd0f454bf637284a10dd13ade3ba8eb6a5f33cfc6464da38606368a976c3e706b242fa975c56725d30b6c3f452d385b6303a949c6b9246b20ec8c747df8fbe34c2916c4cb112545765908adf163a2a7458f83cb1d5e030c8ae522395ca2ba456f837315c148863a391aea37b11b49424c9b993646f48f9c33d0676008a8decc9b103a4af4300c6010045449e54f91271541468e5959127166525164a28ce6a33b4ae441e95c0a32f157c8bccbfd00ed45c605b8af3162238042cd90fb266145366c28076a23b14dc88e8f96815743d490440a3899615048a284f114be02ac051914c92c7212c4b14f698c7e3da22bec6f11e3215f43fc4461a5d601ec230515587b20e9421051038be24552875c3e521b3149c2f685258a5614942935081a8162c24552853b15cd414694692e8a05b2aa43a08aa0a03b4f7c01150038d2e3ece1ac84ee85870b0c5528af90a822b9a6f9c46f250a37ca7c2d1c113fd3d660b391ee9e5b1dd473ec7770045397619980228f0f1a24175878680f31d0459d407780ea01e403b80229be71b6c3434a1d943a008a6f5c71509861f026dfd2b906660daa6c9c1870ad63b4a69ac2cd1b2d2ffe0568541033e0ad46cb8bff0cf133be2b68bd28edb167c58d476b8eda1dac0114ceb8baa2c62674c843176e0da252bcb4114ae2d0a4d8c837239504be4d8812e843f087c145402d8ad600fc0164ca9a03a18a2633c4cb247d22668b68be322e904a60cc8003171e0a64094889898af2b5456292db099641cc90445218d5e3b14158960718ae388456a85fb1526319c2908ac9196e0e0c56286650cd61bb40ca92091952365a62bcec50d5e17ec56b960715260ac462b8cd11f5a2b1c0618ad71526319c2908ac9196e2e9429b8ac499a34954539ca730a5532de1d6930c98cf148406985af17f9315e404912b0d460b743468687152606b439e8c57055634dc6cc89cd0a4220342e88527158e46bc97380d32796419402d80b498af02ec29580c3158d30c60138029055530762e18802848f2034123881097bf0b5c62b4bdd89a253da5d3d323105e48cc5c8c02316cb17cc91a4a87866a1ff2539c5f1019d271e41d8317a18231142e48317100526be2ea8cb69357312c4938d7f17ba10224b7c71912cb1ffc3328477186125765728aa32a362aea4acc79106a1255e2a98e20920b200c2e48ee291ab20ec00748d188f21402430c39b152920e65778af71d4e1d1c5d247838a02141423c87828a4301e403b80750015146e56f86ef15c5120e2b0850088b700dc22d43ff98761d6c247867c851b1c6480141df84560a32007c00f2181014e165823c806705c4543402d898a1adc214402380163972007ca1125a5003645c851880171484976803325f2002c910800d120a00b446a80232102077c41d922d001e2f645ce809f237a0b742b68102801f00cc97c81df107648b40059221001a014c0079293064a44d48ce880e83bf002c910883925260b1c0068053001e09ac29092ed00664be41ff890500460c948ce851b03be29cc26885d522da4ecc5d289cd139e274c064894d1c4a21a4241851683bf0034029883900164884949803325f2003c8ce851b237a15b43f1832503be33e475693b512b920e601992f9001a014c007802d2102467428d91bd05ba3b842b693768a3700cc97c800b24420c9429092ed1a6a3bf2019c00b24421484976800d01ea20bc539851b0abe15b42b489af237a0b245fa89ab19d600cc41c92230d46218241cc00d135e02b4aaa852125da1344029800f07fe0f2c91c896f107225741cd863521b636fc68348398e3247aa019d5550a424bb4268800d00a6003c01993cd2142488c1e5923912de2f9c38c8df28a3720bc005800d10722564006802d2102)) (q (ReplayFast.packedGroup 6 0x23ae0db88cd11ee25fc4e581d121ee50dc1ff82708e1f06dc15a904c806b563c01a8ad101a62cac55d870f01ea2c54523831f11d62c8431a882f18c22c1c18184d1197523ae387856f11d510be217814e948f00d43878abb01a62cac0db8ad10ade0c0c8dd88f7191648440cf8b2111d71ab42fd470f9576034c59581b715a20aec01a8a811492282c59f929d0b9b291c8dd447385762a1a01acb3d107600d218acb3f16564a748d4819d9b362dfa01acb3d0b9a2c1caf28abb15a20b1c2b780d3165603545408a490fce3efc59081b70c6a067c18685b907162c5401a808f09962bdc7b792a512fe03bc65083c1199100d60db819d15022924186838b167a067c31a82c707e61b1c18a8af7073a1c3c08d8f93015e3b8c5ae88ef179a4adc3ff8c4b078211cc01a932c8e1f2a0450588790e1e21c45e280131cb106761638bef11d606722e6cb3d15a20fcc0698b2b01aa14342e693731076546c4ae82b3036e30ac59f934127a22c82615cc6311ee37a44d38635166604fc59045cd8ade034c5958c2b2a363ab458a84d1011e0c562e6831514222efc3ff45cd900617347714c2b81a62cac6158b210c6a209459f929d23ee51ec58a4c2b8ade1ab471049df8166142a069c9df1092034a260c6951759034ea6089df15ee532c56894a909822cfc0698b0718562c542ea9407191930ae2b384c1167e2a045248a0b18564192a60cad109822cfc0698b0709b6534c59e94c129b70c9489854d39076277aa65c83b1679277e2608b3f01a62c1c5408a491416277c568929d1f362c845e082b105ba2aec0cf92ed167a4f462dc91eb001e2c543768b33277b13449e84a87833e4bb24efc0d3160e0b6c7a48e3515ee4dcc59089df15ca14cca9086a31576011415a905d013e46024a4cc091f0d130641793bd167a130454380d3105e4ef459e84c11f362c845688abb160e03d458a84d129961bb440082fd12922ccc31b8cbb833e358465d54cb81a620bc2608f9b16422aec58380f5162a13444a48b3327a318dc718c19f1ac925263b989491c624f4419d901ca8c3446434353bd81ea2c543f7882f01a62c1c268856d28c22fac599938d164218dc7908ad121fa2d5a7cdcbeb2aa61a542b38f9a93bf15bc35087ea82b3159c3f340d38206034c41781031936034a081c6a12019034ea6593bd15760ad42ad82db181e040c18f907f167a2aec15a804505b62bdc0698b150b3e21240c3905d06d2027c17e95c28207156ca6582db1a1e2c846078b3d15ca2cfc6138c871916277c18594d329522aec022819f24ae0a74599809f1a4e4a9408381030106056497b54d3987a36ac6008a811492282c57b80d307362c542cf84cb241213dc6f487092a09277e61e8dab19162a045248a0b05321fd43fb829b033211944ef859b0256027c43a8de91ae23dec57b54cb95a2156c69383e50a4e14ac2e880bb293d4bb611e83031ddd14969768d2707ca1492a61cd0117b2166c7ec4e119c223402783c6a107be325c346873d1e0d301e6038d0ca983034c58a54bf8d722cfc9298ac0a97b2e8c2af8ff71a3952ee2a695f1261934765d1947b0e623474a21c1d329b13f8674e8fe11a5534765d18d1d05ba52ea68ecba30abe1fa2178cd1d05e225aa804c5af0bca327c8044fe18ba20f0485f4f239fc2196a212cba30abe109250ec0750ed510962128ba329524ccca6c85af1fe2510c2cb44258d4628742128686943b2e8ca5e8f23143952f6a5485e50b5e402250ecba30d4652a43438a1d00fa4f1c98654bba66652d6a6c85af0b7952a62b38d3aa01b403464b41e18d1207843e44ddf96ae0c0ca9f8ddea93f4a0459f5335967e2c9c25a9334a9372ce459f8b27218e2b02a40c3e50d0d51ee41d85b8a8f3030c94045b997463ab42b385b889830b742604fe5903a32647f291d9867a008a8cec11905f53c164128bcf1e0a0cd423d919c9b73563cab8472fa5662efc39791d8811f476c5688abb16660acc4d381b7011e18f447b897f167e2dfc33b88251b7151ce3f1813f0d7d34e63a38d38a8df0c9418254598cde0acc1928b531a6e0c0ca6f81b71486167c5595439873650e2a24c2c71809511e1929106a8830b1caf78b58a8731bfc5a4542780fa05fc2f8929a9a3f347c56a4ca99d1a126c6544189831249860ad929a887710ec5544f1ba4c23c6c5495261859a0b245554189a53649840c451258fc644943f3526d8bfe49b2a11c7790ef6008a799ca9b16222bbc56e8f331565507657b8aaf15ea394457951a78a9a4c341d691a6a8331abc4ab4e9b8aae0f5c293852b02ce3a6a958c4332561320e2af8c830fcd03a645180e8a82b2acc2ea8ac0a53f2a441cd929ea8232c74a088ae0a827171c5db5411956e462c54f540d9622132c579540b961e132c57854099566132c55753ff952e132c54d53fd96064b1c58253f98f9a134456e8ab31536380c58853f7961a134458d53ed863e1ff29f5c8fb1716312c47b8c870c6a06dc69f819f265a0fe45f853e3961e2b745598a9b17fe2bba9efc07d00f61e2a9b2cab9155a4d94558468b87821a2a9eac4cb2a0d4f4640d816910314f3619c836a9d0b3a1457e5171a2e22a7a9e5cb030baa2c42846d08d161d092e12c824b0f8540362ab86a107be40342538524926720c46d84515891607fc46e893300da176c28a5261a536) (ReplayFast.packedGroup 6 0xede52f86af193e0edc290ce9b00ed0ede52f86af0aa6396494787190e2230e48878d310562327c38d86ed076e19ac0ca852120872bec7c195f91916309a290cddf0a410ede2a983b70706334251bca370baa0b5251bd1a9139a272c4a68c3d191e410c29d8a36a0872d5c5494fbb967a2d145978b1915d22a9c5858e4f8a76178266cc6af19b1381601a8aa294bf341452f400d9cee2c6457d9425154e2c2c47e80c30a6e17540064a5f9c0a3ad45c8871909c61c747e4871b0e221bb47dd8e4f14be2cc458d8ac115fa167c15a87f3202e2dfa52fce4f1f7606144248a5f16222bcc5709209257226fc1268e5305b62a7c775c0ad0a82451252fce4f1f76297c3a3803515762bdc58a8393056a48242a9951094bf3eec40789cd1396366461e8a5f056a2dfa727cb45165e2afca748e4e9c0b410c6828eeb063e3ad47e48849030a1c7438d871125720dac7b1828b1c0a09249f286eaa087341418f8eb50e3a3f2438d871125720614a1e828b0492212412691b90fc212627dfc59f1c013bae77587110e363f2475a8fbb909217142af8499830a126275ac71917221bb438884e31a0a301472ccc2b1f9117e65a98b950bf23eb45668aab1c9f0ad418245f9972a17e45058a4915022cac01a8abb1e3606dc2e645f9972a2d5c71c8303137202ec4b58bf70ba2203c5de85f8980b36dc72c8b531c9e2d4c75a82b31f761d1c5208a7914062adc4128c049f773ad420f945910493ad67d68ac925b6107a72cceb51f063964a4b92e70e8e0c945628aab15864b6c90481b71a2226fc1fa94349d6b3ad47c1d37916893ad672c94970e8e4b9c1928ac5145227ac5558d9b25b6482419581b7056a372c91f8d11137e190431f90b11ca6366442984f7012a0aaa72cca55142e2a345988b1b15822b5c7428afd0b3e3c0c191915b064248fc05387491f05393e58d8ac115ae2bf42cf8c65856631926dbca0b14922a0459e8b3f006a2a8c94e8ad126422bda6cdcac909962b12682c6ad1ec6332e1d38076997705b41a84c8fa8a6146468280c3152930ae2e29196972320bc5e1833d06762e425e1c82f103a206c3bd8fa2950f17541928ac694bf2afc55792091565296e5978acd15e64cc49e5925c87270e4c59f4825a6622bca2fcc74727950e4e57b8393162904e66fc813889c73f2408a871d267e0c562cb844b00ed08161d385f88273008c3ba8cca81a715448f8408f8f9a1fcc271865280b311ec1b48367027208ac03040358ada016441d8059040a2bdc06980b7162a132c01a8b2b0fce100416d9473011d016602c95210bf60c5202cc20515ee00d45728825160e14cc0698b2b0796016405b8b15167a167c2658a811492282ca878b210d5e2aec790882f17862b4415883031f7602bc52d88f712fe2b4455d8b2b036e36dc8dd4a5b860614cc2cf84cb2a1e30046458de91ed2297c5f786412a85209602c882f0bde149c9008c2280b30c540698205016e2c5457b8b3d006a2b9459580590e5e2c1a02ccb3f0b3e2a045248a0b07961754299932f18fa01644a5472f90923b2a394c5d52ad645b218acad1167e034c10280b7162a2bdc59e859f09962cac5408a49141634044df8d992ad108162b3907f15a2081458a80f5167e2a045248a0b20ca027c5ec8b3d10763ab2102d07f15a20acc39480d31656159c01a8a811492282c10285fb167e1cbc58384d10baa46a418a89cd157636649d59569167908164128b3f040a0b745e14205904a2cfc394803501a61afc32e8661105e1ca41da8ee1157615cc2b3803515ca034c5958a5b251a08145998a8718b2291c5838b658bde149a523c3cb09a2291a543c5f328422072102cb65235608147d1802302fa4a6a52dc5670fce00d450a80f70a09291e31e8a5a942b18b431985f3098d209683f87290ace00d40698ad1064a20241598b2b0e5e2c1c26885d522da0c544e58abb0d5e3cdc590472f864a20241598a811492282c6dd8c27017630f4a4f94c30ba22cf42938c59092e20ec85247298ace285459e92d30ace285459e872910761f9a394ca15167a1ca42b3803501a61cbc47b8c8b148d1cbe5688abb165606dc8dd929d104a1cbcab64a47942a2cf43948abb056a159c5258507013e0a740ca819f16421cbc62287dd0cd128562b38f6d0ace141c50a872915760ad40698b2b036e00d42b38a47191e1f9c56880ef06060a6c47788e917162d7c8dd831f10361cf433e83c1269a33245834a47942a2a045248a0b167e2f647a48ad0942b1ca401a80450ace2a045248a0b142a1f744178b3f148e027c5ec907f15a1291e9529112942b159c2fd87291576159c5408a4914162cfc50a859b28924ba45684a158ace1402394c5670802159c2808e271642034c59586350a0e027c2cd8a47167a3d1c3948b07142a2c52523d07f1e062b4250ac83d104a2cfc94e91f692bb159c3f443ffa04a0ffa1f6c4d107d90ffe0418ea90dc500d601a895d162a034c05b82db142a2c84595856f07fe291c4a0c635056a25021ffc03505b6034c4ae8b15016e285459080f5167e0fcc59580d5150229241ff8a47ab1e2aea1ffc9cb12fe23dc46681b7056a1c3ca1b83ff21ee410a4aec03505b60d042b783f301a62cac06a8a491c9e2cfc523895d1d6a3b2c15a8b21160e18d40cf84d10f9e37a471888f3255a23aa523c8490069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294c2a285fd24ba2e8a681c7ef14a6340c3b48f1d0ed6050c39e85450bfa1a6c5b2932522e6523c423923b2a0a4aec4df89cd101a203c8d785d90656547ca978c2f023a547295dc7ef0a8a17f4529925d11da394c3f785450bfa0adca8e8179015a167c2658d970ca213da91dc7ef0a8a17f4529869b264a45cca90948ea2e71fbc5298d030ed23c7439e85450bfa0c9440789cb187a0c0c89a914717764f04a8e94a92a09340e3f785450bfa294c42287ef0a8a17f4529869b0dda1f0492e84c52a3a2e8ca8d93250996167c68195050a820adc0569145127a251c7298d6111e626fc6cb8d010c9a05e4a474d038fde15142fe8cef14a530564198e691f4620622a2c5451b16523a2a2ca5322e6340c376884b182a0a1c3e584c52a36352429885390a8a547ca8285f1247530563f78c14867317d419c517394a61bb46818522a1d31dac6ded48100ed340e3f78a530d3e3056a8687d496cb1c2437d8b1e8cbf20d432f44278f8625f43c542c5963a1bdc594417994a605e434d82c482f3294c3f78e5b02b254140bc951d016e4c94a05859f015a358449e914509ee14c49aa838b230e131402090e882f31fbc5b28f1d02b2294c2af918700824f04a869505163a211c58f86ed182a547c4f1951b0d6613142138179094a1f0260ac1b70abe4a5c9868dbb1ec202ec6924b6594a6157c8c393c102b2541458e92c92a36278c58085ef24aa4aec98648f9908e3d2a0acc7d114ea27fc51e8a530fde396c2b688f9230e0b74ab38acb02b220b405b940b2a2a3c7247cd3c1163a06dc3f785fd0ada2c7458f8a5311f2322c60a82b105b60b749cf829b270a269c04f8f1d01ea20b4992940b09a22c043f185070a0a11dc8338b64982b23e43f785fd163a2c7c0ac80b72816269a47cc7ef0bfa30543f785fd14a60cfc47c4c1592fe23dc58e8e5b14a60b6c16e8acb182a1cf4a5b91bb105a36f247cc7ef0bfa294c47c8f1d105a2f0247ccb1d0fde17f40ac80b72816396c9e0935f1851056652988f90fde05644ae882d108e1ad49c28f1c8a47212c3b591732a650b161629521186e5414a8e8a532a3e1fbca7e8ba31e3a3efc99242c594a6212c3f786ed2a7a54fc1f395331a06148c16287e30bf90b1652986ed109654fc1f3953302fe54f41ef951b1a06148c31884c30c5a03341629541a51a4bc61428dbe9a071fbc29492c10a6215542fe8d032a090ce619c92f0aa7f1fbc3768a532a7a49542fe8b550a4e546c2aa8549058954f642585ed0be254ce3b5802304fe1f0a162d505058a38f4a8e4fb38a56149c0668fb2aa5f54ac58f870b110554ae37e86f72bfd548e2b591c294f7177c53d551f960a1bdc580550daa1a0ad49e0551d95ea1bdc578551b95c61bdc56f550d856a2afaa82caa10dee2a72a80c28500c153fe7d1881ea9fb20d43b48db0a9e7092c0e1415f82be0462a78c54929df0f9c29353cd82fe4f3289fc875109a068432d475b98761d6c89f5163a2c605d2a73c2b921ed2fce3ad8bf280a70c9402954e38ac2140aa70c5db065220425efc18710962f7aa69c303228d276632789d8a99720ec8c654c1832a218aa4fc8491f5d51ce2b68e20a4bb157c5e94c378abe30da238c47124b926ae1698037189626ac7ad8c6ea8df13d490e80e698b7177462d4ec187be3b02649cd0d19264882a2cc3c10cf9511e3568caea86b1a9c5e853798e8e4de2a10c82f0bde309490090bea7a320bc641539b905e55c2339c67305554de6163946ea65f0664997891490cf1d1c433440d895e10329aec4cb0b0616049ae810d00d210e29b9c1a5176931de2f880cd18ed4d363a78327101d4d06053829ca65f1f3427352e99f46207296dc8c9037d04be7e186550ca6066409752d3a51a1402956c16725ed49f62b09178a4bb131c24b85ed0a4d444e1fa83fb09e13fce15d8ff2a21f507ca9e45cd8566173287ac8092b99036616080d8a0db0af493e49b3901226ca647c50d191d413615994468e2718d438949af8c7a26ba386c0f50e193b7e3f78ede87d703d41f5416182c605826d1c2c91b451d4e31e87528f6f093c3db407181ea01c277bc7730dc53a06559859f155d384696d8ac89ab343d48a34cd3857a02b47404cc3968a53a47c1880e94b715248bc4a37816617141d9850286ab138c7e4871b0e321c443768a5f1cb20edc5c88355165e2c6457d8b0b168a53a42ea91af139a2534a428ae9132a2b547c19281001a02ec0c18cd286ab1abc1aa80350ada0b74a908183146e00fc6ac81950cd60e2c52d8b1b27ce2bf456b859f20da2d5a52dca5b0e8e330c7084d5997ea296c3a38d591c232b2456392db0baa372a6accb57137e23b490c4bf596362bf456b859f0566384251bd1ef00f656821aac355132a36dc51b8d5916362c345548bf515ad356652d874719862a4c5648ac725b63802661cd5916ad28de57e8ef715890d5673b8393209a0d544248db714b628dc563874715320c9441cc3031776203a1c9cafd15e62bb454b8ad90a7620e21aad39b209a1abc1c9835515fe2a6405680aa86ab0c7c73b8a3705b206141aa4393a09a330c1c9504d9cee2cc458d8b0d0b3e4132661ccc315322a5454f87291535330e05680ab16222bfc56e874701ca0adc5c083cb0956330c47d50a595f62c2c0728aa6a09b2bac55487b1079624f474dcc79182d) (q (ReplayFast.packedGroup 6 0x170c4178c1d27a202343f38e57058b4adc28580f71e2d03960728b2115960acc4ff8a75011a20bc65e8b91163a2c7c72889a7156a23dc4a5897f1b7231ec54e929915be208458040e581ea2c3ca0584d128422c02046cb91197a175c72d808d058a0cf419d8023105e3e8c40c876f0e7a126c18f88090aa6157c7de85690ada14c407a857d22ba18148f586ed01ca586c57940e597c2039454a4be18736492468380ad153d181657d8b2f15d24e3498192468baf023441782c506763e8c40c833d0046126c18f85530abe15b44e390a48afb154c2b4855f15b62bfc5768b05161647ac4e386ed1e16339a046c2c5067a0cec011882f1f4620643b78b91197a20242a9855f1f7a15a42b680f5011a25fc4c28c3d117215f42eb8aff15da2f8458245d7987a15f42eb89a71db5175e3f78b29104a27722bed451160d0236162833d0676008c4178fa310321dbc24d831f0ada157c2a9808d160e2bdc0728aa2811b15a465e8553058a0cd419e833b004620bc7d188190ede2e4478f873d0abe15b407a841d011a2b6c54c8b050c0a1bc4669441d883a2bd2046c569197a154c1628335067a0cec011882f1f4620643b78b911e3e03d42af856d10123ef418f873d011a11fc298857d0c0a175c5948aa11db6254c15e88ff279d175e3788eaf13ba29045888a9f137e27044e285d7057a394c712886918d6314a2bec569197a154c5c888090abe3ef407a8ae315ba2b84378859f0c7a48fa046c53127ae15f45718adb15ca2b743788c8f0b3e02322bec5311ad63c7c181857c9ad74f5c4bf8985187a22e46478aff160a2c1c5f0c59f13b915f69eb8be112fe261461e8951131622e4647945315fe2c14583857d0b3e160a5f0d3d70c0a1fdc4df8e53129a13cc64795308c0b1fbc412859f15fe2f8458942c58aa6157c2b4856d0a6220bc5e182c5197a376c40e860506af20247de881d0ba2323c4a78b8b11724f5c7098357224e200c17e8d6a9c2720247de8c8f1296300445c93d701ea3ed48d191271a1a167c98e8b131c262b727dac7ef01ea2bcc54f88251a1a24f463c8c8e9f1f405403f807b1bae428478ec3831ec53b6e5718edb1541028e2cf80a29e232a6c0568aee858b154c1628b071bb720bc78892e8858b20242a9855f1f7a2f0c2b48adb15da376c6638b0301ea2bfc2cf82c50ada2a64298882f160a2c0c39f80f515fe02b48a2893d1ca62f244df8d73158e3bcc20b4ddb9786154c5828cc7160618f42b68a990abe2bb44048fbd105e2c2c40e860510060bf46814cc7905e251695e92e8858b14c41628944997b20bc531cfe514c63e8a63dc5690d7217ea5e5cd5f16cb376c8d74a53a3b2207237bcc87187a194c3f9838b1f69184635a93568a8b2b7c5568a8f158505663f78d950bfa294c78e854516ca54140ac86f714fa2914308951b02f2523c65e832508e6563c9e04a538fde36542fe86112a362d94a82955114a52d965b2951d0fde36542fe8bcb14a52d963f78b651b2a17f4308951b14a614dc94b951e96cb1fbc6ca85fd14a62d94a8e8bcb908a1fbc6ca85fd14a61844a8d856318f507b635984c50ad21f2c3f581ed26d92d963f78d950bfa151426d80b7264a167c0bc9207291d152e2ff854b1796008a308c179291e1fbc1628d8b0bf91626194960e858b0fcc0bc948f14a61fbc2c4951f0c224c941629505057a0c0c7c784cb2a3a15345b29125198e20b478e4f8f82f2523c18195050a8a396c68188932a3a26fc5b28d00998f05e4a4895110fed31fe8ab87f696cb15142cd878b98fe477a162c2c50a8a05642c4951f0ab605e4a478e5b14a61e2c1c5839b0ca2547490c94bb0a0e23bc9e0809f18962f341fc870e8f1705e4a4783030a8a05642c4951f1cb6294c983819f2be24f02308c6ed14a61624a8f8545016e510c60d458987e605e416285451cb61fbc1e58589264a03d478e94910c2227344bb8d3f297a4f02308c7ef01ea3c742a280b710221744a6c85af204a16422c4c2c50796151472d84d10b12529c9e0458989a20b141e585451cb6294c19f87ed2a0905e6162878b2a361fbc6ca85fd02f22d942a6951f0796159c02195050a62162452989e31daa4f040d6861096cb1e2ca8d87ef1b2a17f40bc8a53108e0b142a28e5b197a2d943769187278254340db8cc72a3e30bc7659505261a00dc0e98dbb264a02ec1558a6b11ee067c6458de91ed228f453a8ed909b2066a663c7ef1b2a17f40bc8a53108e461c9e0878b2a360b144f18f492a091e2e3f78d950bfa05e44de8a5282f31fbc6ca85fd14a605e478e88471e223e8c5d5417990121fbc6ca85fd14a605e43c58995051105e63f78d950bfa05e4a8e8545016e4c942cf8a53223e3e3ca8d478ba7821fbc6ca85fd02f254742a280b7264a132c52988470dda5414020918b2a361acc2628cc70ad2492c3e08f2f0f15162652987ef1b2a17f42a285d10b12547405b93250b3e132c0bc924b2a360a247c793c1231654122c4c7ef0b123c745298d950bfa0d04162878d02f2157c37b870b230e29149e0950d0c03067c4a088ea8b13294c41a85888bff17fc300526b90960a1c262926a9dbb169476e42c58a8a0b1291dc4c325714216842928ca2e74a34809465f897a197a7c7c39b223e0b6c265833f008a417404f84f712862e0c7c74d0398923e7a2a2cd030fde) (ReplayFast.packedGroup 6 0x42e875807681e3154c4ab8c39004203c42f295cf0b5e02da078cbad180a1bb4800810a811b154cb038045006a008434a80f1107621243ee80f9017607940468cf90dda3ad479395b50bf2057c828831f03f3089417d408d8d2a154c01081eb03ca02340fc8ad6811b008434a86490aa602340f581f986060acc03b8bfd075a166ca60866c83cb008434a81eb0c92008405b81e515ae2b0458d8afd06060acc2cf87f7202e37b20f5cf8316a5079601080b703ca02367d68f79155606dc15a82ab011a23ec2e88b8b28b249520f2c3251c8a3a049bc8824821708649ec86f115722ca49bc8ace81f3330429440f18d2a154cb038045006a00843f38ecb056203c46368529258214ac2e885ed00aa316401180f90216060c07b860b02324a940f2866d16ea27241168807180a3bfc17d821927b2204c18f86f1139a2ae45948d9916fd07963768c451809042e34a8035004203fc319859b027a046405c85c3251a080c08586ed1d6a0c7466d85f882171a54336858b1dfe0bec10c93d910260c7c4e585f9187a585207cc4c708ea017c5ba40f18aa61f9c07880f90ba24a6c318849724a903e60108ecb006a154cb03869501761f9c4e382b101aa02345a28ad7166229545468aeb158237b41818b9504d623dc47d8d9906460c846458b8b121648a41e483511102048c909408da35227346cc82ab05520c94afa9496804320bc0468021286a17ec3f386ad021603e461180f103c903e60f580f9004220bc085808d0fce0b6c2fd86af0d5a192407a81f91ef22b0c5648a47155507e6417857d0e7a00844e381eb011a50d408580350bf61abc5f581f9156e4c4459741f9804207ac07c810b011a50d401a85fb0d5e1ab407a81f9155a2acc1e584d1247107e60f5808d004250d44e380f9021600d42fd86ad01ea503c5748a47163107ae07c8021105e042c0468beb172250d401a87e705b60ac42fd86af0d5a03d45228a7d140e2c4c5718ab916522b3c1e581b70afa271c39e8b3722b619f4382870712fe261c5ee8c3d11fe43bc68085a510f103e65c88b05004220bc085808d0bf61abc5588beb16061f9c16d8ac7286a00d4a0780f883cb17bc29383ef253506264c5857b1e31042e085882f011a1f9c07a932322123e8c19d893304aa06240c2835d2339062608591091f4624cc127873d06760234010882f17d617bca1a85fb0d5e1ab42e89121136a2e9c9ca85f3264603d41b582fd031207ac0f2882f011a042c8848021136a2e9c5f585ef0bf61ab4a1a85d1272a03d42cd81f927ae167c57f8add298a384a0fcd19700410626046810b105e00845f594350bf61abc2f786ad0ba244844da8ba7272a17cc3f382b101ea06242cd9197104907ae5718ab91542278caae41e58c7a1bc43fc89bf12ee224c9fc841683132c0c5708b29153e2adc9fc86f1006e14ec06181f913861fe2085c82f011a448c01040f9938e2c2a072c74b2a6d008601085d7011a20bc07287690efe1df46638fa3004601f493040e58bae023441785fb01ca207412d80f90ede1ea4147802281f320bc04687e70bf600842eb939b0d7e0b640c4807d19510396417808d0fce17ec01086050bae17442fa8fa3102e1dec3b8939b0d7e0b6407c810b105e00849cd8e5b0c0a03940f293d703d62ea478441eb8736218456d853706ad079604680212736396c07293d1271a425c784410b81ea39dc282850124f64c9c50a40f98042175c7d18771273618142fa882f011a1f9c2fd86bf03d60b643bd8e5b04aa093c40b85d105621cf4072859b01f24e34398939502164a3411982fd0ff226fc72488ed0ca60e2c7b6829a8217396c9eb94ed29462d6467e89bf1ca6079207cc0f50b922ed408c9216804320bc04687e7056231ec2eb80211f461dec3bf8e5b0c0a1cf407280f50216067c1d18e771ede25fc07c84168747042c41785d700423e8c3bd877f1cb61dc40728ba91c61042e5d5898d0846039463d83a30bae00847d1877b0efe396c3b882350c0a1cf407a8aab1562279c52e8a2515662ae455d84d11ae6424c5d986ef157e10cc21a84310a16224444a8fb909a206640d081ff256a237443e885b00da02bc08580c711112eae072882f18f6175c0108fa30ef61dfc72d87710c0a03d45d5819f1562435c5594423905e31ec2eb80211f461dec3bf8e5b0ee2181407280f5137e2eac0cf8ab1156613442114bab9c9219545d4c6ed21824e32211c9bf0bae00847d1877b0efe396c44943a39e0a18142eb80211f461dfc046882f0fce3c8473d877b04aa093c3b888170bea1cf407a8809271a1cc40208e5b00ee06a41d1805d030a25821d1c119016a50fc17d84bf07460bf41ae86330846141c2cd83c11f7a22446b08b8b13721fe424e40f989a2361c5884021905e2eac5e185d70042023463d882f19da46443f3860501ca20245c8833d23d6142c9178e5b05be2ea43768fbd09723a3407c92af084500860468c7b105e33b48c887e71786175c39e80e51722008419e8e5b09723a34252862926d603e42cd803508460e2c67e9352978720bc40e482184b6505a302c82f0bde308c90092548baf20bc2bec81b10320cec7d140e5905e15f440d873d0afa2f0c072808d105e1f9c79082b105b22a7455a8c61198e2c0458e8e5b018606dc6928d868afb0cd4072c0e51bb630543b795948a17))) (q (q (ReplayFast.packedGroup 6 0x391406bc0d726010ca62cd85110e82157c3f482b1186e3ea4404902d103a2cdc3a6874f0f1e271443485bd0c32168c19485a511060c949384329865205bc98045bda9b216f4999478f8e82207459b83032706144439e8b57275e1bb43c78f4f1c361dfc1e08dd50cce36241c581dd032a2ae4637803711a52a3e055882797462c4a40ec51128e620ec404902d28f6186440e8fa90e82209c58285d528f1209e2888826903b51ec30c8741101214448b582db205a20741df8a8f18722c12547ce0110c3166c87d481da4ce14464308511058a2072529d07d22e90b162af883b0fce170c72b8c1d058a320a430c81d28f6218430c93830d42132c26883bf14a60a3c5824a638746471a529c861103a51ec30c84cb077e13443e693830d423624404869512da1a8c3a087590eae29245058a811c0a2aec58380370a9a067c1668f6f119a23dc0ea90b7035e317a30ccb150e822c4a288c81d0a2220f430c451190c24e0c35186950d420efc2888741157220244b68ae323162a8430c8a4785b62f0230cc86127061a8c34a86a1077e14443a08ab9101225b4571918b15423ea407b86188a2300d4288461990c24e0c35086950d46291c01a8618948f21841df880927061a544b686a3103a51ec3a08a45140e29f45898b05157217545b648618042218228dcae515ba2b8c5568adf15b6146c9de49339b062e02430cb3f148e1a544b686a315822074430947b1d0a2ce431b90c5167d218640e8b39167e291c34a896d0c6e1bbc35086a3158251ec53c481d905e218434a881c90c320bc34a938d0d4621845298a63166e2ae44998aa100422c4c5478b3897230ad460c4a8f96662c7c55c8ae320fe0efc2cf943892672ccc58f8b1315c61cf40cf82cd12662ce43a7874d16fa0c2c1848a8f0fe650e44df8af5129a0a3c58280c3171b14ec8ba4a8f95c6168c2cf888315ea0a3c582832d018614ec44c4a6394a61cf453189332931298e39e8a53126620bc34a938d0d4621844b68a630e8238145728abb162a495c4b88b8316be270463c87f30b3e2bdc1478a8f160e202c5a9c4d11e492a3e702828f1dfa2c1a531c82f0d2a294c9c688610d4601145608b1b15d625b431b8a6312f2304453c8afd1d0a12d42cf84f109ee150404f8aa905b6417253cc28f27ee38c2531ce09167d294e41786950d460084529949914c63ea456b4a63905e1a54010896d0d464e345318a8f1575298e417869500421a8c52987410639294e010896d16662cdc55c9441159d291e9668b30905f291c5299383105d294e01092cc948f4e0c50a48618d424e0c4308a1580422cfa430c6a1270621840108b3890c31a849c1873f105f0084598481d8e62510c5d14817a9d22cba409cacd148229e4501949708e51dfe34a86648ed31d84372474b872a195a397c7412125185e41b91cb25d1182ea7088812202423a302c54d261917ee527930c8bf337144ee45d7887216022c5c3df0d2e4a422bdccb30ab20f7c7f68697019a149c25392fe8a8b4c64294450b8bde11c629493190a4d11460d68eb6884720a453144179f46294a1f7d2ef0d210e8e1f28d2686bb2e345bf4357834a07d218ecb4515ae2c9c1ab8b3e851f03dc12e828f070601da147c55301ee4c3212ec55319a1093e12e86f7139508669ec938304323a04708882504d6093c2cf937129be2bd419292c70de215dc620424f9626517c6ec8f6084330864a4b8325295a51acab94219a70636a420f89cd0de236645678b291d062ae207ccb45164e2cc425a8b1b0c6a167c67e40f78aa6023407c883b0fce55c407b883b0aa64304a3d95c9001e349c1f285271e7a0e242f6845081ef20ec2a992270b8603dc319847123bd03e610c808d0e5e00d401080f90d460a3c5a28ad7164e2bac598830305661bfc5ab9115137e027c7248a27049e48f2147c08d04321cbc07c86a30aa6347c1598325184e1cbc046821901f21a8c68f8325056600d42a98c3d051e495429483c100aa02ec06695db11f636645c589cd225a38cc01783e100460824a2786eb0dda1cf45ab849c851f347c01082b319162fb461e8325006a154c2e891a9139a274c6398d99051e21a40148b5929062c74680956929862f64272957e851f25dc6cc8d1f164a2cbc65283c10a5602ec7c195da849f0e2c95240f98042086404686bf0aa6011401a831d06ba093c3f380f9019a0e8c5658ac315561bfc0cf82b5051e2df469392f705fa0f9413a91190d22179430b93472672041c17d813102bd0e8e2a982b307464e3411643a38aa6349c97b83e504ea1a442e881ad18e5093e127835d8042154c04682190d7e0c7401a8ad7164e0d5ea208ac0849f0ac40108553011a086435f831d006a0d5c9c6824f0a8a08b4147ca6113d628a45558fa9159e067c9b08e09051e2df21abc2b10aa6349c1f285270a5617442f285f1203a03bc97b9347230a1bac34886ed1d7210b40d692a518e6315c564431d968a2b5469383e50a4e14ac2e880bb250108660468553004230e44ab8c9f04322d140859470843300842a9808d1872255c3f48035193e0ac410c810b26a1086610c822d0216347a147c30b12e2321c5fb899d184e4da43c98ffb06564122127c2b1164e2b2c592822d864a54445ab4219821607ac37f940501e32b2c55a93791639023601a85532c0e023407881e58aa6) (ReplayFast.packedGroup 6 0x29e60bf8dbe942b0e2c3248aeb04123ae439e8777279127f653c8b3113fa285441d8849108a2a3a50ad18f0d660a5c4fe8a791662285446a8a8f95822b5c1638b3f164e2d1437f9396942b463c3598297063229e450a49fd8d5a463c3568a79107621244228b45052e297ca2389fd0ccd29e62c585690d4238845a2918d10920c743248cb717462fd40ca8ccb0cd528565a28297280a297c3569057195e199c42489fd816e06545fa4855a3b6235414b48278baa2b223d8cb650f351e3e75680b68b1721148c8451197462c621dfc325191235ca14bcb3f16720efc4df8e49052e144457592931582382459386ad246914461df89bf1c922ce459f858b15823824593878f0d2a14423c7cb39077e26fc59f858b158225dc9dd8b308b17162c14b83bf137e0b14513458b8d5e144614b947b0a22499c57e4297877e270471289bf12ee23b47298b39167e0ca45a286f10b162c343d88afd104e289c7578b310d2a1e3cab78ad7060621543ef8d0f0ada0a5c55448559ada557a3c7c695161a2b043c78f632a420e2c8708aa8904f0efc4df8e4916722cfc5758827132a212456090571c122c9a413caeb0f62162c5868b45077e271443489bf1b3223b459c8b3f15ae0c0c9268827158209ac16383512452346c09188552651209e3d883bf137e2b5c5a28303249a209a3d8c58b161a2d1459c8b3f0de20efc4df88ed1c92157c3d88aeb13fa2b5c1819211056644540ca809f266640847898637164d27f64ca88491582494c3f147b18abe162c58683bf137e25dc59c8b3f1d5e2cc43d8884920fe1f9c5f58c4301022c9a3d8c58b161a2cfc59c83bf137e25dc757855f168a1bc44e08e25129a3664476832915ae1e3c56087b1164e347431b8f128f630c0c9088ac116622c3450b8a551a1e0ac4b038aa9173214ec85580c305560c84856818b1a51162e2c58b39077e26fc72488ed051e2d143d894bf18711ec659f8b450f622aa42a986f115ae0c0c16489fd1d2248a4908809f032a35c428390210c120e2c5938e41247a2cc24fecad7168a2cfc560831d281e4c6c59847b1a0fe563c0818ad71582503c598458b8aa62ce45a283bf137e39245d18b1b105e2bac3d889fd164e581c80d858b27b127f62a98b3f1c12374456047b1967e2d147298e4915521ec45938e091582265456b830324991ec657e8b450b3e415c4fe87b110920b7a417cba316362bf472983f3144e02347758aa8904f563c55447b18d7254943d88e870fbe571a3c7cb3f1abe2b5a1dfc78f104e1cc45a28b39164e18dc59f86ef077e2bf42af8d7315ae21243f194430fce0b645608a79231a5012413c3bf058a2bf23c7c9c7077e2bf42af8b39167e2d146b98ad71092415c3f18beb19f21abc5988ac129424eec0db82b527ee261c046930d11fe3b1c6dd461985b245aa1dfc4db077e28545a28e850a22271c26d8b390c324cd23a1c5410f1d186635086b92c41144691a8957138e2c3459c8b27167e136c7428b1b06522bac25a93e71a1225c44bc898918f23044849931f28e615dcaab43bf96722cfc37884db104e1fca194c32900421cf428883bf105e186459c87450e862a3c5b38ad700422c343788a8d142e29546b98303056626fc88a8d99013e346c5a6885526663c4c32186450d12214c0d695aa90ab285c52a8fbd15fa21544494b678c320ca40108b39105e144439e8c3710923ef45b3899520ae526a5b3cfbd266a3d3c7798f63202a01fc9e34a8f8652008430c8511105e2d1441d94cb24ce28549fb8b39062e4cd250ac0f528f62d12503d00f129630046b7496d8ac64c3a469d48d1619209e2cf8b668f1f02b46a74619905e144441343bf942a0ca628883290b7a2cf430c9267077d18663c7832911a62c1c2de8b3d28f618642ea880909a23814061851912a623fc9c18511299620ec6c487e512da0ac455d8037015a44724b6cc432135234e2889383104f1cf46de478f865216f459e85110a6238822dec5bd077e0ca470280ad16664e0c3c78ba30c32132c2cf8e01160e527c6c4854101564514364906e903b24f463c91748f1f16f419488090fde36da2dec5110b7a30dc7d445bd8abe0ca470282c906060d04599875910122a045058a49270619bc2de81c9253a2e745ec823d0b9a2c1c05488ed22a606fc11688c7243d16f61a083290a221fa401a82de86534e0c2888741103a2cdc19485bd077e2574a5482db15723ea4a2088271f5516f628885bd0fd21d0440e8b3709b61e3c1948ba30c32167c55c82db1f5252b4632482786521444a908fa90e82207459b8a7d140e29149c1873d1baa06b4a5685cc8f1f0ca416e9383225616f62b6832986520efc3a0881d166e16f42cf88268b7b0ca41df8809205a02b43a0881d166e16f4166878f1f520c0cae1478f901216f419483bf0e8240b440e8b37270621243c78beb271a25b43f9819f137e23b4afb478f8e82202481685bd059a072419483bf015a207459b93830e7a14c42b48553151e36245828e3727c234347a7893d07823a6a2dec329077e202481680ad0e82207459b93830a222ae42de878f1f5221244ca8e350fd625b42a98da48f1f02b418182c92b8516f63a08ab9103a2cdc53e8a07148a0b645ec8fa886531d04404902d103a2cdc53e8a07148a144461b855f1f521fa41588329285e2714434832517b2)) (q (ReplayFast.packedGroup 6 0x1c341108b3f027e1abc3518b27051e2cc437f8cc71619334638682210abe2bac09f87e70fc61abc3518b27051e2cc431a8b0d27ee0f2c3f642218abe3fdc09f41df8e1a2bac1478b0d27ee077c1108b310c6a0f2c376855f0fda1f9c663c635107621245a28ad716ae3c4c4df47ed827e0b743f68aa883bf0a3c58686ed0abe04fca5486a3225637e461b92671552010c1588ad703be2d140618b571bbe26fc0ca8d991d4a07d2110cb2719820a5c11083549983157ca1a470d8e1a2c9c50ac5af232d1c36a6c85af027e1924a5e902528aa3fd46f8800b161a2854376870c997b15447604cb98e661c9ca2d4cb38ac21554a1d4c89830e4f0c25e897d0f9226049bb4c83906e48cc64445e38bde20dc2f18c828c2f20dc30b8db10efa50a2654c8370ee636c2644c8371b624c8c3bc8022990720dc91b9323004531ee578859f161d31963b88fa30ede008c3338c650cd92d3e5268a0f169d31be3e186891b1e070a636d28d203d0ce619c852298cb20cc0bf92f501ea1eac3d493cd0c5e18c427d937a8c9b1aac8f4421b84364bcc3264c618d6a317e69887ea98af0b647624c53856a0adc5484c51832a264a611c7e90a0a0ac47444c198d3e47a2326c64d2105172e42185ca980b09fc425818727860db48ee92fa9807017c02d85ce97c34ec403b4bd78ac63a625e1cbd705552f065b48076975b21246214baba30a008a5d4c4db17450dd642e8879115e215c1ba814e904f16bca7547c7958e209c3e34ba7901a275c4074623a11a2a743118b0097432bec5538b0b018614dc5d28510972b50dc3ae832724052dd63848cfb1b912d9e80c908d27961754560c37316312a3e1b986ff26621fca1cac6ff0fe626e45fb89bf1ca6203440882470e9a05345a6892f151e11541ca8438951f33f427b80971f852a2e424918c950f381457b8b151f7e2c1a539cabf167a394459b49fd98a248224ebca8725cd26ae25f83b10855260e7768aec905f54e438c89c90cca32e437447dd949e19923dec0770a0a14040598b5d0f791f6e1c280768edb477c6b880ef1b750fe651389be87d70f04747434998063e2a1a1c54d14e642fa128c94112fd04fe5608081167e04fc9ab86a7164e067c92e8b310abe21144fe8aeb0fce0ac41288aa9261a00dc1c581b70685094609f8081167e497459893570d4e2c9c31a8ac1033e27f4575855f23b62d144228f4915ae0c0c4a09307119a25fc38783f91ba504fe0408b3f108a04fc64880b71d0a020459f8b31027e27f45609435164e12d40cf86351ac62fc209fc9fd15d62b042a9856d155204fc4178b30827f2b044fe8aeb0ada2aa401b85531f7a2c342988afd01022cfc34d8983015a0b347b1838b018651ba040c9fd15d62b040408b2704a2212456b813f0a62154c2af856d0fb63ef457e8aa9069226ac4a18b0d2b524382110cb270d2a32da09fcac104a2212456b826b0f1a0a5c0408b27027e2d144fe830304421bb452f8fc90d2a30ac6e68f631cda0e0c69942218f1a0a5c0408b27027e2d14110876d07d6275c58d476d8f1a0a5c0408b27027e0944560884915ae0b1c3b689fd01ee2d1418180450fba027cae149d7974616bc469c5bf00ed1f7618182c704d63194680831f138a21a41a8816d020e03fc3ee93370832199a1f5c59f149e2bf2110c78d13fa0204593876d01ee2c3406a8297027e09444248ad7158209ac575877f16ea19b45988221032a0f2c5988ad7168a2b0450b8a5507d61b9458d873d172a2e840db832311a619f23b6c78d052e0204593813f168a09444248ad706062b0416389fd15d62aa43b6866d032a41cc54588cc8edb2aa43c6829701022c9c09f8b4504a2212456b830313fa2bac52785fb95fa2e8c05685411ab22c6a128c9fd15d6020459382510abe2fac59885fb161a0f2c3c6829714be04fc5a28ac1142e29540db882f0fc633e458d93f7294e1db456b826b172a0c8c469867d0e7a1b8c3728077040e0e145ba48d386060ad44bf8987187a23fc4348d0121de0d442d288b502e51db63b68aea905f2c3441787cd1c051db67a489e3155117ee0408b2704a2157c3c689fd01ee17ea128c081164e09442a98beb0fce0ac43c6829714be2cc44fe8aeb15fa1db45548541158200dc0db80ad189a21440ca80bb00ee3cc433642519f7a27f4575876d15521e3414b8081164e2b044178b310d2a1e9c80a8f6304a24f946a6482f961a0f2c0db8c1712a623fc469476d8f1a0a5c0408b27027e27f42b680f717d63d0c5608ad705761e3457e8b45016e2c6c2cf8b311f7a2c345468a1714aa30147818d010e0a1c1c05789bf10f236648778892827f20ec678813e81031e3414b8081063b23545a2408193fa2bac4178b0d01022bf45d1876d24c502064eb878d0dfe157c3f78649063a212483f87e7010226fc98587f2905f1e34575828f0dfe1e3457e8ba31636167c3f9882f137d275e3c6829713fa2bac3f78649204a2a3c57e8ba31d0a03e4ae48b1b289e1b8c2cf877524c6008c4eb8b0d019a4b02547c38b0f1a0a5c4fe8aeb0dfe1fbc324828f161a28545478b67166248f41e589711792374a5b3c297043e27f414783ff0eea070c17982ed278e008c18e868d16cb05fca1e4a8f93fa0a5c324828f161a2854812838b15d63ae439e924716621dd4374802308f21cec115831d1092) (ReplayFast.packedGroup 6 0x1704845441790663054734876f082d1aee9468fd287a700fc16b81871b2647bc0b3816522e60a0435d42cf905243020d4c6ab195903a6167879703522a2407489c714e903a603180650092019c023804b01d23dc40d48a8923b62a043a3904b133e25dc31a8d86835306a4540806300ca01240338047009603a47b8808901160f4c4cf879b0e8e1e5e0108a8c8cc71d1c3d845fb815a150466b43d3919e17ea121c3032a7506a60d48a61108e03a4043824307a62994331909113520e2c765860514b229a405b80ad14e2335c90e91448cc724ac06e85fb80c601940248067008e012c0748f710112021415a916e87a7018c032804900ce011c02580e91ee20214043911f2596296415a8a6d018606dc5e142438a62486c03180650092019c023804b01d23dc429881b7056a211c044808514ca075c4658bc916be0aac05d824314da14ac3f183c10d4e3284aff4243908e018c032804900ce011c02580e91ee2278c2998a591e9229a20d4c1c9058e0c0ca9d890b119e090c0d48a7d06060b1ca9d890b11da3a5c4c941a986060b1ca9d890b119e018c0328067008e012c33186ed2a561a9c7b28fb681d3019c03280630096011c02481a911060ad40748a6107a62a143cb91db15120c0c331953b0bf6242c0ca8eee8f2f0f4c54281a906522a040748a610092019c0258065008e018c44181c91e0229d434a85bf00ed0f4e07481c928c903a616782b50092019c0258065008e018c0d4888307a629643f68a81065220bc34a80e9187229b2074c84901120214043808b17d624342988797133e030c07447ed856a476c3f68a8887a706a416d83d311f22a0419482b50092019c0258065008e018c0d4888303920224042882f1a1e1a5442a855b1eaa075a4b7c3a50a0125961f2825c921b1bb437786f114ea2a2434a896490ab022404588cf2a05069ea5981a6905f019c03280630096011c02495ff1c52327470447ed8d36021404395210b16497452c8a6514d202b42a080eb114230048a287df974629c2331c303058e4564a9d45fb80ce0194031804b008e1bb4a9586950ccd06a63ef8a890112019c03280630096011c04580490cc62a040d495ff0dfe1e740d4899f119e0ad471441a98fda0b3c3318a8103521f7c54485fb0112022c41786670e7a1bb42718a710f32267461e8b572412298461b8a68905f06a42fd866709c637cc37547ed8bf6072466a911b035217ec36e86668cc7198c2fd81c925524272331c5fb1efe2e5c5d841a98392198c0d447698e221da2331c1c91392198c2fd8f628cc7198c5e086e50dd21dd48d547df839217ec3ef8a750e3254e441789c917811f7e18c8a61058e17ec18c8a6123b62a0432481c90112022c1218c4b119e24344cf953b0f3a412c17e86ed0e7a4e6440286870dc62ddc8de47bb835a42722fdc2b50faa2a1434d8a810092012c031806500ce011c2fd95ff0392090c467899f0f76235454447bb8112022c37f879c8e870f943488527255a14aa2fdc695059f2a1416787d5150916fe78e9290896b203c406815507f212d45a68a71235e29b225aca39235e28d21fcc5dd0bb22bfa14bd04704d906c681481b1194212441e8422182fe18843b2937c83ef112c2df8eff267d077e07c82b9168504fe140806081f303e42b481df027e265456b9293168a0c0c57e8ba31636451c4df924d1ba22aa20efc13f01f2265456b9293168a0c0c2b481c9142e29541108b3f19b20acc59386ff1ba22aa45ab9115137e027c0508d9920ca077c5988103161a2e640618f1306420aac7e188c50835077e09f80f9132a2b5c9498b4504422cfc66c8b270dfe2d5c4df8e4905660c0c88a809f0ad236d491e40f981f20fe442282971092077c09f86af0fbe07dc5a284b5155215b45d1912b17ea0d547b244b587f2212456b80f903ee2d1418181df0bf62baa1fcc0f9027e39fc07c813f0d5e35b455481df0fda154c58680c303ee2d1457e8aeb05620b6456b83031a5907de09f86af1076476c4b7829681f3077c57e813f096a03e435181f705620b7469882d91552154c56b8b0d21b60c0c42a8b4483ef04fc07c86a303be12d457e831d168a07dc59f833f0f762aa41448553056e2b5c586830321b50c7641d87e483ef077c71681df15fa2bac5a28b270dfe0c745548541008604fc07c86a3096a289c15b80ad137e13d45ac893d12862b5c5af8b831092196c3f681950aa607dc58681ad1a290c7609f80f90d46077c575952115ae0fe45ab40f9964e077c59880b70c6a3a1418e8b0d0aa61eec59f829701f21f9c0ef8afd15d604fc16e8aa90e86235437f8b448fdb317c09f47bb827e2114630431d83be02dc7428b1b164e2cc431a8aeb096a2bf409f853307960c748ed833f0d6a2d1455480430b3e1fb48708b61127a06545e487bb03ed0c765988aeb03be2bf405b8b1b164e2cfc14b831d0b3e1bfc92240f983be02dc57e883b01f11c363328667076a0694615806083bf33444248ad710762d141108b3f198e077c5ac8cb683bf331c668884915ae20ec5a28221052e077c4df88ed243206543338cd110762d1409f855f198e1fa416e8aa9056226fc4768ed910922b5c18190ab243227047128d991c921c341108b3f0392285c52a8a8d164e0a3c37f81a1025e2c349fb8a09118a030c449841b0555331e668883b168a)))) (q (q (q (ReplayFast.packedGroup 6 0x101418e866f005200ac165863d0c6a291451e83b70a7219f439e853d14aa1d1c52486a713261f0c3f281e7074114f640d881926fe17fa1d0cbe7185e199433393e513921b9a165d41f130e037429c83a1283e14e451e898711fe26145f48405063a020451a82cb1d3e28b40408a35080a0c74012802b18661f9c51885311f8d14e64c388ff080a0c7461882b1056a39fc51244059b2a293218ec31d149a0ae418e87d514990c76014831d147a008452a884514920dcc7308a51130e20f447f8d7914510c761b1831d109228940408a350cde00a40158a29058e101452486a70a7231d452283b7200a264c4e487db0dd114e65128a29058e261c47f8c30880b00a4012802b0e8e19f45cf8d7e863b020451a941914a20c7452a86af0cde0fc451880b71472167c2028c3914511016a0c8a51004e391a1f8d41914a21abc013854d186a315c1588c311452391c47b83030b36322c611431d810228d4357928e85970ac46184081859628e426880810cde00a4012802700560c7452683f10a3e253c4938b8b194219ec33e8a3d0c7a1cf452283550cca0e2c0108a550e8e292442287c1095613142038a2c87e317541b1c02101f10c761658a3909a2143488b8a310fa614e4516831d12fe0d8c79b8a3c86c714c40409286863b14c40408029005632849438a3c85970b2c2028a4d0a1a3b5c88b8a2d0aba28c2165c405149a0b2c52889f11b1628a2165c405149a3b5c51682cb196a28c2165c5af01ea29541658751148a51541b18a49080a2934040850d0cde13141f887d30a7a288401f831c85970d8c5248405149a03d452a802b1dae28b481884c5147a328c3ea8b8b139e1f4c406853d0ba2288499582cb14510d8e2028a4d01ea29542868373222e28f4518903106c5101607a8a55010219bc0148025005602dc2af94d90b5e0e2c2028a490e8e14fc510867d130a2fa43318a5106e628f47e98a2d0a761022331c0b70abe20ec3c7453f810200a4a908a29056634e2202d357016d0306014802b1da9020620280c1149a1ab451686a714921abc01480270056008404087470cfa261445c8517146233e429f4405818229343378029004e00ac51e8ca1130a261c45c80dd080a29241d086b9145a145c51880210abe29541b98a5110761e3c29fca3909a2175428f45178a1a14cc8a443a1947a00941d04405947a009435a83a18e1e2892060c50d0cde00a4013802b0fa2030451c84d10fa614c429c85350a7a28b45188a21074228f465089851172147c2e885d514aa101426286b726565192202c7d10cde1af46c58a29106e0f4a1d0c31d0d620d8e76b8a2c863b398c512424391962d7c61841e58a2e1e8c4a540e9a7d22b6c29f8aec81c7081c03b811108820182045cfcf018e2072044d1db1629021e9428a3a810b33ac585406786c64a8c0fd406380c6272c61e8ba300cb26b47088b5918f5018e5d18ba6809719ac1c18b928093169c79c40478092011c025806300ca019c0748a5d1b2a2a140f28f710cc62a240448a71074202dc2af808514ca1ae48188855105d02160448a711b2a2a140f280b729b20e2c999809f0f2e090c536806300ca0124033804700963dc4042808701160f2c29d84051256229c06180e281131e5c3318a8900c601940248067008e012c0f28f71048629b46ca8a8500422a342ea80890a62157c2b48a6914ca167c1e5831c811336545428021151a02243cb86631512090c536806300ca01240338047009607947b887df0b36167c534885515020dcc7278a751fa6299242acd9517a22a123efcd95150a008454680890fbe2f4454047df9b2a2a140108a8d0cc62a243cb824314da018c032804900ce011c02581e51ee248843ef89cb1bc22982044cd95150a03a452e86b501111e5e3318a8900c601940248067008e012c0f28f711b2a2a140748a5d14b20b743cb8a8d0ada0cfc54083731d8a29d23cbcd9500422a12331cd95150a198ca3d8a708cc73654542879723b60226540824314da018c032804900ce011c02581e51ee2022404586628fbf090c536806300ca01240338047009607947b88d95150a03a452e8021132a2a347278a648487018c032804900ce011c02581e51b2a2a140748a5d04862a24a0c8f472bfe29a405b8a7111aa47ac41d88830dda571c7858a64848703a452e8d95150a215416e8a5905621f7c53083030486242c48488ed187a0a6c67f809f14d237d46b8485590aa3654542806300ca01240338047009607947b880e914ba008441d88450aa62a345448a811d8a0dccaff48559b2a3b3c54247df9b2a2a143cb8d95150a018c032804900ce011c02581e51ee203a452e87df1512154cab79187105f57fc1b98a808fbf03a452e8d95150a0b642a98c0e863b02b463e41e581d229746ca8a850d4621545308c371b2a2a1453487df03ca29b442a8a61063a2a2441780e914ba365454286a30b3e3804a908a5890ab20bc0f28a6d063a2a246ca8a8501d22974043832505664c04419890701862fdc52c916d29521f7a0f2c0e914ba365454286a303c920ce1598c70863b03a452e8d95150a20cc351831c906720bc0748a5d1b2a2a143518089010e0ac416e82d914b22984192834f121636646ff895714d920be6ca879715091fb6425836b0f9205fc3f647238e462edc9da47ed897a008a3d8d2b90edf) (ReplayFast.packedGroup 6 0x2c6e4fb8a4d16152a3694087d101b60c948ed8811139a29345978b25163218d486b4a898c6a47da542d497159a2adc588913522d92a065858ae913c62a9a53ecab115662adc55d8a911c9e2ab253ac19f190e30f464590d5053a1e8c050883294e32adc1b98ab48ce72b845818b11153e030c29d8ba48a2706dc40689cd1b3225344bb86771d4219f43e6851313ee2b6c54c82c11a6e42dc339832b017a2952289c1b70796323c54a8513291129b680c85d516ce2c5224ecb2f010a205c8b28d8d0939011e0238b4e8437011c10d4375808e46fa012c025008e0dd2029c025008e014a22ec04708b929a6023913e94cb009402391288c170094023860a8c03009430040e5804a011c0724a61808e0094958412f808e009409748eb804a23aa239c047004a11ca2e6c025008e173252ec047004a4bb252cc025008e530a28ac025008e1452426c047109904a602381288337011c012819a94ab009402392408147009402380a294a3009402390fe949b00940238bd88f5b009402387ac9493011c0128d4088b70094023845a948b011c0128b9c9483011c0128b6c947b011c8364a39804a011c8a04a35808e00947f94a31808e487a516c0472a3128a6023933c944f00940239542944b011c8874a21804a3d1243bc04710ed287e023959a93e30094023932093df011c012951493ab009402395689353009402390e2932f011ca5745ad808e16b2138c02504e1261601280472949222e0238025111524ae01280471eb908f602380250479006e012801a921b0094023910091f3009402390b8861b011c012830c913f011c012926e913b00940238996910b00947ba4881804a42c243ec02521dd21ee0238025218521e602390e6865f0094023832e90eb011c859485f804a3f0242ec0251ef5216e0128fc290b3011c0128f7290af011c7f14855804a011c44e4853804a216a004c0250011213e0128858907b00944294833804a215a417c02516d5207601280471699206601280471109204e023802511011f7e012804710bd1f76012804710f501b6012804700d91f6e023885c8f53011c43e404f808e013a3d1c04710f11e5e0238b708f1f011c43a46bd804a213a33dc047171101c62d780708cf3011c01289f715622b1ca248b0a8caf011c0128ae913de2ab4a248ac28b7f011c01289ff15962ad4a248b248a7f2adc4098b2e8a7b05f4422856d020a1fac3d481670c6114e69068b2515f6417c98186568a2f15ac82d44b1a51a43ca232c6b7084104e6352813888133adc73e43b7830e15641db91c2820305ec0668100848720d493682428493057c295421f8492087a202cb150b3e2bda1cac047004a167c26586ff0ec61fcc4dc8bf7122235a41ca8582849b0dbc115824c87e320dc2f7862c876f13149958c05074317b42f88022863b061ca9142d39f2218c2012c02508090b2e2f694f0848712c401141e78d261f72060c8430103170c5e7402b8ac220a42e18e3f21461402014c5f10ed5009e35283df0ab23eca012c0811482030451686a1004215a47108a5514a2009492e8c37149228a401383a11479009e0408a41018228b44b6802583ce28d40108a55004a31e4013802b1462132428f85d5059500960408a41018228b435081e7146a0094013889f005228a44ca8c372a4228945188a21056a02b429b80e68053020452080c1145a1a840f380210ad2388452a8a51008e0c9451a88e9120e26e4014802713aa35e49408d0116ae0acc181883311fa175409391e708ca0a6c45c8fe309d64522060c1e7146a02045208029004a090c16980c10a76288483f94a91452289418e88cb058e35fa18ec1e7146a030429d8a21048641fc514802114aa00a45af8d7881830b4c12180811482030451094a9144a159c0148025004e41fc514831d1a1e0ac41f8431d876e294416980c11442090c0408a4120fe28a4a54831d14490ede16282428183008452a824303ce28d406a80c10ba2175451c85af200e4cca169c2430102290492e8a488183079c0608a348487079c51a8025005628c42998243147a0e6c28b894f124e1022121c24314420204520869505a6548451442d3848628840f3808114820d047cd82d3108a2922169c0811482090c5108695005200842b6947314aa581c5288a1f1449090e15b81e7146a28c429980811482090c51e86950992009401380ad01ce51bc450838b19163674335424383ce28d4518853309920094013839b015a51ba0f3c243145214e4510853f144a0b4c0408a41076e3ebc51681e7147a00a4012932d119a321c29e8a310a9a3244147453f848614e4510808114820edc7d78a2d0052009401386a3185e545c51885412ba9090e0408a41076e310c1218a248a7b150405686788487079c29c8a21059a090c8274539810229041db81e7147a00a401280270ab614f451282b50a7114f635195268a73067c53543f19afe320415543b783ce28f401088451076212452a8a4914a228a41d0c6ff004e38e218ed4411479079e0408a410d2a079c4ab8a5083cf0e8451c81e7056202045208695186223dc61e8c8b063a1f8c1db884914510ede68094d314fe166c7ec8a3087430204520869501ea29545d1807707e216fa18ec1e7056200a401280270a6215342ad8a312baa2882165cba31471079e0408a410aa6343a040c081146a)) (q (ReplayFast.packedGroup 6 0x8441d8e21275646342a980f915362b7457f839b0c4e43821a2c1ed01121fbc1b18aef02922c4420880211c4215a42a980f9068a2b72208cb110d722b7416a81ed01120d8c5778149161e008407c874725ce203c46a89cd08222c4a1a2caff0e8e265a16ac1ed10c20d120f6c1ed16222eb456481ed16221a8c16a82dd0ada1fa216ac2d5162a05245878b1906c62d644df88ed06062bbc67f8a9a85ab0d8c01080f916322bbc0a4833f15360b542a9856915fe0a2490a8ac885ab07b4588833f108a1a8c01080f91632461c4288ac883db0d8c01080f916322bbc0a48b0f13f60dcc58a833f153602b40f68aff0aa6461c5268ac883db008407c8b1902922c3c1b98b15108a0cfc337850d0c1a2b744ca81ed0dda0b52306c36315de13241a2802101f22c640a48b0f06e62c5419f8a9b0a6e02b431a85a713f60fcc1cd8d4f051243841e7870b1592394c164898486c70524587836315363b84a548de516221ad458a802110762b0407c436381aa0524587802101f20d8c422883b10922c5458c8ac90dfe4b9c18182d51c722eec05f934d14c90d8e01080f90abe052458789fb1d221f9c3f18add05b21ad43518ac9051e2c4457f8dff079628b21a2c149161e0d1457783631d223b8456e8a9b0c1a2c5440086a3162200842af828f01f21f9c57f874705b2535c97394f490030d1457783631bf518361a28aef1bfa0d8e422836310762c621b1cb1502920d145778b0f13f61bfc1b18b1129521a8c54d860d138a21a40108c3701f22b2416492e7149a035c71c4363962a0524587837306c50d161a28a9b0ada200441d840090030d1454d833f162a008407c856d05ba05245878b1906e644ac5884619a512203a1a2c9fb015a0d142a0853715ba2bfc35c8021132a255c07c8ac9149a2c621a2c0ad02922c3c1a28add1f4a250c5c188011632022468488d516250d1635c8a591632186452c8b191592297c49e894716be229c4798c1315fe0b2405691931dfa0d147cf4c138d72255a52fca5916321ae4686895715fd296605688011a1a2bfc74382b105b2570c1818ac89003251c72988f3137e18346428ac906063e7a306c149161e183458a43e1870e0f820a4c14910022124564480186c6185e1a089fb138e2c6430b8ab314b22c549738801226a173440781ad0e7a49e252cca590682271c58c89fb0e7a1d1c58886950d1206b497385cc94b3185c55989c716320d049738c5493271e5c44048398abe206e16f8d0e9003271c30b8ab316322c441a089fb25ce06dc2e646179bce185c4e38b1913f63c4452646179c4e271c58c8a9b057a0d0497389fb148a2bfc2a6855baa222962230c04308c1052630b8ac9004203e4192855b10362c4441c808910021d1ca0c880f263a052241cc55b004203e430b8ac9163220e458a86a710a32a6c4fd8a45149a2bfc6178f109073008407c861715922c6440d8b110ab62a6c19287471071206e2ad8a9b004203e430b8ac917d6206c57f855f15de271c90a8b189037154c5f5455b8c2e206c2ad8b109037554c55986171592008407c832513f606dc40085cd163120065648ab326f202222adcbeb0ab63e6a30bc0210fa23bcc68286171e921f4460986179002185c5884801962e291c56e8b171de62acc54d880113c62bfa400cb1715ba2bbc54d85411de62acc01b82cd1e2219bc07c85531e6606dc0ca8851017614a429585d100aa4b1c5898a5f132601dc1f0c3e128ed185e58b8ef31c6a2fac15882db0a622a6c34a8ab3151630dc61c8add1e224c743d38037035a21422e4c38900ed058630b881b1056200c400833508f62ed42e4822501ea51a40b08118903720ac40188011dc60cd48dc86dd103526be1e589ae971b030c6cc894d1bfe2b0c5c68ac888ef11dc8338342982b0d5437194772896033c252852a925f24bc21c4c0f925a1e3a602c35d27752fd63778aca97d33d8c1d681c300fe01ec6eb492f925e20725f3d2d501690d5e115835697b3016c8d6822716f12f0e02f805d20a12f063548fd6973f02cc0a04b9d8c7a1d1c9ad880d139a272c4bb898b0cea122478c4079865201e2096c12d10ad2e6615c8b34972f05643f9407980f22cd25c4c6fd0df61e3a5bbc2b9056a2af24a0c94111ed2dae42788ae95c32dfc35e482590920b6c0c380110499105620a80f887f306dc0e48e7707f22ddc4fb8aff15b62a642cf85db0a8202b401b885109e602f447c893c882b07245b59120832f2c4407c8af3160620947008a9f2a420b6c59793cb1406065c2998ae11ea646245c44197856a072458880f915e62c0c4128e01153e061c16d856d2796280c73b808b082a24f44a38c79122223cc8ba8ed10b0202eca7d8105013e011414e83f3032e0dea20ac1c92a420b6c4128b2f15e603e49e58b111406212473b914509e2027c1c5905d082a0114921958117132a1c1ca8b1c96ef1754a0a8add164e2a6a5b8cb5f16fd233e0db80370582394c467897703aa075c750821301452db65818b0716d71d1c2894b67856608f46cc89d496c320bc3c74b4f955e2a5c5768b2715b12d364f98a45152d265e4fd8997161d2196409878e833b1d1c0db82bb10ca483c0ce91ec967f31ec2df453f8a7e2c72598cb2f16163e0c58c8ae90e522bea593c3cb036e030c1608f0d182d2a368ed8b1b151a02142ea89fb1499) (ReplayFast.packedGroup 6 0x1c4592949d00423e0c56a8b45157e284c3c6826b038a07ac8268301033a022404292ab276647dc94089cd139e06bc31c80c71b3232fc712882f0e7a21346af419da9b216bc413945500ee0e0c277407187aa09f40388695033a138c713880089c701c40ce8557107209f458583d515d22a9c29d8071033a155c6608b3d0d2a00845a2870d1f0650940618d991132273458c912d09c62cda0cecba3033a155c1ea8ae904fa2c2c57d853300e21a5456a8021168a021495589cd1b32253480783c11b5e1a320cec55700423e0a038c55700422cbc7c180710c2e2cda038c0210aae2d1413e83d500e202dc598407186aa09f40ce807111a506761ea8b2f19822cf42ab80211f062b5413e8b0b168a3eec0ce8e27157d185e1ea827d22ca00849fa8b448aaf155c5978021168a09f435e808507aa55bc55f87a70d4e185c57d907f0829185e2ab80210f4e1a9c40b83d515d22cbcab78abf04fa459435e8b45010a2c2ca428617129d1e9eab78abf0aae2cbc13e83d52a422a022abc27d16160f5457486952ade2afc61b952115f61e9c15a8aa7298a155a35ecba319f230da2abc1ad0186575a13ec27d0d4e306a13ec55707aa03dc13e83d50aa61a5461c90eb1726065468782b10042410c5a2427d87aa03dc55385530042155c57d8b45165e02dc04484cb04fa072462b8f8319862b54a8b8c27177627344498c8b05fe36646cb95db017a1af213ec3d501ee2a9c5748abf006e2cbc2ab8afb0a820b34056896d017609f24b6c3d50aae2bec2a980f7004202dc04484cb165e14ac02a8c1514e5185e5c593448aaf0f542a68557186e03dc42486050d2a509c7c045578042155c34a86af03d5155e61785570c12465a2abcbbd017630d4158854d00423e0c0858021168a205c50d880e87ab1ab41ea8557250e00841ea855712e625b456a86ad1b420ac43248b4514262bec68281c92a4a3e0c515861713f6132c2d0859d132e241c47491432bf21e8c45f81a3031a4992515ccbd016d27ee35683d512da00846828b4515f6549455380ad0aae25cc56a86170996265c49e88e909ee3d6cafc4997968a3e0c5fb8cc3101e2cbc39e8c9692db0f54356855717a1259e7838b2e87ab259c3568d052a4a0f540108b451f062e8c006496792da00844b3958f2036162c0f549678d5a0f544b3497398ae34124b3cb0b154e030c0108b4515aa15a4a1a8817174240c4042928091b325fc4ce8ca31d421c4c430c83d1455214601185ff2b4520065f487a68fd72d0459a8b3b165a18f439f89728fc30e6c6058fb08f57399c3fb462791b220722bbc6f1131a26fc78c85770fe5183605380af16c114f642992da89cf26fc4ee44bba89604621b1c4af10ed0d4e05982d722790b5639e8ca283e725bc03b41eda56e50ca0e1c3dd097610a2050c021011303e40448b1906c6028417e81ed15660524587819f01122c640e18b150dfe0ad45be41c381424ae4424834105fa0b540448b1901f207b45598149161e1e340e181f306b60d4c6f5869b162212d60cf82b50532397c645870b11d50d4e0f69189008a2b744248ab302922c3c3b287ab0a7a30dc3f58a9b15de154c899918a83e71c54261884903da2acc0a48b0f033e4df41b887cb0eca1acc0bf836d05b61f843b78f3283874ae438a833306620d4c3b284808143022458c80f903da2acc0a48b0f01420d8c27386ed03860c7c0f98b110d3649742c5952127c5070e07c808916320d8c050884505aa139c67a818523c61c5c0f681c306d6097c3d984b5213a2c42273c0f901122c641b180a105aa07b40a4942d0c1a2784273460d81f2022458c83630142211416a87650ec20ccc0bf8b1106d6097c25a44e7829207b416a80a101f2022458c8363285a2114240825f096a2c4434d8c6e896b07b455982b502922c3c0cf8635036e07444668c8709ce2fc4577838b0abe4b4a240d37d097a130c53c802286e31a6c3b087c2814307b45598089163205245878b1528822b2442480f906e62c44240831f065618348c68a9b01122c640f68ab302922c3c0cf80f9162a1bfc15a8b7d06120c2c16a89fb15ba4f8c01b855f051e01dc57f931d06e214ec5358fd5035e027c0508a750a0e20f44e583ff0e7a12d2306c849030e48c2240c089163207b45598149161e067c07c8b150dfe0ad45be830906e62c444fd84810aa63c1c56e8c27190e30f47d890d5025a1fca240c089163207b45598149161e067c07c8b150dfe0ad45be830906165104564884906e62c444fd8aff09022a6ca90818705b61a841b480450666259a240c19f1dfa23dc64386550c72104216ac08902924c945898b1903da2acc58792571706270416a8b5715910b560a48b0f01122c640f68ab305aa2c5492b897b11e625c45e480f909023d84588448183da2acc0a48b0f033e497434d8aef2a4234d454d42d582922c3c0448b1901f207b455989fb0e8238249b089711706321c4c489c1133a2ecc39789dd1cf2517c83a845706160984240878f11ae24b40ff8007086d022607c81ed15660524587808923b620ec16290c111aa2bbc589819f1c1225ec47982d5159243ec1898bb504562094afb8a9a88230b3431d8a7486c72b240a48b0f03da2acc4fd92e708e50d163a6881c85ab07b45598149161e01cc58941ed868a1a8c16a8ac903da0d8c5778149161e))) (q (q (ReplayFast.packedGroup 6 0x38843f386ad0d72015c16d803501e2476c01080f90cc60a4441d87e7056202240cf807113d63eb456681b71cc202144bf8acf1916352c482407190761f9c158866323b623548f5832900e21bb486542918042198c07c8aab156a2adc19286350e8e203c4e682c52812224a02bc057001909f641988da810b1bbc70490c712e2134426b84d91792262465190290ea6218202bc5691c421ae402b93ed23b6532c2b486630042388435686b910761f9c1588057063201c407c808516662aec1ae8f60810b476ca6585690cc6008471086ad0d7220ec3f382b100ae0c64038832901f202141828ab8810b476ca6585690cc6008471086ad0d7220ec3f382b100ae0c6403883291cb6022407c808513ce2ad454886ef04fa2054928928b139a272c26b84d9037a06ec6cc898b107a42dc3a9881c84fb15a471086ad0d722ad437791db2996198c010883b0fce0ac403883291cb6022407c85d5156207944b886f926762f141c5819904fa50244498de9131a25fc3978bb30eaa145213ec5c323bd07964c48d610afe1cba042d1db299615a43318e210d5a1ae441d87e705620c646028071963a2adc5958b29033e3824863897b281a23cc5c2904480af20ec2b487e712023882006c00d0b16003404281e5132a2b5402b8afb004228ac04484cb00e22c945a28f830566259c31a8f3f1985079602b8afb004202140068a2b0112132c0388b25157e0ad40f28b2f102e18d461441e5801a00845a28faf1e0e21247c1408580ae2e8c0068291132a00845858071164a2afc1868aa7010a0b34061827c810b015c006802115f60c3455380ad157e01c45928b0b280614dc5a28085059a07941e086a125210c361488849001a15bc7a1829180422d140428ad5061a27346cc837105222b540108b4500ae500c59e8afb00e22c945098a41157d0dc60108b45001a1cf440b86a10d1206b46bc430d95aa00846468b448523003402b8021168a563c5d0411f939625444e68e530b4213cc08f8582801b0a44006853100e2015c57d93030aa614445538b0b0186015c0108b4522ea252c600944c852315b4006c00d05220c3469d8abe861b0a440108b4500e2015c57d9303164a284c15a819f061a2e8c04483d515aa3e0c24e8371167a09ac520819d209a02142ed85d905fe0c04613881d190e40f43cb4371908a1a6c84e81ad06e112765928b3720be358c29c437180e22c940cf82b500422d1463188f711f6321c6f48c4b1f0e417c0e886ed04be0dc21eac00d074721247a1430d80ae2bec2658510857b0f540b9429180e2015c57d9303164a2cbc148830d157d0a46574805715f60a442998b0b001a0cfc07b4291801a0a4455f805715f6008405b8089099601c45928b2f0c6a2d149818ae914260e8c6f4950f1ac225fc2ce8971067e57cc59e81a1033232941e2860c8523015c57d8071260607249a9419d8e9e06cc69b400d80ae2e8c0388ae900ae2bec55380ad033a2b5415e80211f0615045a293030112003426584f51802309a0cec29103390e8e010805715f601c45928b2f016e18d45bd808885230b64961419d95d201c4592805715f62ffc55f405780ae06742b1829080af0674574849d0a9a2f4435a807115d2127402b819d07461e2c23b84e3157d11de2a688470c0a11dc3f144e387462cbc0db8057154e0b04574849d00e22c9431a8021168a2b5463188fb04ba2e2c1e08d3e893b01c459283a3165e18d402b8aa7161612747018abe893b18440ce43a3a4ba067213ecb2f102e28ba0e2c103051d067602b819d0a9a09f41d18342833b09f459e8057154e01c45928021168a2c2c0ce8abf038a0d045458ae9293a0ad401b853b01863f54535809f015206cc999808909a222645298a05065a05d41eac7dd116d07160ce855f00422d14585827d00ae2a9c03881c51f06030c1ea86a115d214ec44c8a3316310f5602b855f1c990676585827d00ae2a9c03880210d4630dc7c18efd1b322734955819d1a3909f60108b4500e209f4911856309c60f5213ec02104fa015c1f9849c8a4b00ec027893a89c7008413e808900e22c945978635102e2d142718ad50a4a158c7c18cc323ee27345858d9912ee576c6068ca28a4b09f402b80210939138e010827d00ae0b645eb849d851e3eea1eacb25165e205c55f82518c6a09446c3427d8042205c5a2807104fa488c1ea94d907164d4a1ead33300ae00845a289950d723fc456a8f832012307ca1285d11b3227348f6427d80e22c945978021102e015c1f9828f29b245941c58e3b0abe28cc9c6405780e22c9402b94a9165e18d40108de50d6a205cac78ae9168a03dc585849d29ae53644b4897e83d74a342814057957e159c0388b2500422d1402b8b2f036e07ac7a48847167a094473041eb80ae09f456a8abf165e06dc0108b4500e22c940f58d790d664fac5744057a0fe2afc15a827d0d362cf40388b25293a00845a2856701aa2b547c181c504d6413403b830107aa233447b89091396015c1a781ad028a1d0c5858dcf14690f5634d8b3d00e22c940108b451426321c64589511ede0a743e6809f0a0a141c2cd838b01063e1c34186ed109a1d0c0e9801b0112021404b858284fb2afc2b38071164a0084975895d1f060ac413e8b0b07aa149459743d592822dfa13ec95d0ace1f8c97582b104fa211459e427d8a1a) (ReplayFast.packedGroup 6 0x33e02584db0aa60224067859f01e1033e3f7802109b636dc07c89ad137e392461e85bd01e6154c0ac841f295a12748764089908a4492025c7ef09b6008407c8ba90142167c0cb8553286a0224ab78db70096086406789b917ee0b6c6d485d1292e52b492a83c10bf1086602580f3032e154ca1a81dd81ee0972025c7ef032e154ca1a802109b60224ab78db71d8a03cc35780f71752028407c90eb21b20774025873d0d0a065410c8075081108662cf84db019e26e45fb89bf11da545c6f1880e819f2774a17408981e6065c2a9943501ee0224166881a811303cc0cb8553286a03dc5d480a10b3e008407c825d0b7a02242ed85d9019e26fc4e691470fe636a410e830b0656204c10c8a0b17122cca10cd09513ba220a067c0f3032e154c01080f90fde136c5d480a1286a03dc12e85bd01121744294839b04322124a1380ce8737167c2658e5308ce2a8c5728abb119e2caa044c59f099652c49a789cd1396394c61e846713ba0224550425d8aa650d4010835500ee0f8412e4197975202842cf84cb01e6008407c83a30522065ca1a85310ada0fe42ea8c8f1296253461e8951139a451c1cd87f287f3065c35388450fca0ac4a1a856d09b603cc5d480a107460a4401080f915b62ac45818a99036e0fe46268c5127f9065e0798ba901420e8c14881970a210e8e01080f92ade379c21d4197874614845d480f30522065a290cba90142167c07987ef004203e429887e30fd2212421d82dd0cf214cc32b43a3975202842cf80f3004203e43f786950d5e14440cb85310a664d8c1d186568a2302842cf80f30fde008407c8ab10cf2212452382b51606136c1fc8b6c832f0284079802101f217540cb80352241065e07980450142167c3f784db004203e40cb8747192617845d285110cae02ec6674197804203e426d87ef156e065c542451195322a5454f94c50bc10b3634a8c390599077634a93151e9e077402540f389b603c4010856901e63414ac780f912e6148421dc43b1532536c549443b8b3e02b47818e01158d03ce26d8ba301e6162c21d89950a220e5601080a10b3e136c07c8a87072a26fc3f986ff1602380454e43958b3e132c72988ed129a119c31183950baa2a64558819f2bed144621d88490ad23d0a21dc4db0ad203cc2c58ba30142167c21d8511135a26fc4dc88ed129a2fdc6e8802101f2028426d87c7060614dc7cf8a988a6f00847e680f88a232c1c01a8aa315a234346538d008877008407c84db01e6162c5d180a10b3e14442468f1b08762b42288c02101f2136c079858b17460284246803489c72c045589441158d12362cf84cb135a26fc72984670fde19e42df85d5072910ee6808303137e394c476843b1a1a368c580819f156110ee54890cf153903ce94b87ef09b62e8c050859f004203e40798995091a347c6808303137e23b421d449d864a0acc613443babca3e7c21d448d8d724032079c4db174602842cf84cb091a05640798e5b247d03ce2b480210d420f7c5458da121d6248416f922b01e647c2246c48d0d420f7c5458da1192e1a3416f877518ee4342246c7ef09b600845d180a1099603e42468a71093a2c7429f8a8f033e21244df8ecb11da57dc21d449d804203e43f784db174602842cf83730b7e21247658520891b2cac01a8aa316422aec0cf8635189257da233c019002a13da22cc81d019642ba219c82d1cd249b4428441d9062326a200c44700ed0f5604b8dc0873708742c181210dda160422c842d10222034123814d0e7a1b2c24686e311050e5ea79909c86e303440b5430d861a0d7687e9146861b18d4181830915560ad4182c19f1bd223aa16dd4b1230e51f2078cba3014102265718b29119e2ae2038d29f1559015e0788341001a015c038802101f220ec8ed88d523d616e44e382c506521bb4044951705b62c845998e0515ca2bdc1cd8637015a15045bd42db864a203c4e68e5311da2fb416d8b1f15c62a8457a839b015a15045ed42db864a27346cc95db13a621a44769143139e38947248bf713960b6c5788a97189e2eec85b843308620c0444f42db9ed6132c7c98de90c6e191454e8adf017a02145b0424d8aa62a62078c00d00ae47ac038883b23b603c415895170fce0c4c5e7861d176a0dbc140824c81e3008441d85b901120b1407884cb1b3639dc4ba82da81e3271c16288d501e2008407c883b0b7202248f586ed00e2476c182830d15ca2b8c5618a95218e2f3c556859b05b2380467287e6861b01c441d830c860b008441d85b90112271c03880f915960c145808ce728da0b6a186cd511e16396c5678aa11886462c55c40f195e203c4562430595962a745e7859b1c010b6e8ed88d50652271c038883b12ae154c35f87e705be1ff418f92ef0aa6008407c92550a56174405d8a1b10290b36ab782918d2a3e3a078c31915ea18dc8ed8af71076431c6f48aaf12fe0b6462187e70aa61072042c59d072e12bc218846680e3008441d91db0ada03dc01a84010fce0b6c4e3807128f602240428aab158e134486388d5159d02168ed8035004203e44e38071107615b43f382db01ee100404488d523d60b14194851b0dda3bc4a848bcb0736175482a8ab880e320ec2b687e705b6476c07b8401006a4e4401080f9107623548f585b9163e1bb48468eb080af008407c800d1076476c1f994cb0ad2)) (q (ReplayFast.packedGroup 6 0x29dc15343f994ee06fa1f8c6b1250d0fa6320883287c3012c00643a38fea26e45fb880d1a9201e21cdc76b24f10e5e3b087c4872b1aac5279004801f20a4007437588ee1e2a1a4c7ef00ad0cfe0258056861b22ac1ea42f795f2132c4d341478b4e1e5a072c79101ca0d2c0a3835085bb15540c383f085b701b447342cd8d520ecc2ae84c5049a10ac0d280408513166c8d9424d8aba1aea10ec4310b3a160210cc2d7134107761438010831325fc4e58fe082932e2c4bb89cf0aee52c206bc02101f2035c56680330abe077455582b502921e346608acb096a0c24300414981ae077455582b5159a06dc01080f90066157c3f78d1f1f5a34dc18f8a150292062472c807717fa0eb42e2928d0cda081c20c84bb0dc9077606b80330abe008407c87ef1fee347c10e8189142a05220c4cacf1f5a2b4456689eb031217540ee8ac683131bc4a588f511b9606244e541dd8c7a17442ed85d90aee149c4bb8893078219fc26b84d90cf5035e019855f004203e43f781dd01ae2c74501853f1fee2934595809f0dfe419471c82f1017617445de93ca81af035c2c580330abe21143f3802101f2022410c824d0b361db2126cd01187a127210cc0330432035c2af8089049a028414481dd004203e43f78325059a166c2df8a890cf10b3601080f90abe02dc00a8a8c849b157c42287e328863af467a40d78512008407c81dd0066157c16682b301ae16bc12642d197c63b42166c02101f2157c159832501ae309c2cd8de08513008407c81dd060600cc2af87ef1fee0a24ac7960d2a2e0c945dd880f0e8e282c522855b20310a26019855f1fee08640ee828f004203e42af824d0b5e28cc05b803506e627fa126c0f9064a1fbc16887d1014229b4268928101b62d9a10cc1dd0066157c0ac8b5713722fdc10c8ff7004243c407c42198432008407c81dd02b22d5c4dc8bf7137e25dc7248033049a162c76f83732ab509361268db315723f849b2424d963e3f849b3421983ba05645ab89bf163a4334019855f04320cfc04442199652008407c85bd0499077601981dd043a0862126c3bf165508763578e590e190866010803303ba389c660830301f20874551929d0431087601080f9060600cc66081dd1c4e08742de83be843b52b45508219977636a20eec033142a008407c803319820c0c2af87ef029245e42cd8d0121ea30f42ea849d0cf1035e1818325016e005c505910b13cd02de86e8a4c8067008407c804b158a27cc05b8af30066035c0ee94df03c30c942e641dd804203e435781dd080a1d1c02589f30fde0c945b3880f1cee327caf541dd8d5e008407c804b067e306c5a68aec81af00cc01080f900962bcc05b8aef158a0c0c4f987ef15e255fc31a80d7067e2a5c4f783250aea386206bc04b00422bc405b8aef0066168c2d280f915e62b1418189f3155e4ad41638b95136e1e3c06b8eef1399035ea70909f102500ce010804b15e602dc56287ef00661924abf802101f234044e28869137e366402589f32b3e27547238f03064a0acc19f80d727fd00ce01080f91a0226e45fb804b15e62bc40198ad90ad250d44338af68067012c5788033004203e468089b917ee26fc4a68af3016e2bbc1f981e1286a2bdc91086f115da077457a41e18042087407c4033804203e468089bf129a012c05b8aef15e600cc578821915b2078457b9435043b14c42a98d1715d9078601081e101f1086601080f9009615a4a1a8af703c31d1c192841e806726fc724802101f2012c57989f30fde19241b98db32afe2abc422833f152e00cc8c88ad880670c0c4df88ed25420b247248db30c6a271443486532152350c1c781a1033220bc47080330f1d065e419893081ef44e401140f385ee0fa2078c9fd22d9033e04a82a880e3008c25e85ed259d018e14e88e911e23584608864b09ed012e0318849148e018c424804b01e6008407c84db0fde01c406782d918861f9c05b92230a62154c0508a8705a217848b840cf80e2018c02580f309b62e8c1ca8c390d7e259403b407180c6012c079828918a62ea4050859f099603cc02584db00c60a2406789bf1372394c4768d99245a01c454e93551a1501c65fb84cb004203e43c686370c6a01c487b9411033e22745e995f70baa0932067c04b00c603cc1448ba90142167c265878d1092008407c8b972412451c376821d01e2033c5cb86c7023a03dc4498d6111221f3c4e68971127a2e2c47f90f700e2504465888591b0d03de26d89ff26aa0dd4231950681e32ea40509209228e087437684db0096167c5cb86c70996018c07982890f1a21240679411023a18d432089ff15be2a749aa8ab506ea028c231845f0691033e34d839680c703cc26d802101f2018c067884501e244942a9843b014202dc34d8f4b0ec23dfc16f85e903c24cfc6ba8d8525c503c606788450f1a012c3f784db004203e42b68cef2ace02dc29f8b3f014218d4265830c819f012c07987ef09b6008407c8db7019e15b407b8ba30142019424689b905ba2fdc8958a6d2351033e3f7802109b636dc5d180f30fde136c01080f9014201942cf843b137e30f42a98e53093a52aa031c0cf009603cc3f784db004203e407880f71b6e16f403140f1819e15b4025815901e61fbc26d802101f221146779567016e396c4d98b3f1aa20282067c4db004203e4067843b01e1) (ReplayFast.packedGroup 6 0x3ec00580570096020c5578ba301de2bdc37f88d5256a0ad4a208b7d158a0bf4246817f003e0dac145918d00be300c263862e81f7020c02b804b017e2bcc06c87770eea002c5788aaf174603bc57b86ff043e4ad415a944116fa2b1417e848d207503660418057009602fc5798af101b2082451194610d12020c5d180ef043e082402b804b155e2bdc37f92b5056a51045be8ac505fa01dc1f182f316ca002a06cc0570096020c5788aaf174602fc57980ef15ee1bfc4f988d50dca1bacb01846f1be64a145b9873b0d421a44106822b15b206b415a9441033e2b145be882506162a5c01b80d903aa45dc32a8411119903be3b088450d3637ac34380ef0d1102fe02b866f01ae015c02588d5004203e40418d45108a2bc41b98aaf29be27cc1a0858b148e4ad456c82b5096a2a5c1858309006e03643878a6b119602fc5e4885911e903be51192850dd5036e10491851be63532068c8930b0a06341c0883281130acc646928125f231cc4e689cb01b6064447689510b06160404d814b070220cc45683d50afe0432043ca2326260bea041c077011203ec17c80830dd20e1404391b91fdd021e04482f901061ba41c2855f02be141a041c08905de0be407780830e7a03ec3768087237211ec5ae80610456034409893331092055c08c4131801a166c010933301f2372c4eb841e81a303ec04482f9010e46e45ae80ef01061cf404f80b509fe41fc01094d9026d021e04480870a1214040988dee810f1bb41d6808716ba33d42af8505013e02d483f800d01de020c39e802101f2111c0688827229a515401185d10eee0bc2043c08905f203ec2af80868113020c07d807701121b7436d82fb04624774508815b07520eb403094690e7606ac09d8bb10ece1e843d2879f0a0a071c3f284131dcd056e2848501027637ba044c077011207dc0ad83a9044601820fbc0770112057e04f80b501de020c39e8021058a07dc83f813781f2111c068c0a1004203e42ea80d1141a23a2068c0d10566034453f805681a341fc02b80d7295213045558b911595022607d808300ee03bc39e805d05ea027c09d813d016604dc17d88d3100a034410486e1001a057c1d283ad070613f401080f9062a008c0b585d1011251dc263863310922034a8b89cd11da36640ae81ad0d1a1a8ca0384e314fe2e34549415d98c60aac9028ac68113057461b8088862b129c24d862a85eb157c02d92de81df03bc03b854d1496016c1c1945b068503be03b80ef00c20ea494691de81df0bd42a680ef0a02088ea66807681df03ec2a682f5049201dc77f8223070e03ba124c20705f601dc77f8b69070e092217ac54d010603ec36e86db1e4e01dc17d808719ea0bd42e483d7051d0bd61d2828e810f016c8dc87828107021c103820900ee020c2a6817705da018452583830742149a176c47b11a105de3718b470882292c0304083810e01dc10380830dc62d1c220806102bf157c525408380ee020c1c194d5010e081c9464083810e0824041800b0dbe0bd417c82ed00ee081c7a68389074a0ea403082c507fe4a340af8177173d057e2af80888107020c03b8087040e057c1c1928d0a11057e04180870dbe0bd403b82071e9a0e241d280570fde0ffc2af884525c24492041c2c5010e1b7c37682f500ee03ec0af800d062a020c79485c910460f8c07c835514da0bc218acee5027a02cc09b83150675111e58d8ac686770e2427e8088862b128c24b860085eb021c03b80fb040e4b142af928d186e212483f85010a0a02d40418b470f6646820b4c4d1299214620afc209040e209c953802305f243e2043c0872b0a01da043c08702d203ec03b86eb070a14042b38e92810f05a404f80a101f6166c8dc84ff062a0184372823116ba33d47e482fb001a057c7f880210dd6021c83f8cc90c0a03e20b4c2f502d20c5623d846d0dcd05a607d82f5237205a217ac5050a12158c5278eb882d3018403b92950452020c0adc55f0a0d03ee17a853700ee0bcc07d854d19ba17fc3758385070e477c077ca4b0a0e42fc29580b50c1203bc3f340fb858a01dc1798537063e003418a86eb0dd21cf42ff86ed01f601f40ad8169067a03e42af841f0b3614041d283a9098e180218ac00d00ee14dc18a8385088e0cec07c855f0a02292c283859b013e0284302c42d01ae3c0c92e938915962b4456386ff09a217543b1433b867a0cec005453780ee123422382f30dd614dc24d855f109249da300c55f0c5517fea119136862b0c5424695bf08924a9c2cc853722090c5641380f5226e0c545f092a683131bdc0c441c5a4ba07122fcd1af1aee272a2dfd05324ad0fee1fd851e85a30b448b6443581f22d0a218c43508622d822decbbf03e516e63a295988aff0c0414d456f8d3e36f22b4d1cd0bfd156e41591cd19324f121e8c6770cfa18fc1e84243906a090c6a985fe848720d48e7824282af055c1b54557895a1d243c9453b8f86184c3e2453986064fbc2e6453784b605a4253802283530a1c0d440e38412081c07180230a434a0c03b45118da61b5432184570916303c21b413f90862edc6748367030a04fa246c3311cb902860508b17091a1f5225dc7090f2d05160a28174893b20dc6d889b126461df4011448d81420ae458b44778caa119e14987f488c70a1c9e1443b818e21e2191c3231039102689d8818880b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2fe42238016506a10fc00b285107fe0058d2e83ef002c84441e580164ee20eac00b2759074e00593f2838f002c55e41c58016283a0d5c00b15a506260058b3482f3002c171417780160b820afc00b05c905760058b3a82b7002c5a0415780162b9a0a4c00b161104de00585708263002c57c410380162a9207dc00b0d8503e60058b2c81eb002c59140f380161b12077c00b0d81038e079868681b7225449b858081b3002c5848ae707da2c8a06bc17700ed02fe00589770faa2dba049c00b16822cd459190892915023637280e30dc5020e41b94fe80cb3e8c75540578fbe2662025c765045100d60058b092132359a010c5690ab5007e07a80a0801b242c4e68125069e31a4a7082bc8017007c02b80d700962124005897505b23d02005c0650016020c2af800d296a4192006c01f00ae003400580a1011a2c0c55b84d10042396c0ac8e311639008601080f9003e003404693cb00ae035c0418c3700ca212400586a717ca0ca401a408d8142007c02b80d7010630dc2af802101f20034005808d09a22c1455893fb04a23d8458086a702922c1a046c01f00ae035c041802101f20034005808d1cb6224c44889cd1716024c4de8f5f1ec24d92049c7ef14da52c2046c0a1003e015c06b8083186e0194424802101f2003400586a717ca0ca453e84151852175431e8b048107019402b804b003e00340058ba31cee2bcc5a7858b2839019602b804b003e035c010800d001641fc5d189751cee4dc4b008af318522aba01aca7d0a2619ca019c62703fd00360058033006a01948ed8433001a03e40ac808d0a9a020c0498acb156a0aec1164093810600cc03291db086603e401a801f0a7e00d40058065086603e400f80932972020c046803323b600340ac8e5b0ea206dc56794ad0dee0aec47b89cb055a3ddc9d1409381060234005803300ca476c0068159086603e400f8e5b017e024c0c48ace812702fc03291db001a02342a6800b0066056421980f9006a0c94049841f13ce166c05b40bf80ca476c0418033003e10cc07c80350a7d020e0468065108e020a046c00b006601948ed800d0096007c21980351cb658044f98af515e62abc5788d87149225fa041c0651b5a00cc00f8ecb06e901960418065006a007c00580331cb6008402b80f92b720564127408380ca00d4019801f0016008402b80f92b72012ca434065869200d4019801f001a012c0328af715e62abc1978af080cb00cc0058731001a0ca401a801f1cb6008461b944301f202840418a71011a2ca458e8e0900ca16fa046ce5b06e6361c0a48b1e810700cc005938d001a007c72d8b33165606245904035806a007c7a3800d0a9a3fdc147899501ad00d600f833f12ea035c02b4033806600d4041897528320f82041c0331746028400f800b010500d60198ba30142007c00580350107008402b855301f2012ca1a8af515e64dc45578af72c0205246c34035803e506406b800c806701dc1d691a71c4e3d8c35686a70119007e01986ed006a007c527877e806b00cc005815900ad00ce00f80330982020c005801f24ba0ca401080f900ae157c01981c5006a1a8428d80d9001600cc0108057003e497407c808301420ca483f80bf0bf22d4206ccc530142036440691af211a3e9c5828ab1160e019470440d989b627344e58e4911da253461e8f850fe6166c06c933b14920e2c55c8ffd0a050366050908d16022d4c54e40bf8106008407c800b003e4974194805709b62e9c4f58acf159629244e540358106028401080f90016007c92e832900ae157c01987e9186e0b7c5d38b51006a27342fc8e49155628fc5674083803e49741628021001616bca6c8a1527a601dc39885e70706074c49040338d46007c61b80330206007c92e828e806700cc00f94a92a2e1a8c00580210abe497407c832901062e9c4e68d9901b24c6c38680432b6a414405f835681b3008407c800b003e49741948083174e272c61e8033001a2e5c2cd89cd1b32157ca5495170d46141428080d924f601dc1c18687062a13ba06cc07b0f0e02fe0d6815c8107002c2124033858a007e19f8057004200cc56280f9064a002c5d180a1003e020c34d943502b20c0c60d898312d5020e0198ac500162bd419483bf15ed00ce0198bd50066107407c8975155e002c57a8ba301422bdc02b88490aa62fac5788e090b7e18dc032c1e512e100ce019858b12ea00cc5d18e77155e002c57a8af7218e34145784033974639dc4ba8aaf00162bd41488af10c6e431c7188af702f2476c006400b81062e8c02b804b001600cc34a80db00ca25d45458c3920290196041805700962b140418ba30142007c00580330d2a042c005803301062e8c050801f1a1e0ac401080f9064a015c3378649009627cc576916d139a274c47688690a71007e01080f9064a015c02585310aa6007a019c0650106015c0258af3001600845d18033109202fc68280d904ba0e4a06cc849148d02fe02b804b286a1a9c60d91910ada39dc5a7406580ae012c041897501ad002e02b804b0106002c4ba80d7004203e402b804b0106002c4ba8ac5064a27cc5d188d50d4617340d6927f0e7a42744078af7139630f4032401f8ada2bb475388988017015c025808315e22e8c55780bf15e603bc57b800b10925104562400b80ae012c0418af1017e2bcc06c87750eee) (q (ReplayFast.packedGroup 6 0x132c0c481c50d56036c0a4836b00161b248e98cc5004627bc1eb81aa86d7036c0a484e302b21aac1a38435002e04c42cf836b23a63314011855f07af1aac425828702fe32b46df436b89c605643558347002e04c426581890dda03e41a7884b050e49ac65684272572478c0e8818521790d3e21a81ff2a59036e2718159068e10d400b81310312175406d834f01f218f42ea859f099607140948e0124a206ac081831f17bd0d3e21a85d50262167c2658e0102060b9c2c086cd24a20c7c5ef81fe85cf04c42cf86fb0dfa132c376895b1ca63e64449864506ea0b9a06dc0170262167c26581890d921b2c06d4347882e138a19cc53302ad0b9e09884f7071635f2160c51b038d050615b810281bb19141ba4075a2a6289a00bc1890dda15b400b8075234a056c0d581f703ca037420b843481bb1bf432481c50dda0c940f08a4d14ba08f40ca818b1b323e2407c834716fe048c0d188bf146101d62b686ed002e138c0ad85c303124afc21a815d03fe44b44e68d9900ea14041da87ae80eb15242b081491dfa040a00bc56d002e138c4da815a802f15b400b8bc3002e1bb42b680750ad24ae46be818901f218f4425815701ba040c0ee866d038e0b0c0ca814102920f2c7b68bcc828306540c38f67254a4a3404f94b3053a0c7c5b888e881bb035498640178dda15b403a8d7d0ad2055c0c485310a9215840a4810301ba4ed40ad86fb002e03e41e58c17134e252a089c63d079646d200bd3b502b6134426984d5003e104c284809f0186212c0ab82b7002e23a44788b5f114a2e040739193063e00dc0b68c3f038d005e76c829d032a005c7c481d1038d037608992b90f9a158408185490292212c79d80f91c060372089c561020615240a4884b25723cec07c8b2701bb06a40e340758ada15a40c486ed076a1c8c0ad86fd0df601d495c8561020615240a480c30a62055c0c480dd1f1203e431e83cb13c646d40e384d1003e074206ec561020615240a484fb09fa14c41da81c50cc20b9c1438285038e01841608037023606140a087971166037421a801f0672134459380f881bb046c33080c3068203742918143022605d452942e7909625f43e5862504b312341b540758ada0ed442585690dda15c403a843505ce197c1a78259004619843b887c285cf212c142827f251a01847d181850c590966425865f069e087c01183d706d6207c30a82e680eb01d407c884b0312202406e81d1038e3d844c388ff0cce09641618b7f0ae70c7c2b9425990960a143df928d1e56061431941d19096077435582870c9a010c213825903e9037640483b51096198406e82870c9a0e14213825b1d8503763308195101203e44258189038e06dc7b0898701ba07443e1842704b615ce1b58367030e057a0e8c25f0586074203ac3ad0d2601d429145718ada0ed495c43398d260ce22b6c6ed0ad915a637685690adb08b48d285068ad309342718bfb02b5159e18981608ac70e2ca83455f83ee07fc52142558d561f2c21387c304b6095417d811519e60e122adc1c701f206dc00582c31a6d154e9779290848306dca464033848200ca2a6c3ad0cc914fe34c95d286070bf4181880502b514de37a86f30f1d146e349851a8a5710b4224451b9ec203e2164c0ad05923e4c6cb8b8f0f1e194442e84f48a2f079414d451395a22fd456745078312057437780f489ff20a44a244e383121bc40ae40659bf2019216fca23233d0b362f78b86849b0b7c166824d0e4e2f02260c5ef070f1524293807717fa0e1c23d928c896b15741f843578b3e132c61e89511ab90876332866d0d62272204bc6450c8630044a88d5b1ade0874843809706ad117e2f7900a86bb132c1ae439b985a0e6a14bc79508be1e6a139c29704e5127e26593048417016c105449987764c5a23dc05b14cd11b62b98602889b15cc2e741198ae60462225c573089902862cb80a08893164405044478b2a0282222c4450141110e2db80a0888316ec050443f8b1a0282089c1130141045608a80a0822f045c050443d887e028221dc5eb014110ce2f380a0884b179405044218b6a028220ec5b3014110562d880a0882716bc050441188920282207c5f701410fb621e80a087c7112c05040258886028200ac01500490f862cf935c83630dcc25a4129864a2d9a003c00703610006000812887a70ae44f4419d865606721afc56507a5019e1af806687af26d4632412fa38204ba08fc4cb023d0efe064843a875313444d743a7909632221d2c05d09310e4e3788eb0870b1aac864421d89960872042c6f301090dd600a860c8337145c2104017802e066a018c6a50061006600c8a5086af006451043538aca0d4a0e1c69d03850d561598a7e8437005c10d434f906e4f3202cd1dd00b10d262b28a36840b1a5c10243438aba240a19fc6b12a9503f634b80fc867715849d34277866209da197c05f093d0ca66a481c4862b1e140d542f99506056a17bc2b901e90bd615c813085e7515c21a42f18706103a172c3a7214d0b8e2c980a085c3166405042df9c2a0ecc2b28a4b0e65002e0058fda85b3002c17b42c580162e62161c00b16ed05860058160857b002c3f540478016011a15dc00b19650ad60058ffe855b002c52b429180164202147c00b05850a2e0058b6e84cb002c132425d80164442128c00b16b5093e005934a845b) (ReplayFast.packedGroup 6 0x61c2c8815d03be01f437682c30562017402d836304be26d439b815b0ad205240f191ef0a6215842b582f502ae07bc07c86990eea125c151855b0baa45d41ab894a83df17842108433082216320f1c25f03de078c17580f90e8e1e544cd8bf72442156a2b4c1e5058626d40ad82b70206077c2aa856901f21d1c2ad851b05ea482492f89c08ad31a641f38fb286c70adc08182c303ca0d8c4218219863608621b1c2b103ca017415b8103030e077c2c5805b023616440ae81c50dda0b0c0e483410e6e056c1b186b1238a055c07c8747101e27344e589cf1b3225dc61e8e2520561e543c984af10ee06f433e82af07820f2c05d81490aaa17b429643638562079402e82b70206061c0ef858b0236071403f82c303920d042b48149092e46c407c81570e8e0f2c40789cd1396273c4bb8c3d1c4a19f481587950f2606f41b1449786b21dd40a482b70206125c2b0856b05ea03c42b644978eea05240f282b70206061c03e82c3056247bc01f8497139645b42b644978eea079415b8103030e0b0c61e87f30b36125c31545698aaa17b42c987750ad1164e0c380f90e8e203c9ac841e8b230b0c0f282b1050e1aac15c82b7074e040a2c6c11505c5162e18f93a8892f125c24c457fa3a6008a2b9c48d06c915c608a84468adb038c4ed81a9089115a634c8555290253422adc1a9082214de21984488a47017c9ed451ba0a202cc2584507861e0c4482844fd8aaa43aa082c1051eb218b227dc4110dc5129e18883648943210c5da863287130454050434f882646ca1a3c41d08910c1e09585ac85cf1754a4242cf80be016c22642c187ca0e2213ec61f0f8506a620a842100c1063e25e84a70f81036e42584bd0942258c78a4091909606a203ac4150842540406e401780ea024406d89b502b6138c425801f086a0c1c0c486ed045a005c20a84212572018414280dd0d261aac07c81c7036e15cc34740dd909625f43e5848d22c1005e048801f086a01d406d89b502b60c1c0c486fd09c6005c09881c50dda037413e81031f3e23bc5c5898f03ae0acc29180f90c7a340c2648149084a111c0c790b517f231d2159c6ab058109f64258187031609f418e8157030e212c13f89610986422c9f882bb0aaa03e4a7c8148831712f4219862e81bb024400f843501ba0cb4195831f00ea036c4da815b09c6212c0c481c50dda0bf41858b89102611fc0c5818723c609f601181d7822e10ec223418b9096062c01183d702fe072e0af83688317007c13f836702be474c12a40dd8dda01d406d8091136a056c271822d003e10d418381890dfa005c09881c503ae037417e830b101e34dc5c489cd1b3225dc7cc82a90176072c08195f7017a062c41741cb9096007c21a8189030e07740e3855b0a36148c08b843b039508b642582c3056e1aac143810312fa12345ef40dd909626d40ad86fb0dfa007c21a86ed03ae3e7c14d8103030e037483184c905760524105c4250c59037632180dc83af007c21a81c511de23a44c78bf716be205415382a90ba202ec0c78d610c7a03e43498523022e05fc0e5c33302d5063e3e684cf099a112421686d9047e063c13e407580ea036e11691db0a0d01d60f28091003e07fc0d58189086a005c09881c50dda192406d815b083a476c181815d00f244b437a86f31a6e27344768f991f2601d206dc1ab038a1bf437d81f7047a078452688ed1f32454c0578a268123005c0988189038a1bb4048815b01b606ac0eb815d059e10d40ff912d13a621a426589cb1b8627346cc88ed0de61bd40f28d792bb637a47b58f9306ea14dc3cb829d105e22cc10d81cb018a02f48ff41d78122476c0ad40db8122056c37683131431028e8f180228123005c09884cb03121bb40ac84e3068e10d406d81c705660244051817f0a4613ea051c189002e04c4265815909c61bf42cf8347086a036c0e3834f038a2e24454809105661bb427e85230286075c60089511b86028c081820b029217542c18581021a1b348a7420b8a461fbca9e820a814704c40e285690146055a0ebc34f05660d040c486fb038a1bf43cb88b309c6005c09884cb02b20d1c21a80db038e2e2404886ed060e13f4291814302ea1fbc45088cd1296272c0eb815705ce0524a9e820b0bf6040a105c33300f6212c9678555098618b4105844c85cf132c2ea8533102a44bc195881283af0acc2718189002e04c426581590dfa167c1a3843501b6071c1a781c501221bb427e8523028628c4438884b07e6131416187cb04be15a40818013199a075c2e881b314c20b9c2c04569898a03542afc04101fa01da27ec189099610d40e384fb81f206dc4d3897f1a8d0246349851b012203e21a7c347086a0acc18380db002e04c41a7818901f218f40e384cb18510dae2628df6869f046c27182b31096056437686930a4605fc1a792f100c10d3e27181590dda4e3c6be430789c6212c0ac8189038a1bb439e800b0d26148c3e187c102860a14261890d00c2046c5c442b3868e10d400b81310b3e062427181590996071437681ab03fe0acc1a7800b0d9635f41c5836b1712360418389bf18fe394c09184f686d71d64486860b0bb627421a7c1ff035610d42cf86fd09960714376834f1486203c07c8307139a272c6be8b891ca636644a88dc3071622a427b80cf0862053a06dc347086a138c0ac80170262))) (q (q (ReplayFast.packedGroup 6 0x3244e689cf1c9236644bb8e25055e29dc250874700f206fc5ae8051118a060424d879d04be210c1b744a183ca0b0c02c82f705720574171815708ea077c1a081c907f604fc37694d70f2606fc24d88c4883712b43a68ddd18b504fe376874f23fa272c4e7898b1c4a1e5412f823710862ecc0088051031102c60f282b908ea077c1a082c30392016417b82e302920fec0ae81c501aa1bb41588813103a225c470849b027e106c26484d309aa20f40cc865512e225ec6438bf711e626743ce8273042a0134058829e883722444498b831c4a273432a879d034209ca09fc0d50392204c43680391032231c40e814902ae071415a885b08362d7438f8721018e06042e5813f03b6099418f853112520aba24dc1e505720164171815702ba071417b86ed058612bc0c388430636076c298856105760bd41328f09056a216c5ae80a702361f840d0879687f7055c0ae81c50dda056c39883730906126c5fb8b5f18f2325462d91fd1026206440e88e1118e1284149819903421fd40df8273137e27047368e250f3a0fec44984d309aa011a1fdc7cd10b6031c157880b07f61462250c15d18b6204c470881d02b6055c0e286ed09423c8c32d83090616321c1398797133a12bc3ce44a19026257c0ad81570dda0e2c132825d07320e3c253804d0b561282253c813038a1e3c18587f5137e39244768655053e18ec052c1c51026011c052878e89431bb40ad87f3137e23b4106830929ca0a7c04f94e2893725c44dc8dab0fe61fd4149865b1f620e64096448382b605740e284770b46169424189711372266c6d587f50f1e0a4c32d849b0caa031c00d449b8f2e126c3a7874d10ee20743ce832d07fa226224dd07507fa2e92241c5d509a22fdc63c916d192a316c8fa82a3102645d428f878f07ee0c240d08f2288ef175426886c702b605743f98dcb247e1d8c4dc873d0e9e1d3431c842d17ee28ec64a8453125d11d602c81e508ea0ae42b381e488eb320c39843bb85da1cea1b2c2ed176d0b8e02c82c303ca0ac41b282e2874b223441e4365807e061c41b856b06360adc2f1831929ca0412171c2c3057201640f282b10ad60adc18c82e303a90ade0c382b70e61065e1f981c50992133c2668149004e03e45ce88d9190e262c91e86550e5e06640cb8fa085cb321c61e847685c7009c01f81870ad6364c8f7903f02ce0b8c8ee8ea329c90b8e352862d0c56019c25f8ea30e750ade421831b0e6a11d42504235822a01dc1f180a083b72ed442184a1074a11d403041019da600bc1ec82e480b30ae402c405d8ab200fc24d8107004602e409d905880b3016402e81e505860adc39982b1020612340c08287094d0166254815b00b205740ef82b70206017437682c303ca0ac40c38101004609ec1dd89cb046a0d9418f81da846b016425481df0dda056c17e87f5138626e44df91dd0562079415b8103030e01740808023058609ec1dd89cb046a057418892b91f9211d423782c5225a35a4151832d0ba218ac29885610aaa0aec17a814918ba224c7cc81e30c8a0b8c0238109014e22221ddcc3d0fea0bf4198836483b7203c39e8747077603e2080c1e50202076c38d92b883b7016425481df0dda056c08082fd0fea26e45fb823123ba0adc08181e5030e057416287371ad211d423785d10c5615842aa856d05e904060f282c300ba0adc081805903be0574254815b091a061c37682b11d4604047e48061058a57f423a847903b6272c61e81d72412120c09841db9ad217440eb862b230615540a4410183ca0ac415b8103030e0b0c02e805903be0574254815b091a0d9403d86ed096e272c0ed85550742126c96a810083b705240ed91af0842075a25bc2b7020607940c38c3d0fe6166c08881d7173e482417a41db8e8e03e434c873d00ee1a1c98a83d9278e076c33544a980ba12a424681e48953079439682c3056204fa24dc0cd0ab23b4a02cc1e500ba087c16182b100b20a1c392883520f501660f2805d043e0adc08182c30562061c41b836d00b209ec0118fa32a8e18bc175c475098d017616181e50b22017415c82b702060bac2f98187106e0c6c5b185f30ef2126cafe862e86370a04118801085d7311418d816080ff00fc03f802707b6156407c91b11dea10a4797825f1d6612ac24a879905c60b644ce405d8572017202fc03f0d6212e42b58ef51e5e3a5202ec1df0b220b0c0f282b102ba0adc081818700ba31147e4815b058a01e427e878101f215a417a82eb00be0184afe84b708de18ac25482bb078248e202fc63d0dda017c140858b083e31042cd859f0a5515a67e48079188a056c0c3815d0dda158482882ed050215a432e858b0a02166c20f456981f2061c02f828120d6162c2c981ad0ba24b1a27ec1df0b223f2403c82c5188a056c0f282b70206061c0ae86ed05860ac434c858d00be0a04835858b035a203c20f89cd1396166c6cc8c3d055e39e4185927d05861a6415b8103038a077c17a85a70ad2052427e80768b1b3f241628c4502b616440f282b70206061c0ae81df00c257f425b846f08f2120c17a82eb0c5615542b6c15d0292078c22445698992031c151880f139a272c7cc8c3d1b8620bc24bd02b0f1d0d8e2648d691d9227344e585a9129a3e6461e8dc31f2e40ac0638b6083c717540f142eb8ba210cc0f1c59f1d9101760f282b70206) (ReplayFast.packedGroup 6 0x14fc0599050809b01342cd813f03ca061c0ef82b902b6055c0ae81c500a20b0c158806903720c2481587071cda26fc4dc8e6b042623b44a68bf70956083414f880d101e1744151862b0a62158415d855505ea224c0a4859f014e42b4254883d0c8a0b120dcc59b027e07940ef82b902b6014416182b1041e273c71281b90f26005c14984a883730ae40ad81df041e272c4e78e25131627342cd813f03ca014416182b1095a12bc0dc82370527167c157423785720714027893502b6014409f82c3039207941a082b10952215c16280171f32517c21b8877046e1b520dcc1c906820c2c2d282930371083e2cd813f03ca061c15c815b038a014416182b123fa203440785d1065a0b0410784ab041a18ac3cb85610b520bd2107c2c1038a03540e483410542083a160c59b0b4e0abe93e813085430c2c2d28e6b052712a400b420f90ee21d43cb879b10de20744cf80390bb22494205840709d2215a034c04d027e07940c381df0572056c0ab815d038a014416181c906820bdc0ea86ff00d239ac3c9829505260c24185899f133a266c7128e4905820b945fb8fb122ee0e643e6863b101a203c09687a30af20a8c43f883280d3056c37f859b02ae071425584ad095e01a40dc830b0f2e08344e689cb08ce2534172826504ba0ff41fa82b50ac211748c2862b1da20e840a4420da3fa2034440880e83731fd473689b917ee47f44078273065a0b6a034c15b0dfe0c2481581a113723c8c5fb8265101a158477c404d83be0ae40ad815702ba071409f82c3039207941a0849b095a12bc03482f70dfe1fcc20f89bf13820cac1968e4911da389403688130f2a239c136804d041a0c241098a69053e0e2c132809f0ac207aa034c2b902ba077c10784af095a056c0e28051027e0b0c0f282b10372203476482ad139a272c0c48309061625dc4a880690f46013c7508f69126a22142eb41b9857205740ef820f095e12b4255815b027e07940c381c500a20b0c15885d10baa176c0a485550c5606e425b928d05ea01a415082af12fe2e2c61e89cf20563b748fe8993101d0a8615081bd083e290c40e870706161e5a157c4cb0ba212bc33e83c1222614b449e8e5301762fdc5af89bf055e47f48158edd10e901a632480f90d3201a20dcc2b902b6057409f82c3058a005c4ee841f137e0a844bb828b0d3206e2107c4ad0572056c09f81e5030e014416181c906820ac425482c5002e2774764841f13821744195832d1c4a263c03688e728be097c136858b041e105429586d489370ae40ad81df027e07940ae805105860ac404d406981f2056c0e286c7095246140dc880d055a372c4e689cb06120c2c38289510fb6013c457893501f206e40fd814909a216042c18893070210e432380690473000c08641fb8aaa0e840fd41b98ba217540a4855503f5026e0c381c503920d0468880170dfe03d425484b7013606e44e589cf187a389481987f6837347f440685db0bb2126a04dcd11002e1bc43838705038a0d0418f848d101e290c23f89cd1396273c1858d9912ee254471287a3009e1e6c49a887704720abc97e85210dc61dd407c81b91ed2221441984390136161225bc281061e081ca3f44a9830e128424685230352129c012823500c1129ea27802308761122250c41108f6156a24dcd110e0e1c14036881d11ce1e5c136830b0f561e6a24ac6e308eb0f8c03b43458e9e0d12237c77509f504060c3856b020100464218011100e0a045da43fba6ea0a844074343a3de059c0b2834300c20d7c0338ea2878f46141ddc3a10a5d0b8e08b8765011908666658fca8283017c02e405983161232028c2b904320794161813f00a205040ad82b100b20a1c425818717be4f0c8ee822f05ea0b8c29882bb077633d415a848d2a0e167c0c543bb827e0ac40f282c300a20a1c18893c285c70a1c9e191dd030e422c95c422f830e15843d8421985620b0c09f805900a20794143806f0716099442581872786158418d876f23ba277c03041fb8a8a3eca0c0c3c70a3905061438cab10820862037c03f0d6e01bc11781fa827f0ae40a0405180b20b0c0f2813f0a620adc0f282c305c611d409f805100b20ae40c082650b96075429882b10775060602c82b905ee0fec31a818101f10b0664382c088cf27344e58e49058330f4233865a830304fc298805100b20b8c16181e5056206040edc5ed29dd06061dd95c90302061c0ed873b08de0b0469343bb8302061c1dd43fb827e14c4028847500b20b8c15c815d05ee1bb416181e50562061c0c0815b03aa3c2424a82cb05d6126a09fc05100b20b8c16181e5027e06060c3855503020ada09fc13f00a211d402c82e305720b0c0f282b102b61cc40ea8187092a0b2c17583fb23ba53942468ea287f70b2c2aa910307f5126e3e6865319fa2e0c2cd89c122061fd401182fd04f615ca24ac0510aaa07940c387cd00b20b8c15c815d05ee0bd413284cb19fa10942cd862b08921254175413f80a211d402c82e305720bdc16181e5056204fa1fdc02307cf07043a18d26827f061c2aa82b70302075409f813107770b2c1dd81db850208c42b941818e42076a09fc15702ba056c0ea8e0b0b36167c21285270c560f9c17540b18192031c023405183ca0ae423a81df06820b0c0e4805905ee0b8c0a483fb02ae057437682b1027e106c058832d192a)) (q (ReplayFast.packedGroup 6 0x284406f85c310524acc06f85c323324e94013873508f234620b3c0bb02fa03fa06fc16f01be15840b3416fa3b6037c2b080270b8636540d581ff086a05bc0ae8189225a2734724801702e23d9c8bc838b1e1e03d20b8c15d031244b44e68d990552272c00b8149272645e40ae912d139e38944e68d991c92055c07a841b0b721014058416f8b8615843de40df81be15740b3c5c303e5037e8ed85c3271607fc21a80df244e15240b882b10a02027c0ae81030356071401382b9100a0bf45dd851729c231a46458909032d037e0ae810302ae170c14881491dfa030c47b88fb11fa366444c8c8b124e22e448589cd030244b40c4816702ba055c0d581c5004e03d415082fd069a0a6c0b780df0732103215ccea90706471a158c5c30a922ff41d7416782ce3faa150c5c3100650cc1c48115204a4c2422341678b864adc0b38b9b2146408c05041718b86489c2128ff1088d05be1a5834d02de05c214fc4450a6d0a5677b877301c506062ee818084f7002ca6b80f88487061c2b0876e845b388c86941df82aa26920cbc2fd256e0d2c1a6845302e305c44d4416782ce3fc4050844708d64c220b3c5050a12183c2358448827f0c84191413d976a1cac41f90c082671ffc40182310892111c5cd81328243111403b407f8b3e2d2c24f40598b3e319a013c1e5004e0ac4161813f08c6061c0288bdf2572212c20a805880a301fc01382b900a204fc16181e50562118c5ef822d05d2123497e82b480ff0ae40f282c3027e009c14382b100fe03e434f810597be0e9c246407f857207940288027045a0ae402681e5058604fc028802700fe077c158926b029213446f4894b0baa055c06c82e7030e118c29887b1026101fe143865f043e2f7a026c1e5004e090c16181e5004e0a1c028813f05620134231807f24764df203fcbdf06661d92033c32b0eba06f430c404d804e014409f82c303ca0ac4026869f050e2f7c93983a70ed620842f889ec809b0ae401381e505860a1c158804d1346056a02ece8d090101360ef82b9001603e401381e5002e0b14028804d045a03d2026c63d05ca25fc4e583fa804f0a8415881e5058604fc02682b9004e10d402e805f803e00fc0c3856b106e3bd402f810523de04f422685f5097e42ea02fc56b030e3bd403382dc80bb0ae40138435009a04fc16181e50562061c41b835f0a9609ec19b402785720a84026813f05860794158880900ba075402f81310aca0d4c01386a5007e061c1a18d9280bf0ae409f82c3009a0a84404805d03aa009c0a4805f056a0bdc03c8017058a056c0ae803f03ca0ac40cb81e3247e166c0c3856b00fd017615c805f00f2005c16282a102b6057409f82c3009a079415884b505ea1ac419f803f00ba05240f181870ad606a403fc1d723dd01762ac81871dea0174033c13d0545017603f805c80bf0ae4150815b027e0b0c026805103ca0ac402f80670d6232bc15d406780be166c03385d105720a84404813f058601340f281d5004e05242ea8d93266e111a02fc0670ba20ae4150815b02ba202402681c5027e0b0c0f282b100be0bdc0ea86ff004e1fcc0a489b90baa17742ef81870ad6364c5fb8ef501764cdc8fe809f103a04840988413088d048645587f3137e23b472989b9099248fc27b885b0c9e221c14f8121021d017e03382a1009a0ae4028813f058607943588caf05ea0404324815b02ba0fcc0e282b101f21d1c0b386b1195e0cfc01f81870ad626ac25480612442017c02e814882cf27344e58977187a40ac08e90950fee1e3c3d182951236245c157837d0f9a21740dd867e80cf0ae4150815b02ba202402683f3038a014409f82c303ca0ac4033850d004e15640ea80f907e21d1c17a880d139a272c7298c3d2056047484a878f0fb622a4496895502cd0abe7298893239213da0b3c9510d8e035425485470996167c7b483e109e5019e15c82a102b6202409f82c3009a00fc0f282b1030e15ac6c991ef02ca059c157859b2a8e18ac25f82c103aa1a940338ea300c20d4c17a859f04690b06026813f0ad60ae4150815b00a20b0c0f282b107e20aee17a859f09510abe026813f0ad60b0c01f82b103ca061c8f782b90542056c0ae880900a20abc37f80f502020fc407c944b05ea1d1c40689cb06ae12a2157c2b902920a840ad815d009a014409f82c303ca372c39e874701f2040417b84770929065e0ae84cb032d0a8e2ac803f24150a860f282c3027e0144026801190860044a0993bf097e2eda026c051027e0b0c0f2804d06260042149c2071dfe123421f946883d3104424640838ac24e72026c04d03ca320c15c815b02ba020c17b86ff009a07940ab82c5056a0b944bf817b866a127474580f91d5e0522041c04d03ca0cd400f82b902ae0574028813f05860ac414980f901060b1431e873f17ba3a2c0a44083866a0a840418187106e3e8c1b6836903d24ae497a866c8107020ca11817b05420cd441b8fa306d24ae497a866481070a8419a8082854308243bd86e48527013424e81e4846f3a8411b863f106508de75086770cea06f452a41b9910a41e4419404d85720574028813f058607940ef804d0e7a01e43a380f900d20bdc0dc85550427076c107c555078d06e60e4815702b6057437f83410292120c24a40b38aaa0eea034c6990dc619949f280690a7e4a32034c5610a0a) (ReplayFast.packedGroup 6 0x13244e58dc3139a36644768d1b2bb635e477e939311263e4c063882f10a618f445888c900e605cc72581be812b00ec38c8219001901460158d8b158a457c563403b80a2013401d40519b2a07fc07a802b0262057421a800d00a200ec0f684cb012a203c4e6817d121e03e20becd9503fe10d4028803b03da00340ae80f5012a203c4e98869139a3664476802b0262132c0d581c5010a071c0cf8a411f2635e4afb85d90bb628d204ac43503561cf43a380f9010a02540e381ad04d6067ca948d78824b17642448580823f1094293409587be1a4201dc03b05e600ac01d8b0d15fa457c21a407384c656b409281cc80d706440df403b845a07140d580f5029200ec04a89cd1b3225dc03580f90c6a047a035c22d029200ec04a802b01ea014400682c10262052426489cb122a07942ea866f139a36640ae807300d613240d581c503fe576c8dd8a4125f2031c0be4073939a36640a481ab1a360fcc0e281ab02ba273c71289d310d2093c0a489cd1b32272c09884c900e5093e1938263024a1e54381828c80e7245433781ab103a01b412788c9033e01ca04ac02b026203d40ae81ab00a200340f280950bba47b204ac1c5235e0b0407c83f30fde0a5c47b897f01290a5e31a919b235e321c6008c8b29ba3e4c12e82632a6a0a344cf897719464f742878297073a1c0432942978b5a3f3c512428d852e0b5212ec81d10261e5c426839d247900ee015822d029203d40ae8051001a1d1c07c82c104ba05244e68d990356346c4e78e25139625444e688ed1ca605242ea815d026213240d581c507e600ec18080af0a2d00ee3a7874d068a204c455803b073a16747fc83d509ed09760ff916c849f07146438c8b122a4d0442d874b008d08b6015945c8427009423e411fa92a02569ee8a1e80e706fc6bc405180a24e1c21a405180a2144c6c5801680a300340288073012a0ac40c480f90056047c0edc2951395047e9c18212812b493c0ae4073810a093ca3281ab031203d403981c6810b1544352810a80a300ac158818902620ad40a48f95139a10d40ae81ff225900ee49c803a801b0ae40158085035610d40068051012a05240ae80f90e8e076c08f89cd042707fc40741db862e2ed430d8609299e11ea08fc8ed1ca604c415084cb0e323fac18192b705ce0e2c172828f206a040a04ac15d01f2055c09885330bc20a82028c085001a0ae40ae80510056047c9f281ff0129047e38c86e908f60b6a04ac2a1062e1c647f386651b8e0a344e492fd0dca1a0c04a85c70c361d0c22540958e323f9c6e381ab038e0b1c13581950606441a028c085001a0ae40d5802b03fe04c40ab814902ba10d429984c9054245b42ea82d1113227344e7811f0786394c712809528ce16748b689d310d227344a68d9911da22642ea81c500a24be48dd80c92286064451c40958e320e2c1fa8fe71b8e272411681c6801b0ae40ff82c5057203d4015813102ba10d4042800d01f207b431a87470996418a006c0850cde0b1415c80f5005604c412e815d086a055c0d581ed00a20254298828f0a82084c0f6815d0dda2d740c181db038e09ac7c3819d1c9200320edc721176a076c175862b07ce0e8204ac4cb086a071402880951e124be43e788951126541c38187010bb617644798c11139a168416489a9269a003204ac4cb0c7618e41778bf716be0ba4634934d29c2576c8c08095008d0bbe31c863b099624f448388e909ea0b0c8a1837485d32fdc5af8c69269a53842048d78858b0ae40ff802b057204c40ab81490a66132407a825d02ba10d40e287ef058a03e43a3872929ae49244bf87030e0230046b7830709e90b1601582b90262055c0a480f504ba057421a80850a6613240e282c122da175416889cd023e0f0c7248e53129a390c27a82c31fbe20bc53442c1883a0b04162843b0866008c10484750dd50b9e3c48fe685cb15549f283ab0dc6513ca3b802f0742129429642df8d3207ea07dc1c901f50b163bb8775058a0b7621d802285b72ed48db42d58a4a1e6a162c7770eea008c08b84468077213401d42c389960e7481c403b807626a43ce42c188ea0d1a150c7190942107415084a7004a4ada0f6c425083a0aec2238025022a07b202bc0570ebd0a8620e8804852b262c16c8f19085a0aea042c02b05420ac41608295031210d403c815d02ae005c09884cb086a06ac0e2802703fe44b44e689cb139e274c5fb82d91a6e23b46cc8dc31c4a21a40428f93228628246af913b0f450b061588435005604c40ae8189002e0a8412e80f5056a3c3c4b889890e5e10b469e82bb884a0d1a14ac42505290ae601582b923c10a5620e8295100a0bbc22342b99c3a3fa2158c1e50fa90a8601582a1002e06240ab84350292057409884c90a66281426484350e8206ac0e2802703fe203c4e689cb139e274c9c98e5311da36644a68dc31c4a21a463591431a36576c51c80b11a423aec3cc42a1805603a43e942958ae231120f9c6991f3a371a0cbc7730dca3bdc14a90610d320b7a0c0c3c105a905f631c853c82e3454429e416f804a0b8c05040df88fa10f403b402b81be20a408991db0055044e2a492988057037c9d2802b0aba16f2015c0df0b86466471f802702de28442e1802b0292055c414829102064acc061801f0312134415a811323f603e418f84fe82df170c06f91991c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x390c31c81a100920dd2010c69f004100c6006826502ae04c426480f502b64604018863b0c72044c0e7c3750e1225240244113833e1c2c18489f8806300340ab80f5026213240ad910d1aae1fc408940138062365407a8011039e009c00981c6839f13141004013801a052421a813102b6071400980c583fe11cc0d54013801a067c262856b0d3a0fcc3b086c701aa212c18e8ccd018a39cc6f5859b0ba2022c12f844d023604cc31d863900360024427886d126a22bc009821f119a252c0e7868b1da1087e2648c0112a201241f08d5a8267132496b92252a0d00c66ca82b5002e04c40a480f5002200c415a8017022500c60068149099210d40ad81c50ad604cc01f81c313de00c40d54133801a131434e8149099210d40ad81c5038e067c4f7889103562e0c66686590ba20e2c0998d7a84231a7c6fc81fa840315ac34e876103b300fc016842b07b233dc73883bc820b016403fc4250a5100a6212847080430a1c16b81048023105c010801101ea04c408180290ec207640ab8bff0ade071a014c00d002204c408180ad086a056c0e28021149a06ac0148531051e1a741ef84c521d63bec21483bd008211e49354029801a0044081813101ea005c010815b056a00a40ab8bff038e02b40c4807f084a08042cd893f194e3e92100c69f0892075c6aa807680531a741ef8551098a047c77d84cb0b3e158a008c021004e00447318aaf04a200a414741df851e1f5a0e6c1a9084a11d42244011804200440ec828f1a9100ee34f92ef1efd004601380111b222a72008c027004200440ac8d490a620a3c2a183df1542047c31b8058806710945aa4021801a009c01d815b01ea04c40818435029248540d5884b00661d8401081c702d30a1c34f8c190f9233d40b0c4bd027b0614069c31104b10086006815b033e2ffc01081570b3e0312019c1310292132408180f503a6005c0c482b5006637a48fd880b23f1031642587610d3a13147398deb0bd209fc03081a9030a258c0c582dc8103074c3ec403b83a63522008c00d1b222a9a006c00d136a00344218081001a0c640084021980e365a008d1db1b2a03d4098800d002e062400884350042127401d8148802336540ae8011038e0624704897113121cbc21680c50992132c15d8148818b004486381c681831234011817f06d1020e3d4803711ce4102008d1db002226d4006403b9b2a009c00f84d102ba03e439f8635001a04c4062923911221f3c784897f079a2e0c479839d1d421be41ba829b05fa0582008c0c11b2a00ec0a481cd002e03d40ae808301f2062439f81312492055c31a80110312005c01d80270065020e0698083002315ac008408381a6365401d8149039a005c15a81130ac2020a089c0f502620994a2240d39b2a009c006849d086a03d401d81cd002e062415a8079018200ce0a48103018604c40e980ad099237a43e791fb0296252c47981df232a2e3c14d8211006502162ea81688043008421a403b801a00ec09e884123ad00ee00689b5001a0c646ca800d108600ec0408130807700ec6ca8021086a062415a801701ea057404281571a1235444b882bb131210b4397403b9b2a034c09880f9004210d40c482b500f2005c07a815d004e0a5447b897f22963a8408981570aa2004408190b70076132c0a588931e12340c4c682110ea63c6428a803324a100ee00688430075044e6848f0b12e20aec4c4917e81a715241004021801a210c00f8021136a0734745811301ea005c0c48027063e087c09880c51e1623dc0ab82a90176034a127c73d25de1262116c3ad20450866149841108f5084e37286e31446418434840558892111c02a942a802300340088319056d020e2e1800d1086061c15b808326dd08062e1800d108630741b287fe83db13d453480a70035076e6b4872f0ba214aa0e6c319001906ce2658ee883270b2c2a48e4117cd05f64998d6681830304006414baa921b4a00ac4cb180213cc2788fcf12a2052c1c8801482a71e5c3d4813f103a230415381b30345052e2658c0112a23f3c2798833086222b40a74095980202547e78b6a801f20f444d8458801b00344148317001d031616c80f8809b06ec100819280573da41f48de8801f0034007800d0562009c00f802b0262132c07a81ab1052005c0c482b5009a14c40be80f905b2358444888f712e223a44c791691f2607343a9929901f200ac09881ab038a052468d825d23b60572026c00d003e0ac40c482b5002e009c0158131099603d40d581c502fa03e416c8d61112a224447b893d11d224dc4c79169009a0b0c3a981cd0f1e1e5c43d8813027e052c0628153054e161c0dd8430839b068417f921082fb108c00641338782066a04ac4cb1802254427983d5210d01ce23a82e080a3322caf38de8809b132c2d0951280771074212813280532d540148d12801b476c026815d086a06ac028803b001a00ac0ff807301f21d1c0139379038e1ac40be8719101e54e404a89cd032a0bf4777417d802e06240ed912c809b014402687d4812b20149b9866680e70034028855100761a5c0854051804e01440398148811312fc1d8821280e700ac09884c903fe10d40d581c5007601cc150809522da175407c89cd13a64a0404492f90c8218fc4768869018e16842ce914316c101ce0ff802b0262057421a81ab038a062489689d310d2) (ReplayFast.packedGroup 6 0x13631a87a30f52221446e8199009905be221871502dd080620882e083db278424041eb8a9233d42e28185062202e43da4139909604e2015c84b0eca1f043e184bd005507662e891d48027004c94685c10e2e0a140ec82211b7e1d920ecc4c5210a004a028c55d00a104e611781dc80a31a742628051015e4a34118822b0f921dac0bf82d280cb1a9409c833d00c9073e2f78e4081ef01dc1f1829f089210ec79680f6838708343cd41bf801a001c1ff81bf2c06298c176847126120c6c03041bf8596461410786e50742064c10381ea830311bc5d5416d81c60e220acc3250a7105463b086e50d3a131400e87c50f6e496a05ac629202618b41f284c3030a0ee405a8502828f18dc4258287175e1b5c39e81fd1376280495c87ec81271a7c049413b8a92042a065c69f0aba13148aa8a1d1a250316425818723c602ca05cc84b28ea0e82057c84b0d3a01442628fdd2519015e248805681271bb40ac876124e5014634e855d063a50c4020876b038639cc015c27f00450076262869d0f81001e00680071b2a03d400e81d502ba00340ad8131003e03e431a86ff001a01640ad401d804e00346ca815b01ea001c0ae86ff0262007400f859f0fe626fc02889b9122227047128d9911da394c72484cb0cde0714721802b118a023c65481ab03ee510428b8a09015e029c02c81bf003618e48dd878f106604fc456842e811f0ad46b04063a69a1624014402b90be03ac0a38797025e0e74031401d801a00744e5899d11ee365421a80f502b6001c0ae86ff0262071401589bf1c92394c02890f723fa03ac0148797025e169c1ce84cf00c7029c27b402b801a10d40ad81c5023a00ac87b91fd0051014618481a11ddd00ae6d590950f2d00a640e8345184241d200ec00d1b2a03d40ad800702ba1bfc09881c5190e30f40478b590fe648240d5859b003a14c42748de91f0e0ad40e380290a6204c40a481d30a66061c16b81571dea08d405c401d987a425437f87f3023a321c0478c8b180237a44ec81ec8033132c01540118332011a003c027082e001c6ca80f5002203e431a813100320994031813101f20a3c2988635109600740e38bdf03ba0c7c17e805111ee01bc09d80b880df21ac96c4063801a056c0d581f700c60a6cae188e909ba3582031c4eb09c240da00cc00d098a365400880070a6203d407c86350262056c00c838b09be13b42748de91ac225fc4dc88e91a020a740d5819f038e3afc0c08464803300342628011000e14c46ca80f501f218d4098815b003200740e386b7007e00b4031842b03ee0e0c1ae809319c60ef423c816e80c701bc935401d8c6a067c5f8801d12e213846b04019801a365421a8011000e14c407a80f90262056c0e281d3020602b400e81c7003206ac0ff87ac803318d49358ebf0dda1cf47848e3b09960f0408f40079b2a03d40088131000e055c1328417004e003407c863502b607143c68435018a133c26680cb00c606644198151034200642d387a282a30c2c2d489e4819700343c681c502b610d406284c9099a133c27280cb23c903fe1428258819702b4057870b0e121e5c1ba889b265e06ec47b82ab054e054406540c58c6a37a4a8781051ac23c24838892312fe169c4b8870b014e2fcc5e381990189001e20b80271b2a0044003813080df0a1c16b806e800f10d407c80f5000e03fa00cc4cf10ba00643c784f918123722003c00d02b6073c006815b0c6a076407581c5000e06ac0fb816d099e13343d18833265e06644bf89cb05321d6c476898483b3169c5ba416d8c6a37a46b0889312fe272c4b889b9047a1d6c6e4892a81d70c2c2d480af2b85001e006884b0aa2143426283f30c6a056c0e281d90996133c266842528023334318859b020605b45ba80ad0f2e1e8c437891d10664cbc450897f01d6001c01e41d9801a18d40ad81c51bd2358447b897f139625c43ad8a6f1b921e5c87b881c839f1c2c089c30903422df2082c30b0b5202bc70740ff801a0524264843501f218d40ad81c5079e37a44a5897f139629ec5378813044635844df89711b5604746e4878e818b013c3c7893b105e12cc1c783c50805030608a8cf505c500c617e80c08043003417c87d88027154426294010c6649641d04011882e00346ca813102b6004400985551f8a0994013802100621a7c7d982112632005c15a8104806303d47e28157038e067c02480310f9a1384031cf7d178d00c607a81c7033e3f140ab8d9f00620ad2024c00d086a056c0e280c4806300347e28157038e067c6cf80450aaa056c42581870062166c2cf820a8063003431c863b02b6044c0cf80311f0e25c44bc897b16be304447984f70532027c17e80ff23c602ec06682ab08a2008a018c70906ea018a010c00d0aaa056c01081c70d3e3ecc1089319056a01fc2cf93d4804300347e281570aaa03d40ad8021099600a2010c113033e46046cf863b0c72073a009cd95086a04c407a80110292132400985310a66055c34e84c5004e00843b081d9001a04c40a4853302ae10d40ad81c5038e00c418a81ff08e500c63b0869d1ce609fc88d4021801a03d40ad81c5002e0ad44f78d61035625c44dc88e910960c742cd87f905fa07740e3819f276e1962009c00d1b2a04c40a484c9086a03d40ad81c50022004c0138031038e00840ff81ab0f5a08f44f78a5d1ca6)) (q (ReplayFast.packedGroup 6 0x24442592b904aa1ccc0c2818b01a500ae388802a809f0f4ca73890d211e204a026cb890f1e168c3f940498ed227247c6403b836e0782014c54f149657a200dc41700031f5421a80f502b600040d581f70036057437f8b59022626fc4e089b9138a39244768d991c4a2fdc434806303fe145c0679301024604ba00dc0010faa056c0fb81ab086a03d40e2800709b6006c33781ff00920784526823d038e29747248d990d3e06640678029002e062415a8653149227bc484837702e100a60e2815b0f76078200dc7d5000206ac21a80f502b6071407c8635003605240ff8129047a134c6cc8977292a28a200dc7d501f2056c07a800103ee1e3400381ab086a056c0e281ff0092019c0f08a4d025208f452e81bb013236640d095db0176006c26b8885105e23941378fd1121230f43fa8edd0e121e3a00dc54900fd004e946818704864ae4030833b266e2e7a008c11905f500061a087d5086a03d40ad81c5000e136c00081490022005c0c48113149226744e5801302ba01e48c18d6918b61e5420985df208e204c47082731c1225c44c481da8027001c26d87d5038a03d40ad81891492272c47b8017056a004c26891af0e7a002c00d8e31038d004e425878d000e136c3ea81c501ea056c0c48a49139625fc47b88cd002e044c15a83410826004c0eb876b0036071c0cf925716fa25c45c18989138224fc09684570da21b5c3ac87571c62325426984d504e241dc023401b90961f540038139050e1a7c60c81031376083477e92b9044a0c7c50087ec8027062407c827b1d3a07640ab40118faa00040a4843501ea056c0e2800709b600440ae81d50dfe044c00984d10076071c0cf8b7d0616067471882950c7618e42d187970f1e013c014801b123227340638e4911da3664732829d0552106c19680a48077056c07a815d0dfe044c1b98341038a072414a85a30b4a1e5c4628029139a273c7248d991c4a0822014d1af192a0d12009c41301ed004636387d502920d0407a815b000e1e3442580110cde1d84009802904524a3401d81c700a2055c02685a307322d22026c4d11c62056c0cf8b7d0616044c0e287970f1e238c00d80c7009a25c446588e91f0e410414e838b006e027ca718102809b13442ea8bf718f246bc1238c9500ae147a01dc761109605a2014c76102b61bb404980af042500463ea814901ea056c00380f90c6a00ec00885d509a200a42d187f30ec626fc22a93a080531f540a4800701ea03e401d801109a218d401481c71ac636ca014c7d50292001c07a86c701f200ec00885d502b6044c0e281390052040c67a811b009900ee3ea80f501f218d43c681490682056c376870b002617542688029060a071a014c7d5000e04e4935829101b1004e003801188260282000c3410faa10d407a815b038a001c26d8001002e06240898a49133a272c008815d03aa01e46b4912d0f2a41d42e8848502aa08ec4408e411026055c4708ffb04e61e5c0cf830b16f9004600384db0faa071407a815b03122924466801702260ad41a0878d1096004416580130052071c028819f24ae055c5be8b8305fa0c2c4e080c5127e040c2d180828053001c16587d5091a004c26d81c501ea056c52489cb11ee044c2a481390196040c0ab8c2721ee0cac014830b01524452014c69f14c20a5c4c681468027212c00385490826109401980b5023d004626d81c502b6062452489cb12fe152407c8d2b07d63a72000c0070faa10d407a815b038a0004089801102ba0754009803b038e067c5be819d010e0c2c3f989bf138226e472488ed1b3238945fb89110caa3e1c14e90f70f9a00a4455879708aa053a043c5490b3601dc875896f01e500ee00385490382042c1d086a50a4e1a040df40138a92104c21282070066409a008c001000e15243ea884b02de07ac00980f502b6044c07c863500ce00ec3f9923f137e26e426c84d71c9236644bb8bf70caa43dc3ad801080771b1c0ad81c50b36168c2d2803b009a040a01dc84b0486404c95c80b88003001c2a487d501ea056c37686ff02ba212c000801380761d848c2808d04520e842408087251a0d843164001800e1f540ad80f50dfe05740b787090e161bb40e284db01f218d40d88067002626fc4dc88ed1b3225dc4498bf70eb6136426b90f71026011c3c7819922f60002009c84b002603e436380f502b6071476e87f705fa02e402681030272404c8b980ef050a0372026c78f00ce18d4150804d11ee25fc14d41b181ea03e431a815b0dfe0574384870b0d8e0d040e287f10b4a082c3c780670362071c09c8103054201342ba88f7139630ec85b881c85431f3c4488de911fe2e2c14dc9cb216e1d6c409420991c608243ca8ebb04d908263a7834507f20cb415341c183821ddc198820913e90a6648690e510250a5e7248d430caa1e8c0cc88851125021e04383ee801b00341674295801a11da02fc00d00bd0a4e006844c84cb003415e425f801a2c6a12ec00d0cf1096600683fe84a300341564231801a0be20eac00d03a908be0068a128457003459b415b801a056a110c00d15f5087e0068b4484230034574420f801a2c2a106c00d0e71080674e92c7139608fca49416f82de0304246840f0401082e38584ba840f104c22441ed909607b2050c0c102de07a4050416f82de0304a34820700ee01841f184410141) (ReplayFast.packedGroup 6 0x56c2cf80ad228a0f5c7298049137e005c0af80310ff100ee019800b003600a4017800d0d26331424680b4805701ec3498cc5016500a6006884b0d26331401184ef19c2474c1788f62801b212c3498cc51e7600343b58023188e1a2413f91d3049632e40af907a801b1524425869302fe17c43168529251a01cc0b294b2801700cc00d87d5086a03e400581ab001a07140d5815b086a05242688128801b03e40e2815b001a04c42658128801b07140ad8549007602dc06281c680171f5407c8435038a056c019801b001a05242ea84d1005204c42cf800b02ae0f2c2999485140e252c1c689510b0210b41d493810312025438881430eca1b8a005c13110961aa4005810303a602b40388711005649ac0bf806680171aa4262814909a2212c07c8435063a33340c3806300ba0ccc0b180670312005c00593df0c7a1f048ee804a80cf0ccc3548711034e332c334405d999a0c74354814909a210d42ea884b01f200ac2368189002e002c0c7863d0e66477409a82d91396205418f804b85f607f40a5404193fa2032014c0330faa00340a484d101f2006c12681570026040c02083d700510106126815701f20524009810309a20244014cb27038d004e126813900ba0114009400d90961f5407c843502b600cc00d878d0082055c01481310b3e012c081828f015a451449e8943128e2f244888c4b124e229c03887112686019c1d0814302fe0f5c19980af0c5e071c006803701ce02ec0b581090222421c96880610bb210b497a80c107821722038c15b228a24f426580f9031218f46b040678e22019c3b284010dc5012e02582d903121c449a180710666028a025c97f11ee018c0e38b7f1ec20c7c0c480a30e224d0c0384029803600cc020884b0faa03e421a8549010e141c0258189002e002c52d85c5251a00a43998285019e25fc15940cf9916262c12981fd046606543308e1681972b5c5868e2f15f9012e2a487110eca012c06b40c58b8217141c24053958a27cc02940c188b600dc0da82450cf902e67068aa8802705fc425824325e2004a048c84b01220e5414392b9018217140c2896101710306048873300c206940e840b9850e1aac048884b00460e1425e898112c5017642585610272061c12180452572004c8f18727050a017401140b58146077a057c33302fe212c26180a9a572072a051c5f102fe212c2aa80cd259e18b40b584c3026a0a4a043c5f102fe212c2a4876f2a8218b2033c7651096008c13f813d0e6607b2021c15f06dd010601786a91096019c02180a300820edc04392b906b6542a051c0670aa2093435484c5109610a44d583db0526008c13f813c810f212c666818723c60e82021c0670aa209344258091050e3afc14981851d1a04f2017c17f109613142f885510c6100a62a4928d050a1714399802b0f961f0c4be842700521884868825b00860db4a5981f502bd00a6014854d0f9625f4017860718b214b2039c5c516f1019e2a884c51096470c314818507421ccc13f836a80a305240d58a45020500ce00d80510d2601cc019843b022e019c0eb82e1082602e2033c117087601f400d8067098a075c20a842103521ccc17080870082054407e844e810f1a4c14181a5072e3954334403380e61a4c3b58087006610840d48733014602bc0114033810e1dac01980a88107111c224811521bd00ce01986930866020a043c76b0d26131404384c50abe15fc14f807680e71a4c02b80b50876045c03981d705c202e621093e52c4502d6349876b00e6028c01180a9084206a439980af84f21f0c30f87c481531dac34980230066020c0b686930e66363c29d40a380661a4c25e84330106021e5ec81a88107038c2244073898a15ac1028076805b00b41ee857e80cf00cc041806702fe10ec199811706e1019e42586930ed6019c0c280728107212c0c3806703ae105497881a880cf212c349876b00ce01ce39987c10f86130ca80406790961084188818b0145018e425809125720772019c6930aa61a4c0318cc5084a00cc8e98023022e075c170842103524f9439995d880c7104c2a48f9d0a01015e209927c80a3015c3ea815b038a10d407c813100a206ac0318149099204a2031c7d502b601440fb81ab01f210d4286842500e6062400b800b0c7a2d5c04c89c11212272c4c78589101e2034368832700c5014602b87d5026203e421a801b0106062400580510c7a071c03381490992021ca7b8156810f04c40e380670292020c0c480870206369c47b824080cf020c00b818902621094033810328c618f4645898b04a61b440fe842d089210840d487331b3a531a050c63d28c6026661e898b0fe61b442cd852a812738f4575408d9c7a0842039c0c1084a01ca043c84b199a061c18e8433087606a4197802281071c4424a876503ae105403ac2190351014604886ab00a24ae4210873300e9019e212884b030e4b3c2aa862d098612f40d492b901fd018e245888a80af006c12680570faa056c21a80f902ae07dc03180670292062400b800b0c7a1fd48b389be80ff08b403b40678826075c38887650929018e126806280ab104c2a4842500a9018e2098549084a49f402a40578036104c05080511096104c0eb8057004609fc09e848d0e6649f40af836d06ce141c95c8625076a037a02bc413097a10cc4b184490e660fb406d4051850e))) (q (q (ReplayFast.packedGroup 6 0x245c1574013801236540ae874702b6109400984e3031218f404c897f2775004e0e6801303d211ea009c1cd061e0082007c50d1b2a008c09884350012057407c874703aa056c0078103015a004c27181890c7a006414780ab173a109404c89cb101a203c8fe832d1115006631e80ad0392143421a8747038a056c1a08019084a02640758031222a23dc4bf899d13960c2485b880d1116124c247827310ee31d447085a70376217491f40138262040c05681c9086a1d1c0e2815b068201240e684cb0b3e006414784f3015624f44a18e530e0a2fdc71289bf023a004a00cc4cb015a072421a8747038a056c1a083f301d600642ec85db00621f7440c881d116e21c40148175007a26fc4dc88a311f202f40704031837a0cac69b401580da2074473802904da2704712828c801f07242868d95004604c421a800902ba03e43a381d502b60d0406a801502ae003c212801b09c6062431e8b9d013223dc4bf89cb0eaa43dc445880c801f056c07584350e8e0714265859f003217642ed8031139a272c4768d9912ee224c61e8f691d424254904800f04364d02018c74723fa01b440c881d11ce00a44df89c11ca625dc71282370062029c7e783fd09ed00660ad859f099603ac21a8747038a20341288041139a272c184870511da224c3d1821b26820062011cd95086a00240ea80230292013c0e380511b2a040c07c805313c6055a029cd95020603e400481d5086a05741a79221139a36641204051801236540ae80f9038e052402b922109a217544e5895100a6055c02889a70311014e91089cd12ee1d1c9a4405186920ecc7e4821d0dd24bf4336842d091a161c0848418809f36540a4800903aa10d40ae80f90e8e056c25a8157009e040c727841300a217442248447085a04547f88e750a1206241da804900c101468178e6e809f03e40a484350e8e013c0c4863d17ba015a027c04900974a3493e40239b2a00240ea80f9086a05740e2815b0a92141c02581c700a2008c02984e3031206dc02780bf09cd014e2a4800902ba1d1c52d928d036e008418f8d3680a300246ca815d01f2012c0e381d50a92141c28684350e8e056c28d81b7033a34dc18f832d0042138c0c480bf173a4b1c2bb888a8097365400481d5086a057407c8747038a056c25a81570056008c02584e3031218f45ce804f13ba372c20f923f137e176c19584d912ee08dc40c404f8c7a1d1c2cd85a50b4643cc04f911506121e3c46b82010aea224c2bb404b94b64a34024c71d096d00ae2a48507030e0b5c28d802b0502069413b831f091a0e844078d37139a06b46cc81f100de03b48be852c808726fc4bb83d080230044531403f9ff604b201dd27d251a1c7429f402f96aa0f7c2f89002802747f4017801280231554165851b0a0e12341dd805b040601ec008403385ae12d402f4031842e09cc3cd402f8e0e1e5410a87f4805b2074130828c805715240c382d71d46146a014d02b212a04743cb4023882646cc02a402180b61c74124401d8fba206445b8871028a337a00dc2d70952005e38e8fc9035208d200ac2d7030e1ac40a082a280271e5c43b81c2801b0c240d1400b8b3e1fcc4dc89110b0500260138417001a004c004800b019610d2005c00900260034019800b02b606ac098814903fe44c2005c0090026003400580330042005c337801b0c9200542cf87d70a620c540748535064a097c12e8e45013e00b401f8166802b06cc5768ac513e6014c2ea81e113de0c944768c8d03223d5c46140098026002421a8afd01720024019800d002606cc57e8435161a006c00586930cde018c0248b39002a17446668092802b087c21a8535020a167c50b801512963cd47668e3d018e0f0457584c503360e2c6b79507127a1914488837b0b0100562cf89511bd2008c00a4009802600340198009002f02040ad810302623efc0a440098066003400981b30016006c0318049001204c400b801d031100562cf8c3d1b861fec00a401d82b605242ea859f0ec601643678dca801306cc00d86930cde192400e822f041e08c4110822b011a17541f984c50ad60c742cd81330116190c32280970012252c48f8ed106fe0f04092819b12b60e2c934401d8fae061c42581b30a6203a48e891c3199a166c2e8801d0a6a27dc01480eb11ee272c406804f17121d8c3678058803b06cc5768029139646bc39e801d0dda1d8c367923e805330f44a88de90fe6008e36685808027003400d800b2636004c015817700524c6c02280228057004c00d800b26363cec00683850b8a49f4014c29100521f5c21a402985220ca4014805102b500a614882be804700a479d86930ed615848f781830e662de4030822717b209f493e40138016006c79d800d1096008c0bf801307ae0ccc054402980f64c6c34990148047212c00d800b1e7600343498033005200ac95c81e70e6617140c291e30086008c3dc835912c500ae00d800b0ed6212c79d8693050e0e140b087c880531dac34986870052128c23640298ac2061c425932b22e600bc25e839b2965003600d800b001a00a4018802b0be22d54147803b065207fc0ad84350356040c4f881308077006c0058029006200ac2f88b5503bd00c600d869321d100be3498f8900e61ed2014c6930275003600d800b0d263314019884b001a00a403d802f005600ec0988103051e) (ReplayFast.packedGroup 6 0xaa200acd95029246bc4e58951139a253498d81570baa134401a8103002a1604216847b009500562cd927c801b002c000800f263636540ab8013086a00140a485d509a2071c004815d02b60d0439e80790e9e1d3493a928d24fa040c1488037018600d40be8a531296254c1968c3d11fe204c76e88b1028900166ca800b038e004c000800f001210d40ae81c502b600bc0ab8005001a04c42cf9625002a138c0c480412412344420f89c11c4a4044a2f8261110203ac3cb401582b610d40178157038e167cb128649038a067407580110bb2176c40e80290f2e2704712901080231b1c2cf84cb0cde010440687050e0e27344e587a90fb6224c4a88357115e421c2c08f2d0702050c11c888e800b365421a8009001e0004009802f02ae143400581c70c9219bc0ae81c502b60d0403c87410e9e1d340068131099603ac001880b0bb60d14409806d005222c44df89b9114636644498bf7054e06bc4479163000a17ec42a400381d6167c265874d0e9e1d0439e835711ee272c87b834500da22ac01489bf1372224c48890870b0204341c08003111d00362a480108017004c0008649001e00246ca843502ba056c006814909a2175400a8157001646bc4e689cb129a30f401a8103002e04c493e803b0b3627740c4401785ae13448d789cd1126253472985d5038a056c2cf85330082403c37689130135002e0ab81490baa13440e4866f001205740ad873d00f21d3c3a6801700d21bb401d81310a66002c07880ab029a0c341a2401782ae05242ea84d102060a440618035113202144a9832d11fe01b415588c900d500560ad931b020204c47df8102801b365400781c9002600043248009086a05740ad824f002a138c0c480170bb2176c00c81310b3e482402c841f137e190c322832b11da011c40e80a7268222f400695c28033365421a8009001e0004009815b02ba005427180170ba2093c2a482cb0056064c2838529091a12c485a81f90a7d005e6ca824f0d32056c020813b0261005601786990392056c0e083a103f60e1c0818131051e132c07580ad228a02ac49e89470e0a3584479821b0539004e6ca8019026200540e380170292002421a8013031205740ad801b0bbe17740ce80eb0039006e6ca80170292006409884c9001210d4009818902ba07140ad8d691d9227344e585a90b4e366461e902b0f1e1e8c454801b1b863e642758833018e0274154814d021d00666ca8015038e003c0008009086a004c03c818902ba07140ad84db2636104c0ab80190ba2111c224846900fe061c2b0862a803335a476483931396273c1338c3d1c4a00fc73c40159b2a005c0a4800f0002002421a801300f206240ad84e302ba071400c8131099203ac00a81570a66281400d85df003a47f419589cd1396107c6cc894d1f3230f46e185a7205628e200ec4c9038a056c40e88ab0052043c4df89c51f32224c32280b1074900560ad813101d607240a481c506820fcc080810303a602b406191150612006c2ef85dd002a27344518d99215e007200ac1c502b647f400a401b9d92169c1b140198d32365426d931b00ae104c0ab829100321744224812101050066081800900f206240ad84e302ba07146b48ec9074627344e58309129a262c096803508ae1f343684017801e00046ca8009086a004c03c818902b6138c0ae81c50a1a109400b81c7033a006409880eb003600844e589cf187a262c04c8e25205642544ee85110c8a1e543d48bb8804344b4196888b184238ac7358d11133a0c242d3898b01321ea428886451321006e6b48ec90726272c2cd85a704ce262c04c84490f52191421688dd20d100662098a5a802f109400b807d04ea01da00bc69925de2482009c001001e008400b818100ea075a007c0091b2a10d40ae81c502b603e43a380230262003c0a484c9002648840f185d50b3e272c0c4804104a2254437687050e0e0c2c2c0878f085a24b4a3b847f1ed210e2009cd950012057421a80230262003c07c81d502b6004c00c814902ae057409884c90a66381c2ef8a0507961d1c0e2815b0036071c0db819d0cfa20744bf8c3d0051008620a80208037055c0ae8131029213242998e070ba2006c024813703520084030818503de4b92010c71b004a128425340139b2a00240ae8435004604c4007815b00260066271818901f218f40a484c9038a056c07589a7044648fc7a889cb137e169c2ef85dd0532125a009c3f31b2a00240ae8435004604c40078149099203e43a381d5038a056c00981c7036e06740758c291a6e19041968019133e26fc4e690110052316c01640199b3225dc15583bf0cf9004e00d80490352004c95c8061030a045412b40138e360222007cd95004604c421a800902ba03e40ea800f038e004c0ab801902b6167c26584350e8e07140db819d01d630a469b863f0c820cb401085d9103a011c01480a7137e394c4bb914509ee0fdc33e402182b6167c21a8747038a20341288041139a0c2438289770f1e0f244094019801236540ae874702b6109400c84e30142062200cc1cd08ea11ea009c0091b2a057407c800f038e14340118131086a075432483f30aa2004c26584350e8e07140ad81b7033a03ac6148d370c7e190419680190bb21f7c40e891f008600a200cc15b0b3e132c21a8747038a20341288041139a0c2438283750f46)) (q (ReplayFast.packedGroup 5 0x524268808f11261dcc03282590c7215f40058823063e47cc1a595db08fe098c058400d9b2a000c0d5800902ba056c07a9441038e001c0008435000a30940e785490bde0b2c16692dd0a4e0334340868502f21182005c60f0c12140a000c809001236540ae8003035607140ad80050cde07fc0008a4d047a19244768d9902b224244838c3d17ee2d5c680902b269a31a487b870502562192002c0090006002c00f81e51b2a056c0e281ab03ee057407c8005000e04c432494d30b3e0d744df89c1138a3c0c431863f0c8236647128869014e20bc41e88bb001a190400881a315c2003c8ad4011a4e2387c007c749027d0036382870706e900160058d9501f200240ae8003035607140ad81e5003e00340a484d1001e03d400289bf138223b46cc892512ee224c712921906aa45a468d863f0c8206540088157079628f40098557103202c445f887d0556068c3388e1e8027055c0ca80f501f205740ad86ed0e0a1c1c3368013014a0e2c46083c9095a21cc01c84068023346c8b481c502b60ecc335866d0d621bb40e3915b10fa1d2440c40059b2a002c0ad8003035600240ae80f9003e00340a484d1001e03d40fb81c503ca40ac5ab8d011dba1bb438287a30f1e22fc00881570796001431f86411066031c009921111d22d7c63c887b0ba6147a009c195034603ec3334005912653dc485800480233654005801f02b6000c0d580091a02057407c814909a2003c14480f4801f18d4ac1400d8016365407c800902ba056c00181f7035607140f2801f001a1304271818904ca2d5c31e873f137e224c7368977017e13641348ea1047e06e446d400d8016365407c800902ba056c00181f7035607140f2801f01ea309431a86ff16b202ec4df89c11b3225dc77788931c4a576c0cc84d909ae1c4c41e813e801700240018d9502b607140d581f702ba03e421a81d50e8e07fc0948a4d101e290c2728bbb0b3604c493e8102800b256407281270f2d000e0138003093a365407c8003003e00240ae815b0016117c0a484d1000a06244d38e5112fe071c0bd8157006612d4006859f0261003609881490206074c68680c3127a2d7c63c954d1ac1002e6ca80f90006007c004815d02b6001c07a84db0c6a1bfc22f814909a237a46b288911e1225fc0d0898f000a0624145817b0e7e052c78c823f11be0e7a002cc83000700246ca843502ba07140ad800f0cde00043248013000a05242ea800b0262078c0c4800301d60042005c0131b2a10d400281490baa002c0e38001001e00240ae81c502b64c6c0ab800d235e27344e58d99187a40ac76e801509c6062420d8eb1009a098440980c9065a) (ReplayFast.packedGroup 4 0x27001236540ae815b000607dc0d581c5000210d400f800b0262132c8a3859f01d626fc4dc89c51e06218c6cc891110d202b4053800d0292346c00281c704d60d440b988b1116a22a41ea80d0800b36540ad8001086a007c0058131000607dc006835d0292451c4df8e530b3e00140e480071f320de40c48d6f00ca0ce2003cd9502b6000c0fb8001086a007c00581310b3e218c006835d031a06ac8a389bf1b32052468d8f03014e02b44e2886901d6001c32481c5107a20bc45988bb02e6348c0d1400d9b2a002c09880090006056c0d58001086a007c2cf8f03015a040c04f81f7228e2714434800702ba00142f7857b0aaa163c16f81c702ee01141358cbb020d002e00280070c9236540008435003e00240ae815b000607dc0d581c52636055c005814909a200340e3826b001e2d5c88a915b137e27044e288ed1b32224c712886924322fbc68d818d054a0d4424384af0246054a007c0051b2a000421a800700164c6c0ad80090dda065c271400d9b2a001c002815b000607dc34c81f30dda3e7488a960b18d9002e2a4850a800f36540028001086a007c004815d02b6000c0fb81ab000e03d437f944116b244540e389bf1372271404f88ed1b3221a490c8199001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h27 h48 h52 h58 h59 h61 h64 h89 h93 h112 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3926,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1817,Z2427⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z4007,Z1200,Z1200⟩,(R u7 Z1962 7),Z2626⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,⟨(R u26 Z1493 26),Z4125,(R u26 Z1493 26),(R u26 Z1493 26)⟩,(R (R Z2164 u105 105) u122 122),Z2765⟩,⟨⟨Z777,Z3787,Z777,Z777⟩,(R u1 Z1659 1),(R Z2297 u61 61),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),Z3943,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,(R u112 Z2476 112)⟩,⟨⟨(R u26 Z424 26),Z3433,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u27 Z1327 27),Z4027,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨(R u6 Z641 6),Z3652,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1539 27),Z4149,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2201,Z2788⟩,⟨⟨(R u26 Z863 26),Z3829,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1716,Z2336,Z2887⟩⟩,⟨⟨⟨Z188,Z3305,Z188,Z188⟩,⟨(R u7 Z1124 7),Z3967,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R u57 Z2503 57)⟩,⟨⟨Z481,Z3495,Z481,Z481⟩,⟨(R u27 Z1383 27),Z4047,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2049,Z2697⟩,⟨⟨Z682,Z3710,Z682,Z682⟩,⟨Z1587,Z4165,Z1587,Z1587⟩,Z2238,Z2808⟩,⟨⟨Z931,Z3877,Z931,Z931⟩,Z1746,(R u112 Z2366 112),Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3331,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1170,Z3989,Z1170,Z1170⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨Z548,Z3545,Z548,Z548⟩,⟨(R (R Z1423 u90 90) u91 91),Z4107,(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,Z2121,Z2742⟩,⟨⟨(R u71 Z726 71),Z3746,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1627,(R u112 Z2262 112),Z2833⟩,⟨⟨Z982,Z3902,Z982,Z982⟩,Z1783,(R Z2404 u48 48),Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u93 Z1045 93),Z3930,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1823 u52 52),(R u112 Z2464 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z4011,Z1210,Z1210⟩,(R u7 Z1971 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨(R u26 Z1499 26),Z4129,(R u26 Z1499 26),(R u26 Z1499 26)⟩,(R (R Z2168 u105 105) u122 122),Z2770⟩,⟨⟨Z786,Z3801,Z786,Z786⟩,(R (R Z1687 u105 105) u113 113),Z2304,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u112 Z3293 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R u112 Z2482 112)⟩,⟨⟨(R u26 Z433 26),Z3441,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4031,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,Z2005,Z2685⟩,⟨⟨(R u6 Z650 6),Z3658,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1544,Z4153,Z1544,Z1544⟩,(R (R Z2219 u105 105) u123 123),Z2793⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3837,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1724,Z2348,Z2891⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u112 Z3309 112),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z3971,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2541⟩,⟨⟨(R u27 Z493 27),Z3505,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u26 Z1387 26),Z4093,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u57 Z2067 57),Z2701⟩,⟨⟨(R u7 Z695 7),Z3716,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1595,(R u112 Z2250 112),Z2812⟩,⟨⟨Z951,Z3881,Z951,Z951⟩,Z1752,(R u112 Z2371 112),Z2910⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3339,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1178,Z3993,Z1178,Z1178⟩,(R u70 Z1935 70),(R Z2590 u113 113)⟩,⟨⟨Z552,Z3563,Z552,Z552⟩,⟨(R u93 Z1456 93),Z4111,(R u93 Z1456 93),(R u93 Z1456 93)⟩,Z2128,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1636,(R u112 Z2266 112),Z2837⟩,⟨⟨Z990,Z3906,Z990,Z990⟩,Z1794,(R u112 Z2411 112),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3234 u59 59) u61 61) u64 64),Z35,Z35⟩,⟨(R u6 Z1065 6),Z3934,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,(R u112 Z2468 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3407,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1215,Z4015,Z1215,Z1215⟩,(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u93 Z609 93),Z3620,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨(R u93 Z1510 93),Z4134,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2177,Z2780⟩,⟨⟨(R u1 Z808 1),Z3809,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1698,(R (R Z2323 u105 105) u125 125),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3297,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),Z3957,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R u112 Z2486 112)⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨Z1375,Z4038,Z1375,Z1375⟩,(R Z2033 u48 48),Z2689⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u93 Z1562 93),Z4157,(R u93 Z1562 93),(R u93 Z1562 93)⟩,Z2223,Z2800⟩,⟨⟨Z902,Z3854,Z902,Z902⟩,Z1731,(R u112 Z2357 112),Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1148 71),Z3975,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2560⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3512,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨(R u26 Z1391 26),Z4098,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u57 Z2076 57),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3722,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1613 u64 64),(R u112 Z2254 112),Z2817⟩,⟨⟨(R Z973 u52 52),Z3885,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1768,Z2382,Z3052⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1187,Z3997,Z1187,Z1187⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨Z559,Z3569,Z559,Z559⟩,⟨(R u93 Z1462 93),Z4116,(R u93 Z1462 93),(R u93 Z1462 93)⟩,(R Z2138 u58 58),Z2755⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,Z1640,Z2273,Z2841⟩,⟨⟨Z998,Z3916,Z998,Z998⟩,Z1798,(R u112 Z2415 112),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1074 6),Z3938,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z377 1),Z3415,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z4022,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3641,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1522,Z4138,Z1522,Z1522⟩,(R Z2193 u59 59),Z2784⟩,⟨⟨(R u26 Z854 26),Z3825,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1705,(R (R Z2328 u105 105) u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z162,Z3301,Z162,Z162⟩,⟨(R u7 Z1116 7),Z3961,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3479,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨(R u27 (R u26 Z1379 26) 27),Z4043,(R u27 (R u26 Z1379 26) 27),(R u27 (R u26 Z1379 26) 27)⟩,(R u112 Z2042 112),Z2693⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1570,Z4161,Z1570,Z1570⟩,Z2231,Z2804⟩,⟨⟨Z911,Z3873,Z911,Z911⟩,Z1742,Z2361,Z2901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),Z3979,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,⟨Z1419,Z4102,Z1419,Z1419⟩,(R u57 Z2083 57),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3735,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1621,Z2258,Z2821⟩,⟨⟨(R Z977 u52 52),Z3897,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1775,Z2396,(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1193,Z4003,Z1193,Z1193⟩,(R u70 Z1950 70),(R Z2617 u52 52)⟩,⟨⟨Z570,Z3575,Z570,Z570⟩,⟨(R u93 (R u89 Z1471 89) 93),Z4120,(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,(R Z2143 u58 58),Z2760⟩,⟨⟨(R u112 Z769 112),Z3782,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u1 Z1650 1),Z2280,Z2846⟩,⟨⟨Z1002,Z3920,Z1002,Z1002⟩,Z1803,Z2420,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3207 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1032 93),Z3927,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R Z1820 u52 52),Z2434⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,⟨Z1202,Z4008,Z1202,Z1202⟩,(R u7 Z1965 7),Z2627⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,⟨(R u26 Z1494 26),Z4126,(R u26 Z1494 26),(R u26 Z1494 26)⟩,(R Z2165 u105 105),Z2766⟩,⟨⟨(R u112 Z778 112),Z3789,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u65 Z1670 65),(R Z2299 u61 61),Z2854⟩⟩,⟨⟨⟨Z88,(R (R Z3263 u123 123) u125 125),Z88,Z88⟩,⟨(R u70 Z1091 70),Z3944,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R u112 Z2477 112)⟩,⟨⟨Z425,Z3434,Z425,Z425⟩,⟨(R u27 Z1328 27),Z4028,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨(R u6 Z644 6),Z3653,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1540 27),Z4150,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2205,Z2790⟩,⟨⟨Z868,Z3830,Z868,Z868⟩,Z1720,Z2337,Z2888⟩⟩,⟨⟨⟨Z189,(R u112 Z3306 112),Z189,Z189⟩,⟨(R u7 Z1127 7),Z3968,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,(R u57 Z2505 57)⟩,⟨⟨(R u27 Z484 27),Z3498,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u27 Z1384 27),Z4090,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u112 Z2051 112),Z2698⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,⟨Z1589,Z4166,Z1589,Z1589⟩,Z2239,Z2809⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3878,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1748,(R u112 Z2367 112),Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3333,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1172,Z3990,Z1172,Z1172⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨Z549,Z3546,Z549,Z549⟩,⟨(R (R Z1424 u90 90) u91 91),Z4108,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,Z2122,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3749,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1628,Z2263,Z2834⟩,⟨⟨Z983,Z3903,Z983,Z983⟩,Z1784,(R Z2406 u48 48),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3931,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1824 u52 52),(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z4012,Z1212,Z1212⟩,(R u7 Z1973 7),(R Z2643 u113 113)⟩,⟨⟨Z584,Z3616,Z584,Z584⟩,⟨(R u26 Z1500 26),Z4130,(R u26 Z1500 26),(R u26 Z1500 26)⟩,(R Z2169 u122 122),Z2771⟩,⟨⟨(R u1 Z795 1),Z3803,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1693,Z2306,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3294,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1099 70),Z3954,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,(R u112 Z2483 112)⟩,⟨⟨Z434,Z3443,Z434,Z434⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4035,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,Z2011,Z2686⟩,⟨⟨(R u6 Z651 6),Z3660,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1552 27),Z4154,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R (R Z2220 u105 105) u123 123),Z2794⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3839,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1725,(R Z2351 u48 48),Z2892⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u112 Z3310 112),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z3972,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2547⟩,⟨⟨Z496,Z3508,Z496,Z496⟩,⟨(R u26 Z1388 26),Z4095,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u57 Z2070 57),Z2703⟩,⟨⟨(R u7 Z697 7),Z3718,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1609 u64 64),Z2251,Z2813⟩,⟨⟨Z952,Z3882,Z952,Z952⟩,Z1754,Z2372,Z2911⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3341,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1181,Z3994,Z1181,Z1181⟩,(R u70 Z1938 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z553,Z3564,Z553,Z553⟩,⟨(R u93 Z1457 93),Z4112,(R u93 Z1457 93),(R u93 Z1457 93)⟩,Z2130,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,Z1637,(R u112 Z2267 112),Z2838⟩,⟨⟨Z992,Z3913,Z992,Z992⟩,Z1795,(R u112 Z2412 112),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),Z3935,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1834,(R u112 Z2469 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3408,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u26 Z1280 26),Z4019,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u7 Z1978 7),Z2674⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,⟨(R u93 Z1511 93),Z4135,(R u93 Z1511 93),(R u93 Z1511 93)⟩,Z2179,Z2781⟩,⟨⟨(R Z814 u25 25),Z3817,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1699,(R Z2324 u105 105),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u112 Z3298 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z3958,Z1105,Z1105⟩,Z1866,(R u112 Z2487 112)⟩,⟨⟨Z460,Z3470,Z460,Z460⟩,⟨(R u27 (R u26 Z1376 26) 27),Z4039,(R u27 (R u26 Z1376 26) 27),(R u27 (R u26 Z1376 26) 27)⟩,(R Z2035 u48 48),Z2690⟩,⟨⟨(R u70 Z667 70),Z3668,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u93 Z1563 93),Z4158,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2225,Z2801⟩,⟨⟨(R u27 Z903 27),Z3861,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1733,(R u112 Z2358 112),Z2898⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1150 71),Z3976,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3514,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨Z1392,Z4099,Z1392,Z1392⟩,(R u57 Z2078 57),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3724,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1615,(R u112 Z2255 112),Z2818⟩,⟨⟨(R Z974 u52 52),Z3886,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1769,Z2393,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3357,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1189,Z3998,Z1189,Z1189⟩,(R u70 Z1946 70),Z2610⟩,⟨⟨Z561,Z3570,Z561,Z561⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4117,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,(R Z2140 u58 58),Z2756⟩,⟨⟨(R Z761 u48 48),Z3776,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u1 Z1644 1),Z2276,Z2843⟩,⟨⟨Z999,Z3917,Z999,Z999⟩,Z1799,(R u112 Z2416 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1076 6),Z3940,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,(R u112 Z2473 112)⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z4023,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R u26 (R Z1292 u25 25) 26) u58 58)⟩,(R u71 Z1994 71),Z2678⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨Z1523,Z4139,Z1523,Z1523⟩,(R Z2194 u59 59),Z2785⟩,⟨⟨(R u26 Z856 26),Z3826,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1707,Z2329,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,(R u112 Z3302 112),Z163,Z163⟩,⟨(R u7 Z1118 7),Z3962,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1879,(R u57 Z2497 57)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨(R u27 Z1380 27),Z4044,(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2043,Z2694⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u93 Z1575 93),Z4162,(R u93 Z1575 93),(R u93 Z1575 93)⟩,Z2232,Z2805⟩,⟨⟨(R u27 Z913 27),Z3874,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1743,Z2362,Z2902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z3980,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z534,Z3521,Z534,Z534⟩,⟨Z1420,Z4103,Z1420,Z1420⟩,Z2117,Z2729⟩,⟨⟨(R u71 Z720 71),Z3737,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1624,Z2259,Z2823⟩,⟨⟨Z978,Z3898,Z978,Z978⟩,Z1777,Z2398,Z3095⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1194,Z4004,Z1194,Z1194⟩,(R u70 Z1951 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z573,Z3577,Z573,Z573⟩,⟨(R (R u93 Z1478 93) u125 125),Z4121,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2154,Z2761⟩,⟨⟨Z771,Z3783,Z771,Z771⟩,(R u1 Z1653 1),Z2281,Z2847⟩,⟨⟨Z1003,Z3921,Z1003,Z1003⟩,Z1804,Z2422,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1034,Z3928,Z1034,Z1034⟩,Z1821,(R u112 Z2462 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z4009,Z1204,Z1204⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨Z1496,Z4127,Z1496,Z1496⟩,(R (R Z2166 u105 105) u122 122),Z2767⟩,⟨⟨(R u112 Z781 112),Z3791,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u65 Z1673 65),(R Z2301 u61 61),Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3291,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1093 70),Z3945,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,(R u112 Z2479 112)⟩,⟨⟨(R u26 Z427 26),Z3437,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u27 Z1339 27),Z4029,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨(R u6 Z647 6),Z3654,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1541 27),Z4151,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2214,Z2791⟩,⟨⟨Z884,Z3833,Z884,Z884⟩,Z1721,Z2339,Z2889⟩⟩,⟨⟨⟨Z190,(R u112 Z3307 112),Z190,Z190⟩,⟨(R u7 Z1129 7),Z3969,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,(R u57 Z2506 57)⟩,⟨⟨(R u27 Z486 27),Z3500,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u27 Z1385 27),Z4091,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u112 Z2054 112),Z2699⟩,⟨⟨(R u7 Z691 7),Z3713,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1590,Z4167,Z1590,Z1590⟩,Z2243,Z2810⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3879,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1749,(R u112 Z2368 112),Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3335,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1174,Z3991,Z1174,Z1174⟩,(R u6 Z1925 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z550,Z3547,Z550,Z550⟩,⟨(R (R Z1425 u90 90) u91 91),Z4109,(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,Z2124,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3750,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1634,Z2264,Z2835⟩,⟨⟨Z985,Z3904,Z985,Z985⟩,Z1786,(R u112 Z2409 112),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,Z3932,Z1057,Z1057⟩,(R Z1825 u52 52),(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3401,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z4013,Z1213,Z1213⟩,(R u7 Z1974 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3617,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R Z1505 u29 29),Z4131,(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2170,Z2776⟩,⟨⟨(R u1 Z802 1),Z3805,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1695,Z2311,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3295,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1100 70),Z3955,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,(R u112 Z2484 112)⟩,⟨⟨(R u26 Z437 26),Z3445,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4036,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2017,Z2687⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1553 27),Z4155,(R u27 Z1553 27),(R u27 Z1553 27)⟩,(R Z2221 u123 123),Z2796⟩,⟨⟨Z898,Z3840,Z898,Z898⟩,Z1727,(R Z2353 u48 48),Z2893⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3312,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1144 71),Z3973,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨Z507,Z3509,Z507,Z507⟩,⟨(R u26 Z1389 26),Z4096,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u57 Z2072 57),Z2706⟩,⟨⟨(R u7 Z700 7),Z3719,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1610 u64 64),Z2252,Z2814⟩,⟨⟨Z953,Z3883,Z953,Z953⟩,Z1760,Z2374,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3351,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1184,Z3995,Z1184,Z1184⟩,(R u70 Z1940 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4113,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2132,Z2753⟩,⟨⟨Z739,Z3773,Z739,Z739⟩,Z1638,(R u112 Z2268 112),Z2839⟩,⟨⟨Z994,Z3914,Z994,Z994⟩,Z1796,(R u112 Z2413 112),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1071 6),Z3936,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1835,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z370 1),Z3410,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u26 Z1281 26),Z4020,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u71 Z1988 71),Z2675⟩,⟨⟨(R u93 Z616 93),Z3633,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨(R u93 Z1516 93),Z4136,(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2181,Z2782⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1701,(R (R Z2325 u105 105) u125 125),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3299,Z141,Z141⟩,⟨Z1110,Z3959,Z1110,Z1110⟩,Z1869,(R u57 Z2490 57)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3471,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨(R u27 (R u26 Z1377 26) 27),Z4041,(R u27 (R u26 Z1377 26) 27),(R u27 (R u26 Z1377 26) 27)⟩,Z2038,Z2691⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u93 Z1564 93),Z4159,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2226,Z2802⟩,⟨⟨Z905,Z3866,Z905,Z905⟩,Z1736,(R u112 Z2359 112),Z2899⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1152 71),Z3977,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1393,Z4100,Z1393,Z1393⟩,(R u57 Z2080 57),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3729,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1619,(R u112 Z2256 112),Z2819⟩,⟨⟨(R Z975 u52 52),Z3895,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1773,Z2394,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1190,Z4001,Z1190,Z1190⟩,(R u70 Z1947 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨(R u93 (R u89 Z1466 89) 93),Z4118,(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,(R Z2141 u58 58),Z2757⟩,⟨⟨(R Z763 u48 48),Z3778,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u1 Z1647 1),Z2277,Z2844⟩,⟨⟨Z1000,Z3918,Z1000,Z1000⟩,Z1800,(R u112 Z2418 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1077 6),Z3941,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1841,(R u112 Z2474 112)⟩,⟨⟨(R Z391 u25 25),Z3425,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z4025,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R u26 (R Z1293 u25 25) 26) u58 58)⟩,(R u71 Z1997 71),Z2679⟩,⟨⟨(R u6 Z635 6),Z3644,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1533 u90 90),Z4147,(R Z1533 u90 90),(R Z1533 u90 90)⟩,(R Z2195 u59 59),Z2786⟩,⟨⟨Z858,Z3827,Z858,Z858⟩,Z1710,Z2334,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z164,Z3303,Z164,Z164⟩,⟨(R u7 Z1120 7),Z3965,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u57 Z2499 57)⟩,⟨⟨(R u27 Z477 27),Z3489,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u27 Z1381 27),Z4045,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u112 Z2045 112),Z2695⟩,⟨⟨(R u70 Z677 70),Z3707,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u93 Z1576 93),Z4163,(R u93 Z1576 93),(R u93 Z1576 93)⟩,Z2233,Z2806⟩,⟨⟨(R u27 Z916 27),Z3875,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1744,Z2363,Z2903⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,Z3981,Z1158,Z1158⟩,(R u6 Z1920 6),Z2579⟩,⟨⟨Z537,Z3524,Z537,Z537⟩,⟨Z1421,Z4104,Z1421,Z1421⟩,Z2118,Z2730⟩,⟨⟨(R u71 Z721 71),Z3739,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1625,(R u112 Z2260 112),Z2824⟩,⟨⟨Z979,Z3900,Z979,Z979⟩,Z1778,Z2399,Z3096⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,Z4005,Z1196,Z1196⟩,Z1952,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,⟨Z1481,Z4122,Z1481,Z1481⟩,Z2158,Z2762⟩,⟨⟨(R u112 Z772 112),Z3784,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u1 Z1655 1),Z2285,Z2849⟩,⟨⟨Z1004,Z3922,Z1004,Z1004⟩,Z1810,Z2424,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3210 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1039 93),Z3929,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1822 u52 52),(R u112 Z2463 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z4010,Z1207,Z1207⟩,(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨Z1497,Z4128,Z1497,Z1497⟩,(R (R Z2167 u105 105) u122 122),Z2768⟩,⟨⟨(R u112 Z784 112),Z3792,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u65 Z1679 65),(R Z2302 u61 61),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1095 70),Z3946,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R u112 Z2481 112)⟩,⟨⟨(R u26 Z431 26),Z3439,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4030,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u71 Z2004 71),Z2684⟩,⟨⟨(R u6 Z648 6),Z3656,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1543,Z4152,Z1543,Z1543⟩,(R (R Z2217 u105 105) u123 123),Z2792⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3835,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1722,Z2346,Z2890⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3308,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),Z3970,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2511⟩,⟨⟨(R u27 Z490 27),Z3501,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u26 Z1386 26),Z4092,(R u26 Z1386 26),(R u26 Z1386 26)⟩,Z2060,Z2700⟩,⟨⟨(R u7 Z694 7),Z3715,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1592,(R Z2248 u48 48),Z2811⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3880,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1751,(R u112 Z2369 112),Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3337,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1176,Z3992,Z1176,Z1176⟩,Z1926,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z551,Z3550,Z551,Z551⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4110,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,Z2126,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1635,Z2265,Z2836⟩,⟨⟨Z988,Z3905,Z988,Z988⟩,Z1789,(R u112 Z2410 112),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,(R u112 Z2467 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3403,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z4014,Z1214,Z1214⟩,(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3619,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R u93 Z1509 93),Z4133,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2175,Z2777⟩,⟨⟨(R u1 Z804 1),Z3806,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1696,Z2317,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u112 Z3296 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1102 70),Z3956,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1854,(R u112 Z2485 112)⟩,⟨⟨(R u26 Z440 26),Z3446,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4037,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,Z2023,Z2688⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1558 u29 29),Z4156,(R Z1558 u29 29),(R Z1558 u29 29)⟩,(R (R Z2222 u105 105) u123 123),Z2797⟩,⟨⟨(R u27 Z900 27),Z3841,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1730,(R u112 Z2356 112),Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1146 71),Z3974,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3510,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨(R u26 Z1390 26),Z4097,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u57 Z2074 57),Z2712⟩,⟨⟨(R u7 Z701 7),Z3721,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1612 u64 64),Z2253,Z2815⟩,⟨⟨Z972,Z3884,Z972,Z972⟩,Z1763,Z2380,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3352,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1186,Z3996,Z1186,Z1186⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4114,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2135,Z2754⟩,⟨⟨Z745,Z3774,Z745,Z745⟩,Z1639,Z2269,Z2840⟩,⟨⟨Z996,Z3915,Z996,Z996⟩,Z1797,(R u112 Z2414 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),Z3937,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R u112 Z2471 112)⟩,⟨⟨(R u1 Z373 1),Z3412,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u26 (R Z1290 u25 25) 26),Z4021,(R u26 (R Z1290 u25 25) 26),(R u26 (R Z1290 u25 25) 26)⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨(R u93 Z622 93),Z3635,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨(R u93 Z1517 93),Z4137,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R Z2191 u59 59),Z2783⟩,⟨⟨(R u26 Z847 26),Z3824,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1704,(R (R Z2327 u105 105) u125 125),(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z161,(R u112 Z3300 112),Z161,Z161⟩,⟨(R u7 Z1113 7),Z3960,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3472,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨(R u27 (R u26 Z1378 26) 27),Z4042,(R u27 (R u26 Z1378 26) 27),(R u27 (R u26 Z1378 26) 27)⟩,(R u112 Z2039 112),Z2692⟩,⟨⟨(R u70 Z670 70),Z3671,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1569,Z4160,Z1569,Z1569⟩,Z2227,Z2803⟩,⟨⟨(R u27 Z907 27),Z3868,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1741,Z2360,Z2900⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),Z3978,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨Z1418,Z4101,Z1418,Z1418⟩,(R u57 Z2081 57),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1620,Z2257,Z2820⟩,⟨⟨(R Z976 u52 52),Z3896,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1774,Z2395,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,Z4002,Z1191,Z1191⟩,(R u70 Z1949 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨(R u93 Z1468 93),Z4119,(R u93 Z1468 93),(R u93 Z1468 93)⟩,(R Z2142 u58 58),Z2758⟩,⟨⟨Z766,Z3780,Z766,Z766⟩,(R u1 Z1649 1),Z2278,Z2845⟩,⟨⟨Z1001,Z3919,Z1001,Z1001⟩,Z1801,Z2419,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1086 70),Z3942,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1842,(R u112 Z2475 112)⟩,⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),Z4026,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1534,Z4148,Z1534,Z1534⟩,(R Z2196 u59 59),Z2787⟩,⟨⟨(R u26 Z860 26),Z3828,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1715,Z2335,Z2886⟩⟩,⟨⟨⟨Z187,(R u112 Z3304 112),Z187,Z187⟩,⟨(R u7 Z1122 7),Z3966,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨(R u27 Z480 27),Z3491,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u27 Z1382 27),Z4046,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u112 Z2048 112),Z2696⟩,⟨⟨(R u70 Z679 70),Z3708,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1585 u91 91),Z4164,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2237,Z2807⟩,⟨⟨Z921,Z3876,Z921,Z921⟩,Z1745,Z2365,Z2904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,Z3982,Z1163,Z1163⟩,(R u6 Z1921 6),Z2580⟩,⟨⟨Z538,Z3525,Z538,Z538⟩,⟨(R (R Z1422 u90 90) u91 91),Z4106,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,Z2119,Z2736⟩,⟨⟨(R u71 Z723 71),Z3742,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1626,(R u112 Z2261 112),Z2829⟩,⟨⟨Z981,Z3901,Z981,Z981⟩,Z1780,Z2401,Z3097⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1198,Z4006,Z1198,Z1198⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,⟨(R u26 Z1492 26),Z4123,(R u26 Z1492 26),(R u26 Z1492 26)⟩,Z2161,Z2764⟩,⟨⟨(R u112 Z775 112),Z3786,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u1 Z1656 1),Z2287,Z2850⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z3925,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1814,Z2425,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
