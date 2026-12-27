import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 6241820693) (lf 16040927409)) (node (node (lf 100066162573463) (lf 139653681234026) (lf 100066162573463) (lf 100066162573463)) (lf 101717107974297) (lf 139103322218701) (lf 139104060407996)) (node (lf 123705863954585) (lf 105015911309487) (lf 59930162274341) (lf 3195157)) (node (lf 89464347826477860678582308) (lf 120410416455883) (lf 131407546245291) (lf 3309935))) (node (node (node (lf 385055) (lf 123157785346106) (lf 385055) (lf 385055)) (lf 12148170899) (lf 696345) (lf 811091)) (node (lf 1269787) (lf 34638710399003) (lf 8523604059) (lf 1153061708850118846)) (node (lf 15235113123) (lf 5033746499) (lf 13208364209916567371846) (lf 3309867)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 68726792478797) (lf 3219847))) (node (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 122610379350171) (lf 16577781943)) (node (lf 4093878299) (lf 855787295844221082) (lf 123710025212113) (lf 141304224751841)) (node (lf 99517413531813) (lf 117111747289283) (lf 57731273498665) (lf 3440955)) (node (lf 4094009381) (lf 14966989007) (lf 16980484269) (lf 116558433779736))) (node (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 68725987057741) (lf 8255266907)) (node (lf 4228112411) (lf 139100906021037) (lf 7181492323) (lf 3383707)) (node (lf 127004935774371) (lf 14027382981) (lf 16712016101) (lf 3318163)) (node (lf 3154468903) (lf 1728595) (lf 16040911055) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 11879686313) (lf 990909030104334484) (lf 15906709713)) (node (lf 88520954929301) (lf 136901614297241) (lf 9298167940976811344076) (lf 14093889002893577404510)) (node (lf 123156108116120) (lf 140200551866527) (lf 13134568226422339960868) (lf 3162395)) (node (lf 101716168335497) (lf 120410416439491) (lf 131407411962027) (lf 3391859))) (node (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 6510256153) (lf 2023651)) (node (lf 10404368998033204142098) (lf 94905178124558541550665754) (lf 123710025195727) (lf 2105473)) (node (lf 55528088969251) (lf 15235326147) (lf 128108608643239) (lf 3375413)) (node (lf 129204227498147) (lf 14027432133) (lf 13429720636300764741676) (lf 3441021))) (node (node (node (lf 29138736029715) (lf 128657088397396) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835947542) (lf 999920078253867210) (lf 140754200477928)) (node (lf 6241624093) (lf 1548349) (lf 141302345474209) (lf 3162371)) (node (lf 810742502202319010) (lf 15369674949) (lf 136904835916005) (lf 3350935)) (node (lf 11611234469) (lf 16040714443) (lf 69826438324327) (lf 126454038577176))) (node (node (node (lf 954862087519248530) (lf 139653010145376) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772813353) (lf 123709890978005) (lf 68726792364093)) (node (lf 10805829787) (lf 851282596235411612) (lf 15504023779) (lf 3195149)) (node (lf 100617059360931) (lf 15638077637) (lf 16712016041) (lf 3391845)) (node (lf 7449468967) (lf 680003) (lf 140203773485287) (lf 138549740404776)))) (node (node (node (node (lf 17716936713) (lf 126456051843126) (lf 17716936713) (lf 17716936713)) (lf 3959857203) (lf 120960574849172) (lf 17248690353)) (node (lf 101715631349909) (lf 136901614182553) (lf 9298154428528259072156) (lf 141304358953183)) (node (lf 6644129827) (lf 1144019321196298414) (lf 1062977070778040516) (lf 3227941)) (node (lf 101716705222793) (lf 981897982156300482) (lf 1071986469458690218) (lf 3252619))) (node (node (node (lf 5570207763) (lf 1785946) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782372) (lf 51133398278171) (lf 1859763)) (node (lf 120409073885339) (lf 105016045559963) (lf 140202833862815) (lf 70926889590881)) (node (lf 55528894341157) (lf 14161633475) (lf 9076870068535266394310) (lf 3522869)) (node (lf 129205167055019) (lf 15906480325) (lf 15906726061) (lf 3408255))) (node (node (node (lf 10182981046451145187346) (lf 123159932829786) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 105015777091735) (lf 999919527894007962) (lf 140754200363192)) (node (lf 14832345243) (lf 68723570860077) (lf 9445746397716005126304) (lf 3227907)) (node (lf 1026919682631073957) (lf 6912794691) (lf 1908967) (lf 3195211)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 69826438291535) (lf 139648178307096))) (node (node (node (lf 3691241495) (lf 138553766936676) (lf 3691241495) (lf 3691241495)) (lf 66524279136297) (lf 121510733455565) (lf 14020088513050138345532)) (node (lf 10671579287) (lf 1135011022027194524) (lf 15772475619) (lf 3326221)) (node (lf 819750800968704162) (lf 114362498449544) (lf 67627415085163) (lf 3359079)) (node (lf 12819243183) (lf 14698586323) (lf 140203773452495) (lf 1474612)))) (node (node (node (node (lf 1417373) (lf 139650191573046) (lf 1417373) (lf 1417373)) (lf 3959840787) (lf 5570617367) (lf 1153052362329948336)) (node (lf 828750302635278484) (lf 1116994424628641944) (lf 69825498701915) (lf 140204310388927)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 1062977070777794724) (lf 3457321)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 1941613) (lf 3449251))) (node (node (node (lf 12013707411) (lf 1917034) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 104576584816600607743361050) (lf 16712130791)) (node (lf 120409073868947) (lf 105015911276699) (lf 1144037465621381278) (lf 17249067257)) (node (lf 125905424130211) (lf 1459212463857246274) (lf 9076870068535266164902) (lf 3522871)) (node (lf 3020251173) (lf 6375989319) (lf 16980484325) (lf 98966247473176))) (node (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (lf 135802505322663) (lf 68725718605909) (lf 8389615675)) (node (lf 12684861589) (lf 11658900734477227884572) (lf 6913040483) (lf 3416479)) (node (lf 56628003282983) (lf 15503777987) (lf 15638257833) (lf 3391835)) (node (lf 15906349229) (lf 15101206735) (lf 17114718443) (lf 1376296))) (node (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 139103053766813) (lf 140754468831452)) (node (lf 14966579351) (lf 69823216705567) (lf 15772442787) (lf 3260687)) (node (lf 1035927981531652258) (lf 1663051) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 16040452267) (lf 14698569875) (lf 17248936173) (lf 125356405981236))))) (node (node (node (node (node (lf 548883) (lf 139650057355316) (lf 548883) (lf 548883)) (lf 167129056133164) (lf 121510330785989) (lf 17248936145)) (node (node (lf 100066162565266) (lf 138555109113976) (lf 100066162565266) (lf 100066162565266)) (lf 136901614297269) (lf 139103322218653) (lf 1153060608667254972)) (node (lf 123705863938201) (lf 105015911309471) (lf 13134568226422340206660) (lf 3227925)) (node (lf 89464347826477860678565896) (lf 120410282221763) (lf 130307900334251) (lf 3342703))) (node (node (node (lf 148439304618014) (lf 125356808634426) (lf 148439304618014) (lf 148439304618014)) (lf 12550856883) (lf 991329) (lf 811059)) (node (lf 50031738724379) (lf 33539064487963) (lf 69825364451407) (lf 1153061708849987774)) (node (lf 8338730055520019054755) (lf 6644392003) (lf 13208364209916567371814) (lf 3178801)) (node (lf 102816082665643) (lf 13758980293) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (lf 846777897163456660) (lf 121510733373595) (lf 1144050661371723958)) (node (lf 6241361947) (lf 855787295844155546) (lf 141302345490653) (lf 17249050849)) (node (lf 125905692598437) (lf 125908377182403) (lf 66527500754985) (lf 3178813)) (node (lf 7315234853) (lf 16040730831) (lf 139104127590605) (lf 119856968712216))) (node (node (node (lf 117110136348821) (lf 128657893703776) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 68725987057693) (lf 8255266875)) (node (lf 4228112407) (lf 139100906021021) (lf 6913024067) (lf 3211529)) (node (lf 100617059377319) (lf 15637995717) (lf 136904835899561) (lf 3514795)) (node (lf 4228243499) (lf 696403) (lf 16040911023) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (lf 97318457409704) (lf 120960574963860) (lf 17248919729)) (node (lf 84122774184073) (lf 101716973658265) (lf 8265136760400524181660) (lf 14093889002893577404478)) (node (lf 2885984291) (lf 140200551833775) (lf 128108474425541) (lf 3195163)) (node (lf 128105521160359) (lf 129206509461699) (lf 131407411765419) (lf 3424627))) (node (node (node (lf 13825851550) (lf 138550948364346) (lf 13825851550) (lf 13825851550)) (lf 12550824083) (lf 8120868889) (lf 2023635)) (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 140202833862875) (lf 70927023841401)) (node (lf 55528894275619) (lf 13624729795) (lf 131407143526599) (lf 3391797)) (node (lf 129205167038635) (lf 14832771277) (lf 15906726117) (lf 3539325))) (node (node (node (lf 46732801122323) (lf 136353669906516) (lf 46732801122323) (lf 46732801122323)) (lf 11437233557518980268054) (lf 999920078253867162) (lf 1153058410315186360)) (node (lf 10805813403) (lf 33539064504365) (lf 1153045214564942032) (lf 3187075)) (node (lf 1026915284316102818) (lf 125908377247941) (lf 15638257893) (lf 3547567)) (node (lf 12684992683) (lf 14966972615) (lf 61030076833839) (lf 128653061865496))) (node (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 123709890977997) (lf 14020102025499227553884)) (node (lf 10805829783) (lf 1135011022429913260) (lf 15772459235) (lf 3244301)) (node (lf 127005338427555) (lf 14027366537) (lf 1908905) (lf 3424613)) (node (lf 7449600047) (lf 679955) (lf 131407411994799) (lf 139649252048936)))) (node (node (node (node (lf 11342651529) (lf 128655075131446) (lf 11342651529) (lf 11342651529)) (lf 3557187619) (lf 778311) (lf 1153052362330144976)) (node (lf 101715094446217) (lf 833265998702641304) (lf 9298167940976408625308) (lf 141304358953151)) (node (lf 11208532131) (lf 1144019321196298398) (lf 1062977070778040484) (lf 3309861)) (node (lf 8560118009301034123428) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3375481))) (node (node (node (lf 5570256915) (lf 1835104) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608782356) (lf 104576584825608357357961290) (lf 1728691)) (node (lf 102815008776339) (lf 103916399648923) (lf 140202699612367) (lf 141304359002361)) (node (lf 10773348923201055662114) (lf 15235375299) (lf 9076870068535266394278) (lf 3359031)) (node (lf 129205167022243) (lf 15906611405) (lf 139104127639781) (lf 3441023))) (node (node (node (lf 86321931657363) (lf 125358956118106) (lf 86321931657363) (lf 86321931657363)) (lf 135802102669479) (lf 1810525) (lf 8523849851)) (node (lf 10805813397) (lf 68723570860061) (lf 1153045214564843680) (lf 3260675)) (node (lf 1368103) (lf 6912860231) (lf 15638257833) (lf 3359063)) (node (lf 15906250925) (lf 14027448525) (lf 69826438291503) (lf 98967321215016))) (node (node (node (lf 10256632915856673923090) (lf 139653278580836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 66524279136281) (lf 139103053766869) (lf 14020102025498287898684)) (node (lf 12819095707) (lf 1564735) (lf 15504007363) (lf 3162383)) (node (lf 1035923583082487970) (lf 127556637982856) (lf 59930565173291) (lf 3408231)) (node (lf 16040468655) (lf 14295916739) (lf 140203773452463) (lf 116560312827956)))) (node (node (node (node (lf 1679517) (lf 1523770) (lf 1679517) (lf 1679517)) (lf 12282405043) (lf 1540282755110715414) (lf 1153052362061512880)) (node (lf 828746454143238280) (lf 1116994424494424216) (lf 8523620447) (lf 140204310257855)) (node (lf 12013854883) (lf 1597507) (lf 1892455) (lf 3522857)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 68726792478821) (lf 3473785))) (node (node (node (lf 14161191059) (lf 2031736) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 104576584825607806998102042) (lf 16712130743)) (node (lf 837756402579759250) (lf 105015911211163) (lf 1144036915530023070) (lf 141304358969569)) (node (lf 99517413499043) (lf 13758931139) (lf 9076870067985174806694) (lf 3211577)) (node (lf 7315234859) (lf 7449731143) (lf 15906676941) (lf 100065759117336))) (node (node (node (lf 117110136283283) (lf 138553095848026) (lf 117110136283283) (lf 117110136283283)) (lf 7010591510958326464662) (lf 68725718605901) (lf 8523833451)) (node (lf 14832345237) (lf 103916399665325) (lf 7181475939) (lf 3449251)) (node (lf 56628540153895) (lf 15503843527) (lf 16712016101) (lf 3440987)) (node (lf 8707709976289488486564) (lf 1712333) (lf 16040943823) (lf 116559507521576))) (node (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 123709890928845) (lf 140754468831420)) (node (lf 14966841503) (lf 69823216672815) (lf 8634112179769926238370) (lf 3293455)) (node (lf 1384489) (lf 58829979623499) (lf 109412288167125515646877738) (lf 3391851)) (node (lf 12819226791) (lf 1744981) (lf 16040960209) (lf 126455917625396))))) (node (node (node (node (node (lf 548899) (lf 102266795671606) (lf 548899) (lf 548899)) (lf 11879702701) (lf 121510330671253) (lf 17248936113)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 139103053717709) (lf 2089087)) (node (lf 88521290514584) (lf 140200551866551) (lf 13134568226422340206628) (lf 3277077)) (node (lf 101716168335525) (lf 129206375243971) (lf 130307900137643) (lf 3482023))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 794649) (lf 679987)) (node (lf 50031738707987) (lf 34638576115755) (lf 69825364451359) (lf 1153061708313116862)) (node (lf 1351717) (lf 13356277955) (lf 13208337187768711561254) (lf 3211569)) (node (lf 129204361732267) (lf 14832738507) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 122610245066907) (lf 2039929)) (node (lf 4093878293) (lf 846779546229620890) (lf 141302345490641) (lf 17249018081)) (node (lf 125906229469349) (lf 14295867589) (lf 66527500738601) (lf 3277119)) (node (lf 7315365933) (lf 13893198023) (lf 9298226494919463764140) (lf 123155503644696))) (node (node (node (lf 810733705035423890) (lf 136354475212896) (lf 810733705035423890) (lf 810733705035423890)) (lf 9076653868811560468630) (lf 68725718556701) (lf 8255135803)) (node (lf 6375596055) (lf 139100905971885) (lf 6913024035) (lf 3227913)) (node (lf 127005338443943) (lf 13356277897) (lf 15638241449) (lf 3195235)) (node (lf 7449468971) (lf 6107603027) (lf 17114718415) (lf 128654135607336)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 117112082825364) (lf 17248886993)) (node (lf 101715094462601) (lf 136901614280873) (lf 9298167940976811344028) (lf 14093889002893577273406)) (node (lf 6644080675) (lf 140200551833759) (lf 130307766132933) (lf 3244315)) (node (lf 101716705222821) (lf 129207314800843) (lf 129207851638955) (lf 3473779))) (node (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 8120967193) (lf 2023603)) (node (lf 120407194837147) (lf 105016045559987) (lf 123710025195679) (lf 70927023841377)) (node (lf 29140078370853) (lf 14161600707) (lf 131407143526567) (lf 3424565)) (node (lf 102816082649251) (lf 15906513101) (lf 16980484331) (lf 3359103))) (node (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835849238) (lf 999920078253801626) (lf 140754200477880)) (node (lf 10537361557) (lf 33539064504349) (lf 1013431976714698912) (lf 3195139)) (node (lf 1026919682362613922) (lf 1026937276964839618) (lf 128108608659625) (lf 3227973)) (node (lf 15906218155) (lf 16040714439) (lf 69826438324303) (lf 136349643374616))) (node (node (node (lf 3691192343) (lf 128658162139236) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 139103322218715) (lf 14020102025499227553852)) (node (lf 12819112095) (lf 1135011022429913244) (lf 15369789635) (lf 3260685)) (node (lf 127005875298467) (lf 15637979273) (lf 16712016041) (lf 3457381)) (node (lf 11879702699) (lf 6107586627) (lf 140203773485263) (lf 100067638165556)))) (node (node (node (node (lf 11275534473) (lf 136351656640566) (lf 11275534473) (lf 11275534473)) (lf 3557187603) (lf 581655) (lf 1153052362330144944)) (node (lf 101715631349897) (lf 1116994424628740264) (lf 1826911) (lf 141304358756543)) (node (lf 11476967587) (lf 1144019321196232862) (lf 1044961022799544484) (lf 3309863)) (node (lf 8560081976655523119240) (lf 1679437) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 11363446580124630417428) (lf 104576584825608357357961242) (lf 135255098540210)) (node (lf 120407194820755) (lf 103916399583387) (lf 140202699612319) (lf 17249067261)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 8781695141208057757862) (lf 3408183)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 99516071190675) (lf 126458467762266) (lf 99516071190675) (lf 99516071190675)) (lf 105015642841239) (lf 53332555817045) (lf 8389615723)) (node (lf 12684894365) (lf 68723570810925) (lf 1153045214430625952) (lf 3293443)) (node (lf 30239321546787) (lf 1468229558850871362) (lf 16712016103) (lf 3424599)) (node (lf 12684992677) (lf 15101206735) (lf 13503516619794991923246) (lf 100066832859176))) (node (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 121510733455517) (lf 141304224653501)) (node (lf 14966579355) (lf 69823216705591) (lf 15504007331) (lf 3211535)) (node (lf 1035927981128999074) (lf 127557309087880) (lf 61030076801099) (lf 3424615)) (node (lf 11745452199) (lf 14295916691) (lf 9372022478413690945710) (lf 119858847760436)))) (node (node (node (node (lf 1679533) (lf 116560715481146) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 794709) (lf 1153051262549885104)) (node (lf 828750302635278472) (lf 1531963) (lf 69825498701903) (lf 140203773386943)) (node (lf 15235080355) (lf 4765294659) (lf 61029942616163) (lf 3162411)) (node (lf 1400875) (lf 7315497029) (lf 59930565189709) (lf 3539321))) (node (node (node (lf 10403111059) (lf 2064508) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 122610379350227) (lf 17114783975)) (node (lf 981871590655615122) (lf 102816351084699) (lf 1843297) (lf 17249067233)) (node (lf 125905692565667) (lf 14295802051) (lf 1908841) (lf 3359035)) (node (lf 4094042157) (lf 14027448523) (lf 15906676909) (lf 102264782405656))) (node (node (node (lf 99516339658901) (lf 139652607492186) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925158) (lf 68725718605853) (lf 8523833435)) (node (lf 14832607389) (lf 103916399665309) (lf 6778806339) (lf 3482023)) (node (lf 10847144912193109418018) (lf 127007486173379) (lf 1908965) (lf 3490139)) (node (lf 4228259887) (lf 15101206733) (lf 16040943791) (lf 119858042454056))) (node (node (node (lf 86871620378770) (lf 136355146301546) (lf 86871620378770) (lf 86871620378770)) (lf 11511308765289750265880) (lf 139103322218709) (lf 140754468700348)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 1876069) (lf 3326223)) (node (lf 31338833174565) (lf 58829979639883) (lf 109412288176132714901618730) (lf 3342701)) (node (lf 16040452263) (lf 51132995624981) (lf 16040960177) (lf 128654940913716))))) (node (node (node (node (node (lf 141841429446674) (lf 1490998) (lf 141841429446674) (lf 141841429446674)) (lf 11879702697) (lf 120960574963908) (lf 17248919785)) (node (node (lf 3825410069) (lf 139654889193596) (lf 3825410069) (lf 3825410069)) (lf 136901614297257) (lf 139103053717661) (lf 70927023726655)) (node (lf 123156108132508) (lf 140200551866543) (lf 13134550210374361710628) (lf 3277079)) (node (lf 101716705222823) (lf 129207314784459) (lf 131407411962059) (lf 3359091))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 991257) (lf 1666398938913718322)) (node (lf 10404224882845128286226) (lf 94905178124558541550665770) (lf 8523603999) (lf 1148553160883421374)) (node (lf 29139809902627) (lf 13624713411) (lf 13208364209916567142438) (lf 3309873)) (node (lf 102815948431523) (lf 15906480331) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 11437260579666835947558) (lf 122610245001371) (lf 1693423836756508728)) (node (lf 6241361941) (lf 855786745484361882) (lf 141302345490593) (lf 1157564759124410592)) (node (lf 125906229502117) (lf 15369609413) (lf 15638257893) (lf 3309887)) (node (lf 11879686315) (lf 14966972619) (lf 1957999) (lf 125354526933016))) (node (node (node (lf 954848893111279762) (lf 138553498501216) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515577) (lf 105180088500219139439820828) (lf 2072701)) (node (lf 6375858207) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3178765)) (node (lf 127005875314855) (lf 14027382921) (lf 2040041) (lf 3375461)) (node (lf 4228243495) (lf 745555) (lf 17114718383) (lf 136350717116456)))) (node (node (node (node (lf 13020446866) (lf 125356540198966) (lf 13020446866) (lf 13020446866)) (lf 3691421747) (lf 990909030104334484) (lf 17248886961)) (node (lf 88520954912905) (lf 136901614280857) (lf 9298167940976811278492) (lf 14093884496544365527102)) (node (lf 2886000675) (lf 860289795624386718) (lf 128108474179749) (lf 3277083)) (node (lf 128105521160357) (lf 129207314768067) (lf 1071986469458690250) (lf 3539315))) (node (node (node (lf 1812111379) (lf 1736788) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 1794139) (lf 1859795)) (node (lf 102814874558611) (lf 105016045559979) (lf 140202833862863) (lf 70927023808609)) (node (lf 55528894308389) (lf 15235342531) (lf 131407143297191) (lf 3473717)) (node (lf 129204361715875) (lf 14832738501) (lf 15906726093) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 990912328639266970) (lf 136905708339384)) (node (lf 12684861595) (lf 68723570860085) (lf 1153045214564941984) (lf 3219847)) (node (lf 1026919682631049378) (lf 1630279) (lf 16712016103) (lf 3227975)) (node (lf 11879686309) (lf 16040845519) (lf 69826438324271) (lf 138548666662936))) (node (node (node (lf 3691175955) (lf 136354743648356) (lf 3691175955) (lf 3691175955)) (lf 31339772715033) (lf 123709890977949) (lf 14020102025499227422780)) (node (lf 14966595743) (lf 1135011022429847708) (lf 15369789603) (lf 3293453)) (node (lf 127005875364007) (lf 127557309087940) (lf 1925227) (lf 3539301)) (node (lf 11879702695) (lf 6107586579) (lf 140203773485231) (lf 102266661453876)))) (node (node (node (node (lf 147339658756124) (lf 138550679928886) (lf 147339658756124) (lf 147339658756124)) (lf 3959873587) (lf 6376022087) (lf 1071986469257216176)) (node (lf 720660063086346376) (lf 1116994424628740248) (lf 6510338139) (lf 140204310388959)) (node (lf 12013838499) (lf 1144019320927797406) (lf 1062975421309026468) (lf 3408169)) (node (lf 8560118005452542083208) (lf 6241755211) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 104576584825608357357895706) (lf 17114800375)) (node (lf 120409073901723) (lf 105015911276715) (lf 1008928926708908190) (lf 141304359002337)) (node (lf 99517145063587) (lf 1613893) (lf 9076843046387410583718) (lf 3424567)) (node (lf 1053937981860438178) (lf 7449731147) (lf 139104127639725) (lf 92369177608216))) (node (node (node (lf 117108257235091) (lf 128657491050586) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 68725987057755) (lf 8389615707)) (node (lf 14832378013) (lf 68723570810909) (lf 1859683) (lf 3350935)) (node (lf 56627600613411) (lf 13893165251) (lf 136904835915945) (lf 3359067)) (node (lf 15906218149) (lf 1712335) (lf 16040943847) (lf 102265856147496))) (node (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119913) (lf 139103053766861) (lf 141304224522429)) (node (lf 12819095703) (lf 69823216705583) (lf 15772442819) (lf 3244303)) (node (lf 1035927981531660455) (lf 127557309071496) (lf 109412288176133265261609034) (lf 3457383)) (node (lf 12819226795) (lf 14698569923) (lf 16040960233) (lf 123157382692916)))) (node (node (node (node (lf 13691617436) (lf 119859250413626) (lf 13691617436) (lf 13691617436)) (lf 12148170915) (lf 991317) (lf 1007667)) (node (lf 828750302635262088) (lf 34638710399019) (lf 69825498701855) (lf 1153061708850118878)) (node (lf 12013887651) (lf 5570601027) (lf 61029808365607) (lf 3195179)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 59930565189677) (lf 3187075))) (node (node (node (lf 14161207443) (lf 2080894) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 122610379350219) (lf 17114783927)) (node (lf 1946378261) (lf 855787295844221098) (lf 6510338141) (lf 17249050873)) (node (lf 125906229436579) (lf 15369543875) (lf 66527500755045) (lf 3391803)) (node (lf 7315267629) (lf 14027448519) (lf 16980484301) (lf 1245208))) (node (node (node (lf 117108525703317) (lf 125359358771296) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925142) (lf 68725987057749) (lf 8523833403)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 6778806307) (lf 3547567)) (node (lf 100616656707747) (lf 126457663250626) (lf 15638241449) (lf 3277149)) (node (lf 7449485359) (lf 1843409) (lf 17114718439) (lf 123156577386536))) (node (node (node (lf 100065759912082) (lf 138554169589866) (lf 100065759912082) (lf 100065759912082)) (lf 101717107974313) (lf 123709890928797) (lf 1153060608667254972)) (node (lf 123705863954589) (lf 11732412989545260630046) (lf 59930162520101) (lf 3178773)) (node (lf 89462576903014139050622984) (lf 12175256455500821782594) (lf 131407546245323) (lf 3285391)) (node (lf 16040583343) (lf 46734814781461) (lf 17248936169) (lf 136351522422836))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a396c7990e591bd63d3877a8dd3194c51185cd00461bd43d086e9143e168c2d08016945703d41604a298b5e16c400f4a2783560afa379c6f3004528960e681b69447118c510c2d70cdd287e336866b05ae0b542308016943b07ac0f482469437031c11946ef802e1d843774a1988ae210250bc4270f812856329866c8d9b1b34003495192a20afa509c01706721bac3a6c7910e9928462b68650941f04540a74a0d8236046415f4a0b80260272504c65708ae19aa503c01306ed28160e482be940717243444a0183660afa4ffc3e7108127f61a3851093f70b1c15f80cf117525262de89489323010c4c849f982ce09723bac7990eea148a4fbc21705ea0aa24fac16d04c927ce1f884730cfa25fc189c44903b2033c472801e86230d6c29b426386260094188425b84c618b412d493b8c8224ea3c2c785046127c62438485003d27be2408483003d27b607d8314923b18dc48e49eb847e08ec06c806693d31e2431349e78d72247a4f2c5e7060e1a824f1c2070bce186a4f0c55b0a31277e108820f1009243e097890f12ad0cc6225844d06620e4a43ac4d909b621d2379c79f0de5243e487823093bb0c9c1c949db81b2228a383c0d9081501ce01180730df21dfc38349d9842208c24ebc6550b3619aa4eac6531309274e329866a93a3175c29849cf8bd21a7a4e6c2230c691dae3cc876a9397156c32749c989b215044cf474b89c217244cc47398e961ce24e3c65b0d1527162c682c69387010405d49c189d2086c31a490d921a1a2248fc639123d26564ca8688937f058429949219242191a4dec2f304b926ee275863493730e442ca49b78aba25024dac4db0a091bde37b80229317002c05c898a8ef31de42bc49b38cb20b3c33746978d2e163a4d8c3050d4126be354892e935b1dc43d149ab92ba19ba4d4c66b12ba1a224d3c0a10869269617986a09343011c4d049a3852a018414c49a1866e10324c8c9910c69255e09788f68e67255c399499f825e141a4cec589058d266e2cc85029333056c29146d982b6189c29186d90f11265e3d987378f321cda4cac7b313271e643ba49918012002c27d498f91ba14124c6c16d0a75262e1c98450931313ec31a49878b9214824c2c49b0d11226644c876a9307172429149818b3619c2458c6550b3619b2366c7a10d991b9e45880228d971b9c00b46c98d961b223c0c0230baa1bec3b0878085db0c9c1d1834c85d70bb400c82ea92ff0fc4225497d8cfa19ec24388a292f70eb41d4851092f3178c0b5853292ef0ecc00f84830b8925d61d7834c92e7178c30d48c789d2145223cc479118d25c61ad853092df0f7c26a47318aa214ca36fc7310dbe191a4b6c3df06e925ae1ef84ca92d318740f9861292cf075c00f496583aa007a4b1c56712c3099c328495f8cd6257648587a292b7176447449598ace193a4abc7af0ecd1d563cc87548ea71ebc3a9479d83aa08fa3a2c02305fe1be43bf87448dfb05142af84eb0b56144a36fc6df0f391b5e01186d70df9255616782a892a7251c34449518c6216424a7c5d10d1125361078234929702e416349498b76007a38dc6df0e35251e4858766928b0a1c2b4864e928724fc337494186921442451c5bf114524fe44c872c927b1364292493b82ce14ca49cc223060a0b0249bc49b0d1924d636289338c7624ba498c5f10d3d1d0e0fd802a85b31d0c16c472b8f4e1caa3b4c7a70ed124be2b386488f2f0d1420346db8db61e5a384c79f0e1124b601180a90dea1c2e3d0870a8f5b243434646e18dc21eb4346492b87b21862494c55b0c911c661a5801e8dbb1b7438c49278682101a492c5df0d41248e33789218f2a1e963d387a4923f153c324491d8d721922488c56912211b6636c877292370f7c26949198b8e14ca48ac3f11229245e1c78450922b11a422549138dbe1cc2488c28d0c9d243e3b6872e921b1e4c485c7af0f5924263b88792920f115c337473d8dc21cf2482c55d06920dda481c6bf0c911d3e3c8874e9203138431347858f0a1caa47fc6c50c9123f610882cf046123ee35586468ee31ebc3b848f9875e007a47bc4d90a0923d606e848f074a0ecc2ca48e5874a2392479c5150a260ec42de801e91e30f3447548ef8c7218d2476c6ab0d1515de26d859b0aed1de63d187af0ef123ae0ff802a91d318dc35c869e91cf136c2be48e5874e19e2159c6330566112a471c309060e00aa470c5c10cf5237e2f2869e91bb1da43c2c7a70f291dde3c28776913b227400348db81ba0b0246cc2c101f6112a46bc0b908951db636e876c91ab01b412448d384ce23460ad8246919f12d4259802a919b145c28885630291232e1fc88c987ee003a463c477003d231617185b491870b8c460c2e1003d22fe11488bd8456003a45dc5910b2e07641d3801e91731ad433d48b78d6a19e245ac387003d22ce2f785ed005522c637a86cf802e1b3c37446c98d92001a457c4f7071e1652456c4f709f2003a455c007002e1b243cf86e69153091c453c793114b1ebc39948a38b82007a2dac5b70b6a007a450c38d0966112244ac6310c5a225244fc2f50d150e261c48334913b008c36687a10de9226e37a802291331b6c3d4489786520c9c2c7489582ce14da449c061081922461a48406911f201c13687f0911b108c42f48899112222e20f842310852226425841d10c9) (ReplayFast.packedGroup 6 0x602371c7a90dc505fe167821102fe1ea43968233008e1e7c2118af095eb0d2428c4af1909621bc1f88841869210320bfc211059e26cc229817f0e5a08cc02384230ec3212c392c3f1081505fe0bf8085121d1b8e3d987411366118451182f705f2084416789d910822bc409386cf0dde0aac44d8721093a0684374868882ff1ecc3b085c7093626cc2308453059e19b451182f705ea0be4374888908460fc440a887d112221bc097879f0b4e1cbc36786dd0dc61c9444d80110406253c0c1817f10ee14f40a9864109e214ca579c343080d2bc6108884104661b54017870f01512bbe3d1890b126d013e02782368b6716cc4194aed823206d2039c2f900e52bae38b81808b6710742d94ae98df21d9c28241e9844a089c00741df83be07a40c04ae384d209d45714ae78b7220d2572c55b10692b8e558880695c313e40d4859095bf01b43db4add957a1f5205fc233017e0aa255cc4e90a8e144a2e7c4db0b9e2ae256dc27710752b6614e8ad88dbf04bc2a286df13b12b66239867d0cf207641f882e90626033c06c844f081e0f1c2d689dc8a1304bc2844ad78f661cb4496c23311cb011c20545b38b6620f4472882e83cb079449643138cfa19e4189844a95ab16d433d48e5853a23924f9c3c713b92396239867d0cf207641f889f314a6036400f88e5089e00dc52e4a5387e211cc2054841842221021ffc2350c420ffc28345498c922ac42a48a53100d152641a8549106d2b3e1f786d0873b04bc26c8957129e141c44d839d0d9d2b3641c84878cf619f424385b4934304bc4d04ac988a610da4d0c7690e56141c4d08234953f0fb43b1415782b2055c44e490d921a191a547c5150a22075c0a44841859604b411845b3951e2b3455088890b661fce434841d109d16ce2ad87f30b662a2454f8211123e21041f1841d10c62b2443048419082211c42483e7159116ce27585b30cf219ec28883af01ba122a566ca8f15122a7c5598acf10021fa44438561123e2b3443c881714a7294c17a826902b6265c5434ad38ab6144a568c6390c912b3e1a485610c9218a431585150a2227a42e18966959b18ec3244acb85ea0922564c4e10b921d8c563c7b10d112b16442842310d12b0e2a385309583108c4194abf8a8e13a44a04a8f951e20d255ec63b0c992a3e5478ab29577219c21188829573141444d859d0d9d2ade17c82f70dcd2ace4198a93884620ea547ca8910620f9c55987f7084a1ee448f87fb09b22abc4018a9f0fda2a3c10b8a9295670f9c4198425156620fa55ac5670ca12ace1088a9f15622a3c3d986fb09b2247c41b4a8f853a2a3a558c63b0c9a0a243df4aaf8c760a243264aad814a22aa555c54f0c952aa62d68678954f18dc4974aa584221d8a551c6370d452a86426841d10cd1c2e410841d1039029e38580a68fe71fcc20e87f6953f197c332885c953b2a5c4174a9b883a217a1aac4e506a901ce17b8072953308940b94a97883a20ca54aca5315271d8c3d8470b8e16226a548c7d904ee1fc23e9c7d304e209dc3f647d38fa609b43ea4a8f94c22a3632f865d103d2a2e32f8a6095132a2424d84a110a12a26434849710b92a1e10b8246950b06942c94a8390ca115c42c4a8187820f2c1ba4a7f836627ea53ec4230fbd29ee53d87d504f61eea53dc27304e21eda53cc62b080a0c9c2274a779026166c4074a7583f207f40914a7382d614ea538c1b314521642537ca290b1d29b601483c70b2e1e1c0da4a6b8aa214c2534c6590caa209a533c3cb06bd299632b865510ad260e270898294c3298440d4a6385ea201a530ca53100d296e52d8a5f9102166c4394a5d81ea02ea52dc88114aa21ca52cc87514af166c2814a5589b6140a529c2f50d19294601284b8949f13e410f8634949b17fc303858e94971964329882c94930fcc27b8634948f03e403e490f947e243a522c4f30a61290e42f842d0f8d2906407879f0fd928fe21184270f8927d64f4848f080d27a620680db080d275611083f50c691e6623887989323195c32c881e8f2300241108790921f219421287cc8f5f1fdc21187fe8f4f13643d0c15b0ec6149420cc41904951dfe08a877e8f3f04bc47e4799887e11d43c3801e8f23016c3c7c23f047a07540a5478d8aaa193a3c5c12f04611e1e2c781cd0b2d1dfe0e481488ecb150448747618d5a27523a4c64113e9005e3a4801680471d8401140078ec2001a376c77f0dd91b563bf86d48da71dfc36946d18f221b42388c7910e211c0e3c887028dcb1e4437244e78f42139a3a8c7a10ea11c7e3d0871e8e031e84380471d8f3e1c7237dc7990df51d8e3d389e88eb31e9c3ac473f8f4e1cfa37cc7af0df11d5e3d787568ebb1d8c3ae46278f1e189a37dc78b0c4d1be63c386268de31e3431344e78eca139a011c6fb00451bb637c8022802f1bc400b46eb8dd6005a36ac6ed002d001e36a80068da71b4c00346d18da2001a020c0411321262e1fc898a947b0a4450849258c7a24924fac22513e9282e1488a0a93f319044fc49c18c8227024abc54112ad25e627a8978913f197c44f48ed8ca623b22bbc6550aed283e0e48a0e93bb0e8c4ee4a3b8ac6193a51cc0dd092628de00e82f092030e342ca47898f4e1e244804a358ad61872519c3cf0782186a518c61507861872517c01306e928b61c683d0943f09ac46a477b8026)) (q (ReplayFast.packedGroup 6 0xa86205840d01ba1c6214fc01306e509d62a28646825b128c4a7408b84ea022a093c5d70a65022e09382cf05e61f7456d8a63107620bc36f8835053e1efc2ae812d0692022c229847f136625243d485190e5a049447e408b86922244208862b0c66024c045825e853f0b3c36f8835053e20ba093c7dd024e1b144998a62824f049c13ac41f1075049e41d87dd024e20bc13b82750dbe0a8425087c284eb0b2413a41278fba049c41782770dbe1f74150883c853f021414f42a18d8611f4573867884eb09d441e429f802a04b61ef8904824f09dc16482cd05960a8414f81270db6191c2a18545105e0e5c096837b08fa11fc43c887112922afa1bdc9c9101504b632f85c70d121ec41ce812d06fa0dec55b439d943621e42eb887e86fb0df40964397927e27243e142758d862042093c65f0f661a243ad82a105960b341648277105e049c32385430a8a09d453c8ab707ce0e5a13ac93f0d05049e213865f0f661a243ad82a105960b3413b82110f2a1cac1ce849f04ea2adc380839707de0fb402881270d99127e1db83e708750e7641787b30b9a0b2c17b82f9059a1e543b4865f0f661a24164893f073a127c341439d8dae1e0c3ca87690d12175450d8543073a1f0a2e6c65f0d12171c2e885cd0592084441787950e5609dc49f8a19025e214c11a4a798b8e17341db8ac91433286c4054853808e2862341c7c30d861a0c56c85b910a51f0e42d87c310e1202e43c880b10e1286e3618acc943324fc472885b13931b0c33e493f88fa11a442d41b9821606e40d0410d821a04ca496c7a30eae10ca472c3f108d2102a453c76d0de1204623e867c809f0844166804e90170d2444884e90a96231c547862b022614ca3e1c4690f851f763ee87f09013056c54347dd800620fa3e1c3f1112115f605082aa825b1bd43ac843b0c4215f2001c00310650446088812c80071f6400180be837f24fc119400380062acc24d81be897f0fc454441bf859e197c10884250f8606fc34687b30f621cb43d2883113660fc422984bf0816099c1348047100e08dc31d812f15ca193a3e1ca630f7e18ec14489588f7718e431d88108f1b18e43c647b794ba113a001c00315661afc41e46ed8dda11223d5c3f9044e18d23afc2250e9f13e431a4397886a0e5c21d47418eb210ea39ec0f50089127e2e6849e8ddb03d422746e9819a00dc03246e3819a103a2e7c54302b6191c4538a868b6716d4340435584220d522a4c5c10d01127e09785450b9d0d561668a1a824f049c11a432385a219b40dd82a684eb0be417b889a8007000c3f84073842e2b2a001c83f00060a742d98a4b093e099c03987df0fba06fc17a87d514fa2af43f34073893e000c2d9826904ee09d40398355053a292c0df832310b101ce24f827504ee09a40398355901a219455787c480e7127c13a826904ce000c108829d0b66292c039832308ae26cc3d48ab10c9a19441f386390df620442b084d9101d0c8e4058aaf0f8501ce24f826904ee09d42d9800309360bdc17c8211053a292c42c8a8313661ea43d187550eae242c34483e70df610cc21a83b70646029444d86f700e61b343a783550835147e22f8a18893f1f6424f88328a3b0d24463449f80060a742d98a4b093e06fc418449f893e244c3d589b309cf115c418449f817e2a4c17a8211059e08cc4188499084a011c3cf8ab10a9229043158840893b035c04f41bf88ae12644d9895d0d1902fe20e882e8007000c3f580bf04d209dc13a8819110a2abc3e840bf952e000c42783f10fd608442d982cf017e1ea439682330f3e21cc0238841109d02fe42787eb07e202fc44282cf136606fc397876d08a6213c20383371122247c43989c910f5119e26c85410a0d06fe2298466817f213c10882cf0dbe21cc0df82cf0dbe21cc05f884e88cf08444964003800620ca0f2c4670daa1d7a0dfc7a90e5a08cc0238840817f26cc229889080072a5c21782110b660b3c14e8a4b0006139c3ed80bf04ce126c34687b30f621cb43d2873f13660aa415384530142067421187e7037e1edc1358adc837f0fc4326840b080e18a431686390c7629e428f40bf84220b3c05f81bf0d1a1ecc3d8872d0f4a1cfc4ec823313660aa415381b9021600bc23086eb0dde1b5438887210e1e04cc05488b1004206820dfc0bf04220b3c24f849d037e1ea43d1872d0e7a242c11982a9054e1a2c01781e489cf0844167829d149620bc273826704d209dc13a849b0d1a1ecc3d8872d0e7e0aa415387a5033a02841f88211059e0a7452589b3144619b42298461037614743268ab10816101c314862d0c7229e43dd851f808e015c4bf844f046e003c1e381250972048c01281768a3b0fc43758703112221bc0978237005e0142273c82f07e22bbc25fc211059e26cc22981bf15ae1a3205fc211059e02fa0dfc4bf136502fe51187a90f461cb439e80be80071f6454b829d0b66292c0018267156a16cc14e8a4b152e2b6c001417f91ca08da001c17f0006109416782110e5a08cc02382f5037e0fc42068ab1069229020dfcab11011000e21787410f521ecc37189b30e5e1ca425f86dd084a0bd4344842f0006253c558891f102104b62b981a080070bdc17c86ed11361c3c4d98461059e19b451182f705f2084436786e9025a06ec2d381bf055602a4019800100061be4273851d0a3e) (q (ReplayFast.packedGroup 6 0x176c4c8c5dd005522b6456858f0b2a07e42ed802a920f10bc4c88906979b015c2054bcb97961f842a1886a979714fc2a287e29153150c0ad88a90c8d2f262a885e1178f0d6c2464bc589b214fc2814bc388ea11c400f4bc18c660fcc1fa823f026e003a5dfc28100c22bfa595c4db16552ef60eb8240977718bc1d883b3081d1a0e0a286830a2a0ec458a4bb9901a056c4304b578c5218ac4b34aff902208fc57cc1d501ba0bba515c1d903ae090a38dc45f13ad0eee2da859085b317e457c42358c82098429b8b570a65038e07d8a2a818b09a40ad854109b204bc28387670ede1dc4452871b12262cf4292824704962bfc0c08231046a0eec07181bd018a1bcc16c4bb78c5a18c429b8a4503fa05c25dac47b08fe007a5d9c471089d2ec65d888870cae21725d8c6530cba216a5d7c5950b1e07e40da4ba98b1e2ea42c94bad8c521a642c74bab8bb229bc2c986a1175313e40fb81b49427284c441496786922244288851513d20ecc4b34ab18c722ac239ec6310c5e03e439e4ba7878a0cac1c84ba58c72155c2994b7d81e22df25d1c12503b52e861048198973f15ac1ba4b9d8b921ff252cc56b14b11c7638e86ca973712bc46f4b9981ee011259fcb3f032200525cbc2f5042e093a5cac075001d26a632989a89727071c1054b9183aa0afa0cfc6cb0e3a067a5c7c4a70d1a038c20d478192161d5c3468689086607ac1db878094af136c52b4b8d8ace0dba5c5c7ef042e1fb25c4c3a507252e1e1f18b8591f219aa5c1c823025e1f5a520ca410fa92e0607b830e96ff00642494b7d807a02ea28fc51f108611644284b7b85da114422480d1075e124a5bcc0d905e12dde14382c7023205ca5b9c30b16e52dd62f6869e96e717bc3504b5781ee23c252cc01303311e9e0fe802a8b3f15043d3408b845a022a001c22d000514e62b78a588263167c0984535819a007a246c5390a691226244801b0919022e0bd808a8647196419140038d0a000a4c7c277131d2a2e14e8a8a94db0f3c536498789c2261a58ec65916ad2c362f18b0c825b19740964a7389ea29ca4fbc65f13ed2c0e27c8b1c8bd317a4581449f8446127a5b8c637107d04460dd811095db07d45764b6f86e60efc1bb497192e200aa5b6c35b14d52bee01e8afa96d7015c0224b698c760a244e54b67842e092a5b2c2290c692d8e31f8223060a09725b0c00900c92d7e35689d296bb156c48e41bf8cb20b3c0df4b5b80c20a2c11f4b5988a6101a5abc2cf0cd92d562a3853296a7046c0b84b51822a052a16fc2df0d012d3e0308240969b057c12e4b4b851601843bd4b49867a101a5a3c33706ed1cc631e85df0e612d162e988ed03ce2cf250fc20f143d2d0e0058064968326ac3454b3f86a61b5c1ba4b3d89b2148a1bec21b06f92cee232866e96730a243274a9984be2a6412d4b3782320b1a59ac3f70c69235e1fc88d6966704fc1204b318f661a22597c38f08910cbe197835e831709940c5825e965b02e41624b2b8b361412594c32906992c9e05c844e91ab1d8c39a88d4964b027c04e8035010514e63148538964701842054b2186ea1b5c1bb4625843a0afa20cc62508312c7e402882d0e96209a56ec26115ba097a58ec1b30b292c5611f823b01b22c5258dc21d04762c6616d82dd003d2c5e10f84ef047e08ec289851501b20ec458ac1d9003d2c4e31682c1058e03740e5801e8f6b0a3414780148ebb1d743da4acf8766037400f43ed87da2b3a588c2e3090627bc4518b0f85c219ea053c43b0866038406180a685c719f433c82e31145188e3b5872d0c46141a586c55302ca14ca509c83d0efb1aac41f45a98c8214cc298835902da003a00bc0170efa16a2453c3f1114e25fa01fc03f148d0cb61bb832d06e51f26123824902b601b43e4446181ba0344161431f8f4a1d8c3358a23063e118422f8a1296170e8c1c84b09819e02ea583c4e10df52c1636186788f0b09b410787850c8d2c0e278863d0a752c0611e8241051a052a57fc15903be148a508c28714212bf627885eb14312bee078807c95f317ec268493b8aa624ea57bc4a50d192bc62e489c695df1974250868c95cf11241e7858e95cb1a9c2ff86a295bb07ec0b94ad98cb219b23c4c6550f112b5e22c86570cdd2b36362891e959706c4163452187721482564c1ff062d2af60d88307058d2a9e35d8aa6956b06dc1624ab18aae193a326c64d0c9215a41494a938c5219220dfc1bf0cd90bf61db843a81cb0bf412480e50d1914262d28509073619aa53ec3f1081d29e6315869e943b12d42244a1b89561a8a17dc2fb143a1a2a50cc1b10b2127461ef8376931f1514097898f0c8d26d607d80f50585259629885370bc605c249fc4dd09be1b22499c2910c99241604f809b01d6041a47cc6f90f45229e1e3844e913b03bc0834131826226d2429c28f1023018411e480b803600642e243538ace0dda196c32d077e0d7a1a8c35106a622723e1c2e505ce007a3c1c67b0cf20b9417388f88e3316e4380c67b0cf2144c06e89648dbf02c422746d7864a0d7a366c3e70df5078616081cb058d043e0f0810f033d1a0e0a285128c47188c11845d581de04122e6c2830502243a24fc305057d0fbe4538502873b13c44e8439785aa169c336421389be084c3b1437d850609721bdc6cf05950b3627984f5001d0b2e1dc80e71135) (ReplayFast.packedGroup 6 0x221a3d6c94710ea2a4463386470f2a1e4c3b4890b0d16315c58d883c8dc3107c42243a9883e2122177c01b003a0bba12cc259075231dc0158c650f5a30d437047ad89de143c53946e18ace31941d48c2505621a041f8825913ba112424a80b118ee00ac180830703e207dc17983370a7a284c2a889470dc22c8c29e833714260d142b5801f17463162370ca13111a1b843d688868dc309cc6218c750f261b8452d47ad8f5a310a632c259075231dc632802a98ef03ec079897e98cb30d41d4802518c931b621687d098cb0fc40048c6d184930d627c8c72875315741d44a73845207ec475c1ad02451ede184802a87531edc12c800d066e0d34176801d07520d8c53985510ace03ec015830103e20c1c0d68743045223ac16f8c3518fa048a621c2730c8d30d631786810562113a475c56b0a7a0bcc5818a13128e22344758495045231ec09281230c5e113c158883f0d1a1ecc36d8c610c8e099c11d4a73960608a41798c35089a112405b82bb0c5e18ac015874303fe0c1c0918a73024a159c446853d08252236621888c8827284c43a8c790a0e1d9c4858771107e1a3463b84131092261c42347b7801a0024632862f0a160d34176801b0f6e1122632c55d18c932163ee8c6110513206525865f105531ce0ff81f70b21319612c836906c6003419b834d05da31bc00d8c65001200ac05d81ff089a163c639844f0c5629cc25c8567160a07c40ff812505e614f46418c810d521862641ca4b111b22344434c8190ea251c63c84950a0e1d9c485868d18ff107c4274c7d8ad605424a3c947110931ee43a84950a7a18643548c790a0e1d9c485868d107d31e6422887318ef107c4a34c758ece1db4485879b0d1a191c4424c73801202ec226802b18e307c40ff86950c3131966328c6f81f603cc2264c65801200ac3a180bb03ee113c31981229877000c41587d71046319441346af819a02ea1dec6af110a30ec4434259877a0fc412c80270012229c636c0bb019a102a4aac21112a931ae31a81230c7e05da034c09b013a034c0344c69909213844234bb997721f7a631c3e310390ef62ae83bc98771ac443443bd8ace0ef2618cc3b10890ef612c8027001200341a6801b01760bb462a844c84b300a41148c31114e0fc415d83bd09de143c2af8547024618d412c8176877b159c1de4b1b90ea219628385390ffa04bc3f243bd8ad630c445382b1077a0f1c5818b1b09520fc44324c618fa6191a5f6c87d10de295c441488d8ca6196c43f4865866e14f42a8888c8d5f1abc43288828d5f1aac3578866877b30c445382b10d022c6c05882bb07e20bcc19b853d08920e041c683bd003e15442b58c6309961aa45f681250276316643a8c67128e2a4462c887110fe318443c4c5990ea23ec3ca87930ed2242c2838c5718b1319e44287eb1102221c439880318cb166c4c74c63866e223634082f308162234509c77d142522365628875128e318c54887af111a191c3ca87690a0e04bc3ec4c6380c2243a4a3c87d10de21dc4418af1128e14e2630c507128e2bc262bc86d0b9221aa58dc8a701620fc4013800d0966315c1c083bd06da15ac58d8c5f8d7a132a58dc305003e041c58d4c5d812e243a58dc40b13462c94374813b163530c62b3855d18aa0034176834d075230c42ff84cb1111316e211886698b3310c3be868a989b31344434c57896617946184c5589522222432c6ad10c9314e1058c518d8e1862627c635024609643214c4d90d222143f5887314be200c358898e97bf0a345ef40c590e221e43f488171002083c0624c4b910e126c4334c4989362182623c4f511dd311632d899490eb21d443684e110d5310e329865511013106446886e987f057c0914c3d8936217a61dc45f10bd30e6329868c986f30dc3e08425108530de20e84210f8930d622682b10d0130ce22f8832926318f44984c3188920fc41a683a906c60f42617c01f070e29ba616c0f701e20b1a615c1fb062d30a6078803d0105309e43c845910a9242629f8b3d1212191a597c3f7165d23860ac85cb0a450b9617288e0984b0fc44538c2393ba113a610c6190c2607b40e3855f04151df63be883a983f18d460ec21f183708840074c198c6208fa60bc14104852ab6274854d0a65028e0518aac97af13a45eb4c1589d2152c4b34c1381ea088c16380e3039606da608c30b181f0c340154c0d881a27a403248958ab20d6444a4bc78986101a2f8c5f1178d302e0f8861891d70f3c07d88ea981317842f1802a980f186c30981d30415301638886ea9807086c13f89f89803086c13f8bee8697007c1a5840697ff1e945044bfd8a6605bc4b84bfb976a102a5fcc13f047d2fde18286a6823717741038616822f046c08b8194836b164c2c7812103692fd6357800297e7279435085e500552fc602e823c97df059c320826097db007c5f5c60f0c0e076a45ac8b508952fa61f8897f116b112405888b497cf18bc2cb878715d92f9614482870029289e1708a2697c709fc10d8b1484e71efc13988068bab13542ea84ca903f198c330881e97c3159c48e4515827214524cac5c9132a260a5efc13704752f7633e86790b7e1f0a5edc13f0a2d2f661ef8618835f06bc015460d899a18342674bd78a9625c25eac2e113e12f4e35a82e296231b0c588477989b622c42cd877897a3099c11f87d2979f)))) (q (q (ReplayFast.packedGroup 6 0xcfc04f4ab58602088c55a4b29901e09b43fc404180820cf404f40c583561652020c041018a18062368888808303141d785510082027c193832506d22ca41fb82f3066e14f460d8b7b08a211bc05b82bb0562007c457888d0c020494209460197d6076c0ff860107a200aa60dc041013e0c9c19283691652031407d8c55190e00aa594c307061200ac25985e507a1027e2b5809e8d270c5c156c0fb18c9027e5948349018a0ebc2a8836906da027c5948bc308e6101423a846907e2010436381ff18361a4c321831701ee02dc07d8c65189e18d41568c5184520532627c63109f21a52156c1ab0c6a164430082ac8d270c0c3494c1b88d22f0c10e8b19047a063c0e482c5016e173418b4c0b981620f204fc0c5165211a402084750612041c1828bc3080a0ebc1b68c1b03aa07242b5809f043a08f416282991852025a60dc305031e027a516c4b30bda28b204fc56b052a027a605c83b0d6220ca0c7c21d031d2ca6062855d12e90ab615b82ad03b524063218808915309c445448098c6a293c60d45cf88de007a263c0db01ba090221ec27f19110c6603687bc808315740204315909610843e6422785023222020c0c50082089c07d843f193e0c546518896862b01040628227087e327c07d84c7178610142348441087a03ec18a85670b9e0c6400781e9008a01dc48745cf81f612cc608830e898f0ebc4ba8b29001a29b40154227808203141b68369098e101419e85cf044d0c560d4802b09f22402113cbc308e611a41f885670aa215ac1138262813f027c4874227877a0c540768227192206a411284f9189e04ec3ee88210f7a10b4414422781ee03cc00782270089201616787f08d2b011400745cf818a01041b4836d075e0d8c22983370bb2225c1a68469080a11cc5e18a2d0bb223a460885cf061e2e0464b461f952220ea2e7c56b0aa21764179853d03ee07c4639861909ae18c427c86a9001e319c3c882670d2a1ea42e788090c3e19644028825105222a43eb45cf9056205c43c88830b9e1fa2404c66f0592090409288350a0e1db43cd864710751a5639b86db0c8e20a43f388771012205218ac695062907fe0ff8c0a8083159c020469d907a1ab441940418d3a0db402080c508d23144202831501ee325e0768c5c98a3031434e846906d2010423985670d292f36592890e8d2b07c40ff8c50808301041b4869480831a741f88c65018a101423a846906da01042b38bcd061d319601380f313ba11425e6c30d0d27041c648890e8083031434e836908ea0fc4014802503fe07c44ee845101761a4c2a880408d271a4c30c469d818a25d41b482ed0d3a2f3407d8c8718ca00aa646c21707dd321e0f881ff005203ec25c84c30c31131e17684c69873213420f8882979b0bb406284c792ea0fdc00584c708a11a7600584c707ee114434ac0fb0d2a1a742598c0b0055131e06880f30175096630081da818b1574062418f96320902062cc8718ee063c65380c51936096464640c5994e12546438c7707e2063c14e84c704b20bcc19b802903fe0c1c0fb830118e62bf464b8ca10c6202e41c382c506d22f3458c840b00b2007c25c82e10baa159c354853d0ad6031441d8c430f26242c61c84270fa1329e0c784c704b2329659788d7001d321e0c784c704b20bb46378b27190e325c6508ca3879e00aa650c58f0b2618bc15d844e992f07fc44b800e990f1124226862f057616520c7c55d031d2ea6079800f07f2112a0c7c18f04b2131c5d48c77062a09642638ba918ee063c1f888a1005531c61f88c870895063e12c84c7175231dc1f8802903fe07dc0f88c73193e225c3148631070e003c1b48bcd08161abc02d805912fe31c425c818f0ada05342ea86c1192d063e1f8840b160a098c01a805b03e207dc0fd8261192e063c14d4ba985da31bc64f802b1196112453683cf165200745d44c9f83fe2a145d44c9d91ae322c2244c9b80560f1c593c3f9164d2c7e4128b1f0fad32665488646992f016c02c82eb03b6007a263c55d098d325625588889927213c20f88849923025c128809e98eb00a418744c7898e31d412c8c25191f02e4646c33d001d322e193800e9913086c11f4b8397061fba5cecb9d0ff5321e357840a990700a425c4c7d88161abc6124c7b984a1abc4724c7990fe172443c4c75898e309407986af0e49319e307856b029a0bac0ed4c598cf21b0c44449cd986a113c464c0b9001d19fe31d89cc898f0964263867f0ace0bb463788c917db315401548c985da235c46484488cff131c1768c6f04b20bcc01481ff060e07dc0f888cb089e112405c82b10162003c5f68c590cfd223e447883a97db0da419b833b003e076c092888d0ace154463d4a69911a31d452d868d0f661b6c3238bec898f096426382ed18de29a418a4c658ace3152534c2ed005612cc4658448898f009417682591196131c2248a6903e207fc014836918c9198e331865f0cb6209a331c82d0cc62202632c61918b31b0c25c4a698d2a19e2263c2ed04b2232c22784c708911abe01b86ae93d7318443747ad94d220ac331887e898f00941b681f103fe0da419b86190aa215ac2b3853d05e61a5435489471906125413187ad107e1b1c63d821b0d1a131c09287b30db6191c1338c59013a1e3c01b89ea98b300f403e86af013d30d61fc800e9747107c4264a5b94b6) (q (ReplayFast.packedGroup 6 0x13e40d485948fa7187c3638a1301122b8430c800f038e073c0e885910c62313c120807b0fba20f43e988288c3f1b1c5e78619038e08142c981db871a00aa032c56b00c905d63768387004a02244bf80f9095a011444e8c52811302b405a89de80cb1d9c05d855106da14f4044817503b6171c37682ed0b0e102c4d18065092a12b4480898480cb112c066803716fa03a404e8643101201920edc175017615441b487670c3e0d140ed840a8c3f00941a682ed003a11242568c5282eb02ec5e780bb0aa21d9c04480410c3e0d142058953071a296c27c858d102600ac0ba801f040a080230fca13107a292c1a682ed00361124227858f092a02844e184d709f2227c649825b14c21ecc3d8861f0df627dc63140898ece02ec2a880410a7a251c1a2840b0112076c2e385ff126e12542568c91130b284c3ee8829105620b45488a4b121924de509853d14ae32443ee8829105620844168a911496126c4864419907e20cc640898483b7284c19b853d126e12b44f587dd1052208c3eb8b83104a2a44323809191ba119a044c0bb0ece15440f48041128e102c4a9838d068a0da463884b9132227ac52d82eb0c5213e42c68419029a007c5f581db09aa1754102808901222a6252dc591035e28b40d2802a945b1e4400f49eb80c6016c4efc89d003d254e2248525089d251e1a682ed00360074224844f01ea29744e18b7d00122f3c5d785930c522bb4132476781761d9c1b18369145a17644ba8bc3128e02ec1b18369145a01042ec897517862b8458d840515ca1a94314862d149a164422181a50056003c0228075121d251e25a843f150a00aa3e9c7d318c21e543b4872b128e208c3eb8b8308ce20924a3c8350fb21e7c3f847678ad60da405d85d90ece18a42c78591070e0bb420589370d2218640f68b92926f112c29a8037113b2b840074767808202ec2ec86a10ece18c4526859105da047c2058039001d1d9e02080bb15ca12d42b5876706d231f41b6863509f2204c44e8937052a2f3249bcc91113f0d34176801d05de113c0a586af0481204e00d834d08161e4602c800e8ecf07a402080bb0c7e2b9425a85d90d4215ac450863509f210643b383450816007c357844f0ee21634633477180b6003a3b3c2ed0056164c22781f516fa099220cc01b069a102c02f806300b20a6c3b3425b93be2e2a05dc041066e14f44f5825b07c218ac31983f107f225d41a6836905da15442b58c590175104e319862b04ca0974140803e817721d400d8663017612543b88413105221bc43e8883102a166c646441394261064331889f0f22318413382ef107a298411d87b3024a1dac40984128ee3125441f8889095a12a43b3883b04ce284c4a3476784ba003c0b4802a8177113405d80e9099a222212dc25b18ca2c1412d8c65163e22246128a530a4b03d4357425b93d614f449b825b0aa215ac4a9441990ea198c439882d110a221c52d8a5f10f61fac40c82170ece056c13883ef0ee2229420c852492a7284c4a94a55884e1f3a4a9c337107e12543318a5510de21f444188770a7217244a94a55963612b463d8337163612b4254883f13ba0d34227801d0036125452e86af0012052c1778a47928e099c1218a90928f198c5e8479194d2191c52a87950ed2204a12dc937092a27ac3318041066e14f41de836d06d215442b5887504b629ec5238a77128e227c6428647164601841338aff0f22327a53bc3bd16f6114c61d4a47866e125453d8875077a198c4ba834d05da30ec00d844f128e227c52e8b7d0c8e00dc133809a84b721d424a833718922b14523825b03d229dc5df8b22948f20ec1de8c4c84b72b140f48a770f22003c523825b022608fc202806314ba3092626c66304ce2f4632387950f261da4485868918ae2f4441c4c4992ea0d34176844f003a03d425c8029079e314a61dc885189a2c8c63f4a7b877a29ec4428c6d10d129ee3318947113e29ec3234bd18b9214e443c489f8f2a1e4c3b4890b113e204c3464a5590560bd440b481390260bd452a4b7b90e622044438a5b1132275a53bc3bd16f5295e1b484ca913f20ac43c887f102e172444f4a5594aa208a409c813101d295652b88269027204c53b8a5496f71ebc3ee8c3b105124de49b8b1b163f112464482ec93ef1cfc3958a41100a27da49bc9eb14260cdc29e8b7b0aa215ac43a8b1f107a2b14321883b187624dc3d78b2300c2114c5e8863119412c7e2a8887516f615ac4f58a13158a07a441d8c3b0f5e325c64449378cc6310c3cd87930eee242c58f8a6114c6312449b8af110c5325e5df890e99232c8c48749479052205417a894693d701044f5862b07e232545724c87825e20024f5c9eb116e3196239897493d70da463e8c650ad601044f54c7d89561af42658b1b88d225d24f5c5510a7a325c25a84b31636321c4f54b1b907a0cdc3168889192231f24f5cc0b107a0cdc4448c7d08a6314431a87a90ed61b6c6508b1b13d532864ea8c9f843e003a64bc83d066e14f45bd8ae50c5a3224648c453080a2f46605887518a21ea43b586db188214e4283887d0fca04945e8827499131124638802713b9319602085510c7e2b9425a84b318ca321e27d8121005604742f386a10c1e0802632c63f03d218d2628c83513ae20e21e8c4a907a101062b3804098370874628409f83ee07c40ed40418082) (ReplayFast.packedGroup 6 0xebc237801f0982130c285868104a6114c19b853d040a18642e38329142612ac446849518722dec34487b10f4a3142194c33f0c3d094e30f8329017610fc129850b0e0f2224340c33d0c3f02ec0208065075e187c2ae834c8c3f11045e1860f8a7222f40f045398452069c163437d8c760df2285c4a9095a00aa19dc21d0c69068e44c886282a31a7441f40bb8ace02ea0a5c3690d1102ee05d832707ee112405d832707ee002c0d1814b089e1bb45848680829705440a584ab067602ea0a5c0bb03460c9c1948259067e0fdc227800b14ba00643768b0912a6125400683370a7a15442b5883f0296291c41d444592021a220d1c1a317a61112223c68106822302222c0bb064e0fdc0d186ed088a0d0462a8b110971111605d832707ee113c05881a311821a020d1c1510176068c255833b867a222218acb19057d068e05d8327065209641fb86ed089e11142a880b103460ad419f831506762c6218ac53d066e0b2430785ff0082293424a86c7062a111c254802b02c608020d1c0410a16087415f833b003e068c19e8bec8a1715ac19f800d029a0cec19e801f17d6068c5f644458aa21112138c80704e21f62222c0bb064e0fdc22786ed01620104222821d0676007c58c82bf0346071c285802a888b02ec193832904b20cfc19b853d0ad61112285c3c1079e1862223c539149a2234447890112190da62e4883884b30fdc376876704a600aa0bac6370d72279205dc5670175054650984ab181502ee2b5861f0082019405d8259088e15740a8836902e9111e581844706c505d60ba89cd05db18c422389c482eb142c1d182ed11861c1c2858447117a0b1c0d581b10b16007c06c800f02ea326a30fc0bb00ca010430f87e38452280230fc2590176054403280410c3d1c1e159800e8c3f187c22388bd0581187e59386ed1159143e383801e8a17113c15a859486c708a450242b3896a08ac05c8abd193509662b58363017601940a888b50356112c05b8449071a010415982bf12a2306c12c42b391ae0acc0ea800f09f229fc53a802a86c7019405d8151116a06ac28585910a1e096405d806502a211241c6844b016e22d40d5850b0b221e9c28788d705660f4400740bb86c61aa433c83630176284a1b1c56b119e01940a8861f13e6113c05885510176157402d853d0d02125419b82c905c2007c1a28c930fc61ffc43e87e710de0d8c43b47e390ea32643ca87690fc6196c43687fd133e1f923f1cc990f2a1da443a8a51106a2e74283812f0fc617243f248cf8ad6233a29cc873110214e444348cf8aba016c03281510c3e27cc22780b10dda154450d8229008214f446782bf141a1dfc0d3812111d6007c25483451111233e19b8691859220d418a887d0a72220a30fc55100ca286c114855d02a2016c02083370a7a296c2b581a7057e0b84222c83b062b32643ca876910ea20d443284450a0d02ee2b5806502a2286c2a8805b00820da405d88b7062a02c411488cf0bce06b415f82f1040a080430c811d0d2218d205dc0650452054402080bb14b618a40d38b910c3d293643e88830a7221ba30fc06502a208a431a861f14d212cc3488369149929a6114844914b627740d3802918d5296e224844b074602c400f4a519522243250dc15100ca32744f989cc8c4702dc163453b87960f3c29d43d1834e048a0a8c56707e201940a88b1111110d8e0978adb0b92196c3118b3082a30104032855d07e20d3400e805b0ad6054400d836305da0da461a83d11111111664387e887a30bc450d86330c5e0b04506844511d6132c2ff83d0940b06cc163405b80ca010410e8a5100b60ebc2028bc3163228140c74a53906a166c41c405b94a2019402083f10816016c031821d068a2c6400f82bf034e003a528c5671439226622f88488a7314e444c88b0949b00ac4758a7503de186250ec89d1075286e05b84ad089923ae475802a942f12ac62f49f78bb230ba4f5c02914a1277e1f88953184a27744e1c0270d5d01962b3806480cf090411d828f00cd1aee31b86bb1435268e525866e9323292c4c2481d883e20724c2c66f128f201440d47db8f521b6c32387db04e2201a3edc41f0fb524de0368072920320e444fc5c9106d227620f882e807b00f4007481387c6213a404cc210b211f4e02f8bfa8ecf0e3457346a7843609fc11d4697871a12a422443158896113c25989dc85530c5420f8a1683c70aac15481e3034101ee32c807a8c3f12d4013804115ca18ac50e844b074627742ec808880cb157403245ef8d2e112201ac035001d094e2c781f90b2906d62f78a84835f17bc0d2859081771a9c05d844883532c743fb40bb87922772032c0bb00ca31940d4862f07e22aa41768a4c835302ec0328c65116e2aa434085ff0d8606a41a28a530f8603641748ae1001e015c48741a998ca0d34176801d08921bb464181b480cb02ec032862f07e225d41a682ed003a163c2ca8a4d175e176c0d78889095a295a048c3bd0fb901ee16782aa80eb13e40d7859080cb1d9c05d83370a7a01941d78975080a2f0c58d856b06d2154430f80250fa6171c0d484430b0e162c048880904a618b400780450f1e01ec03a829884a7087c129409194261f7441488230fae2e0c4158825105a2a4404888fa84a704ec091823f04a605da0d4c1a9001e02d4228849501f2261411080448353))) (q (ReplayFast.packedGroup 6 0x27c0d284ab0b39069644480591452027c05880110bb216c41f884750046228422784b505660e3c015830701ce003a04fc0590b5a166417f853d0ad632643ca87a5013e022441e414d8c7e2dca04fc823104a13643724089900a2b6203ac3f108961abc2074059913a0694476838d00220bfc44e81a5011206d425a84b3017615ac0158075029a09641f8800f013e01644cd409f85d617640d7809f0d41022600881a50bde176444e83f10d3e1a94314862d0c7e31cc5d68591061e2e041c7869b011211a45e18ae1001e2dac51f41a580221ad417f838d05d6227405d856b0d2212cc25a8075029a06d412c802b076a0fc400781a5003e016602c8408834b06945f541b5896a12cc5e1843f036a00aa348c89d076a0e341f880bb002217643488b2f089602243578a7c8d23004435a82ff071a15ac229853d19321e543d286bd107a108c348438d913a0fc4008838d178622d41598259114212d438f45ef803600744cd43bb877617ba12cc4f7071e09622f7c479116d10b647186a0877700642ec86290776072c45c41af8bb20074314862b0bde183c2c881af071e1a6c4cf802a871b00442ec81ab0b22164c1c688e30c520bb457242ff85fe0fc42168a290c1b11d4306442d85fe02ec29c842c938b18fc35087671821266e4fb899b003d267e25a86a48d3718ac34d863f133e112a4cdc629070e2eaa17fc889002212ac35e815785fe055c35e85d909561a7c31f862914f21a945d68c730b220e3c4cf899b0895267e04482bb061d266e2e781c717b126563748c249307197c552497d870e230a4afc42310c10046008883e85bf0b7c30382e29213054c48443d184520f420cfc10b033d1d2e11482c48023004441d43ff841e196c26c812f04d21d2c1ff877291cf07dc160401180221aa444e88e711db11cc4be8aa90cf2228c4ed80cf184a29f2473ca130021237651485dd15090ffe3b4872b07fe1d8a467c65b140522b617081ab018a18c416247d7904208443fb4787844a2d3217fc3dd05fd00462b5801082af18240ab47518b4e0b4450a4747872e1b2a03ac4f90c1e01d238fc00f00eb00ac2ee80748d2320844d987f68d0313dc1c787868b3b02c42e788ad01aa1342281c2f3058d0dfe1158681173200aa073c4f9045229fa065c22b0d010046008883a80472f0c5f440118aba20d4011889d07e2004423985ad06fd0046011889d0196140c2d886070c1228a45e1859d106e1a4429e84d90022326446e80e68dcb1fbc4c787d68d232f0c1f8860d80c6102a2cec4d501a62392281c837113a0db405d80cb0a7a00463ec8417085a32645488a510f2a1e6c2e987690f4a1b7441987f1107a04bc5118509072e0042216c893147d105e329883c83bf087458c81de876b16bc1c383db068a11c41da40cb8046227424a842b07e211a448a896b0c1a1a5c59786070bfe032c07480bb020a01d420481e780ae003a0efc2c1057e02c420b41dd83be23b40ee81e703010bfe2d780bb05fd10ae24d883282b305642e98b3c883f0e7c28144178356007a17fc5af070e11ac1da42a58f4a1da42d28bc50736274a10cc42b0f7d05f616b8b3a82af132c2d885ce8047008c41c40e78a7a0cdc4cd8040811f07245a84023906e023c2ae853d085a1f642e4865b10ea008c13d87bf01ce1a244ca87b302fa1dac2838337083e224c41740e7883e126c41788cf1065008e2e4865b0c8e242448687950f361e4c3bb890b130e2bc42e4865b01ce0ee437a815b02b2008c3a382ff082e1d8c10c82a502ae0c84473442d8aba20d2047c839011e20da087c0e901960412047c5c90cb6023c2ae853d14a2125408783f108e60c4c303837f8176101a087cc990f361ddc4c1879312162bc42e4865b14a2261c3ca86f50ed221d421786e10fe21f6409881e70772196c045898f025e043a0c1c46912d5004637786eb0e4e1b941018183085a004218fc59b0ed21e9409888651656275c458839b019208bc18f81e4863b04bc59542cb8fc22664407408f811e20f2087c2cb0a0e167438f8751063a043c1bf88e6811f20e450e853d0aba223464c879b0eee1e5441b85c9130e29441a7849507e2023c61e83718dea1e944eb86910aed023e1f8891507be11a44b5860d0c0e03a406580bb020a0dc404784088d4f2f8c17786a680ef01dc00749539112243c449c3f11125237e1678211054d233e1f88469164523060d9800e915b22d422686330b0a0b1244ccbc312fd21b60ad824c8fcb326c46b47678966237a391c303060200aa383c22b16591bce4af868a8d23114c1bc84488d0302e446b81e1058211445e185cf01ba0e9424942538efe094c0a4461f8bba28622e7c46b0b9d183e1c685db0b1d14e623483f1080d142e0f08bc288df1bcc391820286db0fc405d8469080d0ca600e8b7e862b0754178425383aa0b0a102c3f7005602dc22840bb8aa201062b3804114390196531883e8083159c020405b831e08740e4831480830cf402d8041040a2b9431f80bb075e11a4202847500ca2c4c1b680b71852041c62e405b867a02ec239834908d20ef45e183f1040a010419b853d00ca016c2b58253065202e40078229034e1a4415f432988a214e40f0822b1915094e5e181ab04a618c427c88c903c1094e5e185950886183a102c567017608142368706840b1a0444484ab0176) (q (ReplayFast.packedGroup 6 0x20bc0ab849517c20844116883d00ea1f7435f8a110ad21b94331883f0d6a298203ac6bf0ab601d20abc70b0cce055c0a8843c82af055c11682110c6e176435c86a105e620bc21087bf0ace28f43288267051224a432c83e30c4e1ce437c87291482091c20e8bb8887b20bc1f187191065055e32c82110cce08b421e815702a2027c3ee8c37052220bc300863b147510f65ae8659042220bc1f186f9045a199c3d1843d106522861ef8a2e8083010441d48098b562022152c6ab0549219625e8bf490c703ec43145b78b6e22b2414c4f710511f8632087e08f0319743c0437f81720dfa404c4eb1011022e342808a90c70094609485f8a7e2d120acc54102b1016e00e805a909310144ef484381f62ea2414c62f189d209611488ea8ef319543bc4823801a2eda0dfc211037d205e00c88dc80f7084403d48058cb225523f7c21f17bd1f8627a898c8fbf13a45aa47db87e22eca3d7c3df17191eb627c8a708f43087c5fc476d8c7625123b3c32716151c7e0ec8ace8e33084422f865911f226ca18fc5ab063d1bc601781e28dcb16b435f867b155211e40e588af03a228c41af86150bba075463286e1147a05dc324865106e618a4315862d011a024c2ca812308861a52370c60f105d0d4651e882f083a0d444304075952601d236cc7f70d7710943dc46b58f660f8c37d407580ea1c62357c3a70a211a6e09f8b168d2317243c487b1138d11de58b819b032e081c0bc4313851e1942020ca9d0626010423b81ce8c1f10843df46098b7a14420e7c6c507be192432884d3099618a42e181030b9e23cc4a481cf0c39181e423841d10c1180612d81511496055c619898482af1ea43d1890b02ae204c58388808bdf0a444e545cb8d8a19442e585c28af718ec141864a86270c4c31d8a9d0d8a01043244313953a0c4c020857b0b971b141ef891b099602541a98375064a2c6a2bdc0410af6170e36283df09a6132c06b85cf020a009c0128b3f0b3b187430d85b10be915ee36286bb11d2179c18780ed12350c4e54e86c5062515de36286508ae309ac3df44778082247221ec7ad105e117c40d8835107220144c04419908a15dc424415782a2055a1ffc2910c9d0dc62a08b2a86a3217c42188690fee1f7c431880d0a820ffa189c0410ca10ace424841d10c5093e01a878e835f073c0e882408083159c02041579072172420c4129973a200a038c0ed09a501060088071035e004402080710d52055c605407180821aa4038812905660042094c3f108e60c4a03ac5c308ee19e2038c0410d5201d444e87ad00821aa443e807100eb01d460540718ad61f9c00880410d5221dc2708883105214f442583e30aba21bc03885c70bca0dc440a82170db101c62cd84e1138a1a9440a82f3042e056c3c486f10e6a1dcc3b6824f11c224f447b807100de04a41a8442388be2e1a20fc14508790eee0138c7487370e6c20f43b5820613321d4c9ad167901d6234891514ae133c0748074836b18fc0da86a2871b03b407b809c8083157402043718c7e0dc46078ae486e318fc1858ae481970fe4065431f89d6183a172c3a508a10b8632c88de85bf11e42e08b0e856718041da41af8d6a17642d683bb0d3d01d623480748083010441d41a58d7a0b820cfc7670055016613b879e8083010437080590022069417284ab056606bc0cf82df008214f42b5838d08a62e8c3ed89d680b3010402c83a885cb010444442df85ca11e416f4041835e004402082e18956060a165c3050c7e2fca020c1a5033e0fc451f89531646018402083b11786075c0c7419f8022067c64a819f0022069402c88750a7a15ac16582e1071a114c1d4859d05670c1415942e1833e2222165c01117a611e42e082e11171067e008819f095600440cf84b5096614f42b58c990f2622943cd87770f2a06bc47683fb034a016421782cb10e200ac2b8863f13c90b2e29e80590ad60fec211842f106a326418f8794833f14f42b58c990f361ddc00881af11da0fc40d2829d00b221d41b885c70bca238c572863f1072067c165886a8a171104285457190ea108c5488571063f21d432a831f0f5d108e211886286e3140441c8c990f2622943cd87770f2a2a4414e887507e2067c43587e110e21fe44078655041e1e820cfc8750b3a32643c988a50f361ddc3ca8a910ae2114c224837919321e5437a87a50ed221d443288370caa22c42cd8b2b06e20e6c064857b0382172c0cf459d99321e4c452879b0eee1e5454888350f4a275c2b8c8791002205c3f4820f1332263c2b8859e8347068c43f45018c7e2fda0d2c011035e069428084ab08da0ed2280c1af034a23b44444409804e00a42f2830f0d490ed61da862b06250ed634f85f7116d06960d2889c871b0f7c50b41a58022069425581af030506960d2888885ff0c2c35041a5834a316a0dac5e7181d069602c853d0ad6069432381b505fe32620d2c3f107f6016421787950f4a31440d28453164628fa17fca3f04ce01041d8806114561712159c63f15c906be00886bd1112004435a860701761af40da87950f4a06bc62d41b58a7a28fc2b58893193106be1f880590c0e02ec5ac8c50834b1eb443a853d0ad63264548879518821cac3b48865034a0224402859b0a0227643fe41a58fde0c7c413409f98a230c40d1882f0e3620ca02cc0590b6228a430486070022) (ReplayFast.packedGroup 6 0x18e4033854f06fe0b7c46585c30702175c1ce807f185e02c4172804506b2003a172c0cb05ca00aa1c0c1911196170c16f80670702009425680b7008a003c1ed832b0dda0ca451c81b713690f6e0c880670702009405b80fb10c60b7c31c854f1196170c02284ad02a20dfc24a85310a6e172c2e38171089e0de44f9846b0b9e105c3d887a50dea20f420c871b10650e0631c854f06fe00ac25c85e305621b14102861a86ff0f2c1e78530808b03e407d80448663213c16342e58bd606c42cb894b071e003a158c1f303de14ca102c4c50c91073e26186488213200c40c8a1f0fa1019e0c886390a9e23fc033407f835616c42c8406783220b7c033862f09ea13c416680b911ae01a4228832900520e041bf406981720b9446b40678322153c31c806912f2019c013810880cf08140c886390a9e01a44bc82df00fe0bcc06580b70856181c48881cf00ce2c6416d82b107b6082c198852f0c2d0cc616486390a66171c300406784520024162811500ce006c2638330839f16ec0e7813f0926036c0c746078452153c31c85310a6e171c0898119058a0b2416e88f30c031fcc0a8888d0d161ec43d281a3154110ae034807f0e460b7c11481910c72153c0658151016e081444682f308560b1408a81190a66171c30085cf10661a2c3d887a515421c6c41746018a9e2b4c2fc8ad0885728e4198835d803628da102c06904520b7c0c8807f05e6175c0d987ad0b2202c42cc82c505921fcc0a88aa1085625a2034c1910a9e18e446580690bc20c7c298845106ba2322034c2df00fe064431c854f019603dc18180b70b860814228822b001e0cac4118069186d173e401888110e6136c35a446b8a9e18e44638511030a17e4325437f892606dc06e870686fb0f241e287e085cb0b944c542058322170c1bf40cb86a21d0c478853280ff0b7c06581910a9e18e4166807f004e00a4084c5e112e101fe16f80cb0322153c31c8205045225e40b5802b0bae02dc0f082c1058e046403f801b01ba0cc203fc2f106fa2564147807f021203f2102c2df019606442a7863908d6003c1fb85cf0b960cac10284510bc602c4299849303de0ecc1d586168b9f112422580b706a20cac007446b819611ac514800f0162232c48b45cb85be0ca40c8854f0c7214dc298800f0bc61e9c1fb81b7016e170c51c82c287130d741c445c3843a23ba236c7f9041e203a235c8e715fa00aa0b5c53302d60464311802a86a314dc3d38530863f0f241e28530839f113419883a30d5d06460208aa7153901c63628a3c80d3004c148806880832a74322807100821802038ca9d0d8a159c1ef86510c9218ec03881910c0e0c4c25485c280e311ac256807083230c7c54e85670d8a1924316865116220f7c0e785cb095212b459083510ace0644015861b0c3a07e44058441915a0afa0e7c5670d8a073c25484ad08da16f44a485cf016225bc06a82c0863f2a742b386c50c9218ec1ef8441063e172c256846b959223dc18b431f8ace073c256831e88832a742b386c50c92194458883df13020c7c2e584a91642265c1a8c351012a25bc23584411625265e2b381910056177430d431f863e16ac236498d91ba1c1c114800e930312b4473494b8456252a158cb1905621c7c1d3844c92d3194c346895d1429258e3168629036227ea4aac26515f60b1a4a9c653168124a610581c703a20afa48dc1d7029d245603687be91f30a3432848f783e2186a475c6530de5239e40480b701960d8c0074809804a009c4044163840e058c0cc48e1932e298246fc4ef16c9237647382c491a7187430981f30415068e3378a150346166c618471b90721c6c41a474f84521d3a460c073103522e62288b89089522de41b87d91072056c62248b5860600aa456c1d905e1105e0a884170d1116ee2dd89fc910f158c146868290d3145c05d8512909f07840db44b5896a211618486a2902715b41ff4809871e081238cc38f0b2d0b7e35f82df05c5011611580e303c22de4022470b8c76088c12f8b7704c91be6346868905e6171c07346e589ee2cd235ac88d109e21a440988871032297c22f820f17090dfe01280b7089611441d28a390652124c16280db06fe1ad41c9800d036d1ad61c788c08c1f159c303c6c507be19443da8b208c031fc441786c50ace0c4c30744b38cbe085c54a4477828a11da20ec63b02af0a0c4ac40758c6e1072020c04100ea055c41b84a9095a1384123846d0b5620e2236c0ef0055091e26c883482af20dc40d8075048e055a1a8c6490ca218ec14942478d8211b433e822d0cf2076417480d512dd055e0208075095a12a4255882f02ae091c1a8883c887b0f7c40443518d520f8c10886590c4e1ce430788350ab628f45b486510fb201944698806848f091c41e86a904220b3c015856701de28f432885990fb2099c3b24247907a1aa41f18211059e196437c87290f7e01344b1823282af0f8c108822d107a196437c87a3011200ac2cc80ef8d8a159c1ef896880eb01040ab86070e16091c26c80ef00ea20d2077c22d02a21f740778c36848f091c35c863709b224a454d4247896a12cc26c84d718d221140158637048e0d420abc1570c0d107618583518d72179c35040ef802615b454084b901f203bc50541578e1608b40ab86a917c2054461b80750ace2abc3728350848f16ac63941578082))))) (q (q (q (ReplayFast.packedGroup 6 0xaa08fc98d11ba047c45e44e785221e32226c40713ba113225cc3cb01f200aa115c4eb0e9e26ec547822b0686003a075c0ed01d6099222ac027138d0bae439887b10321fac13482ea80c716b4031883c85d7083c4ab873311a10b6610e82c480c7018c2ec883e80c717642eb85ad145216ac2bf85dd0bb600ac175806301da03ec07985fd0bf217dc2c085c70b320bcc329883704c61d2c16281790c6618b410e8451123612e43258a130d161bcc3d984530db6037c16c8455150620d402f853f188512e631686490ca6284c14a82970de60654229809301bd018e03183031035018e41e883f0606292c2fc80ed01f617ec2e3859905e6018c25c84d302a112e6345895d0111018e1818a4b01da03ec07985f90bee171c2cc82f30af6284c379845301be31bc16c80630a3d0bae07680fb0bf217dc2e3859905e60b2438f8c6f05b22ec425c830302a20bac2bd84e70cda2aea273c7a312161a2c56244b98592139c25c41098f521e8c39b890b0d1e0422273c2dd04c512e60a882f3106620f427389530ce621cc401887b10321ea426c820f097128e631785910792165251bc5910b2e0e9c1c84a2f875e103250fc301159512260338489143b1afc50c4a1b858a0afc0798316943328f461b4a178d5a12644d44a1588ea06423a5c1b30e95174e2e982f70d1524b622b892d1411283e2718a9e8a2b1af43158b9a87eb0fd41f9800f0c5e0d2428a4a0b86b20cf41b74a07855230542a3851d05510d2e5da834a940b03ac2664a0380c6280623f840a8a3b0fd41f9800f027e14724ffc62d047502b6056844e93fb283c0ca49fb8c82059c2a9812693ef212c22c8858824f13c409349c5802627124f3c4270f7d17c65e18b228a1b2c8c20683af01ba123a23bc997107d0c2e185830d0be200aa110c28b002615940a2850d0d3611dc4638221067e003a0f5c68903d61a324efc02b095e2dd24ebc6790a220ebc38049d58cfa120c56a49d38b2622ec30c833307b20e424e7c2470df5272e1dd86a1079e1a8a4e3c029062d149e203840b076214d221cc01901b62c0218ec54506390ee64a785d10772149a1ccc439073219aa4e2c3df173d26ce2b388130c72066a433c60b13951f862b3896c8c23017c0818096884b0a343c641cf884a219a0cdc013102628f4148862b039e009c0128b210c2229643f0819a935b0374248468384361a0a4d5c01506ed267e3d9868e820b2c840138a810996134c06b81049247248c323499b87e60d0c207871f0a2d265e0d288309317131429c484d8f1a21341478970930b006424749819492275400747cf979200aa212c4250f9d25c621287be92bf10943de494b89e6252a426c54f1099252e1928964922f0b1415f80f315910c6617982bf00cb019440d424d950e0c6412648f787c627fa477c9e9003d217641e8459105d0ac61588972909b18e432486c5106506fe0df881a8d9b07845bc82c08cb7237418b45a98cb6197442b44b990ba2ec436644b7881a0ddc31783f50c0616a419644558a3e216c433845510990e6e07c82d6866b18c4319833485af12dc0d284b8802306940084197826e057c0cb422f8016020a098c769165604ac09887a509b6275c458839b045e0b5c3b186eb07da07921e1c3c3079e134a411c3f307ea003a305c56116ad12ae530895d132106960d2860b0956208c47748f18c7a273a1eac3d5140d23be41d81a51139235e31f83050d4509ee3ec827b0f7d17ce31e85f30d3d22062748c1e909f179c17f482385be0642410c0b711711ffe2de86168ff313a456147f38152042c15547e58356164a3f0c11302f11f4605482aa8f4f13d43c745c3843601e42e1471b91e6050c00f460b834a182c4f381908c170694444445f88be261217fc63f05fd0d462ac8350834b06945f08ab283db182c0f685908d832f2c32345f182ce17c202bc05709da003a1e2c3c508a11ad629f895e8d5f0594009819482d318fc1858169044a0992311c0131641181e38f8bbc8a2b159428a46018a9613a430443c5878a0cac45c45eb86b20cd22e7c07f0045172e27586088b870a0412f45bb841205040cd413d89de04f428945b18412066c0eb86168a1b0a2c34144c7816a22e2262c50d017506a60d48820871313cc1c4802a896b13a41a188df117a18d2249c87d10de166c441446b82ca2ab2215c12f0ffd10661ac836e86a305942464329843a063c16d81c905890c7e31b86b915550b7e2ef88e8845308a462341cf964a041c06980d70815015e02b840c833f0c7c1958350817317ac2cb4067832218e402280670d7212d2033c045032218e435c8175033d01160c88067008a13cc27a84f1017202dc07d82e48173073c20c82df0322153c02284f109ea13cc3188067097227ac00783cb07820f3c05c87e5091a0cc4194816704162ad438f8616839f06442a781ce88330f6c0c8804509e213d43188067059a02e44f5820487b72b340c843818c7223fa102c3170661073e0c8863900ce011410281cf095213c427a84f30c62192432786c1001e00ac05c8b2711ba27cc1c983770f6a0d72172c025001e08ac19841a392f200aa0b5c65313561a22022c067092a064431c854f05be0dfc022822912f200ac25680b701f6038c163836302d60b2408a85c70fe622340a884170f621e9455081a30cda166455c40458322) (q (ReplayFast.packedGroup 6 0x147c34f454d92ea132a29bc06707e222e21b3c167179202bc2a889f917de03dc0158c0903e2058c1a883670c2d14d63ee881a8a5f147c352403d807a03c4004403d807a03c400544c189820d842034521841228d2263c94f0ba21482255c23504b9122e2ac80108913153400840e584da083c072429189e20a42242c0f700f9120e527877089030c9c20341498226052223cc55b11fd107e341841f0d3613b43b8446f8ad6278a236c6b700d706942d685d91552120c4f7848100d6275222fc2a510be1b9a226c51f0d4500d627984f5006910e64118634882f1a1420b442980e226ca211c64501151066006894a849f307412741f38cbe174a0f6c1f303d90b9605982e487f32b3430743f7919632721f1c3f10be10e261fb83888773088c50f40bd87e62bca057c89503d1003e057800e816702cc007405380a6003a02ac055001d010e021800e807700ec0074037806e003a016c02d001d002e00580bc8013002405e407d801201f2041c00901050eae42e883087030fd4448436b80be11fc1a48410867f22fc4dd430d908a00aa166c14d061a277a137c7bf0fb209bc40342b3984e211a148c6410f561d7c0074287834a23743a5869284c70cfc20c422780c2089a126c457142d072e10784d904d215044d041598a82056c38b87350ee61ec40c080e502b20ee423741bf841e04bc57441a9928608c208bc0fb019504261f88bc3080e102c61283450a69027e0308904808b15a43628651008a0a44146809e816b00e444f40698396201a01cc045007201a42f185e1037d01a601c85570c721924558860300d20624297837480d3155c02280390c72192403486031416181460484e7084a14dc05a83f10c6a0eac0078c0d06ca045a05ac557008a00e431c86490082069455886031416302414384e7039e171c354842507e20b8c24a80fb01ea02d4229810904520b92084c0650212264205ac3f10113309420340698aae0e0201cc04515620a1c13384250aae18e427383f100d2098c01581bf0a6614c40a98161030e0d6400780b5007211a4256844c8073003c0d286490d5201040e7803906c2185c2cc880b115a2894383824d035202244af424d80ca1ea439b824c8073003c1f8840d007218d2131c35b091a0624100c3d706e906fe21284e700560dac1594069808a155c31c86490d522ac41438267084a139c1f88041034a00a40b28351174a18c4166836b039e27ac103806904c606fc100836513f90dae1f888e50a7211a43748c22837f103402386e90d9a20d441c87f10b3606fa159c2cd09ea18c402081a50aae18e43248ab1050e139c0e786a9084a0fc417180b50756125407d82b3066221242038453095620fa04fc8e50a7211a44ca40458322139c0c880450d52247a022c04106d606440d2804505c62b3441a883d013e1ea441c84db0b360fe441783e30df610a43eb43f98f821ef43e287b90422108a1d5c3f90016009c263436b884a0642171c2e3034a010444642e380820b8a1b4caa3126217cc3db42e394ca0b8c43f42e983f605da171c66110b5096e05582c6839715c43f8418d907a292c417883302a2117a083c85507ca211a020c5670081036e43a81070ec501ae0e581d113a5010635f864900d6228c35f80db0cfa03544ed8bdd05c616b40c6862b081618ec12d863910ea18dc0328663008223dc37d87b3107e25bc17442eb8c56102a159c73d0599036e35f80db0c91041e40f88270cca215a06dc06b1146036c2e089f1031a1c7c2df862d020e0acc21c857f02f2003400a834d06a50ace03585c113e211e40c685ad12ee228c068871f0b322874159410780d617044f88479031a16b445185bf0d7e041c03585c113e211e40c685ad12ee18e431688a301a21c7c2cc86bf07ae286415984390afe003400a835f06e50ace47b8637151218ec31c862d05660b0416282f3033a0da4175880286d316a431c88750c7618dc17487b30f621dac37d86f508da0da41b5820f12ae1f521b5c7fd025215e21b4c6390ff6083c3dd42e98c6e2a2431c89010d1d0ace43a866304b61bec3d98065106e20fc1b4868e82f30a3411e410791ee25dc31b8a890c7218ec31680db01ae034438f897506d6002c006865108722dc450c8293012e020c07b8b1300ca198c0f787b30d1e227c159406b831a1afc33c867b059203742fb89030c6e18e431d82e90f060ebc00f88c3039607540e8825b00ca187430a8a310b8e0eac476847d080a2a243b381790ca216541338b7106d6198c2fa868f032a00943d98293020e1cb439b80970c9601ac46043ab875e01041ef848a85d31afc33c867b0bba0074240848507560ba447c88d285d31afc06e88d309120ba22eec9030d7e19e433d80dd0592007c3e188c303a218741ef85dc83df096c4e7883682f307bc0bc85f5001a26e22eec6bf0c2a171c31d825b0c6e019431585dd09162a24328840d04ce2dc40238a8d0d1e1ecc39682330fe1192e3f6880f0f161f522eec6bf11da2a72126c24d100d063635f855b0b72177433986290c9619e433d80dd03a2007c1d783ab13c2063446946738b72156c35f89d68bef1afc54945dd8d7e156c54985b90d7e156c30e897b0e0107be0fe81ef0c2912762e3895280bb017424e45db8eba10ca28fc4af0a3d0f3e1e782d68aff0a3c5f8457b89d616ac569451f8962) (ReplayFast.packedGroup 6 0x8440c6883885ff18fc17f418d8d7a176432c873f031a0de40d287590cce20c41f3876309ae16440ce82a705e61a84352862b092a12bc219876708a6101c1d5412b825621da159c78910ed068621883ed021601ea0bfc1a5005a1e9432c82cf0cce05fc42c88510d620bb4337417f805a199c605817e831b164c2c7819d0c522694153417f8f4a0b3c14e8907106504ae1f38788805b2f84016410d83863014086402d805a20fa092c37f022d041e26b8762809f067408c89bd054d00b6027802d0e560b3c10886c5025620d42ad865104ce23f41198125008e041a095c02d009e2b3441b86c50e561964167821109b21d8c09587d915c61e7a095c6c5045a01c4508806904660f9c02388e51061041e2ad84790c5218ac50088f2805b20cc027873f0f4a1964167866704221ab45118b1d0cde16641cf8453005a13f40838125038627842bd86ef0e26000c0bd813305da042c2be8c24820f1e9432c82cf0d5a19bc229829d120e013c3958211046e011c3928830805b20d43d286ad059e0a7448388310f4a1ab458e8a530cb20b3c3378453009e1cac10883f102fe1e943568b1d0b321964167866f08a6096402783f1072e15bc1cf8a23053a241c39f8211025613fc37786d50e421c3c0f180a10896125408388070c761d7c01680a900420be40d082e0820f0bd425982e1006606e4051c0210151013e02786850f4a199c116829d07b60632027c7a50cb20b3c33380a311ee0eac418882f0ce2013c08384e91069028e41880a3105e0f944c184d7020f0b3c3d28ad70d52116441a87a5059e196433885990e56156c289812512c22762051c7a50cb20b3c33385f1108e215415981070ce2013e2cd85a50b4e1cfc3958659059e08444c1821309ba13fc05181e3009e1c722f8c6590422136447b8762850f13c41434519808e08dc09288690a3213ac424410d89fe04322d0c45d12451676490866a896f0cf45a1840c87ef232c1fb89f3089d126e2a38010892f1bb416b8448890f125c5ea8486892f19e4462867c815b232c06e80d9015a0e3c34a447788d202dc256897e83df003427c81ee86f716841bd446791962324227897d0485111e34484a110610fce1d887dc87c7088c25b83770dd20f5c36683b911690f7645f8634851f0a3c4ac43c9851e06441f180610f3a20421e1c3f30816101c02f85b5088d0ec60208150828f01840a3435382b609a409781cb15d50c4e1ee8312869b079c20541058c7619fc1118a49104606cc0f78a3902090c4e23d85d483f708744c081b311761d2a0f7c5910b2a0f241c8410586ba038a077c2bf122e286c0fd853281c71c8c15f40958ace1b141ef8353012a00741d888d2812b0d4c23b81050ace1b1432883df01c625bc26580950202040c54087e100560c9407789490699038e1a984770ace1b14328810505120c4c1ef8041154e2b3449781910c5218b44d684910032040c46984d301c616ac24d8c07078617d2071c01911a62ec41a6880b01c6003453680291466115449440e3892a23dc25d802501c6301c41f85c703dd0d4e3d786c507be159c328810506a6025426983cb092a135423b8289062601045538acd125e0644533832f0c5a2dc45d888f70976003401280fb01ea2a3c60385c70bea07bc23385af162507be03281ef133d11de08285670d8a19441ef892f0c5611dc206809306a511de362892f0c5618a42b38acd020a19441ef8aa7067a0d1423b87e1012602544728bfb09a6125c24dc029004a12ea24bcc0707860e442ce85f50bfa071c2ca44778dae00a41e68c06820b0f7c3628567002a2b34082446787be1b1407789290c390c6631c83190fbd0fe61858c02863330541a488230226231a135c80d10a21fdc3e283e704d6083c46a42ed9062115c41e42a18c76088c37283f10c7619fc3af8ca511920ee422788a70056210c17642878bae1642121c24311ba112c22783c70055090e05b88d8848318cc203423f8dd21b320a3c1df028e0a84206823d068630720efc23f0be2090a0c1c497093611da0bcc05100021bc2033c0670c720fc431a40bb8176107440340bb848a05e405d87b282f301040d2883f032220f432981df0d521a740c184a907f102ee0c880bb0a7220cc449897081771dac1228837034a20fc0c883370176114c202846908e620cc41e81510936194c1a4833d106a30740ef87b10f4a19bc164817904821f640928466817720dc0c883f116460c6439b824507e2069441f87bf00da0d1419e801f081630743b882870276206c2f98937172e08ec58a826f02a6074405d819286330fc43064287843a09141f881a5068a2c6418c80b1050e0b0218cc21d048a2c6400f88530fde069c3df87d904de0c64036886c83bf0fc42228a610d1a1be417981df070e16bc238844f04b223222f9c267051e24dc3df45f18c62266c60e430d8a3e0c322f1c1cd0585177622e86ea8ba7010c4c442ff8d3e0bfc28f437d89e2088c33f8afd10462c0c0d9837d0e4600ac61687488aeb115c1f3892d0aea2e1204fc28b013d065e009819707be22841bb832500aa01dc04d45d1850220422e0c20f025e05643b183e1039516b60f3809a86f7168c4678af106f6261a2d4cbb512d515fe22e8a208af31504107812f04621cbc3948777114a266434388d086d31ae431c8369078210b22b8c6bd13ca))) (q (ReplayFast.packedGroup 6 0x114c0bf84068373294c0dc866a8377159c31c81910c6e18ec316862900520f5c22a8177125207840dd836f067a23240d38b9107a106ee1eb8357079a232430b81d707a105ee31c81910c16063452982e30c6e20fc0bd81b98f46242c22281a1830620ca0bdc62d0c5619ac33684530592251c0bd840a831b159c02082e30c720644305814d0c6e20fc31d862d0c5621e4625887118f21a243d8818d1002072c3f4819b039d06361e481ce82ff277424b417d8c720644316862b0c52173c03f8799185e02c412180d905d505ee374824282f318b431485950b2e28a4031825b179d053631d8806827318dc31d862d0c52286c5398624826701c404a412b88d2064208bc7e710de21dc1b8887c82232c0c1d281ee81af035c269410d8c3207fc105410b84c2121412e41078c7e17640a682cd0a5d03fe5f083b081b7165c1e38a3681a7191413a8c408197294c50440c798122ff2061c6c5032211a447283df12de034c2ea409b80c22d2c02780130516040460e821b045e026a02bc4ef00ad02a62a8897303e22492051c21b02ce300c13f8c01046a00d411e408b804a009c0718a1a810f18f4042c6bd0ae227942f2830c809f0144027407b8abe107a028cb5b026e208a027c06116b605045fd404d8a96247c18c85f9157d01261a2841080671dc42054031803e2ed43cb4021851a15da003c38f117d0006065883f019600b43d286590efa00840bd800702fa0002010c0330f4a1964167802d01961df4337872b045a219454880030092013a003c7a50cb20b3c01680cb0efa19bc58e859900621cfc3958211053a05ec00084630186117403d8831021620bc419848b000e014441a40018f4a00b4065877d163a1964167866f073e00c40e1873f04221b54086870f0ec6021417c804d004200043f940858f4a1964167866f00621cfc1708805021610c40104033805a20ea010c0310f4a2c740e18659059e19bc1cf86ef0e421bac38886d50e1e1cfc10881331162078c01980a90042038407f40518a322392003c1c30e7e1e9432c88b109fe078c3b1872107d60fa4003404f86aa196410880310f4a0b3c3378b1d073e04343b181c3097a1cac11983fd009a0792024c0310f4a1aac58e81c30cb20b3c337839f0e7e1cac1088059084609dc402823306aa005c04383fd0091013601887a5163a070c32c82cf0cde0e7c06d85dc8063032c016877d0061012621881e480631cac10882cf046e276439f87a50cb22c74337839f018e012427e8031009e1b5400b870f0e0a013413c87630ae60a9c15580e1005e028c054404d8f4a1964167866f163a0e7c3958211046e012427e80c7009e005c01880cb005a1cfc442804d102a1d8c17a8050809b084401680310f4a1964167866f163a0e7c3958237009213f4063804f002e0acc2cc80850f9a013455f884a810b021412280cb005a22143d28659059e19bc58e839f0e56084411b80c7009e1b3c39d804909fa005c01889d904fa021e3d28b1d005a1cfc32c82110ec6022c028c57305c1013e3958211059e08dc3d286590cde10043958211059e08dc32c873f0f4a2c740dd82ab014200c40248599008e2764133822d00a209b413c87631522135c403882f0abe013c289851102720d0c0f4869500ee1efa028c02d10961e9458e8599009200b42d1887d009713ac4db40318e56084416782370f4a196433780c708a62c7402389d9005a1cfc1fe8031009606ec19182ab01c210c4054870d0e06014413c876110b1012e01883fd07c2031c229839f008e1b54382805104f2102c42540498e56084416782370f4a196433780c713b201241fe80310096021c028404b8f4a1964167866f163a0e7c065873f04221bfc38287090daa0e5c0dd832310e60aac17c8431015101263958211059e08dc3d286590cde031c58e839f13b200b43b1804b04f20124437893f0e8d012e32c82110ec61e9458e8a530ade1cac16782370cde031c1cf89d9019600b439f822d009621bc4398017165206ec1918a9113f60aac435802f09ca138c36980070e1e1c14390810701472b5c028404b8f4a1964167866f018e2c741cf873f04220e5c10986d50dde1c3c382872102f2078c22c804a809f18bc3158633104604e40278c3e80971e9432c817d059e19bc58e873f04220ff4025876301520384051410785ee0be408887d081470b8440280a30221036e3d28659059e19bc22e8b1d073e1cfc10881a101b503fe0dc82e081b704343b140cb834a0dfc32c8211031a1d8c065883709c2136441c85ab1069032e32c8211031a032c3b184d702fe1cac06d84af0a3e03fc0bf86bd124903fe31e8b0d022e151c3ec80591069036e0bf829d042206343d282cf0cb2166433880db0c7a1af434f40cb853a0844016817f0f4a0b3c32c85990ce2036c35e81a513ee041c07f863d019612c434f40ff90ee04ac43e87630b56136443740cb82fe1af406584af1261032e31e817f0d7a00b40158b0d0fce03fc15881a3019614c441184c10d4903fe016872b0a8e21bc56d879e81b7114c35e81a50bb2177c2f285e70bf6147c01584d101fe252406d418d87560bfc2ef818d04221e2441b43ab834a0dfe1f38830825704ac42c42ff831a05fc35e865904220a7417f81a510620f9c3c48763106e136c31e8925106a1a7c4e580fb0e861f7a0c6c17f059e) (q (ReplayFast.packedGroup 6 0xc2419841cb843e2cca05ec0cf0079001e1f884730b6602c436f80070179072619e89e880af0d244db862f00ad070e317840a837b208c205414d8496027e20a893c80bb004c145814d00ba027a0ddc35b040106e600982850372007c5b7833d1742057c03b85ac83730d141e9837683530a143bd41978ad6065a0d3c5510bbe02a4603419b92c614ba0acc4d9025e083c13482310eca15e439585a702b106462b4804707fd01d61828075059603e407a870a831b0cd445f41898052009416b409782022e5404b410b844a042a0bfc34906e60ddc1df832f065a259a049c34910ce22442b0832d08220fd4049417d803a26120bdc21b0ba105de1458c16828f01840bb814682f301844e0828102ef1e844114171805218d45a98310829b01841458bc1164501463198050827b0184145814503bd024e049801480f709fc03d40df8c5e2f6c41140d98aba2bd2069c05f01bd032627684ef00a902fe1e08616816b109c3e3404581920792008c3f1034a009405b8477017e00440068177008a087419880fb055a25fc44c8451078a114c239847105b60ccc0a8888d06520b6431a80610392011c4ff8267039e034c41d404582ee004400680b707e2011423986ed12fe0fdc1c180d911861522022c1770022003405f8477016e00941f881a5029a05e424a80fb10c60cc431880450f621e9409e888d02a2114c056883c808b069441f8045111a054441c8445082e02d40b8854f123105e605b8177029a11dc05f8011001a0fc44bf8451078a114c199867f107a06940a8888d015a1e8c48581a1034a20fc02284450072153c4b2414d829a05de00883f110120e3c27b86ed178606ac06281d913690536008800d016e00940a6822306060cc20a6c1a5111a11dc0a880bf0022003405b802507e2223c41d814d066203ec156897f078a114c62d80d394a602b42ce87a90a7a1b6c069890f053e1f620a6c1a508ee02fc00883f1034220ec62d888d02a20534562888d02a2105c22285c70c5a18c41ac8a6a829b1ec43d280ad08a62d2209ec3f7080d02b6529866a8113026404b81890529004604480b7015a22640d5897f034a22fc0f0808b0e3e0044181813d034a0a1c3214011816e02b44bf847308ee22fc44c81a5027a1b1c04481ab0116074438f83f108a218d427885870022185209ec0b7015a25fc2398899034a22fc0f080890356022c164847702a203dc179845307e2011441f874f0d2a079c0e78653025719bc3d1890b0247068434640ad811222fc1f880fb01f2142c05686ec81130fc445f8027104203ec28580b70111030e44188b110dd02fe05b802707e202fc0618123117e04e40f082c70c522f0c44c86ed01f202b41c982e5074e045443440ad816e0b040f0838706c602b400f4123824616ac457825903562f0a091c34309da003405f80c3016e0094198821d0246036444c41238c12122409140d9801a00941f88bc3036e1bb420789b50706230c5bc40bf816e00941f8804511be02fc5e188990dda03ec095840f02720e0c1c7801f036e03644da413991be0cfc172412b87e20d0c19f8c24817f011405b83f1017e0d0c45f833f055a078205fc3f1008a237c05b80bf03c218c410e86090ac6048e129851703b2178a05fc3f101f6156c05f40c387e2030c20680b701f6226407b83f1098a0ab41a185ab117e04f434a40c3816e03ec4bf889907e2101424d80bf804e18242e584ed104102f61f88242808f010441e8047106602fc022804105da18e441b80c3008e18dc0a88bb1029a20fc31d862b017a1fc4107860b085220d43ec812f04d215041a981cb02b206f40d440bd8186010402380450c5a18ac05e40c3808e05da05ec85300c21432036c3e70fe9011e023882f084204cc3df40478c16011c04a80218ad20082023c1330c7220dc123863b00d2011c5da8453008218dc0228bb1029a20fc31680bd0fe21efc25083e7041e235437d82f300ca1d6c4d381e0808f04cc31c863b0c6e05340228041176218ac2058047017a0f9c37488370fe220d403487bf041e13640368627029a083c31b883f0c5a244c39c8233049201cc16482f30582206a05ec831008b02f406180450c6e0ec205ec0450c7218dc05e812b076102f602080450c6e02f40be8150819b075c58a40bd808a18dc1d886390322239429c898b184a05ec0668948808b18e40c886370c7618b43158629027204ac472853902f2309442480b702fe149c0ec81d7039a0afc02280bd006e30ac09140458a72011417483d1191d05fe31c8191027214e40958179184a23941b6817b02fb011404a417b819a18ac05e834b027a00da0bcc139018718e40bc8071018505e60998639032214e4095862b0d2e1b5c00a87e0827318e409c80bb834202ea09cc6390c76064409c856d033605de4b88832827318e40c8817b178604e431b84730fba206c0d58a1508a620fc31d862d0c5618a4514807f02f2187c45785c7179e245c21f844302ee30b4164831511ce0f44179869503ce254c0e7417b8c5618e40c8840b027218dc31680410fba206c0be8bcf016e31dc36641398c7205ec0c8860b031a0b8c31b883f0272114c0dc41398c720644084801d0c56101c2058c25067a212401b8b19034e04ec09c417b8c720644305818d0ace04241718637107e18ec315817b03360fcc40d81bb0372) (ReplayFast.packedGroup 6 0x1c7c088406d8082011c0408a49056e13dc036859700c61652036c83d008e02045248823015a001c1798385064e0e2c471883f048227d422989af06f220c432b807100da12842ed8aee8103208c0568007008e22fc1ee80810b1a0b14020812906ba0e441e3895a810304ac35c812b06120c1c015811f008e208c1ee88bf015a00b434f83c101c20b140d5858302b21a5404089330219056602381e70c99038609581330612047c45f8823015a00b41578593115a1c7c3c880e101021a52099c6b3090d04ae08f804710460f7445f802d08aa04a42db89f1025600ac07b88290f2216d42d982af0b2504ae0fb88dd118a164a094c02d008e208c1ee84f109ae02b400382f3107a048c0948831107e197413580030d7504a645f8823005a079c070869502fa03dc094865a824704cc0f8411f808e208c1ee84d7117e02b400382f3005a171c2c48109058a0c2407b8829059220fc0f38041107a07c4418865d02a209ac22b8952815b011c10e8a49005a02b431788230e962c6416e81fb0212009c5148b0307460e84426835f171902b6023821d149200b43a7833b046a120c34a80f7015a042408f81ab055e2c0208fc2d90b262eec58c410991662b22056c58d05b22c641d283a3081d001e01681a500220c5c00381f705b22c641c387da800f011c1f8874f00220694179802d08aa0c5c564800712fe113c1c780e103e2004416b4007834a20fc02383f10e9e001c41e865308a611a45e181510d02047c164812a805b011c1118225005a0fc40568a4905220562056c1e317ca00b41118225008e0fc431a80ad09d208aa056c0ad005a078c112828903c2088c02383f10c6a048408e8954815b00b4020883d034a078c11282830512042400c81e116c223940a882e30446011c1f886350386114c05687a3121620fc179812283c3078c1418289044a00b41f88109003212dc5f28223008e18d400884fb119215540f0830104a200ac34a88a7080a2dba094c0dd05e101d6456822e805b01d40164105823202f4506402d805a077a070c823069900b611f893501c200b45298667107e1a7441881050f621e9412141058342199c41f869d008e055c418883f0cba1a240018128805b08940168345083a199c112804712b2159c1448be507c61922016c225083a199c12281050c5e011c11189350ace25643b68b3917ca00b41818301179e00ac1eb83750c2e2e9c3f2820a848b199c49a883f0d3a20c432e85991452090c3d1890b044a011c1118a490cce20fc34e81a10df21a3421c800f05e6160c163423f81c208942ad886717ca05fa070c225009a20c441f8935047e199c34e82430f46091414e81a11066197422b83e701c1090e5048832847f08942cc837d14a508de03887f083c7011c4ac4075860a078c03a404b8b56012a11ac21d137508b63f1836301ea08860678008839b03d40e641d18bbe14020a3c281028d069e0598bce830b208c5a4822c82c30f7c35e81a68067208c5a4803281c7088c07180bd817a0b1a0a4c20f05f501260308048828b208c493803281a31364263845e819315940a280c90d06088204ec51f1581024605e82be81130c1431f82230bca0f3c1cd80f503a1014e27286d08077177c274854b0c7a0134556853108d62f5c0b0835901ee03b402986330076027404885ef011102762748221110e281a029c63d0a9613a42988359110218f42358bd701da03dc2a584e90a620d645568161009a02442f78013013a0d1c1b08089071a014c0c387ff003d027631e8aad0a9611ac5eb80f701da01340488013118e061404e4091986e2a9c154404d8a9613a44b382350c560fd41a486010a96231c28e81490fbe171c3bf84e9128216e44a4804d0e621044319859908a62ed438f80d1097e02441de82c5105a26a441542358c560fd41a486010a96231c28e81490fbe13a44a08349129217ec02f89aa8467095c11a423181f22812116c823080e102c1a28a2c8067208c01941958026065435781610056079c04b4007890e11cc00388bf08cd060e22d8182845715840bf400788e6001c33a825883a3218c59b82648307195c3ad87a9073103260648c18828715741a483df02960ddc0a18014829715741a483df176a0e044d5402d847e102c016840c81271be4222402d875e123c06888da800701c402389591066000c1448970800701c40f5882f17c220dc41f8833030600b440d8667008e2564133865302a2159c1168807041e07443ec82930126052c37c88230456000c2a08834812707ac4178be1107e194c41b87b30f621cdc4c987a50b3e20d4049805708a616645af41d1808e204c4b8402d907e194c3338151045a011c14e87dd005a25143d88a6082b3088c00883f1008e1d3c5e782a1149228540e88bc2800701c43338151106e20fc001881b0ca61f640f5882f045a08cc11b883502b20b541184237808e156c1154233907e01c43338151034222da118c26909b21702117c1b30fc60d740f74071812a08b43628071142207c2112c1eb105d087e27a84f300aa1e9a100c1b10a0507fe0808079013907c602386c50c9907ae54b81db808e076a0f2c3791605078e35c892480eb1ae403a88d681c3242c3ab868d0d1207ac219843501c20edc3a241df808220f20edc6c5125d074651481ab1192164c1dc81da839f252402b41cd804a)))) (q (q (ReplayFast.packedGroup 6 0x64031c00b039a074201cc03904460c1431f826500c6283424f81f5144a06dc00e8019038e088c182863f04ca019c0c5871b0c5e13b409c802b0bca02fc280406384460c1431f803904ca018c08c81f5056a0cc2031c223060a0b1c06780391292018c31f808504460c14132806900ce07f40c4850080d318fc1118305058e09940d284ef022600dc07a8ae50a25019e31f81730bbe1fe428083cb10c600aa031c0030c7e0214111830504be0a144874039860a088c0d28039017a0afa01cc1a504460c1401c803d008f07e428081890c7e021201ec331036e006401e4039860a088c0d28041035a00e2020cc2d006d00e631f808504460c140d2810516c600e428088d70006243c444808d009a17fc0bf403984460694182810516c603e4015807d011a15745404037857e0884163402d8006171c441863f036a097c13286a904ce2422013c63f1361008e35e819b0109008601088310cae20f2010c1a5107a194c41f4011800630e2006c00314aa220a004c00313ce20ea003c1670c8202bc27484aa8007010441e81db17c220fc1d8801103221db4003800903b6000c40d81a10d760034545401183b62f841d88007000614d2003c047051e011c0ab804712222134020883d17c2076c0d08003103619641d8883f0006019413788e1000d003e318821e801b00043d8400983b620ca003c0031036201c10b87c915be01ca001c0070012000c0ef4007801a001c01087f0801b0254003c0ff00121fc405d87f11062010441e81eb105e20cc0048837000e20e4171804717c2159c41f89590b92003c3da817f14a50026112804d0012001c52981de80132b3400483b1004620c40168225001a2b3400883f10a9e011c01384f30832067c2f54027805a00341128011008e001c2a7800907e208a4013802b119227ac29b4027805205c431884f311920812011c00705c62134020883d0a9e2b340168807123a20fc41c88330fe21264126820f0ae9003e24c8bff158d00362128557008e19245668225000e011c00683f1002200e425a84e9161a019c1c488be801b139c354800d0db200b440384e7008220f400382e31062294c121800f02a61e8c48587a90342155c023820f07ce1bec26b85330b8e105c004883e801f001c41e883114a6090c3d48737005a01a44038081041e1fc2006c04d04490026023854f0bbe0b7c35c8175085a0da4603831f0c360f2c0c3848c800f07ac4178007001a171c00783e107e220c441187e306c6033c05080370012121c09985b50d5220fc25f8b030cba111c1bc87410f610026003800f10460fc40118037107a068400783f11062195c003882306c61f8c06780a1045a0f8400685c7008e0024351883f082e1ec43ac8a2903ca10ea004c007001e208c3f18363019e28a4003800f10460d8c1f88b030fc6033c00480270ece01c40068047082208e40314037800e003c411836307e21f8c067800901d201c41168041099a008c58c83ad07422c0a011c3630fc6033c03a400f801a011c3a7800f034e003c0038047149213dc15e80370b2a0c9c01184610dc5008e007804714920af427b80370b2a0c9c1c283790e9e008c05080ad080e20c400685c708a6123c24381330d5220fc544865d086e1d7434440379452003400780ab179d003e023800d000e00dc00785810586076438f84070682143a007c047000e003401b8a4900da01bc2068341001e007a037c0470e9e001c0068037004620c40368a49043a083427b831b005a2d0c05680c50342036c0d5858b003e0e541a0818d080e233422985d9069e171c41f880707ce20f432b841707621ecc3d889a902d61d5437d8759038a20d420d843509be01bc06088aa81b713dc161859511ea1202011c023115d031624383c30cee27c40d582c2815b011c524821d046d020648a824a80db011c003800d039200da031c5ff0c9d00de45f899d07b9003e31888bf064e0312006c00d001e22fc318800701ce06ac41180370b1e225c1c288ee806f010400788bf00c60c9400380e71046101c00788bf00c60c940068631008e001c07380230356208c5da803680c700342c2800f117e0cf419a4037880e27d41d983a50b1d003e00380e7001a06ac0c28007001e0b040738823001a06ac06e801f075e10340068047000e039c0d589f1001e208c52484830d99003e0068047000e039c4118a490356003c01b801f145e011c00380e70872292401b81c2804706c40d5801100462f0c01583c7114e273415e86e4801b001c0738047001a018c3188719117d018e52488c9058d003600380e7008e00340318a49006e0b1a031c063000e039c4118631117e12042cb4063801a001c230806d1452039c4a885911632230c31884f7006e1b32006c063001a01b61d983a50b250036003806308c20032031c00701ce06f2006c01f00fe001c00f805b005a18c451381c30246123a003c02d000e0aec02382b91492003441188c9006e003c07981091452164c03183910ece0e94207406388aa0f1c474400d800e0aec023874f07e20ae452484f901e600b40848a3701b6256c22a4007800e02b403681b30e9600340f7804106b90036036874b118a166416481b309f2003400382f300c6020447185ed01b6256a040c83d034220fc0a8896880c701b400381b309f200340168aa708aa018c51b40718366) (q (ReplayFast.packedGroup 6 0x140ee8621127e03944a6889b005e128c17e890c8033035400c40878fe201ac1fd80e9010e039e2a287d8810f146c01085a70b4a191c3ca87a50afe1bac3a686ef0e4e1c543c988a512161e6c36e87690fb2001404380e681d3035441e40e78042169c32387950f4a15fc2d286ef0e4e080c375874d0e2a1b3c2cd8793114a242c3cd86dd0ed204bc00281810f0a03940aa866911360fb42518780800b04bc0ee82030302057400284df0672141a071c55113a101a61ef80910aa6004c0348377068a1f4c00f40d187be1544309405380420f9402940c980420342053c0210426217c35587a5072e0a940008759094215fc57786cb08be029c3648321171d02be0578a290191004606a801081c31af42ef80230aa20f7c054861b0c26147c0e989770995015e1428056804303540104053941e014c3b140d581aa01aa06ec10f017102b605680ab0171035601b80d51581032606480ad179d036e06d840681ab11f406a86c307be135408188a30cf1035623e86c307be175426a80d51391036e05e89f301710366315882300a2057c08540d7828a007a067c65d09322432065c56b0325032605780c90f5a02da064c09509ee163a063c4f5137d031604e8091112102ee07584cc814718ac35e8515109e304422640978c82031a041c0970106101a04bc0bb0a4a02f2041c9f313ba270c05c40818d7a14ba007c4f509e6086c140807717de003a01ac03506d6073a01ac143029616f406c400f89d2003a003c551043601bc320826104ba2f2404080f709d213cc01a802b049e08f41808367000e16fc177406f8c8213d40b684aa800f09fc4fd800706ce28ac00f85c505ce028a02fc03700d62b04213804d07be1efc4e2801301860ddc1a28069176a007c081861100be06a426680f90972020c103814f00dd01a64e2835b00260f7c5058209032a075c09a861703ce025c60440039582000c54880690fe209e43df82670ad6004c4e283df16420f341ab8a670b6201ac0dc8bb50769020612880808187026c02e40c1885e12ea005c42f001502fe2178390817b113c41840bb889220c205cc44b106102de4648830816b11c441840b188ea20c2057c0b1106102b605b8830815712b441840a1895220c204ec469106102561c7883081230fc4418408d8cce008433740898caa04c2043c26d0291006e00d831281030954119407f8502065a037c5590d5d007600e8328807701bc01d407d8aa206ea03ac55907f101ce2a5826280e317845b6406f8ab20c2a036c28b0191009e05a802680d7227401b406984ce000c5488ac10fe209e43df8057802607fc0b3801300ad019e011800c80af15640b187ce808f197c34640038006223a021c003142500e60018298805b000c14b4027800621ba011c00310762b04001802d0bb2069441880270d7a11b40108039004614bc49288371076206c41a8807042e136429f83e70ec61cd43b983df08de09c43ec815b029900e601c8043010e20da021c0390d7a009c2ec83bb106e069427888f101f6147c3a181f70bd202e41958a368073000c01c883a808314fc41a40398072238c40d802d004e1af4179803900d6069441883e707be008428d8807042e20d426c87630e6a002401f827111a21f6201fc56b0c4500f60018273107500e635e84af07b2132c2ec80270d7a12bc204869f0c5201fc58883d9176a035c2ec81a509220e94537402d805a1af42ec843c805b000c4878003111216ac02b40278d7a041a00cc0031575003601c8305044618fc0d2800d004a0064132816903ea05bc15f82c70ba6033c0054019801a06940148305008e038a006c019001a009c46b80f90a3e0f3a006c00304460c1403382c1059200640d2802d0c7e01040908635007a0674082803900421aa4006888310de124c3f380430cda171c3d485010ed6147c1cd853b022e104c215400d844606941828019005a04145b1806705821aa4164863f0082048431a819d007201a4140803f0a02171c00640698006088c0d28305003200b40828b630c7e01040908635007a045414d8079104a179404e850080cf088c0d28305003200b408280410242045407888250bca140428f8063958200da01ec063007a24e2031c3050c7e1e1c142803f11ae1aa428085c704460694020819d00720b24021800d801a02d421387790f95010e001888310fa1de4437403d860a18fc3c38285007e140411181a5020a0104090811501e21794412402d866200f404840198032088c18280390c7e097c13f826502be010c0c3818b010a00b44318089017e0b5a021c80b144a1102016c0030c7e02146058223060a097c142826502ce099c01c81a5106214042f2802d14a6090c3d486db006e191c35a8a42805b21c40168878806f000c41d401984460c1431f8265034a00640218119006e0b1c07a85010bf2235a021c63f00720064042880b04460c1412f8a25057e173445640198c7e088c1828265003218d408e81730a5213cc29682e50a0200ac1e089290c2d0066001863f04460c1412f826704ca054c01c81a5106200640b988750232283401b82c7059203d4042850111ae171c354804310fa21bc43b87e7018615043ba87a8808721d43608bcb0f2a1e6c3d287770a4621e406588608033088c18281a50e920cc40218019036e0afc067806280330c143a48223034a) (ReplayFast.packedGroup 6 0x4027806100a22c8c3168c1d17f610342298177064a0b2424e8a44801b0054003c00304ce003c003800d1581003e001800f00d6000401e80c304e100564458001000600f402e8270801f000c1338ac1001e003613d806b0002086c030817b044e051c3c7802b03aa019c0898bfb003e18ac048810307be0974266800d13d9003e074800f0dc2000403f8ac0801f000403d883700822b0441b80010006099c03d80d90436013c00c8027000a003c041856b07be00c4229823b007e082416480cb0c2e268c0a985c70751003e00080d9000a00cc018808302be08240654003800603a2002c00114062b02001c0010006154456083df000a008c2ef86bd02c200ec05480d10c3601d428f808103a60c3c0768977099d0016002806a801b00a401280c0800b00040078ac107be000c2a8804d14163074016802f008a003402580150072038c1a280cd0009012e000804703ae07645a7404780022ed4024801e808b000c560800f005a00bc0268a5300ca279c01ac00107be15445058c1d0032010c30b85c718120404023804508a600d2022c00100320254266813b092a01145a740478002040400c8bb50092133400f849501ea034c022c2c912d220fa021c00100c20f7c2a88a0b183a06bc5da8bfb041602543158978805f00bc02f80010bae13c41ef8551141616bc5148a030c56049c03880bf17cd00be0008091140628a402f402d805e000a007cac1000600b437080010006086c320801915820f7c2a8800f0502025c03780250202170c03c82f313da0264266805508a60d64039839d148a294c2e3803591d620fa016c001000e086c32083df0aa200b400a80e312da01f401a8bb5080610140d786070c6a14ac30b40358002086c32083df0aa2025427a816d034603ac11884cd024a1d22003c00102ce09fc003402d8002013410d855100ae0184140806f0f1d002631f8008802700041a480611082104441180df0e3e072a008c00105161af41ef856b138a004c2378377064a16ec28f85a90a99002600082810436089c0bd8061027e019c56e8823081e0d0c03b4003800602245604003800620d429f8836800720dc44e89e70022000c011806310ea265c00b881b106a1f64403815b042e0f9c00487350ee6027c5b3401780020184051822702f607545fd401180c6279c04d80008007000c0168010800720fc41b801700ca011400c8003006a000440d8807105e085c1f288a90d221f6437e8838806b000400b80650032000c40d8807042e22a43ec813d13cd005e41b80450006005c01a8001103620e44178043010e150c3ec806d043100d6000800300f6005c022801910721f642e48543019e00d441940178002011400c800309fa15bc37e804b103620bc3ec804307ca150c02c806911f60b4416987950f261b6c00b890b030604b402381f3014a0a8c02986f68097012c0014045913a000c0628ac0805b024c001c0e9107e20d441b801909b214fc47d87950f361e4c3b487a50eee242c022802d103a000c064808d105d00b600080190a7e23ec3c9890b09b21e6c3bb87950ed21e94022881b005a024400180c905a601642298b2313cd02560198000811b1194169808c810700040a08137176a035a023c2f90105000e25382f9008d000601b8003000100ee2ef86bd02c20f7c01d80a90a5d024e01a8ac0811300d403540878d5623ec03480590f361e4c1698777121607cc1bd400180d6018c01a8000810712940234001800200da010c021012501a6010859c80cf035457c40598042248a021c0d510b900fe06a86a680570354177401981aa010a006c0d5101500260108762800b03542e24001906a2b0400280010fe220dc26c853f004603a4529801901aa008401184d90a7e1fc44cb802b001a201c1f3800907be15ac10783ef00262d1a015c02109b214fc40d83e7084e0f7c2b5821107de1efc01f833707a9006606a80210046294c4cb88390fb20c743b7891300b2206c033880707ce06fa000c0d501d201ac0218069107e008429f86470f26242c3ca84bd07f60064048809d0fe20004044881b107202b405780b9017a125405080950d1a00ac45f82008033008429f86470f26242c3cd877709b2131c3ca875300321fc2034c005106d011601085a70cda0704282402d804214fc47d879312161e6c3bb87950d5600b416985a0805b00843d286ab0ea214fc26c84c7054a117c55b8af68033008426c83e70ec6085405340059582038406a80431582038441f8045000a0064560808300d6024404e80ad1812154c03483df017602840158165040e0d444b98087005a06641b28bc6810701ac4a3855300d20f7c04180650176125405580a112d200ac2cc811b14a502ee04e809101ba1332041c55307be282c04e80910c82059c4fd81e90176302449d8083038502ee05580ba80330064002804500d603540348a54810f27ec2a983df1416024404e80ad1812190406380b701b5011641a8005158212f43f8806b07f603a404380e70042191c2ce87950ed21e941cb866d0fb2142402240878b32294c02fc4f10bae16442a883df01a2185c0f68b92800b0014017c55300bd001641a883f0fe201ac04380e901ce146c1fd87d90042167422e86470f2a1da422d87a5072e1bac3a686ef0e4e1c5436586cf0f262294485879b0dba1d64395812f131e))) (q (ReplayFast.packedGroup 3 0x18ac04780ee8017000413880190006087436087950f261e94485800d08a62ed423f847b18a20b6c0d582bf1436022c1628455102e002c05f400d80060254250802080132b04001806b0002089c0bd81d505ba011a003c00300d6000403080911646103405880b5067a007c0c7813b016e0072002cac10002000c10e804f00d5000e00486e10002000c004803d04f6099c06c80071582001435e83df0036020c0188be30a41002603580010006003c138800d000e05e4004400f800201b4006c06b000600340038271002e2b02006c001000e004402e888a800f000c003800f0032019441f800d04e200f4074855300d6) (q (ReplayFast.packedGroup 2 0x1af410e806116462fec303805b035e238c34c892a800b0014009806a800b03a403580050012001c560800d001620fa006c00100c200140048ac107be000c10e85510086282c0068bb508f6181c0c7805f0c2e187409d8a5318121324261803501662e5417980fc801b0004030821d00922c8c0e18b19031e) (ReplayFast.packedGroup 0 0x6e279c00280031582227400080850c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1158,(R u44 Z2130 44),(R u120 Z2892 120)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4161,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1404,Z2369,(R (R Z3209 u122 122) u125 125)⟩,⟨Z772,Z1571,Z2560,Z3413⟩,⟨Z973,Z1880,Z2730,Z3824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4082,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),(R u44 (R u43 Z2227 43) 44),(R u57 Z2926 57)⟩,⟨Z580,Z1431,(R u43 Z2394 43),(R Z3259 u125 125)⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),(R Z2615 u59 59),Z3524⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),Z2761,Z3868⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4114,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1320 u122 122),Z2306,(R u121 Z3040 121)⟩,⟨(R u6 Z641 6),(R Z1477 u125 125),Z2463,Z3302⟩,⟨Z882,Z1724,Z2651,Z3593⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u120 Z2794 120),Z4021⟩⟩,⟨⟨⟨Z463,Z4141,Z463,Z463⟩,Z1372,Z2343,(R u57 Z3122 57)⟩,⟨(R u7 Z700 7),Z1516,(R u57 Z2499 57),Z3341⟩,⟨Z928,(R u100 Z1826 100),(R u100 Z2687 100),Z3756⟩,⟨(R u7 Z1122 7),Z2064,(R u120 Z2838 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1202 120),(R Z2165 u108 108),(R u120 Z2897 120)⟩,⟨Z554,Z1411,Z2376,(R Z3232 u59 59)⟩,⟨(R (R Z791 u72 72) u96 96),Z1576,(R Z2567 u58 58),Z3441⟩,⟨Z985,Z1889,Z2739,Z3835⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4087,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1260 121),(R u44 Z2236 44),(R u121 Z2936 121)⟩,⟨(R Z602 u5 5),Z1451,Z2410,Z3264⟩,⟨Z849,(R u65 Z1676 65),Z2624,Z3563⟩,⟨Z1037,(R u70 Z1944 70),(R Z2776 u56 56),Z3876⟩⟩,⟨⟨⟨Z424,Z4118,Z424,Z424⟩,(R Z1345 u59 59),(R Z2323 u125 125),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u6 Z653 6),Z1481,Z2477,Z3317⟩,⟨(R Z892 u66 66),(R u100 Z1733 100),Z2675,Z3613⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),Z2817,Z4026⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4146,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1377,Z2356,Z3178⟩,⟨(R u71 Z714 71),(R Z1528 u96 96),(R u121 Z2516 121),Z3373⟩,⟨Z935,(R u100 Z1837 100),(R u120 Z2691 120),Z3776⟩,⟨(R u7 Z1129 7),(R u57 (R u43 Z2078 43) 57),Z2843,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4071,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u57 Z1223 57),(R (R Z2169 u108 108) u122 122),(R u120 Z2905 120)⟩,⟨Z565,Z1421,Z2380,Z3243⟩,⟨(R u1 Z811 1),(R Z1582 u96 96),(R Z2588 u122 122),Z3491⟩,⟨Z994,(R Z1900 u69 69),(R Z2748 u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4093 u32 32) u96 96),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1291 u58 58),Z2283,(R u121 Z2943 121)⟩,⟨Z616,Z1457,Z2418,Z3276⟩,⟨Z863,(R u65 Z1684 65),Z2641,Z3570⟩,⟨Z1045,(R u70 Z1950 70),(R u120 Z2783 120),Z3882⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4132,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1354,(R Z2328 u125 125),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u70 Z668 70),Z1490,Z2485,Z3321⟩,⟨(R Z897 u66 66),(R u43 Z1760 43),(R u120 (R u100 Z2679 100) 120),Z3663⟩,⟨(R u70 Z1097 70),Z2005,Z2823,Z4031⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4151,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1384,Z2360,(R Z3183 u58 58)⟩,⟨(R u71 Z723 71),(R Z1533 u96 96),(R u121 Z2525 121),Z3380⟩,⟨(R Z945 u67 67),(R (R u100 Z1847 100) u108 108),Z2702,Z3784⟩,⟨(R u71 Z1144 71),(R u121 Z2096 121),Z2849,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4076,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1235 57),(R u43 Z2185 43),(R u120 Z2909 120)⟩,⟨(R Z576 u108 108),(R Z1426 u96 96),Z2385,Z3255⟩,⟨(R u65 Z830 65),Z1586,(R Z2593 u122 122),Z3512⟩,⟨Z1002,(R u6 Z1915 6),Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4097 u32 32) u96 96),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1307,Z2301,(R u121 Z3027 121)⟩,⟨Z625,Z1466,(R Z2433 u107 107),(R u120 Z3295 120)⟩,⟨Z875,(R (R Z1715 u2 2) u36 36),Z2645,Z3579⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),(R u120 Z2790 120),Z4016⟩⟩,⟨⟨⟨Z454,Z4137,Z454,Z454⟩,Z1366,Z2335,(R u57 Z3112 57)⟩,⟨(R u70 Z676 70),(R Z1505 u32 32),(R u57 Z2490 57),Z3331⟩,⟨Z905,(R u100 Z1775 100),(R u100 Z2683 100),Z3735⟩,⟨(R u70 Z1103 70),(R u120 Z2045 120),(R u120 Z2834 120),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨Z506,Z4156,Z506,Z506⟩,Z1391,Z2365,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1550,(R u121 Z2532 121),Z3386⟩,⟨(R Z950 u67 67),Z1852,Z2722,Z3801⟩,⟨(R u71 Z1152 71),(R u121 Z2109 121),(R u120 Z2887 120),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2148,(R u120 Z2893 120)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4165,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1405,Z2371,(R Z3210 u122 122)⟩,⟨Z778,Z1572,(R Z2562 u58 58),Z3415⟩,⟨Z977,Z1883,Z2733,Z3825⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4083,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1255 121),(R u44 (R u43 Z2229 43) 44),(R u57 Z2927 57)⟩,⟨Z590,Z1434,Z2396,(R Z3260 u125 125)⟩,⟨Z840,(R u1 Z1659 1),(R Z2616 u59 59),Z3545⟩,⟨Z1032,(R u70 Z1938 70),Z2762,Z3873⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4115,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1321 u122 122),Z2311,(R Z3050 u107 107)⟩,⟨(R u6 Z642 6),(R Z1478 u125 125),Z2464,(R u120 Z3304 120)⟩,⟨Z884,Z1727,Z2656,Z3598⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),Z2796,Z4023⟩⟩,⟨⟨⟨Z466,Z4142,Z466,Z466⟩,Z1373,Z2345,(R u57 Z3123 57)⟩,⟨(R u7 Z703 7),Z1517,(R u57 Z2502 57),Z3352⟩,⟨Z929,(R u100 Z1828 100),Z2688,Z3763⟩,⟨(R u7 Z1124 7),(R u57 (R u43 Z2067 43) 57),(R u120 Z2839 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2166 u108 108) u122 122),(R u120 Z2900 120)⟩,⟨Z555,Z1415,Z2377,(R Z3233 u59 59)⟩,⟨(R u1 Z798 1),Z1578,Z2570,Z3443⟩,⟨Z986,Z1890,Z2742,Z3837⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4088,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1261 121),(R u44 Z2239 44),(R u121 Z2937 121)⟩,⟨Z609,Z1453,Z2411,Z3265⟩,⟨Z854,(R u65 Z1679 65),Z2632,Z3564⟩,⟨Z1039,(R u70 Z1946 70),(R u120 Z2780 120),Z3879⟩⟩,⟨⟨⟨Z431,Z4120,Z431,Z431⟩,(R Z1346 u59 59),(R Z2325 u125 125),(R Z3100 u122 122)⟩,⟨(R u70 Z661 70),Z1486,(R Z2482 u108 108),Z3318⟩,⟨(R Z894 u66 66),Z1736,(R u100 Z2676 100),Z3620⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),Z2819,Z4027⟩⟩,⟨⟨⟨Z474,Z4147,Z474,Z474⟩,Z1378,Z2357,(R Z3179 u58 58)⟩,⟨(R u71 Z717 71),(R Z1529 u96 96),(R u121 Z2519 121),Z3375⟩,⟨Z937,(R u100 Z1838 100),(R u120 (R u100 Z2692 100) 120),Z3778⟩,⟨(R u7 Z1130 7),(R u57 (R u43 Z2080 43) 57),Z2845,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4072,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1225 57),(R u44 (R u43 Z2175 43) 44),(R u120 Z2906 120)⟩,⟨Z567,(R Z1422 u96 96),Z2381,Z3244⟩,⟨(R u65 Z821 65),(R Z1583 u96 96),(R Z2589 u122 122),Z3495⟩,⟨Z999,(R Z1901 u69 69),(R Z2750 u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4094 u32 32) u96 96),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1292 u58 58),Z2297,(R u121 Z2944 121)⟩,⟨Z618,Z1460,Z2422,Z3291⟩,⟨(R Z868 u2 2),(R u65 Z1685 65),Z2642,Z3572⟩,⟨Z1048,(R u70 Z1951 70),Z2784,Z3883⟩⟩,⟨⟨⟨Z448,Z4133,Z448,Z448⟩,Z1357,Z2329,(R u57 Z3106 57)⟩,⟨(R u70 Z670 70),Z1491,(R Z2486 u108 108),Z3323⟩,⟨Z898,(R u43 Z1763 43),(R u120 Z2680 120),Z3716⟩,⟨(R u70 Z1099 70),(R u100 Z2038 100),Z2824,Z4032⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4152,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1385,Z2361,(R Z3184 u58 58)⟩,⟨(R u71 Z726 71),Z1534,(R u121 Z2528 121),Z3382⟩,⟨(R Z947 u67 67),(R (R u100 Z1849 100) u108 108),Z2707,Z3786⟩,⟨(R u71 Z1146 71),(R u121 Z2098 121),Z2850,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4077 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1246 121),(R (R u43 Z2196 43) u59 59),(R u120 Z2910 120)⟩,⟨(R Z577 u108 108),(R Z1427 u96 96),(R u43 Z2388 43),Z3256⟩,⟨(R u65 Z832 65),Z1640,Z2594,Z3515⟩,⟨Z1003,(R u6 Z1923 6),Z2758,Z3862⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4099 u32 32) u96 96),(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1317 u122 122),Z2302,(R u121 Z3029 121)⟩,⟨(R Z627 u69 69),Z1468,(R Z2434 u107 107),Z3296⟩,⟨Z876,(R u100 Z1720 100),Z2646,Z3582⟩,⟨(R u6 Z1067 6),(R u7 Z1977 7),(R u120 Z2791 120),Z4017⟩⟩,⟨⟨⟨Z457,Z4138,Z457,Z457⟩,Z1369,Z2337,(R u57 Z3116 57)⟩,⟨(R u70 Z677 70),Z1512,(R u57 Z2493 57),Z3333⟩,⟨Z907,(R u100 Z1778 100),(R u120 Z2684 120),Z3737⟩,⟨Z1105,(R u120 (R u100 Z2049 100) 120),(R u120 Z2835 120),Z4037⟩⟩,⟨⟨⟨Z512,Z4157,Z512,Z512⟩,Z1395,Z2366,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1552,Z2537,Z3388⟩,⟨Z951,Z1860,Z2725,Z3803⟩,⟨(R u71 Z1153 71),Z2117,(R u120 Z2888 120),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4063,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u120 Z1193 120),Z2161,(R u120 Z2894 120)⟩,⟨⟨Z527,Z4166,Z527,Z527⟩,Z1409,Z2372,Z3211⟩,⟨(R (R Z786 u72 72) u96 96),Z1573,(R Z2563 u58 58),Z3417⟩,⟨Z979,Z1884,Z2736,Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1257 121),(R u44 (R u43 Z2230 43) 44),(R u57 Z2928 57)⟩,⟨Z599,Z1439,Z2398,(R Z3261 u125 125)⟩,⟨Z845,(R u65 Z1670 65),(R Z2618 u59 59),Z3546⟩,⟨Z1034,(R u70 Z1940 70),Z2770,Z3874⟩⟩,⟨⟨⟨Z417,Z4116,Z417,Z417⟩,Z1322,Z2315,Z3052⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),Z2469,(R u120 Z3307 120)⟩,⟨Z886,(R u100 Z1730 100),Z2662,Z3610⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),Z2804,Z4024⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4144,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1374,Z2348,(R u57 Z3124 57)⟩,⟨(R u7 Z704 7),Z1525,(R u57 Z2503 57),Z3353⟩,⟨Z931,(R u100 Z1829 100),(R u100 Z2689 100),Z3767⟩,⟨(R u7 Z1126 7),(R u57 Z2070 57),(R u120 Z2840 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4069,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1216,(R (R Z2167 u108 108) u122 122),(R u120 Z2902 120)⟩,⟨Z561,Z1416,Z2378,(R Z3234 u59 59)⟩,⟨(R u1 Z802 1),Z1579,Z2579,Z3445⟩,⟨Z988,Z1892,Z2745,Z3839⟩⟩,⟨⟨⟨Z368,Z4089,Z368,Z368⟩,Z1269,(R u44 Z2242 44),(R u121 Z2938 121)⟩,⟨Z610,Z1455,Z2412,Z3267⟩,⟨Z856,(R u65 Z1681 65),Z2633,Z3566⟩,⟨Z1041,(R u70 Z1947 70),(R u120 Z2781 120),Z3880⟩⟩,⟨⟨⟨Z437,Z4121,Z437,Z437⟩,(R Z1347 u59 59),(R Z2326 u125 125),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u70 Z664 70),Z1487,(R Z2483 u108 108),Z3319⟩,⟨(R Z895 u66 66),(R Z1744 u66 66),Z2677,Z3635⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),Z2820,Z4029⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4148,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1379,Z2358,(R Z3180 u58 58)⟩,⟨(R u71 Z720 71),(R Z1530 u96 96),(R u121 Z2522 121),Z3376⟩,⟨Z939,(R u100 Z1841 100),(R u100 Z2693 100),Z3780⟩,⟨(R u71 Z1139 71),(R u57 Z2081 57),Z2846,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4074,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1226 57),(R u44 (R u43 Z2179 43) 44),(R u120 Z2907 120)⟩,⟨Z570,(R Z1423 u96 96),Z2382,Z3247⟩,⟨(R u65 Z824 65),(R Z1584 u96 96),(R Z2591 u122 122),Z3505⟩,⟨Z1000,Z1905,(R Z2751 u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4095 u32 32) u96 96),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1293 u58 58),Z2299,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z619,Z1462,Z2424,(R u120 Z3292 120)⟩,⟨Z872,Z1687,Z2643,Z3574⟩,⟨(R Z1051 u69 69),Z1952,Z2787,Z3885⟩⟩,⟨⟨⟨Z450,Z4134,Z450,Z450⟩,Z1360,Z2330,(R u57 Z3110 57)⟩,⟨(R u70 Z673 70),Z1499,(R Z2487 u108 108),Z3325⟩,⟨Z900,(R (R Z1769 u3 3) u36 36),(R u100 Z2681 100),Z3719⟩,⟨(R u70 Z1100 70),(R u100 Z2042 100),(R Z2829 u56 56),Z4033⟩⟩,⟨⟨⟨Z501,Z4153,Z501,Z501⟩,Z1389,Z2362,Z3199⟩,⟨(R u71 Z727 71),Z1547,(R u121 Z2529 121),Z3384⟩,⟨(R Z948 u67 67),(R (R u100 Z1850 100) u108 108),Z2712,Z3787⟩,⟨(R u71 Z1148 71),(R u121 Z2100 121),Z2858,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4079,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),(R u44 (R u43 Z2224 43) 44),(R u120 Z2911 120)⟩,⟨(R Z578 u108 108),Z1428,Z2390,Z3257⟩,⟨(R u65 Z834 65),(R u1 Z1644 1),Z2595,Z3517⟩,⟨Z1004,(R u6 Z1924 6),Z2759,Z3864⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4100 u32 32) u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1318 u122 122),Z2303,(R u121 Z3036 121)⟩,⟨(R Z628 u69 69),Z1471,Z2435,(R u120 Z3298 120)⟩,⟨Z878,(R u100 Z1721 100),Z2647,Z3589⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),(R u120 Z2792 120),Z4018⟩⟩,⟨⟨⟨Z459,Z4139,Z459,Z459⟩,Z1370,Z2339,(R u57 Z3117 57)⟩,⟨(R u70 Z679 70),Z1513,(R u57 Z2496 57),Z3335⟩,⟨(R Z924 u3 3),Z1784,(R u120 (R u100 Z2685 100) 120),Z3739⟩,⟨(R u7 Z1118 7),(R u120 Z2051 120),(R u120 Z2836 120),Z4039⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4159,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1400 u32 32),Z2367,(R (R Z3207 u122 122) u125 125)⟩,⟨Z735,Z1553,Z2541,Z3390⟩,⟨Z953,Z1866,Z2726,Z3817⟩,⟨(R u71 Z1155 71),Z2124,(R u120 Z2889 120),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4064 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u120 Z1196 120),(R (R Z2164 u108 108) u122 122),(R u120 Z2896 120)⟩,⟨⟨(R u44 Z543 44),Z4167,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1410,Z2374,Z3220⟩,⟨(R (R Z789 u72 72) u96 96),Z1575,(R Z2565 u58 58),Z3427⟩,⟨Z982,Z1886,Z2738,Z3833⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1258 121),(R u44 (R u43 Z2233 43) 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z601 u5 5),Z1450,(R u43 Z2401 43),(R Z3263 u125 125)⟩,⟨Z847,(R u65 Z1673 65),(R Z2619 u59 59),Z3550⟩,⟨Z1035,(R u70 Z1941 70),Z2771,Z3875⟩⟩,⟨⟨⟨Z421,Z4117,Z421,Z421⟩,(R Z1344 u59 59),Z2317,(R (R Z3074 u58 58) u59 59)⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),Z2471,(R Z3313 u96 96)⟩,⟨Z889,(R u100 Z1731 100),(R u120 Z2674 120),Z3611⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),Z2806,Z4025⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4145,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1375,Z2351,Z3158⟩,⟨(R u7 Z706 7),Z1526,Z2511,Z3372⟩,⟨Z933,(R u100 Z1832 100),(R u120 (R u100 Z2690 100) 120),Z3775⟩,⟨(R u7 Z1127 7),(R u57 (R u43 Z2076 43) 57),(R u120 Z2841 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4070,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1220 57),(R Z2168 u122 122),(R u120 Z2903 120)⟩,⟨Z564,Z1417,Z2379,(R Z3237 u59 59)⟩,⟨(R u1 Z804 1),(R Z1581 u96 96),Z2583,Z3446⟩,⟨Z992,Z1895,(R Z2747 u125 125),Z3841⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4091 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,Z2276,(R u121 Z2942 121)⟩,⟨Z612,Z1456,Z2416,Z3270⟩,⟨Z860,(R u65 Z1682 65),Z2639,Z3568⟩,⟨Z1043,(R u70 Z1949 70),(R u120 Z2782 120),Z3881⟩⟩,⟨⟨⟨Z440,Z4122,Z440,Z440⟩,(R Z1348 u59 59),(R Z2327 u125 125),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u70 Z667 70),Z1488,(R Z2484 u108 108),Z3320⟩,⟨(R Z896 u66 66),Z1746,(R u120 Z2678 120),Z3645⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),Z2821,Z4030⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4150,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1383,Z2359,(R Z3181 u58 58)⟩,⟨(R u71 Z721 71),(R Z1531 u96 96),(R u121 Z2523 121),Z3378⟩,⟨Z942,(R (R u100 Z1846 100) u108 108),Z2700,Z3783⟩,⟨(R u71 Z1142 71),(R u57 Z2083 57),Z2847,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4075,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1229 57),(R u43 Z2181 43),(R u120 Z2908 120)⟩,⟨(R Z575 u108 108),(R Z1424 u96 96),(R u43 Z2383 43),Z3254⟩,⟨(R u65 Z826 65),(R Z1585 u96 96),(R Z2592 u122 122),Z3509⟩,⟨Z1001,(R u6 Z1914 6),(R Z2752 u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4096 u32 32) u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1294 u58 58),Z2300,(R u121 Z3026 121)⟩,⟨Z622,Z1465,(R Z2430 u107 107),Z3293⟩,⟨Z873,Z1693,Z2644,Z3575⟩,⟨(R Z1053 u69 69),(R u7 Z1974 7),Z2788,Z4015⟩⟩,⟨⟨⟨Z451,Z4135,Z451,Z451⟩,Z1365,Z2332,(R u57 Z3111 57)⟩,⟨(R u70 Z674 70),Z1500,Z2488,Z3328⟩,⟨Z902,(R u100 Z1773 100),Z2682,Z3733⟩,⟨(R u70 Z1102 70),(R u120 (R u100 Z2043 100) 120),(R u120 Z2833 120),Z4034⟩⟩,⟨⟨⟨Z503,Z4155,Z503,Z503⟩,Z1390,Z2363,Z3200⟩,⟨(R u71 Z729 71),Z1549,(R u121 Z2531 121),Z3385⟩,⟨(R Z949 u67 67),(R (R u100 Z1851 100) u108 108),Z2721,Z3789⟩,⟨(R u71 Z1150 71),(R u121 Z2107 121),(R u120 Z2886 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4081,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1251 121),(R u44 (R u43 Z2226 43) 44),(R u57 Z2925 57)⟩,⟨(R Z579 u108 108),Z1430,Z2392,(R Z3258 u125 125)⟩,⟨(R u65 Z835 65),(R u1 Z1649 1),Z2607,Z3519⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z2760,Z3866⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4101 u32 32) u96 96),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1319 u122 122),Z2304,(R u121 Z3038 121)⟩,⟨(R u6 Z638 6),(R Z1476 u125 125),(R u44 Z2436 44),(R u120 Z3301 120)⟩,⟨Z880,(R u100 Z1722 100),Z2649,Z3591⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R u120 Z2793 120),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z460,Z4140,Z460,Z460⟩,Z1371,Z2341,(R u57 Z3118 57)⟩,⟨Z682,Z1514,(R u57 Z2497 57),Z3339⟩,⟨Z926,(R (R Z1798 u67 67) u107 107),(R u120 Z2686 120),Z3746⟩,⟨(R u7 Z1120 7),(R u120 (R u100 Z2054 100) 120),(R u120 Z2837 120),Z4040⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4160,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1403,Z2368,(R Z3208 u125 125)⟩,⟨Z769,(R Z1555 u32 32),Z2548,Z3412⟩,⟨Z972,(R Z1874 u5 5),Z2729,Z3823⟩,⟨(R u71 Z1156 71),Z2126,(R u120 Z2890 120),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
