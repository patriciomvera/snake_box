import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050861) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 126457259802696) (lf 29139809902627) (lf 29139809902627)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 44535120437257) (lf 141302345474209)) (node (node (lf 100615582834835) (lf 12214255623) (lf 100615582834835) (lf 100615582834835)) (lf 270245118056103956) (lf 14966989007) (lf 66527500509225)) (node (node (lf 6241361941) (lf 117657945423896) (lf 6241361941) (lf 6241361941)) (lf 270248416591036442) (lf 123709622509781) (lf 7449927727))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 125358687682646) (lf 30239321546787) (lf 30239321546787)) (lf 55530505183301) (lf 6510338139)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 31337759301653) (lf 15435874311) (lf 31337759301653) (lf 31337759301653)) (lf 279253966913847318) (lf 132505178579145) (lf 1925227)) (node (node (lf 2214846487) (lf 15033172008) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 136904298930377) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 16107962464) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 12483338298) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 7969714099905612644488) (lf 12214255633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655833) (lf 51132995624981) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 128654940913716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429913244) (lf 423388948615217178) (lf 679987))) (node (node (node (lf 1679493) (lf 3211559) (lf 1679493) (lf 1679493)) (node (lf 58826892337187) (lf 16913399932) (lf 58826892337187) (lf 58826892337187)) (lf 127007083520195) (lf 436900847076114464)) (node (node (lf 117110136316053) (lf 15704563818) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 14027432133) (lf 130857454854342)) (node (node (lf 120407060603027) (lf 15435874321) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 1761367) (lf 132507057823917)) (node (node (lf 1008894837687255184) (lf 109963645616186) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228309023) (lf 68725718605901) (lf 1153058409375531192)))) (node (node (node (node (lf 548899) (lf 16980484285) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 138551887888456) (lf 55528357437477) (lf 55528357437477)) (lf 6644359235) (lf 139103322218701)) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 468418346611146760) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 13422362631) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 16040714443) (lf 136905372803303)) (node (node (lf 10537361557) (lf 126454038577176) (lf 10537361557) (lf 10537361557)) (lf 12819325083) (lf 123709622509769) (lf 132507192058063))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 1812127763) (lf 1187845) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 252215324504653832) (lf 1966087) (lf 252215324504653832) (lf 252215324504653832)) (lf 105015642742935) (lf 8855378520966094717072) (lf 59930565173291)) (node (node (lf 6375858207) (lf 1966120) (lf 6375858207) (lf 6375858207)) (lf 8389107741) (lf 9150593986187843240136) (lf 141303419347153))) (node (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 128658162139236) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 122610245099679)) (node (node (lf 83417800140907063963435012) (lf 14228168788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 6241755211) (lf 129757741613220)) (node (node (lf 7969822190145161560200) (lf 13422362641) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 46734747664404) (lf 68726792429613)) (node (node (lf 6509830175) (lf 102266795671606) (lf 6509830175) (lf 6509830175)) (lf 4228341815) (lf 14832853147) (lf 8121024568))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994520702001000833058) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 1966097) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717040857240) (lf 47834259308566) (lf 139104127590573)) (node (node (lf 6644080675) (lf 123157785346106) (lf 6644080675) (lf 6644080675)) (lf 105015844192414) (lf 53332555767837) (lf 2072763)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 9298167940976811344076)) (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (lf 7315365933) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 8781650092566125297862) (lf 132506789388489)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 119311441666201) (lf 1080995317913796782))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747289283) (lf 6376087639)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 58829174300739) (lf 486445941139456068)) (node (node (lf 119307280507029) (lf 16912449543) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 5704933443) (lf 486447590205374506)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 9150593986187843141784) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 57727649128485) (lf 128658296356966) (lf 57727649128485) (lf 57727649128485)) (lf 47834058006599) (lf 1008928926440472734)) (node (node (lf 86321931657363) (lf 14630821978) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 7315529805) (lf 495453140528414758)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 121510599237781) (lf 139104396091627)) (node (node (lf 87046200935750735069642768) (lf 119858981978166) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309039) (lf 1810525) (lf 141303956185305))) (node (node (node (lf 385055) (lf 3326265) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 47830433718291) (lf 1105937) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 5436465227) (lf 57731273498697)) (node (node (lf 2214830107) (lf 16912449553) (lf 2214830107) (lf 2214830107)) (lf 136351858458776) (lf 122610110881943) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 16107651130) (lf 6644129827) (lf 6644129827)) (lf 4094042145) (lf 68725718556701) (lf 138554170359994)))) (node (node (node (node (lf 1335443) (lf 141304157634800) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 136353669906516) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 128107132035269) (lf 6778806307)) (node (node (lf 7896026205551489900678) (lf 15033171975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 30239992635415) (lf 12396576851988690042896) (lf 1080992019110461640)) (node (node (lf 14832607389) (lf 13422362664) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 123709622493337) (lf 141303419363565))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 12175328513094859710530) (lf 486445941139210276)) (node (node (lf 119309428007061) (lf 327697) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813353) (lf 5839151123) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 119858847760436) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 51133398212635) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 16108044394) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 117108525670547) (lf 15301910628) (lf 117108525670547) (lf 117108525670547)) (lf 11215841098488869093392) (lf 14027432139) (lf 131407277777095)) (node (node (lf 87421711769747) (lf 15033171985) (lf 87421711769747) (lf 87421711769747)) (lf 8120639529) (lf 120960776315028) (lf 130307900350669)) (node (node (lf 123705863938201) (lf 128655075131446) (lf 123705863938201) (lf 123705863938201)) (lf 516127) (lf 53332555816989) (lf 140754200363224))) (node (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 44535120453701) (lf 123709890961617)) (node (node (lf 47832446984211) (lf 327687) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 6375989323) (lf 57731273269289)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 122060287959190) (lf 61030076833839)) (node (node (lf 11476983971) (lf 117661166649416) (lf 11476983971) (lf 11476983971)) (lf 34088887386144) (lf 139103322218715) (lf 8389492796))))) (node (node (node (node (node (lf 286727) (lf 17249050845) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 128656283091016) (lf 55528088969251) (lf 55528088969251)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 468418346611163204) (lf 141302345441489)) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (lf 270246767524872212) (lf 16040730831) (lf 132506789404901)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 279255615845777434) (lf 119311441764553) (lf 132507192090855))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 2066179465188917542920) (lf 15436144742) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 105015777091751) (lf 132506252353741) (lf 61030211084363)) (node (node (lf 2080595991) (lf 15301640232) (lf 2080595991) (lf 2080595991)) (lf 4094074909) (lf 123709622395033) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 136354475212896) (lf 26940786663461) (lf 26940786663461)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 46731190542357) (lf 13422362629) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1679437) (lf 129757943210180)) (node (node (lf 7969822190145161576596) (lf 12215001142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639543) (lf 46734814781461) (lf 68726792478797)) (node (node (lf 1318945) (lf 16107601972) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 414381199000682522) (lf 6577340466))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 138555109113976) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 53332622835744)) (node (node (lf 117110136348821) (lf 1966085) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 14832771277) (lf 130857454854310)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 51682885648454) (lf 139104396091597)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 68725718605853) (lf 1153058409375531192)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980353213) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 6644392003) (lf 139103322218653)) (node (node (lf 927837191354318982) (lf 3293521) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 100615985488019) (lf 13422878792) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 14966972615) (lf 132506789404873)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 136904298930391) (lf 132507192058031))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 112713432342723) (lf 6510338127)) (node (node (lf 5570224147) (lf 1089553) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 1663051) (lf 55531981545509)) (node (node (lf 252219172996694024) (lf 1966215) (lf 252219172996694024) (lf 252219172996694024)) (lf 104465954168998) (lf 8855446076609906966672) (lf 59930564976683)) (node (node (lf 3468267126628559306774) (lf 16643981352) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723570810925) (lf 8265118743802991411352) (lf 141303419314385))) (node (node (node (lf 684626317392527492) (lf 3326229) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128487) (lf 16107995236) (lf 57727649128487) (lf 57727649128487)) (lf 43435608825923) (lf 1008928926708973774)) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 414377900465750036) (lf 13429720636300764741676)) (node (node (lf 2214830105) (lf 109963377180726) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 14967070923) (lf 991288))) (node (node (node (lf 253969) (lf 3309873) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 15906611405) (lf 130857387475110)) (node (node (lf 981871590655615122) (lf 1966225) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858475188) (lf 51682885550102) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 105015844126878) (lf 68725987057741) (lf 1925339)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 126458065109076) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 401425) (lf 3318163) (lf 401425) (lf 401425)) (lf 3984766962290204688420) (lf 119311039013063) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 1712209) (lf 136904835899593)) (node (node (lf 14832378013) (lf 12080021544) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 136903762043033) (lf 1080995317913600174))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 128657491050586) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 10403094675) (lf 327685) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 58829979639883) (lf 486445941139456036)) (node (node (lf 119307817394327) (lf 16912539772) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 5704933395) (lf 495454789460115498)) (node (node (lf 14966595743) (lf 109963242962996) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 9150593986187708924056) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 57727649128457) (lf 16108011622) (lf 57727649128457) (lf 57727649128457)) (lf 56630151028807) (lf 1004422578034032798)) (node (node (lf 99516071190675) (lf 15033171973) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365801) (lf 6241755205) (lf 468430992672604198)) (node (node (lf 50031738707987) (lf 14362484822) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 119311307415701) (lf 132507057873101)) (node (node (lf 88521357631641) (lf 123157516910646) (lf 88521357631641) (lf 88521357631641)) (lf 4228309023) (lf 53332555817045) (lf 141303956185273))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 30238650343447) (lf 1187975) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 5436465223) (lf 57731273498665)) (node (node (lf 1946378261) (lf 16912621692) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 119311441649815) (lf 1957999)) (node (node (lf 3615787041520735256611) (lf 136351925076026) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166004293664) (lf 105180088500219139439820828) (lf 2072701)))) (node (node (node (node (lf 1597587) (lf 141304157634784) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 138552693194836) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530236715075) (lf 9298167940976408625308)) (node (node (lf 1450129) (lf 3342701) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 128107668906181) (lf 7181492323)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913945638) (lf 12396644407632502292496) (lf 1117020816129425608)) (node (node (lf 8117414157133615939732) (lf 14227767336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 136903762026697) (lf 132507192107217))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 29138736029715) (lf 12214255621) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 101715631349897) (lf 1187880) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813337) (lf 6107586627) (lf 1941613)) (node (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 50033349713947) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 15435874309) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 13758980293) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 15033573472) (lf 102815008792731) (lf 102815008792731)) (lf 8120639513) (lf 118761551593620) (lf 130307900350637)) (node (node (lf 725166411895472272) (lf 16107618358) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341815) (lf 51133398294605) (lf 140754200363192))) (node (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 57729259987013) (lf 141302345474265)) (node (node (lf 47832447049751) (lf 1105960) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986916) (lf 4058707078566841499718) (lf 66527500738633)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 279256166205636650) (lf 118761685827734) (lf 7449960527)) (node (node (lf 93469629776035) (lf 119860189937736) (lf 93469629776035) (lf 93469629776035)) (lf 34088618950688) (lf 123709890977949) (lf 8389361724))))) (node (node (node (node (node (lf 286739) (lf 17249050813) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 16107765832) (lf 55528894275619) (lf 55528894275619)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 468414498119122952) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 12482723847) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447589) (lf 13893198023) (lf 136904835916005)) (node (node (lf 3394471143134332141588) (lf 123155503644696) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12819341499) (lf 136903762043093) (lf 132507192090831))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 128657222615126) (lf 30239724216359) (lf 30239724216359)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 3422724115) (lf 1105925) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 144128933447761928) (lf 15704342535) (lf 144128933447761928) (lf 144128933447761928)) (lf 105015777091735) (lf 132506252353737) (lf 61030211084331)) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (lf 8389107765) (lf 136904298930329) (lf 141303419347177))) (node (node (node (lf 1122313) (lf 3227925) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 138553498501216) (lf 31338833174565) (lf 31338833174565)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 46732801155093) (lf 13422862408) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 5436448843) (lf 129757943210148)) (node (node (lf 7969822186296669536392) (lf 12482723857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 50583239802948) (lf 68726792478765)) (node (node (lf 2214846489) (lf 136351522422836) (lf 2214846489) (lf 2214846489)) (lf 1135011022027194524) (lf 423388398255423514) (lf 2039929))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (lf 58827831894059) (lf 127007486189767) (lf 53332488618016)) (node (node (lf 6641530511650192507012) (lf 1966213) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 15704342545) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 423386199232135190) (lf 139104396091565)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 53332555767885) (lf 2072811)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (lf 3615931174303144902723) (lf 139103053717709)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 14227767303) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524836) (lf 16040714439) (lf 136904835915977)) (node (node (lf 14832345243) (lf 16107372568) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 123709622509721) (lf 131407411994799))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (lf 117111478853827) (lf 6510338079)) (node (node (lf 3422773267) (lf 1187973) (lf 3422773267) (lf 3422773267)) (lf 3288719403) (lf 58829979623499) (lf 59930430971941)) (node (node (lf 252219172996677640) (lf 16643981319) (lf 252219172996677640) (lf 252219172996677640)) (lf 104465954168982) (lf 5839167571) (lf 495455339820105802)) (node (node (lf 10805829787) (lf 16912449576) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 9150593986187843240088) (lf 141303419314353))) (node (node (node (lf 900799099506311300) (lf 3211543) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999399) (lf 136354743648356) (lf 57728185999399) (lf 57728185999399)) (lf 47833655337027) (lf 1008928926708973726)) (node (node (lf 83418980840616371454885892) (lf 14362386518) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 5436448837) (lf 1892455)) (node (node (lf 50031738724379) (lf 14227767313) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 50583239688212) (lf 13429788191944442740780)) (node (node (lf 6509830173) (lf 116560447045686) (lf 6509830173) (lf 6509830173)) (lf 4228341791) (lf 14967070875) (lf 8121024568))) (node (node (node (lf 385041) (lf 3162419) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 17044108140563) (lf 16912523388) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 981886983952629915) (lf 16643981329) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116994424628740248) (lf 423386199232135190) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 105015575691422) (lf 68725987057693) (lf 1925307)))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 128657088397396) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 9298167940976811344028)) (node (node (lf 663569) (lf 3195245) (lf 663569) (lf 663569)) (lf 11879686315) (lf 128106595147913) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 14630469639) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 12684861589) (lf 12214255656) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 123709622493385) (lf 1080995317645164718))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 16107913306) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 10403111059) (lf 1089576) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 58829979607107) (lf 468429893160960036)) (node (node (lf 101715631349909) (lf 10200743953) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 6107619411) (lf 16040960235)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 1794139) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750325284) (lf 136354877866086) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 56630687899719) (lf 1843297)) (node (node (lf 117108257235091) (lf 15033475168) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 7315497029) (lf 495453140528185382)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 516151) (lf 53332555817037) (lf 141303956054201))) (node (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (lf 129204361715875) (lf 8486466157489704943750) (lf 123710025113761)) (node (node (lf 47830836387863) (lf 10200743943) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 6376005711) (lf 66527500755017)) (node (node (lf 4093878299) (lf 10200875032) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 122609976533143) (lf 7449960551)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 34088887451696) (lf 123709890978005) (lf 68726792364093)))) (node (node (node (node (lf 1597603) (lf 141304157569248) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049348) (lf 119861129461846) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042021443) (lf 1826911)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 128106595131529) (lf 6913024067)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 279253966913945622) (lf 132505178595529) (lf 1117024664621465800)) (node (node (lf 1302559) (lf 14362001448) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 119311307448473) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 46730922074131) (lf 12214902838) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 981897982156300482) (lf 130307766132901)) (node (node (lf 119309428072601) (lf 12080021521) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136309) (lf 6107586579) (lf 68726792478821)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 423388948615282762) (lf 811091))) (node (node (node (lf 1286277) (lf 3227941) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 138554169589866) (lf 32438747504683) (lf 32438747504683)) (lf 98531217785703672605851654) (lf 53332622934096)) (node (node (lf 99516339658901) (lf 15436128358) (lf 99516339658901) (lf 99516339658901)) (lf 97318457409680) (lf 14832738507) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 15301640209) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 120960574849172) (lf 139104396091621)) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341807) (lf 68725718605909) (lf 140754200232120))) (node (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 57729796874311) (lf 123709890961569)) (node (node (lf 84022336846697872777953286) (lf 12080021511) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524986900) (lf 14027448523) (lf 66527500738601)) (node (node (lf 6241394717) (lf 109961363914776) (lf 6241394717) (lf 6241394717)) (lf 279256166205636634) (lf 999917878962077846) (lf 7449960495)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 32989107322912) (lf 121510733455565) (lf 68726725247036))))) (node (node (node (node (node (lf 548883) (lf 16980484317) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 136352864600136) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 468418346611163144) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 14966972619) (lf 128108608659657)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 12819325099) (lf 119311441764505) (lf 132507192090799))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 16107880534) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 6510338135)) (node (node (lf 5570207763) (lf 1089543) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 252219172996694036) (lf 15704580202) (lf 252219172996694036) (lf 252219172996694036)) (lf 101717107859607) (lf 8265082710607389065360) (lf 59930565173323)) (node (node (lf 6375596059) (lf 15704342568) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 136903761928345) (lf 132507057856721))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 126459138850916) (lf 57727112241189) (lf 57727112241189)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 5167996997) (lf 127558718357668)) (node (node (lf 7969822190145161576584) (lf 12483436602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 50583239802900) (lf 68726792429645)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 14967087323) (lf 991336))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (lf 58827831861283) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 7822122132367603810436) (lf 16643981317) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 14832738501) (lf 127558852591782)) (node (node (lf 120409073868947) (lf 15704662122) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 51682885648406) (lf 139104127590605)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (lf 105015844192430) (lf 68725987057749) (lf 2072795)))) (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 123159530176596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (lf 7315234853) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524820) (lf 16040845519) (lf 136905372803301)) (node (node (lf 10805813397) (lf 136349643374616) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 136903762043081) (lf 1080995317913796814))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907571876035) (lf 52232909938767)) (node (node (lf 3025491222364862709779) (lf 10200743941) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 50033081278531) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 101167352037526) (lf 6107603027) (lf 495455339820105770)) (node (node (lf 10805829783) (lf 100067638165556) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 9150562459341049888920) (lf 132506789224625))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 138553766936676) (lf 26940786647049) (lf 26940786647049)) (lf 56629748359235) (lf 1008928926708908190)) (node (node (lf 83418980840616371656237060) (lf 14630469637) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 8781505959783715651750) (lf 6241787981) (lf 495453140528414790)) (node (node (lf 50029859659795) (lf 14228267092) (lf 50029859659795) (lf 50029859659795)) (lf 8120639541) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 6509830169) (lf 117659958689846) (lf 6509830169) (lf 6509830169)) (lf 516155) (lf 999920078253801626) (lf 8121024568))) (node (node (node (lf 647185) (lf 3277107) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 30238247673875) (lf 1187847) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 1695823) (lf 66527500755045)) (node (node (lf 1286173) (lf 16644186232) (lf 1286173) (lf 1286173)) (lf 136351858475160) (lf 122610110881991) (lf 9298240007368015970476)) (node (node (lf 3422904355) (lf 128655343566906) (lf 3422904355) (lf 3422904355)) (lf 4094107681) (lf 68725718556749) (lf 1794235)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 16107864148) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 1187977) (lf 3244397) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 119311039013061) (lf 6778806339)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 53331750395977) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 12482723880) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 136904298930389) (lf 1076488969238724782))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 6376087583)) (node (node (lf 84672462880915) (lf 12080021509) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 12175256455500821782594) (lf 486444291670442020)) (node (node (lf 101715094446217) (lf 10201735192) (lf 101715094446217) (lf 101715094446217)) (lf 3825655861) (lf 5839151171) (lf 15906726059)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 51133398278171) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 3837174991453258285064) (lf 138553901154406) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 7315628109) (lf 495452590436827174)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825541145) (lf 120960776315076) (lf 139104127639781)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 516143) (lf 68725987057755) (lf 136904835801273))) (node (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 1646665) (lf 141302345490593)) (node (node (lf 47832447000599) (lf 10201653272) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579221) (lf 5302214727) (lf 66527500754985)) (node (node (lf 6241361947) (lf 98966247473176) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 122060287959238) (lf 61030076833871)) (node (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 34088887451680) (lf 123709890977997) (lf 8389492828)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 252231819058266134) (lf 132506252353743) (lf 1117024664621449416)) (node (node (lf 2214846491) (lf 14630469672) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 136903762026649) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 46732801122323) (lf 12482723845) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 12080783412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655849) (lf 1744981) (lf 59930565189709)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913260) (lf 423388948615282714) (lf 811059))) (node (node (node (lf 1417349) (lf 3162407) (lf 1417349) (lf 1417349)) (node (lf 58827026571307) (lf 16644964472) (lf 58827026571307) (lf 58827026571307)) (lf 118210990497987) (lf 53332622934048)) (node (node (lf 117108525703317) (lf 15704342533) (lf 117108525703317) (lf 117108525703317)) (lf 131953275011216) (lf 15906480331) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 15302008932) (lf 102814874558611) (lf 102814874558611)) (lf 94300641405253634983526424) (lf 990910679573102740) (lf 132507057823949)) (node (node (lf 1008894837821472912) (lf 138550679928886) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341791) (lf 51133398294557) (lf 136904768684216))) (node (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 57729796874309) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 12080701492) (lf 87421443301523) (lf 87421443301523)) (lf 252230719546621972) (lf 14027448519) (lf 57731139051561)) (node (node (lf 4093878293) (lf 116558433779736) (lf 4093878293) (lf 4093878293)) (lf 279256166205571098) (lf 122060220711062) (lf 7449927759)) (node (node (lf 24741763391523) (lf 125357748158536) (lf 24741763391523) (lf 24741763391523)) (lf 1597507) (lf 139103053766869) (lf 68726725247036))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec39e8973176a25aa5dec52d0a922ede05c831096c7259c34a87d50fae0d8c4a18b850d621bfc4a5859b0b1e253c4a9852d16c52e1604e809b17092d8e4b386950d4a026c2a480b906262ebc4a383b316c52eb649d820b127e080c10481fd12ce1a5447788a9011a015c4568bad12a62edc4a5859b0b42169c4a7895b126e109420e852d177a151c2f48055105e208440f800b013e039c188836312860bb43e14bbd91de22a404680bd018629fa5dbcbad12a61abc49d820b127e07f4211894f0b2e167c4ad8937008e25ac5db833506c6250c07b8bbb839e04aa5dcc3d506392ede352805b00b22edc3b8880906192ede186838d176a1fe44b94bb5813a026c03e807b10221eec5d9c7b70e121e5a5d8c3b3128e2ebe17487c2975b163c2c2894b0846253a411c8a310452eae0e783fc906320c403b4ba9889215a25d3c0f70ad12e963b887b4974703dc18f4ba185c20c725cfc0c105f92b7e0628ade973b0e3c1fb4b9b843e1b425ccc34f05c62e5e1c782fa972b1edc4b54b93905e01525c8c3350f992e0e04e809b0dda2e0a5c7c3550f952e362968b8b818a151a5c4c41709452a064108a80970f11542b14b858e762e0e3dd896a97030e943fd4b7f818a0bf25b1cb6312d52df621186b096f7098c13385bf0b7a05340a984b5095a29fa41ec1091079220e45088828783104426d8444877f0f0403183be96f31a4c34a8a550f06296a5bbc4e509c21b0a5bac78b046a1b8a59ec46f16792dce0ae85ce96e3139c21f4b6f88da2db4370857f0f161e24088808a96db007423686e10dce1e2c11d4b6b9476162c5104b6996d227f42c589f896d3163c2d08a1e96cf139c2224b658f161ee25b1c05900b602743b887ba96b72d6c5254b618dda00bc01888c50dfe1b1c46c4b5f86a22d76023812c96b7281437f89a896b32d5c50086ff13492d5e37886f313312d563f38621146d2d4e2d1868e96a311943704b4f8b0e15ea5a6c1b106592d2e21d8b498b3a29ba5a3c4670af52d161e483f696870d3c3e54b418f760b043d84b3f8c86118c2be4b3d8f121b8259dc73b0d852ce610f86ea966f187c32f4b3588921baa599c43b0abd2cc646f873d11ad1ba6224821f0dd12cbe10f86e2965b10ec2ad4b2986ce1f72576c3670fb52ba64738ae915da0fc44578b29066a1f72595c21f065d2ca62cf8593118e2b8c4654b27866a1f6a576cae915da0d2c4594b0b8b261f7a576c8e715d20cd445b8aed01d62c2c45d8add11c61f441f888af01d622a44528021102e1c540268147028a063c0d881dc96170cfc4594aed87e222bc3ef8593164e232a574c8e715da0fc44578ae9116e2ca44658b2b16152ca61f888af0b262cb43ee4aed91ce2ba445b8b2915d92cb657488b707e222bc595c027004a0d9445d82e105fd2ca61d28027004a0c0a592c6270ac52c2e58587dc95d32ba45928b2787e222bc1b387df1617167c5854ae991960fc445783670b261f7c0758ae911762aac10f86ed004e008c12b88b2964b238c58fc6ed0e121c3c58f88da95d322cc57488e29647070c0a34ae98dda009c0118ae904ad2c7e55d88d6960f11543674b03872a0df21f8c3f111ce2bce1ad87ca95ab00a40128ad487e32c0c1f84ac187360df21f8caf301ee2b041f88b07039e234c2cb8b0a87e322ec5838aff116e009c01187d90dda22cc12c8027004a0fc41814af39606232c579858b163e234a579c0eb11962b043ec86ed0af611240148023090a2bcc4614b21881e11ca58fc02500462c760e7812c96370d8c3ef4ac1804a008c09681cf15812c663af8068962f1d3c3da4b15837e0b241f54abb8052009c55d4b138eba2c4621d86c295ef1d8c57b4b0f8d261b3a586c6930da52c2e57188c695db2bb44754b0988ce1b82583c025004604b2582c2c901152c0e1ab88b296031c243ec4aff86c61f7257ec21f15552bee37a87cc95f318f42bc4af78eca01a257ac7150fb12bce3ec8af18e2a238a577c7750dad2bb640888e295d710dc2ab485191422142574c70911b608a44594ae7837e0fb2572c58b0af1214e451885295832b044694ae38052009456f4ae1887a01a256fc52d0a912b761b1832c95b70e543fd4ad98862155a56bc76900d12b562f3854c95a711b42bf4ad18b0a1f7a567c5850fb92b362c287d895971c143ef4ac98b1e1f62563c6490afd2b162c58aa6958711242bd4ac1902e238a55fc75d0d892af622986ce95771a4c35a4ab9804e009417f4ab788ce2ab255ac43b09512ace38287d89563166c3ec4aaf8d361f0a556c5830af52aae1b1832e95531c24553c8170fb12a96233870d0dcd2a8e42b8867913a219a550c2e307360bea54fc4230d692a7634986b2953714bc3e14a998b0a15e254bc2e105fa0fdc08f831c952b1b1c36284e90ec201a2549c6c70d8a13a421f4a8f8a1a2a3a548c6950e7a1cb2547c2cd01152a3607d80f9045b08ac1168a7594ea002a545c0b90a8d2a2607b831c950f108c2a24a8584520c6a541c2190d9120f62c8857a906320f4412c055104a20c2540c81f001529fe0058055103e22844174a7d907622844434a7b874a1fe253cc4670aed29de21189fc94eb01dc41188a3107929ce41e807694e304242bd4a6f81c2156a536c3430f9529ae070831094d30d0c1ac899494cf0d0c1a789ae94cb297c52586ef14a5) (q (ReplayFast.packedGroup 6 0x15dc233894b12de30e4602893a98d7027404c8c490d1d31a638286e2981f0cf404e847d0132015c02d8be30c2e1a3c631847d12ae254c29a86310ace1f2c0758c0e98cf1c4c55a4c658e2225aa631c96f1893205c4b54be390062f8c624896a956b027404b8ab49893027404d8c4898af31744b54c17982e1b425f1cbe312d50d0e1a1893e97c711f419e809d0132015c02d875d17c61e0c4b18c5d12de317c62b861298c31c445884c5f902a1a3a62ec75d013a026c408870f0f75315e3e386ed0dea1b0c21d894a97c71d7423e8957013a026c04c809700ae016c2e88be30e061b0c3dd8811102a25bc4ad86130c42155432f81cf126e2f240a44be380f601f43cb4b95889215da23ec95700ae016c2e8847d0cf62f8c4a985810b12253c30c894b0a5e2a1c4af8b95013a026c03d807d0fca201c3c987970e061eea5cac09d0136201c5ca4c01985e25aa5f1cbe312de016c02b847d0b2e18642d28937129e255c29a85d10c622e3449f8c0117fe250a600c9370ba20d8c5fa880b18012f8e4ab863117c5312e34a86b2951b0c74546831a907f20fc03b4be397c61f2a5f3c7030d852f8e23e89570ba22f8c302894f06b624dc2d1894b0a6a15142b1847b0f8d2f8e23e805700b618642cc8be288fb255c04c809700ae016c4ad861317ce312c62b813f066a167c4b7858712a616744a585d10a6a187c2b187cf08fa197262dc53518b3187c5ff4c57926e256c2e88c558c423092625c0eb189618842c38c54989718840758c4b18ab254c29a8566989f1dcc3db4c4b8b0a30344b74c498eba1eda623c4a11295310621a86c30db2105261ec099012e0d9c2cf8c5298330e343fd4c0787361fea1a1c34306b6303c4a18937020203846034c1183fa2f5a606c7cb17c70d6c49b433d982230646238be3067a2b3c4b7433d988e312c4a18c4112e630642e8833d18192f8e6238c4b188225cc60c85d1066a2f8c4b78c0d92d63034610c6ed0f91303604e809b189d2f8e4a185850fb22f8c2bd844918421bb44b587091276258c5e2c69317892f8e2c287d9181a2f8c61e8b291891311e03e8079188d0cf604c8097066a0cf41a4893f126e161c629c0e10291312e60c8c4b12de30e46258c518f9625ba627c7bb189b1cec3fb4c478cd6311a604c09d012e1bb437d8c089897306430e85d10b0a311449b8c4b0fba19ac612895a989731044b985d106c631265c0893e988f171c3274c458132025c0848c4386ca051a620cc1900fa01e42ff86050c9d30fe34d86ce987b01e4479805b115a044c00d80b10882156a561c0eb158530ee17082fa986f02e461b4c398132025c19a834306b6250c49b81090b0e051a5a7c109169d0dae1b580e106dd30de20b855a986b082c54e4c1980b6015c60c85c70c2530ce10586b49863164c5944c2f813a026c40887090f7130b62b883329857027404b8c2988ce1c342c784a6984f163c3ef4c25839e197a611c0c505fd307e11486d0983330444a785d10cce19ac31e8957183225bc3ec8c1f184330344af4c1f8a5e25ac38a8a871295307610582fa98371d444b54c199822199c53689430f962bcc6078109126d305e114893a982b14b45c34c13813a025c03e88f300b622b423a84450945304603e80790b8e194a607c099012e0cd41ad8147126d3036387896a98170d746024c098952252a603c099012e01e4479811502360d840a44c058e021f32601c75d12d5300605c80c5061e24fa5ffc0f70acd2fb6253894a97cb14b42a24bb392c61bcc49d4b85970a166c4a785a112b62fd42f385d317c92e164a58bed12ce16b434a896b0d66259c04e809b00fa01ec39d8b850fa22eca5fec7970f6d2e1639e8b85102225ca5fdc96f17a21f1a5fcc6fb0f8d2fde2f38bf58a5a151a5f9c1c70cc52fc611b86e697df252c5f6c6ff12752fae2e9854697cf016c02b8be697d320544b54be78aa2184a5f2c9570fce25ca5f1c71512d52f8622a8bdf8eea1b3a1f9c81112d5093e1ab812d049e0fca5eec1cf008e0d5c0964bdb85c22f661ea831a97af0d8c1864bd58dde1f1a5e9c35912752f4637e893a979f1dd43684bc9866a1f2a5e1c6fd0f8d2ef62e8855c97230c6c12183f496c7038418945ad96c625bc49d86fd172216b25dac4210d612ec620d844d09092eb629b8a8094d71fa44b9482f81ee20861e4831c8b5b07f449d820b127e16b45358bb5126d207e3f386528b5b2d8c4b78bc312761bf4105893f040608240fe8967129e2efc2d6895b103e2ef4211894b0b462eb449b481f92762d8c5e445ad8d2a253c296856103fa19542d6881f0a8a151c35780b906220c4c5d8838d0ffa25ca40fc6950a5a23bc454808d0bce17a44b98055105e208440f8bb1177a0c3420e83b30016251c17887c2976304e41b083131762250a5e6c5e70fed2f2e40a880e97872d8c4b7893b0dfa254c5c88bc2979325bc37e8b90978f1cf43fc4bc584521b4a5e1c93b16c625bc37e820b127e080c10481fd12ce23bc454808d178624dc2c885870b1a252c4a7895b08462efc18880b90a9a15242f485310a6629fa5e1c93b176b2d8c5da896e977f1a5439f84250d612ed637e8bad86ba1f3a5b1c93b041624fc0fe89670d2a2eb45b18bbf12a6163c4a586ff17692efe5de894f0b36252c37f8bbe97831c2440887da977f259c34a8bb58d62) (ReplayFast.packedGroup 6 0x82c550492393aa0d944c3491f81b6246e188830f0546086a47bc8f70fed245e2cd89138e1a1f7a487c2e306963072485c59b120f1c4c3ef4903839e0d5c1fe48ff852e086247dc2e907920cfc54248f793d2175c4f348f384122a7200fc8e5003d23c6466890691db232448148e1917a23fa468c8ed11f522b646a88f6914b23a447948a391c223c2450c8c51149227e45c88a2913b22c4450489591ba227a449c8d91139222e45a889490e72304449487191a2222a437c8ad10e5023e4558870807b00ac01e4033914e00ca045c02110dd0136015804c809700ac0254049811e00d40244017802e022a00ac0150115004e009808a803f24ac00f49079226007a481c90f003d23fe481801e91f724cc00f48f79236007a479c92f003d23c6493801e914b242c00f48a391fe007a450c8f7003d227e491801e913b247c00f489591f6007a449c907003d222e48b801e90e723cc00f487191e2007a040c081003d01fe03f801e8087010c00f40418082007a01ec03d003d00ce019801e90df229400f40838106007a01fc03f003d01564398054801721cc005486d90e621c2425c8731095218e449888a9093224c4244077913a01da415c89d105520a644e8828904f227c413485d913e2172422c89f1089217e4518894906b228441a48419142218a41cc8a110bd0bce43782f2906b21b41794077908201da02ac83900a920ce4198054905720d402a400b9056002a414c8290015209e413800a99df10ec3634a978d2a2a6a19dc33b152d32563788c9496df005c5b74b6d802e2db2116c039045933b63e58a429957010c6554c178b36305a577c69b15dd32a60218ca899631c1c6584c358de630d216cc09305b1074604881d08197009406540cd804a0332107c027041d03f601b80fc846300e4118422f807208ba22ec03b08b910a60148428884f00a421340cf804a033a28dc0950a35146604a85188093008c02440c9804a0322675c713184d325e04e8c96988b164c6224b178e062c5a590c04316412dc60188b7096cf00c45b34475808611d2238c04308e111ce0218472888700c4221404d807a0132293c09d0a4d14ae04e852a8a53027429440e5805a0392073c02d01cd03a601680e885bb026c16e42df81360b7a0edc09903b5077e04c81de809700f402541e181320782547c043151d044e01f8112822b00fc08a4119807e046208bc03f022d090602082408477010411d411b807e046a21fc031087d0876017821c83bb02640ee423f808208fa11ec041047911160188444888300c422044478062111a10dc02f04350866017821898fb136c63e43c180620f02674c1cf069a0fda673c067078933963d985030f75338e20786e699c318c450647558ea61d54034483b907601da66fc29b04f130fe22a8c3e99bb17b466dc3ad0ff533660c082fc906f0154449883699af18c466ac5350ac5334e2eb8a0c99a30b8407b833b063d208e411800a90f3227c43c4ccf8f822ffa43bc889114621da666c5130892129a665c5d70fed33262e8865e998f03dc4bf4cc5803202d41c587ed04f1330e2d387de998308ac34f86d0997f137c3b74a7d94fa01da65ec4170d6932ee21786c299730e343fc4cb78a6a283258cc4390d851db63b08b188ed71dac033876c90fb228443e4cb585d20f6c1be4cb3846e0cca658c4650dcd0fa60dd81bf15310f9e1f4808507cd32be3df86ce995b04a409381cf1342011c4fe4cab88e213fc28687b499530f945474ca78c1e18340344ca58c12182c0344ca38c4a198c27985629943019403383bc993f06fc1f54c9d86220c340ca80e699370e544f74a939526326601886c6992f13942934c958d262df2649c2e919230f2418d4c8f88f21972582c0411609323601680310ab5322e4f189e113ce32262978a86990f163c57a4c85853e0ef2641c2e305c22722640c5850ab131fe349869514a120ee450883a98fb104425f4c7b946e166c4fd4c79805a00c42ae4c7797a225ba63ac70b12d531ce17182fa982f1c5460b4c718e7a1fda623c09d012e112422a8c46962f027404d8783162d319e2cd8c6698d70fcc3f38c6a98df315c4b74c6b87e617446354c6d8e1e1f7a635c9730fde2b6c4a34c098b0629e25fec70112752bee04e809b0e761edc3dd87830e06259c39e895e8c271a6c3ba8c1e88fb1fbc4a3445f8eea1fac4b343f3867a027404c805700b611f41f986130c322fa434743f388be257c1f9896f08fa0cf4456805b17fa2bec4a9857708da119c2208c090f8d2bee1f9896f15f62fb637687c695f70fcc4b78afb0c0a256c4ab861f0a6a117c4af847d013a025c2b187c708921bec5f64c17813a025c479807d094e12a4216847497fb0fcc4b7896308be2f544af4807813a026c3b987750f6e1d444b343f387e62bec23e87e5100e25ac04e809b00f601f45808bfc981f1bb460b43f387e62bee23e833d013a026402b805b0c2e1a3c57d896b102e25bc1a1c34f18720d0a57dc33d013a11f404c805700b6185c3478c4912de2bec376897308be257c2e886ef12d6258c3fb8be3813a026c39d873d0f6a1e0c4b34afb867a027423e809900ae016c30b868f0f92318a22fc47d17c6015c02d86170c32303c19e8c6b067a31b44b1896f013a026434788f300fa15dc40c8c3908be11cc3888ab488bf117c57d894a98db))) (q (ReplayFast.packedGroup 6 0x1a8435184490dce087c5c88985018a03c45fa82fd1502177c2ed839717252e4619a836515d3324c4e9484d85c628344cf852d0fb60cd44268983018a152417f887f882e07f4363484d866a0b8c1b289d1079e0e3c5c88c7288130b8c3f28d290a6a1024557845d14061f642d383cf071e343222ec535170d10263528d291b3e11dc6ca8d450b4e1a946ca87db066a14d417187c50ac6159c01d844915d2360437382cb0f86102422e823b062e0f3c1c783f718e60bf467481c903d20284426445d859600ec64c801d03c607d46c286c510461d5c3ae887f0f2613bc22e4d958a6a236c6ca85629b3f14d43e286a50ac6159c2248ae91b2a360437387d90fb60b2c2d583651b3b08ec6cdc01d03ea2a4a6cac03b05c6284c2e98d949b331c3c51a85350e261c3c6b58d970ac52fae0628bea9b2f11545024d9590ea1f0a6b5c7050e1e294a6afc4051ad6357c52289c71b1e1f642cf83cf071e33a44c84d9387b60ce46c8c2291a49363e3878a609abf34a46af8993137626e44db8535079e158c2b38d8f127a23f445b87d90fb6167c2cd833512ee26cc0e780f508a2197c1fd83f70bb2175414482d51061363e3828713137e11544d94d7f8e1e270a6afcd5f13420e3c1a58c73148207f46bf4d5f9a52357c1e7838f19d226042cf8a270e1e1f626c6c70f144d357e171853f1abe267c1e7834b1b170e3c17e837d19d20fdc0b880a3033e055c065884510a9357e171853f0a6a357c45988f9079e0e3c3e185630ace0dec1be8ce9081207c40a8814d02a62a044148843109e032c07e8d89866e0bf26afc53505c614fc1e7834b071e1f0c63982fd0ac6159c1be8ce9004e0804050803b081205346af4d878a1a11c26c2c09f01f203c4020823712f1360e3f28a589b031c143704d7f8eba1c3c3624d6b9ad635de69889c49ad735ac5148d67133935ae6b58b43135535ae6b58d7d1aee35b26becd67148535ee5898a409af31d743614d779ace0b8c29f88e7125a0f3c1a5838f19d20bf41be837b18e60fd40a6815303ce081c16a80cb108635d64208a810d4209aa6a8c4350829221627f8526880b0dcc2028885134628ec4de82e31aa229341e7834b071e33a463983f5130e090c2cf831b12461f726a8cd67134522161b98405110a355c6a88d73945226746b389b69aa335444c98d71978627126a8cd511ad735ac6b7c99f1adb359c51b4d6b85c635a629a87c29acf0d4c3e54d658fca296a442cd29110a358e4ce8d2b136d22164428d61933e34ac4dc4d5f819634de4148846910b34dc4428d57938e34ac4d648858a6a357c4c988b711fa24f46ab87c30ac60bbc1788d61104e22146b185bd0cba16fc27b84c5029a20cc43e84b89ac722dc47e8d61104e24f42ec85d5106621f46aa4d6188b211344df8d4b136521f6104839105ae098c43e4d5f8a6a0b8c3e18d519a5635426aec59f1ab70d943ee4d598e1226fa6abc6951aab1f944e04d5382a629fa6a8c6951a9f1f944d3484d9046213407e4d4d8e1229826a5c59b1a8b1c343ec4d3f812a02443314d37934234ac4dd4c8b86ca169c3ee4b279476288430f8a2e92af255c00b8013002a21c2571c56310eb197420484f30a8e151405f8479099a21d2440c2e30f85131e571852d0ba616f427b8880880b34dc694840513d2278c45f890513d626c44f389e50ba614bc645854517ea16fc2de8477083a031c05f85630ace131c0d187c302aa0b94413885490fb1d0414946ab86ca1f6a202cd29080a26d44c989bb137a22dc47e893d137226dc2e9852f0a8a16fc2de8423084a10740a681530ac613dc26387c305de209c6a3888510661bcc25c874111e5131e34986991a8d10162028a111a56266a202c2e31a521aac46b891d1476288451785d30a6a1f0c2a28bf50b7a101405f84c70ac62c9c27b8875885221d443e8a810d3e1172593cc8f0ac51aae1718d450a5e34ac4d08939116623e42e987c30a8a1a4c21186ab134a266469f870d164d35263f28a3e91031a6434b8693007615145fa8423017e22026a3c03b09ee220622e800b11013516695899e9a871a546a0c7e5146534fe17187c305fe31cc34b8699018e02fc1cb8a81172634f62f28d3b884a151269cc4b9104e221269bcd31135629344f98d359a562712699c85314e534c63e58d2f86b234b61a789929a570e3c4874d299a4e28b43188a1e9a4f18843138a1c96ab2d545214d2585d20c6a691c5010a16129a5d5c9a1175625d21a4c0f70ad50d1e1a3899506ba25e21a3c349068e25d2690c9d90e7a275268fc76d00d210f43644d1d858e0b2c0fd4d1b846a1baa68cc70b0dc1345e285850708290186030805d0c2e31e268ac043007e15ea689c1cf0cc134462858474979f1a6c5e74d0f947e175c5194d0d934e28fc4c581cf06ae0fda685cc7f1a131cf43584d07872a2f1a682c6950d61340e52c873d149532660178c989a030214328464d805e00b4188464b8c9a021c3254cff810601fc3284cfd837a0452026c097009933ee67d8995068225d267dc357067e25e267cca3b0bae28ba67bc9d5124e26ba678c98301ee274247bc8f719e21fda67ac55b032e155a679c10f065933c63fc839b1376175c4dc491f8032247a5a2c06502d124ce02180410dd523fe0fb88fe925f0cd41b38363131a276c0e78b44925725dc1b289ae924f) (q (ReplayFast.packedGroup 6 0x261406285470ba235026a4c70f1481350e2c987d90fba1c141b28a3d1b26274a6a0c2fd071a203c3ae8a40881329141718d49072f1a543e142d3845e1014204839705a521962f485e51049150e1718d5e88170bfc3de85430d690e5e6b3840885a70b4c50d8a3914c6174c2978b8b1322164c6958a4f1b1e1f62169c2e310ca2864473892d12da28dc29785d30c421f0c2df85bd029a0a4e0a981511aca102c5bd86a3095a12cc393882315022e4c5398397040e0b4c149486590ca18845068d43145e35544aa8915119e0b8c3ec87db0b26163c19a898313f6031417f82fd16be080410383990cae2e2c2a68da3083e2e4a432c865141a350c5178d4112aa245446782e31ad6164c2c7898313f60d4406282ff05fa07f41008207073235c45c98da3155e152451884170e0a1b1a6d1c5310a662a026b8c5e50a2d35ae3ec8d558e1e28d26a1c2e31a86082c3e18d550b1e27ec37f8a9e9aab1f643ee86ed066a1ad42a182fe90cb34ac6aa82e3079e0e3c1a58ce906fa31cc17e83f706f60fd455c814d02a60804103809105aa09ac4348865109220dc06585d50a5e16f43e1840b104e1f944924d5585c60f3c1c7834b19d20dec1fa8c731572024c1288243179e0c6c6aa859312fe23d429785d316f535563ec87dd1ad6248a6a7c52f1757174c5434409935a267c310899b0ba614bc6a788f9116624e417187c31b1a1a8c5bd85bf0b7a05340a98151095a12cc4138833107e0e5c1ee837a845f1014204822f148a268451d89bb1756368c5214bab8b0a1f745668d490dda0cd42c282e31342082c34a887e845f1024202822f137a271c4dc8d5513262eac6b84dad9b1a1f0c6bbc53d104d35661ac87ce975718842c287dd159a2eac56686ed0b0a1a5435a89c3082e1c246438557137e26cc2e88c8f17bd2eae310887d079e1bb419a8bab05d224ac0e783fb0486270c5e78d589757080c19a8695127a23f445b87c31b1a14f44138bab07ea0fdc12181cf063624aa5d5c695072620cc39f85d5095a1cc41bb85c0845f10241178d771755368e1a98d849aef34ac5278d0d8fca29225d5c22f1a9e26b2430c26b10ce211a117c409080a34344d1899f045e1bb456689ab0df61bbc4cc8da3134908be3e389ab0b0a1f7411789a5160226a2117c3350b0a1a5447c88b305c61dd4557853d0a7621fc5e786cf040a1124411857b10c203ac4108335132a08bc1b282af071e2eaa686c409080a0b8c6bb8d0d0c4228bc51b86950416161456687dd0dda0cd443f4dab92c224844184d0d9aee34ac5178a4d0b0a1f6468689ff0e2a292a686cd0d148e2c045254d0d92ba247446b82e31a1a2aba6c2c6fd0f9135de6bb8d850dda1bf437b8da3148d35de6c286fd1adb1c044ff4bbb808e2eea43fc6b5186e0bfa204c405081221fc30e8d6d1342290c4dd83531b5630246bb4dab94860d4c60289fc9b4f161c6d0c1090af135b643f84090c42267c6b689b89b1b1a8429d87c29af7089c1118a7496271d7436281fd173121fe2048b13148a268452189bb06a621fc6bbcd8d147921fe43f87c90e0235ec4fe4b138812101458989c7135a298c1a98d7714ae363637b87c89aef35dc3e48701141229846048ab7167a36826bbc70314c12c4e6bb8d8d1b4e2c4c4d58a3712da24b44b788e911ce0b8c6b28aaf1b5634345034dab8876160c2ab8ca70ed21b0a686c53b0a7a1a6c3ba82e30df22f3c36782270446114c4138d0d150220fc1ef837d07320e5c5c98da98baa145a589c7c70dee1bd44d48b131331369e6c686ed05c61f1c4d58a371b2635944ee87750d362abc5e786cf044e088c2248da70876160c5568cf50ab6043c08480e49b4f14ec473892d0a7a209c5408d3f0d9a0b8c38e8a070eba114c41f8d0d07be0df41c68399072e203c5c985d10a2f145c32e4d8d9b1a2d0c1c789ab14be0d2c3ae8c7303fa1b126d2cb9904a20fd26d1cc09156e2c242878da1837a193a6cfc6c70d86366615282189b2b2ddc2934d8d8dda36343818d729b1b29544d28d8586a61f226bec109065935ce3e38a5e9abf0e5c69bc20705f5102620285850fb21c3c53085850fb21c3c2048a350c422902204c5850fb21c3c20489c29a1b14f429d815114e9102617185850fb21c3c3ee8c8d0812174462b8ca705021f945208a35066a0b8c55c870f0dda14fc69f865d0cbe35ac686853d0a7629645e78039071e073c0e682fd18e6032c0f28d369a1b1f0c2de85bf155e1a7426284f1029a12e4571c883172510262c287dd066a1f64640855701721aec17e838d101d101669484050d4a357c2048a1b147229144e3893111d628ac2e982e310eb14b457187c2881310246b9840910ea35da64cc3590f9521d669484091ade21d45c8cd7d134121d617186a50a6a1f0c2b1803b17221f2c1a9899b116621d25c8c03b1432239c43a487f8e06290243ac5d310e9213643f8c72881334a42048a0b133a232c4a88911143a26dc50f852f05c6174c6c687e5144a1f0c2a385450d421a8c5bd85bd018e02fc20b8a81095a1c9c3638b9303fa0e5c16b829288131a946948d990fca10244e089b5137626e429685d30a8e15142b185670b7a16fc32e865f01421004256814d08f2047c21480c9109621ea204c2e30fca34a442685350812283c48c88d312b228fc5578a3d0fb60cd43e185630ace) (ReplayFast.packedGroup 6 0x298a077c22f0d5a26ec07789b9024b175c56d40ef8d5a08bc71589b5127a23f445b89bb132616d41ae8adb0bd617b432b8125135e0ba41ed83dd104a2e4c4288841038e0d1418e8d2501e603bc7128221044a0df41c18a8114e61fd413586a10ef612c439641c785d20f6c1ee89770b3e071a1eec39d0ff20a141bd41c787b617b42f5893d116e2e4c42887dd05d20cd418e8e25160504964da893d11fa22dc6ae89771c721f6c3ee86ed0b0a166c4db89b3008e121c71e8825106621141ee8e3f14e603d40e381ab024a37d40664e3f93861bb43878709137a26fc22a8781161d0f761ef83dd14e538f61ce87f90e9235fc4de44878a2a114424346578ba218743138657136e161454c8c810fba03ac05c8335025e049c4bb4e3b8e9223ca71cc3351c6538de17488209c670f3c718435d8d5a08bc71589b51326271471985d11c6e25dc1ae87ca9c6f27144c987c70dfa1c0471b4e33938a264c3fb873b1c661f1a71bc9bd136638d62ce8dfa9c671bb437e8701137a2c444d94e31872a38be0e783f69c5b24fc0098017002a227a715ce13137538a638a89c29c27179c56d4ced8fd62702356c6ad045e384c1a58cec99a7179c6694ced8d5a08bc6768e139342389c4cf4ced8d5a08bc70983cf19da38a450782e3073631cc2a182fd124e07f410080b9147623de516895911a62464171839b06e623dc603873b09ae17442f188331902287c29a87c306fa1b140a98705104e1a7451e4e29945a17746034e138d5a08bc1e78e270f9628dc7138e290a7e384a714ce271bda2832713c5d7180d38960d180a902ad388e37686c6835306a43128a7297231a4c37986b48d5b2e442da822f0d5a26841e7834b12b2234c70ec2e30736301c3fc84d70a863376459817706f922ce2f9882b111d1ab65c885b505c608bc1cd83cf1c22266c49c88b31c3a0cd46038cdd0ff20df41bd85eb050a20cc422885d0d5a26ac710834d12e938862cf87dc8d5b0d5435687c69c3f005444546ad850a387c065830103ce1ab270fc00501460c04356c6ad041d3876459893905c60e6c66e8c7305fa301c1be837b0506079c05185eb106620dc415885d10d2215c1078157178e01c41354e17802a2292709ccdd05c60e6c60385eb0a86384c55c82fd06fa028c69f88251c2e20ca709cc070ba20b8c1cd86271572384c4a88c811c3702e417e4e1981d604aa709ccdd1c25385e6f88889108a01cc0d1819f0196198c09580470a3138563e5892c9c230d2c7084e138c5a0b8c1cd8c070bd637c41be4e118b6a101228bc5eb0a2d383e3f589a69c1b272c705c71513b538263ba8a549c0f14543314e058a2a29ca701c0b9190138062c2859f130137fe394826a8047009401183f1025137f608481449bf710ec2ab4df998e6150c6fbc20114fd37d629c80a90acd37ce21a85569be30b8c2a182fd1056028c42b81569a871fac52d4b91845e0f3c6f689a1172237c41a582e3073637cc17e8927180e0df406285411476068c4c285671a86287a6f9c2e30736069c1be4df19342256446985b506960b8c1cd8d710a86301c1be85ef1bd221445c94def8fd628fa6f6c5e7180d37ae2c98da09bd30b8c6b882fd017e055a6f3c533017e151a3f0c5a70e1a1f8241ec6390ac508be117883d1bcb1f9c4e34de38d2a27026f0c0c30259377e3858b089ba3189c6d7483d845e20f43f38a449b671dd451f483d845e20f46e88db29bbb0f3c674486590ca2e2c6edc5310a66208a6ecc71514c1375e6c0846d152537560fc82769b6726b41a58db29ba7209c0d1885502ad36ce4d685b50f96298c1e78d991b6537463f3822e99d30e3c6744db98b4e36e26e7c5931ab5373615c82370afe191c6b54b478b222d1a15cc23708de35aa158c2b1057209526e5c5431ae20b8c55c83cf071e36641fa837d06f631cc17e82d504a2079c05f87c702ae24b4433c85510ae209c4338db104d537264a18937188a254a6e3cc5712bd11e623c86629b8b108c35c4dc38b1e3512551c157154609aa6e0c70f11c936fe38488e49b7b1a545124dbb884615326dcc7130fb135d62f28541172635d43e14db78b4e35126dac58f095136ce6b882e315720f3c1c78d2b19d20fd463982fd06fa0dec16a82d70486080405f81571a4a215442b886704d636c4413890111ea247449483650e1e1f6a6d8c5310d421f0a6d7c52d0acd36661c781c907ed364e07b89749b1714b43e14d7185c60e6406382fc9a670b8c1e7838f06fa0dec17e83f50146055c1568d329ad7005c00980409acb1b1c36181f51b31357e3ad86c89a93011c2444d398e061b12169c2e3079e0e3c169488784161ae241ec22f0b6a1f9c4d684098696101617183cf1b150b4e17e837d07ea33a41fb80a302e20b540658845107d08be202822f05a6264c4e38409138a1f1c3e586f70e02299c1ae89bf136625dc278c467107910264da89bb1372174c2978409137a151420b8d7f0d861d744e144098c4223f445b840905e20bbc2e9852f0a8a16f432e841d084a108c2788a81110e1462204c62111fa22dc2e9852f0f86151434b86990d2a16fc2de865d084a054c2788d3885a70b4c2048b909a77176c69d4d418f061b82204c22f05a6283c516852f134210146a084089a87164c6a487d89a830cd41a887dd0b262612204ca4513420b8c2048a3b1a86)))) (q (q (ReplayFast.packedGroup 6 0x3c0068c1d11153a96212841d14fd131e313852d114e00842e988750f86131c2b14ea38fce21c2750c1b303b91ffe3a483a70ffd3a7e2c085588eb71d6c3ac80689d3b0d9c74dc0e1061d3a6603280630ee13a5e22a8ba69d2b1c542544e9388b2116c53a4e9187720eec0344beb8a5e2faa747c0c50a913a3629284a68567103c23a41eb856607ac1344e8b874a0d2c1058e898d663a1e3df82fa9d0b06cc0ed4e8386c62aac19580b107ca0452740c95b002a004c45643ab87561d243fc4e7f8d320b943e14e7d86c60caa73dc39b05f939e60da81128a6f14dc22685689cef02ec17382fc9ceb0e941a6830305f6030405d87bf05ca1acc35a87470e92106c53f4ae18ab2156c0cc8ae09ce7005400b803e9ce31fac51b4e6f843e39b63c186e29cd700b4018855e9cd31fac63e85ce9ccf15ec732c50b1641398e3d386909cc310f45f34e5f882e101272ec6311441396e207843e9cb314bc2df4e57816203926d6c20113510a0e0f3828304d50916228856283d307a41074201848a03bc1cd82e30caa24a44718969079e301c3fc83dd06f60df41a5817709ae20dc44c883307360b8c4938aa105fa1d2c10080a30e52209c6d68db1116539560438114848b09144d44e53869a2dfa728c52d1335393e640855b0c0639162478de9881e1102128c5f50ab1091612280ef14c2204c17183cf071e0d2c6958a4b18e60bf41fa8251048639142d285971bd139163ec870514a62f3c6c14245848a26a256bc76715ad0cf619e8e449c9b00b401888c90c0a157a19ec099013a0cf43484de99bd22632122ca5f06960f3c1228d589c8b026404e868e9c8718142ac4e41807600dc2b44e1d80aa22326d2c5130d2133b63f38a348cb716542fa8dfa848b369452f40ef80ea03bc70e8e41079e0e544dd899315b61fe42e885e70bae1cec4da89b91c8626cc72389770b3e155c2ac841701aa037c6768e450cb639244df87df0e1e09144de4e4b88aa1b3c3de85629c8b24fc45c86ed0dfe26f43628435087a227c109806899db25dc2e8859f0aae105c4d983cf1376264c3b98e450cb639244df877519d9392638487de8cb70cd449583f707ea349432d82490911391e1ab8e329c8b26cc4c986ed0dfe1be44de89bf0d86360437186c5087a07d410c829d110a1ed2721cadb0bae26e42f389b50ba20e5442489bd178e33b2122c69317221b44121824507e9390603a89c2873f17b41cf87fa823f36bc08f8bf4873b0e743fc40ef80ea03bc4e38e1d1022270a71fc2f106f9389e1ab81cf07f5387603a89c51a5e01d43e589c49c1f1a7c11186d09bff155c6f8c41109b611026b8c3cf1c5d23de29785448a8711344334409839a060432f4405817215720e8c5870ab101d60778075080a234c4ac89a1081229141e7854311ee283a03bc07703a123de1a5839b05c635c4603837d07ee17742f7819f1be1150e29f834b079e0e6c4ac88d305c634ac51d82fd1542150c70e80b903fa08042da88f683e307c46ff48618b4e241a204c811148110164308409080a37b44cd44058812218403a8e271352267c29f839b080a0cd41a689750b3e1f7c38789a3178e383a204c8611bda102271ec6c50d921c4c21f4e3986a22dfa6f4c0c5142d35d62f38a168813389c2044d338efe2af2433c5370ac512c654c8c81016212c2430c86101de01d44d688111351218603a80ef10c2219c4988971143620741a58d750c4218b43158d711a6535d61a583cf19d226441c788eb12e224c41718d2b149e1c3c2a18d7118e60bf41be837b07ea080405182d5048635d4692887513be28ac1b28b0a9b9714b42b14d998e1a2c22621c10b0659219e408886705c6285c51a892911c625a4310852f0ba60f3c1c7837b16f6360a433c5b510cd244e2d38912962704242c98c4290cf0b8c50b892911c60f3c1c7834b1b320fd417e8c7306fa0dec2a182d5014608044338de894f3163c53c486185c614fc4308dcb126223ac51c83cf071e0d2c63982fd0a860dec1be8ddd07ea08040a6815305aa2c4a6e5c53f00ea03bc4088ddd1b95384634987c29b970b8c51a892911c60f3c1c7834b07ee0fd417e8c7306fa0dec2a181cd05aa028c1008b138196210c4208a811b1a09aa430c53f1c2121262cd8dfa896316146408557173e039420785cf00ca1fac28284be80eb03bc03a87f310350a4e3a786c280eb01d452289a114860d4c3e486ed0dfa28ec5898a4080eb34c44d5834b00ea34c450c896d125a239c53189ab05c635c442484b1146e14bc2e987c30b7a0a4c2df484980ea34c450c89ab0b6a372a169ce2506f901d671c88491356298c51b8ddd1c7a29541a5896d125a14fc1718543079e0e3c6cc82d306fa0dec1fa8c7305fa01d40a681530402094412180cb179e218271ec9ab14be0e3c1a58d2b18e629340fe8abf8e062afa715c5d91c552e6652d86951499212671c8b8f0a7e359c4cf82e31a5e0f3c1c78b9906fa0dec1fa82fd050e05340a982ad05b2032c424886a9b4b0e3c6d24e398b6a14fc5a18409135538ae0a685be966b087c59a4d6f808e121242cc1b9016d01de03b8858899f198c267865e99b308e43754b9f831202cc072439985c60e62356c7071611195e34c869709ae29fa258c6211add0e661cc8cd886bb0e3c1be422f85c60e645cf4095812a024433241c78fce) (q (ReplayFast.packedGroup 6 0x44326889f005e31e44648f0111a200b444e8dfd065a0f1c0068011001e3b926fec1cf018a3bf45a6c0eb024d00b675487dd0caa31e4464802d005637f45a688cd027e3c1e0758dd09d53003400780111e023aa44684f01801e0034008864d113e31e44648ebd8bce2e0275ac3490f822e2a63cc011001e00347838ed91e02233444e8c791d6a23540e786271d7a20444688ecb0cbd31e6008800d001e3c0444e87dd0b2e3b6446688d50c4e073c63c865e9e0f0044006800f1df73bec4524f058c42197a781c5350c3e159a5a6c02f00ba04cc5a681dc9e03167c6464dfd805e164c6fe4eff8bce2f9277ec00f001a004419a864d113e0d2c4454efb916a195c5e188d89ddb14b42b44ed38212163457c4ecf83b61a3a735c23d010a0452711c2c904793706008800f001a370402388a10b42166c46a88c9039e3b4a6e0c129025603140e78e4d11a9195e32b8dc111d1195e008800f001a222c32b833506a63b3a15bc2b71c4538be0f681e505f5388e15783f48caf388c3e7402f8cae0044007800d005e3b0a45ec2ed0a661f0a28dc4f30a3513d633284f50a3106a60508a7e80c3106453f402f917a0f54008800d001e018445c802d005e0c441b3889d06260e340d486571cd623c42c58e2f11a939ae73588bd07aa0044006800f00c222e4016802f06220d9c44e888b03521f5c32b88ab114e00c401080f70c4e18e431d88d50b4223145b080470d8e2364190831d04420894176883f1762209a735c8bd07aa0044006800f00c222e4016802f06220d9c44e8313071a06a432b83f7039e23542c58597119a3ab446441a980c222e4016802f06260e3445e800d001e00440d482e910e63bb446887fb00c222e445e800d001e00440d482e910e63bb446885d11cd623242ee88710022003400788bd05d23bea776c02d005e0ecc18941a983520f5445e41a98352195e03088b9066a193229bc5dd0ff5131e4088b00835322f418d8061117200b4008800f001a00bc26388e903520c4418988d506ce0e34717889c898f1f1445e831d01d6018445c802d005600bc1888313071a0fdc0e1814106dd0f4e29785dd0a8d06a645e8011001e0034445822911ba2aa44724061917a00b40158011001e003419b82e1035222c429b83d507a60c74075814103863bb4030887287a70034008800f117a0b841e988cd0a6e23540d488b10cae2d0c474859f1192131c43883d5066e00b4015831d01d604fc0e18eed1df71fbc4394657917a0cdc008800f001a3b0c1e988cd117a0f540d488b105c20cdc0188011001e0034017859f0b4e1f5c46488c511162d8418e80f90d8e2364211820b02fa34dc32b4ef9843e0c6a77bc22510610186008800f001a1fa43f788d100c221c46df88c89a6f0e8469b4ef387420bec143c28707e90f4e45e8011001e00340d488b11de6164c1e988a49de706a445885371de6041c02e802d0056050475085789deb161c2ad4ef3917a06a419b8ef3117a0f5429b805d03ba06a445882e1066e00b4015814101d60c72779c8b10022003c00685931d8514de008800f001a222c45e853711a23bc61d283d505c20cdc17d831b048637da6dfc5dd170114de45e83d50022003c00681a9116214dc2d2888b05c20cdc4098dbf150a22526dfcdbf0fb137de1d283f4840f081c6fb4eef8c72091229bc011001e003429b4eed866e0f245ce46579156229c0108be50d72195c35a4eeb8a4a007a774c1af02353a9e20e88268c4b17d42ae4537914a22f41e9c3370f9506a6008800f001a06a45c788a4835322f417083370022003c0068ee911a20d240d488ec86930e945bf41a9917a3bac1e983d1001a003c0088ee911a20e9475388d5066e323476c859b119a06a4462431f8c4a381a0d4c0f705c222ac45380211cee0bec18f853703ca208c0d48a7308a20d22775c00d001e004477488d1074a3a9c46a81cf117a0cdc1fb4ee9801a00440078ee91d4e2354772cce91dc93ba645e8011001e00341e48ee49da703140934ea7917a0b8419b8ea71c9a031477482fc9d4f22f417083370022003c00688d1074a3a9c2cb8eea9d4f0034007801111a23a9c4668031005a3bb42e88b8d1da53bb61d288bd05c20cdc018802d0abe3bae5bf88c89dd30044007800d074a0e3c77288d09d4f162c17a8011001e003477488d11d5e3a9a774c11d10263b9e1b487dc9d4f0e9445e82e1066e0044007800d1d4d3b963f488729dc7031475b4dc1806200bc6e086c69dc308ec3754edf8ef620ea711c031005e388a76ec0a302a93b2e76588d487c30f84079831c9db71fa44684ec9806200b47644ed98b0a3232751cea311a13b5e008800f001a162c2d285a1119a22744628ed588462b7a726c011001e003447685971c993b4e2ad88ec896f100c25b4ed181f6159a63cc5d118f13b3e32688b89d9b0fec0bd83f482fb3b341fb817d02f22fd2766c18302fe2fd2765c011001e00342e885e718f223b2764c5ff0ab93b1676287f69d8f1e0c6ef4ec58f861a9c2a24ec38f962292760c6e11d7f1b9c3c5823a9d7b0044007800d003d3aee08381dc9d731a5c34c8a809d6f082c17f4eb58022003c0068eae9bfb00b40158dfc9d671a343e886889d4f1f6400f870f1d4e2362758c59719193abe40b801e9d5b14b45ff4eab829205140d781dc9d53204400f4ea78022) (ReplayFast.packedGroup 6 0x3c6639e86b29c3b387428c4889911214625d2c09d0136016402d8c2f17493c5e2c5833c9e2b108c789c5dd0a890bce41482f29e2311c43704c75882e1b0a1a1c343156a252a5fec149028e02c408d4b3b882e2cec3fb4ab597fa1f1a1a1cf1112c631d455a809d012e016c25384a9081e11141a187ca956b3c444b1809d012e1c1c55a84a70952253c22484170a5a027404c85630c3a189c4ad86890ba21512788c5610f8e1b3404e809700fa1bb437a8f0b1295311e03d807900fa253c2968563188e105c2a28f0f8bce174c4b987e712ad3c3607085589e17129c15984a89e130e544e44f019392184c4f74efd865e388c1964eeb832e2dc4772c01b01cd3b26188830d032a3b2276dc30d1db30ebc1d880489d970c4418686c50d8e06542748ec9854e0122761c36700953ade2c285569d2313ac0cc80489aef14ec6bb4e878b9e1fbc0d6818702d139ce407855d0d820c4a726ce870d69373629285950d0d37062c08576976b1d1c5da417b8a2e197432f851502f620c26b5c943002a004c00b88e09a3f302455b81bd022534562fa8e9e992327d464889de99ff00a401386b8994f1b8c3708461046e010a652c8bd05d6209a64ec05511361d2a646c6a91d0d2ce63b98b3896c3036c071816a913b24dc00a80170026227257bc2e11c212b86170833706352b5e0e685e90cbd2a760dd8114952b06540724a8392660c6c18e822901ee2622499ca231b222792433c40110cd00360068e909207003473948f3801a2b5a3adc00d0eb523a60068ae08573003415c48e5801a35aa46ec00d1b9923660068d1e8103003404048d5801a33fa03fc00d00fd00fe006803e810700340414041801a0102466c00d1a29010e0068042918b003449948b5801a329a3b6c00d0ed922c60068ca48eab00343aa48ab801a3272432c00d15ed20b60068a9480d300345414049801a01a2017c8ef011a22a406281cf005e08340968865105a0122453c4e90881195e2ce81408743136c25e42b1831605a2157c29704ed081610d8312824f189c32e40c18d26017401880c1024d00c654e88f30061049e6bd8a7304aa0a2c41240c1844e0ac4368405d841200c61018a7e805f081417282fe805b03dc09340218e2a22e2008c5a11a89003e0628ea2801b195c46c802f0022003c0068efd005a0084458836500622292010cefd0022003c006802d005e008476d40319b0a222a015c749074e1fe2010c021001a0044007802b11da047477e8031074223443e588e91c9a222c46a82d7120500860068011001e00ac476811d00ba237477e803111a23b0c0068011001e23b472688d5003e073c32b88d90022003c006888b04163b6446688ab114e008438484c70b3637044628b6101ea011c5af8ee5090e095c12c80c108420abc418405f836a0452018c02d00ba237417a80311dfa0044007800d1d86195c46c8011001e00344458e8b16c2166c64640318cae2364008800f001a1cec39e88e511461e0c017805f00220dc476c87091a821b8c11c82dd0f6a32ac2498c8c80573bf406288b5006200ac2a44ea38dfe3ada018c65711b2082c3e082fe8057195c46c802d05ea04741b8805d11ba0044007800d0846228476488cd171a00ac2d088d51d96174c751402b8cae236477e805d11ba00b417a811d06e20044006800f084622843868031005612a4472852511aa37f426388d09d931c34018802b08ce163c2524d11902622e62d087d8841b0e841068302913f115475844a18c9215e202ec011001e003432b88d91e020174008800f001a222c0168efd005e0d8c1b2889f0942227202ec05d11aa22e4466865711b20044007800d11161bcc016802f11da3c241b1889f191a082c2cd88c508aa34444688ec910e23ac629a861f0ac53446008800d001e00bc0168365113a0d8c44f865711b222ac45380211ce9017632b88d90022003c006805d11da3ac4780405d8cae2364008800f001a222c016802f00ba082c786405d802200340078d110cae236445c888b0de61a4c366802d153e228478588e90b423bac02e4f0b8cae2f5446c4ecf81ea3b3a76bc151079a06aa767c6331b5d344632b88d90022003c006802d005e0d9478048c985ae082412a44a1818a232223ac6f308aa108c6b7405d80ba00c40158011095212843e984751a22021c7674c798a4a3a5261ac1091b4215fc2c884729193195c46c820b186a2e4418182ff05220e8c76b48b98022003c006888b119222e2460c04718f122e64608f0f1e1622e2787c6571a562362785c02f0cae23640168011001e00347854f0d91723c2e1b18f0091930034008800f005a3bf401788c91db722e41b18ec291930044007800d111600b477e865711b200bc1058f0906ca3b6444e88c9018a0c0c1d28eda9daf195c46c88ab0042135420e8ed717253c2632b88d90022003c0068f0197aa229277dc11106653abe29a8eae9d6f082c75b87bf153d3b9632b88d904160044007800d110e1ad45c8873b0d2a237445187831a821b8c224821f0906095428982d10f693b5e453802105ce0b945404eb58df61f3a016c00f001a00440168efa965703ac5954eaf8c62159a754c1cf024d31e622784848c9b0a2c12c402d805a2354007800d00223abc63c88c9005a2354007800d0022193444f865711b23b5c3ee4dfd8bce3ad2016c00f001a))) (q (ReplayFast.packedGroup 6 0x256c49d807b00f201f42cf8585126e254c1ab81cf0c4e197c719847c974b02e40964a6b87aa2b8223ec5d708f9201e3e3896e88fb11f44ab477198d604b409580b901ee32044a945e583ee086a22fc0e10ab9026600c80e8812f00640fa88aa80af006c072402f97f61dc404c8953188a31ac01786a500ae24ec04b8c810b0a117c07283630bca258c724896a8bcb0d8c3ba880712ce1fb4625445f98d63adc090807900fa016c00d810f08822a64615864f08be258a04bc09912a62fec352809d012e016c4a7896b0bca252c2c787151d2a129c20784448bcb2fec0178a6b12c61dd44b3896b0d261dc418b80991b92254c2f28773013a026c023842316fa1cec24287b70f6a11243e8812100f201f42bb87eb0c9d29ae3b8831717f602646e489530bca00bc3b98d991296011c2118485089225ac060c7090dc102660178bfb0ee604844ad809d0136026449b80c1129624ec535894f12d611d44b18709185e1ed44b9873b179929ae5fd80c1129604844ad8099126e073c2b08771005e31ac3b986a512760d5c02386ff12d629ac4b18455025a397c2424a6b98d6027404d807b00f201f438487b9174a1b84238840f00361fb408a855707d61f5419640c18ac22fec01787730ee229ac060859b0d4a048448b870d1a8a0d8c60089470fda1fa45d2881c94d704844ad8099126e1dc45fd807b00f201f44a78be306c638b40778b8d128e179c5354be3929e02642b08771005e2fec3b986a517c601e44b587151826006c00e8bef822a3bf25f1c52d0242256c313870d0dc211242b140998ee200bc5fd877306ca02644b1896b0242256c04e809b0e1230bc3da89730e762f344a78bd18b3e392204cc77117f60d94090895b0c4e158404e809700fa1b344b58099129e30544a585a70e2a0ace74a82b3094d026636685610132025c2cf8c17028e252c07584550ad52ece145829107f92e1626b84d10cc923be3158e06805f00bc63b8771005e17944a986ed00f601e403e8bb312761bfc4a5896b11de38b45c2894f0b36131c4b98be314f52e163b8802f0dda17944a98bb312761bfc4a5896b00fa01ec03c88ef1c5a2f441b289370242256c5c680c50bce25cc61784c70f062e125e8c12112b6245c4a787db1226204449b89730bce2e32477c12112b6189c1b187db1226245c408893711de253a5d9cbb3005d23be4b981cf0bce197a2f2cbb317a225bc6158bee8b5b1a4c3684059869a37f2017c12112b601644b186930f8e25bc2d689530c4e392c36786d108b6116410f894b12a6258c017894f0183305c4b5402f929604844ad86270ee223bc046807b00f222a403e853f0a5a37440758ad7188e2aac2d38e2d126e2e341a68f2101e21794060802e8b5b1f1c4b7805912c61a4c3b883170ac23724368821f0b5a1fa46c289728b5b04844ad807b00f2251c1f58ddd1cfa24fa02cc93b0ee204844ad86a500b22f0c4b785ad12e62f8c3fb8a7b0ff2179c49f896b071a0e544a783631c920c341878947187a161410d81f51d052f8e4b5870917c53cb639e8695178e1acc1c681fd06193616090895b00f601e403e87ed0fde259c4ab85d718e1312e03d807900b2015c1e183eb061a0cac607c1f5043516b65e185ad12dd300609080ee8ee3250c49d833f18023cac4b187711b0a25ba3b8c771128624ec607812112b61bfc4a5896b1856131c4a985a70b36189c49b8ead129d303e3b885ad92d6027404d8c2f0e12204426387830f7616b44b3873b189530063b8894312760cfc3b98d8512de201c6008962900f25ac40888068ee3250c49d833f0242027404d89730ee230e439e896b12ce3cb43da87b70dda206c3e887090fa61c544b1894b0d2608a4607877f0f020f544778099012e02344548bd906421b4c17582ed01d6113c0a38827126e03cc41f4c0f8e12303c4b14c3992e62e2603d80790242256c03e8ccb1712255a3b8c9730d4a016402d8c390ee13cbe16a883a98731cec090895b00f201ec03e8c389e5b1dcc3c189631e571a4c3798c1e9873332c3f58956981b104c2394343987a24da19ec2e105f9048619e8121129e25ac40b896f1872254c6068342987304844a78c390f953ca629a8f278c622e1a19ec121129e0cf42cb896f181b16646064c57875231262f887fa883f17bc20f85448243048462b896e824304842d28c490679318e1b287de98af2f4c3e54afb8e0a1f6a1f9cec50851048662b856100fa01e404e809918c631ac34686530c3a25ac1f98973067a14b42b38563089204842d0894b170e258c57d8b899e4e1fe2090c52d126e158429f809d012e25bc2d787cb0f8e04843768b890a913c9e1ca847c98c730346314f2586820b843a84f23818a0c0a790c0f50c76159a78bc2150625315e4a98c0d12de312478b4c1b96761512601c5dd0fed2fa61ca87f897070e9c1fa43f397d20fca3a8c3d515110fce19e8b830e76306c4b783f306b624dc2d185991296253c4b5875d0ea2257c2d684230df61ae21f9cc1b12de0cf4601895f07e6254c2c48eb512950fce04e809907e61a3403e80790ac2207a601cc031705306e19e8597129e16844a58b8318ae306c4af84230e76259c2d686950d6d2e0e04e809907e61a3419e807900fa2e0c4b7858b103d2e0e5c187c687e717e41f94f1f862202c44554f1d85160fd278dc1c507ed) (q (ReplayFast.packedGroup 6 0x3b6a765c02f1d950036017800c91e700bc479475b805e1d6a474c02f11d10ae601782b891bb00bc46e48d9805e236200ac02f0029004e0178012802f00bc00b48b5805e22d23b6c02f0ed932a60178ca8916300bc4584755805e1d525b7c02f16dd21960178864905b00bc4164a8f805e2a3a024c02f00913d76385878908ca1b927adc74f0e7117f601786010bfa01227acc1911d353c6634a8f189eaf0d3473b4f55854a0c4a70bc02f002e385a7a9c73d19293d4601788b50edd3d3e4e982291479138e345868f09c614a27a6c817190d3b660178ed89e970a8c7a4c19907850c5615382a50629387632e84091c393d1e2f38c709c3f00bc00b8e1e9e8b00bc006875d16312f4e017832f0dce2f4c3714f438af23d0605881129e7f1bcc3498c329e7b0b2c11d4f3b8ab215742ca84409e7300bc301860700913cde00c8aab06c602c448d4f35805e0054009801710e509de16282769e6700bc21d8dfb0d861b1c67a84eb054a0122798c2290df21b4a791c505082612f2787c01b022931460da8c509dc7063c0ed4edd8e061b8a754c7070dc53a4e15f87b49cf3118c2bb4e618eea270241cc83910b538ee2e185bd034e3b72703c10d00fd37f639d85130f61375e2f38627182a14b45f28bf50ac61fdc3fd8127084a05fc22d87491c390ace159804b805e012a6eac0ef136137260de81bf06590a5614a82dc9b8f02b40aa4dad8b1615da6d5c2390dc535ee285807a9a8f115469bc775161d342e3ba8f2a99ef1a546844ca58de22c3a63ac9b105d226ba637c337104131ae4f5820b132d319e67b899498cb0cdc1a5899498bb018c30d4c51816a05a2623c341187b0f247184903805e004c4814c3b8de626a2615ccd3141e17745164c17942e32545024c13820e15e2606c0c5069a3aa25f1c02f002a005c00988d097bf129425384e108892f4e0dd8a8e97130b2c03c4b51822215e203cc02f00f12c5e1a88ee280eb0bd403a475186821d424b5c70512d51e463908d0a8f1f00bc0c480488c2b1e3c04487908c2318440328614960b1efc652405d804e017255ac03b1d2525ce17a8dac92df00e46bd496b8d5a375a4b3c8db1b550d261a6834892c70d2c69b495f8ebe39824adc4071a8d254e34d8bde929f1bcc71d494b8b02390a0f8c28503e1250e1618dd4926f141460642af83ee0aba472c0b51cf121be01780150026005c44a412196a2027202fc0b500bd02760178013002e0054462407d837a0cca03dc02f160901e600a88e480b7286c6e88a2a805f016c4a5802f12be319403e807b00f20274716886f02420d3c1a6896f12a624da090c12112e600bc4af87cb18dd21be437894300fa01ec03c809d1c5a0cdc628486f92ce04865c4873b10de253c090895b0bce01f403d8079013a2e04716495380b6252c017895f127f0d94430493b874a0d34791486f80b6252c0178b1112bd02764378bd3127621bc04e833f128521be628886f12c602744a1893b182600bc4af893f12d521be609805b129630ac4a9886f12cf259c4b9496b805e257c02d894b18ce253c090895b045225ac62e89730bce15143e08bd890df2e2439d805b129600bc4af86c310de10ec4a74967805e371a49fc417188d0276017895f00b6252c090895b18ce0d8c4a78ceb10c2254c49b81cf013921be017895f0242256c5c485e70e7631d45f2447d80320854455409d8242256c03d807900fa0274787865e813b0484313895a80b700bc4af812112b625ac60b8ab512de1c3c36281fd10de016c4a1809d127e0d8c49d847d128f073c403c357008e1dc60958b2b04ad11f6017895f156a25bc02d896b0e1e027449f8dfd12e604844ad89371b9230f423e409d956a25bc02d8dfd12e625ac017895f0e1e04844ad809d066a0d343ef89371b92167c23ec94f0bce0d0e2968c1a813b37f44b983a5156a25bc4b58c17005e257c38786c503fa04844ad807b00f201f4639847d1701016e55a896f12d6305c017895f0e1e1b140fe8dfd12e601ec03c807d00b638b404dc3a51151016e3b8894f06862ad44b7893b067e25ac60b886f01360274017895f0e1e1ed43b98807082e151402d87bd183e258a3b8cab512de24ec19f812112b630f449b81cf008e1dc21a1cab512de24ec19f83d50242256c6fe897317121fd42f383f7129e073c1a148a9866e30ea437cdfd12e604844ad88a90bce253c03c807b00fa175c4ab87ef128e21bc07748a992ce24ec1ab88a9126d259e49d86f900b6258a437cab512de00bc4af896b182e1c3c36282151bfa25cc6358807086a21bc06d8be30ab1016e6fe89730242256c5c087fb071a0ea44548937039e016a454cab512de37f44b98b81127e1fec1c68807082e30f41b3894f011b0c3c05c854c80b702344548dfd12e62e24017895f12d62c5c4b387450e8620ac4238ab512de24fc49d8c170e1e1b1410a880708ee01ec02d8047025a04ac05c80a1061e03341b1853f0476338e671843e9bfb00bc4af896b18ba2ad44b74d85900a20726a2c6210bae197263bc2fb06060b9c0654c4b83ea1b9a403c807005e257c623c6c3182e25aa622c6270ad5201e4b5802f12be1c3c3768806987304241b0832e985f00640724c17805e257c39d875d1871304e017895f12d61c3c610896e980322ac78f80191df92f4e5e9896e97f70e6c3fc4be38242) (ReplayFast.packedGroup 6 0x415431e905720a61c54384881715fe3fdc4fa8d57149d414e02c8e6907d60b3415f904b078e0f9c04490550c7a0b2482950578cda19bc3db50538112105c3768fe90e16414a82ac4170dda408c32890350f6e206c64087150e1202e4590857b01d604241279051935a2644656c3571959093e81d8791193640cc3c889a7147e262c0e7824e9cd3021c734504b80b2022404282c918fa173c80c855920964142829d04f0dd5414624d901907ce413438f504f881e11c2826cc810b3e1f5c19780b50229412e02c80852032156424d82bf05920b3404484170dda40d42cb8581209a103c825504d811211c4825c6eb1fd140fe52e877514ad40d681187b70fa2206a811c49909c2149a02cc7ef00b13fae1a7833713b90f063e48fea80b301641e081b707d50f0602c83c1193e173a80cc0b32031016681f805907ce40d416482cd0dd63f2c3f384170dda298480f904920460e3460850499a061fe2823c81d15fe4052822c6eb0e313fe604280891ff215c43284059a07e1f9c16482cd057e021404490430782087438a87b7088e2d1440b87d300ce40f42e783e7065e086c328830d021203bc4f189f513d226c402c897a968b110c223801b1689410e24c84e1088d40fe16482cd206a1bac20b903ea0833a1c344503f8dda1f9c7f4c7c71fd140f60328067078540d6247840f088508763f7821ca05f298480fcd030d621fe4800c3a5137908768008e69002a0b1403d821d20371afc0fd4fe18ade11c2734c1bf036e39a210ec7eb058a0b2420b86ed205e08740fd81fd1fc21c548114ff9864a20743ee4fe185920b140fd902f082e1bb40fe8fe0843b40bc8008c7d010a407c00e8019082e1104239806500ce05a42e7901b0e3607f404286ed1ff2006431e8585190215ec0fe87e70dda08740708309022640d4819903b93d640e651d90379346391c4c35035941226b45228947132140ce7e586b4a05f0b34817848f1a3540be8008c7d059a021400e8019082e1bb4220806509c2406c0b481fd0b9e1f9c68d84710c7a40bc384902920631ae4525502f8fce1c7c7efc2bf059a3f7a816c27303f540ae7e590270d6240a66818a60a04f268c5238a490c262752812cbc31339407e800901f0d7e406c3f58c7ca0431f3c52f501fa002407c24784170782407480d87eb2041408e7e59022a04300541668d1b1f9607f437690210e2a408e35a8a4aa0431bb47f0501f803a110c21f86bf09b6406e80d901d837e06dc2e7501b802a01ec16281faa03306240b450178e1e405607789f0a02703bc4fa44b189623d9a808c7c701de27ca560c2e3158103a60a28147031e03a2807c69b0da140364f889c3148233a44c6500b942e14b45135009942a1a6c5094f4f9e9e2682803c9e50a5a278a802c01d0032173c0b48065087e400e24d848f0aed40063f78fff81123ff604383ea9ff71ac43fb8fc39f8628427fccfcb0d6a3fca7fbcff31feb3f2c7f74ff39492288452389ff1fe311544a94fef8d6a1e444e0820b134d3fb63e38feb94b6293467b8a629fd3296c526879114c53f867e58fe09c13382452d4fe794921dd45234fe59a5e1f3a7f1c5e70a893f8635a87c714993f7e40d87b69fbb294c52c8a4b144e365c69b4fdb949e295c4d68fd99e7e271a7ebca2b0c4e29127e2cfc514413f5651e862714453f4e513862714811b5636a8a0308aa28927e8ca271f9f365c2b14fcd94a62f3c52c4d979b2e294a7e5cc7f14921a6c5234fc99452189c5214fc78bce29027e2c62714753f0e2f38a3a9f83125c7dfc4e1087d3ef677186889f77295c2ee8a30890711542414779844e1de43684fb989c2139c34842958f6e0aec14a4fb797ca15142978a1c885710ac25184d908292d4e2928b529f6b16547d64fa7882e3e9a7d9c0b902913ec6086857e9f5f161c7864ef581c23bd26a9c14d1aa53eb63838f329f5704242c685789cf3160c73c4fa98ab633d40724fa58cde3e927d3c5d10aad3e9633585569f4715d41994fa188da010a7cfc3a507ed32a62378ca907c60f9404e4f9d97121b9a7cdc6eb0f121e2c00a4f9988da1baa143c2bf0f6d096614382d704b137860e58de09f2f043c2bf4f9592060cba7c9c0bd00b90a863dc87b105420b727c8c85d10653e3e3b687b49f1b11b4237801300853e2e0c881da91e3005c009801511e13e2611c82b90afd3e1e0cb80e68a37121428d84889f033e040cb8f3901cd3e067c080e71f0b012421e85569f0301940c78f809f070f0c032819103323e0629486889eff22ac073806304353df6371823902413dee27f84709ef30b746554f778b323ce42ac4f75842a0c427b9c2171d921b2276fc77d1dbd0fbe2f387fb0f96189c1f7865e9ee317742e14f6f8f5a1e94154483999023adc0ca84e9009108c61d282b707ea0bec7798243046220e410741a987aa1a740d44f6d8f861a745464f6b95da2ca42d387189ed30d940254f678b0a15da742c6911d0a1a1a0d4c3a5066e0b8418d831d170229ec77982fd1c5e060426b81a89ecb0a6413d4f6384720caa6c3c6e31b0e1b9a13ac27500291eae3d5868a876f0edc1da80489ec312b4418436b861a0dac1894f5f86b2267278ec2911e390a1e146828684430cfc175822117b13a4674889a30dee291a748c6ef0dfa2692017c02f1d213b0e0178ec29d9300bc7644edb805e))))) (q (q (q (ReplayFast.packedGroup 6 0x42065bc87fb18e2326a02cc7ef00b141fe529877514b1144631f8510a0c33d9c830857aa0cf1c3c38a8440857f0b1415f82a8a0cb28943138a3ea0c3191c4814dbd9b7a288240cc1bb120501663f580588c3703bc79a405980b2171c30d471f8bf6012238bca1b0a5a28aa30dc7170d7e01642e884170e3e006c20784350fce186c40c907f20c241945f29066a0c341842bb507f8ba222941f3906d20fb0e343fd8a6090331f9c35f86ed20fa1bb440c507d8ba222941f3906d183241e2836c313061a0d84073461b8e3e01643f38717086a10bc20786bf09ce1bb4381870f0c3641f433c867b209a0a1c2bf81bb07d54116062854c8c37186c84088a5832e411238fc71700b241b42fa854f0bfe1c7c83f83e70bea155435f86ed202a17f418885c906260c8c19280b7053207ec3e388a48e3f016483687170dda1c0c387871ea10303bc4f98997136227841a98c048e3f17d42ff843b0a9e1c7c83ec57720991c7e239808709fe1c7a83bc9e501ee25ea836c7170d7e016427386ed16e238f4836506593c625cc4da504583320c4a811c36106211c5e3f587169fbf06ec684c1b7016e01fa5bccadb13d51c5e02c85c70e2d1c7e7ef83ea850f0b34143471780b241dc2ff854f0bea174438f87170e2a2de41f38bef903a2bfa38bc71f0e2e01642738e4520ee153c2ff85f50ba2110400e8bef07d60f9c40e80870fba1e4c191904497df1c2471183eb07ce06ec5558b7981de27bc4f58c7113e91c7e02c90770bfe174483d90770e3e126402c86ed082e17fc2fa85fd0aaa206c5bc471f80b241dc20b85ff0bea1c5c2fe85550e3e3ff4811471f8dda206c38f8b7996f21edc14e829f06262fba5bcc7c7149a296c5318b791a112fbe07789ef13d627d48258f188e2f01642738e4520ee18042a785770bfe15542fa8089010a0b3416482bf204641f400d801d085a1bac38b83e703ba1c643db804d0fa641945f7507d80b241dc2fa80892046139c2a785ff0ba2110483e871520ff411c1f3507d857e0b3440d87b720f541de3f3841700b2139c22385d120fa1744376907920ee1bb43858fe8a0fb1c5483dd07714c141e63e38a62a0ef40a43fb40598fd60162839ced9062538be4ed89a91de2270a02cc7ef00b108c67178230a0d332042c280b10af5418e50189a714a22894831898a9aeb29046ba905794ba277c52b8613135935d66ba87fa9e0327b47808996a06b1e4c04e4ff989b6104421f43c18af20f042bb4fcf98a2173a499cb210afd08064fa89ad0402271a40cc7c70e3b27cc4b989c48b9b273c499899c80b31f9c02c421d93e62714171837c80b340d483483eb0112087415f82c505920b3402c86bf103210d421d843d01023f3c2ac8fe10b9a02dc2b886eb0ca2415c2cb871c9f9f036c06c83bf0552012240cd0350c3a41a41f583e700b21afc20b88190e1e1c143898ff92042285c833852d1f9d419e4f28973136d40861b183110172285c80585489ff30b241f3863d1ff22aac80a4819a0d20fac16482cd01121bb440c9021155a1bac3e39066a043206481a906907d60afc16680890c7a408c40d87b70c7a1bb407789c313e60d3c3e44819a06a087483483eb057e0b24166808907ce016435f86ed20422ab4375881906c20c440698081085e41363e39070903341a41f582cd0592022455686eb0ca20f9c2e686bf0dda413419a832520e6126c24c8711085e20640408e8520eb035c05b506388aa35ba810c3e70c7a30e4811881b0f6e4084826cf1f065d40863768335204140d683483eb011231f410e82bf05920b341f380590dda173c3f3901920c6156421a843b209a020405a832f066a40d455686eb20e71f3c838ca5b140e28a47f88a548047008c45750358dda345481a9020a0df401c4f289c913c227b474b897aa0d7401c4f28bff12f541a60438c7d2039418e1f380590d7e08741f58089059a0b2463e85cf2032418c00d80b5065e41a455686eb20d638f455590170fae1f4c2708686a0d70cd435f86ed20d60c4c81e843f20db1c446b9506b8f92419a1aec2e306b941a619a86bf0dda15fc2bc848f0fae10fc81e831306e23b4c07787cf13e5418e1f5808918fa173c80c82c9059a1afc0408e8702d2103c217843303161bac189906320d21c3c80b85291d6541a66989067943227cc52d8a2914aa2714171852d155d41960a083250291418e1f385770afe042482e870f20c3162c80a505f938625cc4f8505d8dda41745318991171e271a82ec7c7143227cc4c789c51356416e171839b1c7101663f780588e2f206c3db87169fdb105c7f6505998fa104404140598fce0162829cf0d0ab23d0406d8fa10af5412e63589b088d31604234502fa0a6173a730ce61137d351e5268a5b140e28a46a38a54a03f1dd47254d578c8e005c00988cc88d315e42bb89030783043c234804280b30164734821d082e1bb41f583e701120b34164904b1aae0f0431e8aad203e165c3758fcb205e15645558f0d01b6045280fc089155a105c3768a610dd63f2c38b901f093610b42ac80db01012ab6247904e8783022432883c10e32123c2168aad021e02021e0c81d082e1bb41e0858515fe3574530903b203e03bc34a89ee87831bb41e05053a03215621e0c4170dd615d419783350781355e02c8e6907d6412c15f82cd01120f9c1e384170dda) (q (ReplayFast.packedGroup 6 0x1fbc3f5912d1fd9423684b908f19ee4232896c6ed085e10d4381912d0f8e27cc5318a191c26290a896c63d20992e8e4e68ba312fd44ae4da820b133544a61d28c1ca24f0f544ee45018a02143c3db48d5919a2352892c50b0a1e1baa891c443046a0052890c26f03f5422684489aca23f0f544eb511d8fde039288dc7d70b4a22aa88cc31302720c3288bc5e71429445652d8bc3134d437e511899d144a342c4e7502d9426266c50a8d0b13992ff61ea89da8a232ff44554443a05a0052072c7e71c7a16cc221851101ca1c2480a870d0882139c38484170dda44543eb90dea22b1fac78690a4a1cb434c08a50a594c240a481d8d052009039628885b3088638f402c84170dda429438a90671be2019427390e501ca436e2cf87d70fd640c4077832b13da27bc834c21f179d03962ac87eb21b63f3c32384730af641a4072810901de3c0286dc7eb21b6442e7fb9056a1b71fac88590f1043e03bc86d510b81ca2e7c00c80b10b9e0ccc11e8d0181123402872d06700ce105c81e90e50aa61f5c18750e58fd63a7437690e515fe40c2872c7eb1d3a1bb43e9830d181e39f481850a59c7a429438c50dfa07a207418785530fb942962889015221614442d9849b103a2bfc2218e3d082e1bb478687eb2063415c8028791204d14462d984431c7a105c37690870b2e144438687091be21104270909921ca18fc556903120831c243f590290dda40d686f909b1a0a25cc4de50318b2e09443f590990c7e190481a902901b641040408d1d0b9707f481845118b66110c2cb82511c7a421c2889067102e019427086910fba04d474245119c7a1c6482f85b30886165c12880db01c638f48438f0d0932123c02c84170dda3a143e987eb205218547e585cb0a22426432090a50d62409a221d1150b6638f4221871520bd44562d98e3d08861c3438a80590dda105c22291150fd640aa88ac06706c639f4889cc0f207a0c3271ec7e71c794446529910d94b2254c6cb8a269c7b16cc3878e3d2217174488251099c6e276a882d0a314c1439631e90989c7b38f488485b29f7b25cc4e145cb98fa172c72ac08709fa3ef271ece3d0b661c4c382870f0d7e016472a91050fd6442c38987050ab23c3407190e51f9e19243238f4108e615ea872c70f0e2610f48878f0d0e0a1bb488690e4a21f14a40438501205d443621e855901c6012406d8f0d0e0a1c3c35f86ed1d0a1f4c1868299003e42cc0fd510580b216cc35f870f0e0a1c4c71e8e550dda24dc3f58c7d010e141c27e8f67220a442e2a987d7062144162ac8f0d01c6076c34490e5903a1f7419a90c51e02276c1e782e91512263272acadd06c60c442a980e101b61fac57f881d1caa434c87281149cab1fac2e5893718fa15dc72a4e3d8b661afc71e87eb220a4426387905ea20f1f4c1b28e84a20b13843898b710e0a1c3c35f91049f9f3f3c2bc510580ca1bb481e910106260c3406983350fa60d8c3eb8e8520ae29047808e331319440e52389a51a5626fa85fd0bf14553f1e50b8fc714c142e685c8a56a2030c4c186836701cd16ce3f385b30ba21bb43e390ff93e62b6c53150fd8892254a87dc7fb072a2e044d850f9872a0e944d850f7820a240a851cadb13e116ce3f390a30dda1fac85787030b6643d63e390d8a1d7296c4a98a54a1b3296c4d58a550c2627722d9d0a3215e1c0c38890d90fd61afc02c90eb0b66439487a80ef13e6265c6b389b0a1eb428c3f590d921d6016435f90af0e221c0c2d990e50dda2fb44f98a5b1356298c52a8a43179e391c10f8c39131d40164f78a5d147e269c723898a8b671bb421f90050c7a191c239901100ca43cc1b085b3207a15ec087906ca1e735f46005005887e01947fc90050b9e31442bf833308e6022411e50f1865604bc19950ef879e2782876c5991e1943ae85190af0e221c0c3f586ed209943a62bc90e78a1611ca872c63d0b0240bc63e85050aed438e4cb8ef11391438605c8312a1bf27bc4b989c0816b02d401f50d9a14642bc38187eb0e221bb486c50dd9fca41c286dc9ef179e27b286cc08718fa434c2398ac72099435e4fa89e90bce278a869c1bd21a5435631389cea1a706d42e750d18c82173c0d6868ca19f3ddc1b750cd947a2c1c4fe50cb94462ffc4c450c9944a2ffc4c542b587020df415a826aa18f115479850c593ca273c1e485cca187272c5c389d6a183284c5058b8713ed42fe50f85e7141542f61e489da9a370ba44ee48c5813a346c462506ba0d6272285dc0b1007d42e62f38a3ca16f28ac50d89c715be2642841d097210542d60b2807ea167087c7e650b18a1231f2820c8c51a364104320863f002942be3768d72a1471fac85150ad87aa2722855c39b070142a62bd80b11199429e80c8312990728ac52b8b87141131d66418c74a14b0cb4195803f0466240a851c7e71fd942861ed89cca13f282452b8b071455427611c83329fdb1bb47f64ee98292247c77481449a6b126c24c868698670dbc1878cfb1865319e69a89aa9867426c1e78c67210629744d689c70d2a30ca84dc9eb13de412c34a86b498cf319c1ca8cb4a133173c34481ad205d425e1e789eaa12b0f3c4f650938ba24202848cfcb0d62348484087910fea32d44f7508f879e27d2846c3cf13dd422e1b7830ea113082c4e350878bea2d9a842c0190435420e4f5835d1379) (ReplayFast.packedGroup 6 0x157268ac0131c2d1c7e2fb871e98bb155c2ae80e10b611ebe10b90728cef019c62e45c7934228fc30989d2826b0a8c1e240598dda105c02c84e701ca04d438287090cee153c2ff85f50fde1fac80a881d1652429209ac7e701ca1bb43f587ef0f5e1c0c85740e58fce039402c84e7026a34542e387eb0ba241ea68ac6ed082e04d43f58fe899370e944e241358fce04d402c84e701ca171c3f78e3d00361afc64d85fb114a405264dc5d120be41f488041358fce1fac07287ef1c7a10bc35f813500b21bb4826801b081e15dc83c85d121f6306445283132232039a5cdc99d144628944e78229201d1f5e4cd8229139916ce5c089c081cb16cc02c813509ce1bb45cd87d71c8a3d9c3f587ef01ca10b47ee4b9b8b6601642fa85ff0aaa139c2e884170dda1c3c833801d0fd61fbc443891b06ce0d8c8184b45934a447c5414ac78d262c1a443d0fb202516ce02c854f026a139c2d987d71c8a15da2d9c6ed0fae1fac3f785b3085a1f1c6a347d7886a447233bc7050e1a111a2e3c70f0e2a111a2d7c9a914a6276c1148fcc893326a45308a4b13e2270c4c6820b06a22a82154c9e11332280447d89ca84ff2914127cadb13d104d62e3805980b2447400d801d0822103c13f87eb0fce04d42e787ef049e19dc24c82a90b5e1c348018615202a05a404288868b5f2d14043808521a61e4c38c901515ba3b82154c40f0822006c35f8705202a1854154808521a62b1c44344998fde173c7438eb3093213842949043010e16ba33bc24f082200743f7801b081e10d4216867682d305a480c82b100c6081233bc7190cee021c04290d30f263fbc77046778b9e4064158902f0fae35ca127c411003a1fbc2e7801b081e105c376870f0e2a1c241278b45088e02140ae90d300ce08f4563821b066640f4880910a8937205c868424f8e121c543878411003a1fbc00d8e87081e105c3768f67049e126c04290d3047a0ccc818910b0a23167c786449b8e121c3c2e786ed02d24064158902f00c6081486d424f8b2e1eaa09ac7ef049e44743f5827f003a006c02c84170dda34540448085026a144432886771736126c386904720552e6e223806700ca086c81e910120bd19de37686bf0e0a405433b836321e519de82b8f01072a35d2288c135003a006c20b85110cee1c347e586ed2056294c83f87ad173639f233bc417088e019c38c821b00ca40f488090408a2304d468a801b082e1afc2178433011214a4026863d0e0a0214530905f2042446c3768f01079e0e5464d87d30cee144264dc6911652070c67d83f6826b34540428089003a105c21a842d026a19442c280850dda1c6464d82391cfa1eb264dd053205240d209acd15011210b42188529086a021420b81350fa61c648208a610dda412464d8fed9e5a292a09ac597026a1a4268acd151ede3fb480888879ff6007400d8887202e1c3411e8e7d2029405e5309029088e40540328067043632e483650118c8e192400b4ffb803a1c1411e88871cfa405a7f6cd15081e007400d8435085a3fb440e8f6f0e323b846ae8cfd1fdf2b7482f4fed8c9216148304f6f8a1e1e4a6b9c30f20bd345631f8641002d319e4e985e7139930ce88b8a3e910f103c00e8ee1082e1bb482b888720523f2c7fd48878dda10bc88847ada052292c3cec79d1a0a27023cecd05110e269a338ca03134e270450a800f1315093e3f3911d0fd61fbc338827f0e2a1c3c00e801b082e1bb4127844700ca019c81e821b220203bc84d424f80b2447400d827f0fd619c43f787090e2a1c3c30e84170dda093c2cf858519fa40c456e8c66849f09fc02c911d003a10443f586710fde1c2438a870f0c3a103c20b86ed0ab202e46198d1515fe3c3473e8add0f3a1eb411e90d301124154127908e9a2b319c2bd90130212093e846824e98cf3fdc33a4c339f96409c82b90311e1a3fba338c7e7223a1fac02c827f0fde19c233aca5d1412295c80f8a2a8ce31c2431e88170c821c54387801d0036105c3768c330cea19c409a844700ca1f740ed910706ce442a09ac5590fba063c09a81da98671c2431e88170e2a1c3c20b86ed18ce410c223869100ce1f5c2d2821b19fa22ac196905718ea30ca633c8170caa105c2da853f0b2e1bb438a87090e1e3fcc7e58b1f0d621ad41478c6715fe415c848879121021d1c0bb89651165319e7f98ff7211130ce7e58fef1422362c510427f84fe42ba2d7c6bf0552417a13fd11d1ae6016413f87e70fd61fbc37685af0f5f1f1c4f98a6314b6341c52645af882200743f587ef0b9e006c37686bf0e0640443d782a98562429a13fd11d003610446b98e870f56126c6b9911d0036104474387ab0fce3dbc2e7814b003a1fac3f7840f00b21bb4619808502ba434c13f8ac70552111c2d78067207a086c88c90830f8e319c4f942a98dda10c402482a9071a1f1c5318a5b178e2932154c6ed055207f43e38a6314b63c6452647ab8f561a22619c5cf02961f9c3f784170dda0ac480c8169168a34540318f7721ca086c619831306e20cb27b7d11d082235cc3f387ef0b9e006c20786bf086a3dbc2bf857721a616341589019062641727b7c059223a006c00e84111ae61fac3f786bf085e1c0c2e786ed1fda1ebe04290d3047a0ccc87a42a985523dbc3d74fed8dda0ac480c831321b91ebe3d7868c9ae71f9c3768d73223a))) (q (ReplayFast.packedGroup 6 0x12475b822d0aae167c1e1830d042a3bf401f84bb21c934de12c817b1a6d3e0611e8e7c9a6f1fac3768d3714c137ae2fa85970aad34de8498a4a87830f040bd8a6087831fac0bd86ed228a0964886909f0e2605ec1b18deb228211f410b8efd021e34dc6f583630b160f047c18f81061d34de0bd87eb20fe09641b186ed13e22964471892912d2285c4d48fc71a6e2902886c7eb04b2427c389817b0dda44328a4c47d1df9427e0bd909f14c145061b19140a13f05ec84f8a4aa28f42ec48d509f82f61fac376909f228b29644d4861313b5427e0bd87eb213e09628a1c29d053e0c4a879c5a115fd427e3769092a11b004c8464bb783fa2eda849c3631e5a29620bdc7eb02f5424688189ec9dd303841b3859f1dd1243e4ce890f136d418e2d28d5a9fef266c7a3cd2b1369394623a88fb12f1341e1058a9e8f4f0c340fe8a9e8f4b07d4020479188aa2c92288c9e513c627843d389e8884339444ce417b84b21c3c210825902f61f443878fcb0e2a1bb42888a5d141240fc4a98b07089215dc515451182f61e9402c8259102e1f443878ff72126155a0bdc2590e1e05ec210c9ed148e29446838a5682f73d1c12c870f1f961c54376817b14ba40fc84f90fd1ecd05ee37682590e2a1c3c3c88f4721223f2c2da90f30342450c4f788df124a25945128a3f0c4e34cc0bd80ef0a2228943138455134e259449288df1316418c210894f073e2e4c2b585ad01ea20ea8a1c5b50dda096438a87910e1e3d1c8488fcb21e6068439e877517d22c1c4f250f38b0a3d9c224895313de03bc57f90f2a12327ac81380ef15fe16147f94f478f2209643879091148e28f45288a131e8e295a848c2590e1e1e447e587150dda44d47fb8a5d1412293c81f905720260d8c54f8ac7212207f48a0cdeb18013fde12c870f18653fd660a8a2a9a6f2f343fd838d061e02e43a18bcd0e8a0e7c5c985471c1e368a1edc3db068a36423d3c62718291e4612c87910bea165c34385570f4e01623c8c2590e1e1c543768d37148e29445098a010f22295a69bc2590e1e1c543768d371fee162c6d68aff08921f7419a91351fea27d452789ad138e0b8c89ec38f18393fd68a08ff5227945064a98a489fef3fdc5158a09149e115481f8b0e9fef3fdc50189e11a0e27fa7fbcff3226a108c3c88ff715fe1694831513f97d227923c8c4230f2144d650d89e3142a341c5084d3784b21c3c38a86ed226a36b42248d36a27b280c68389e09a6f409c69b90f3a1e627ba89dd11b13c544d689a913a9feb108c7fa513ba2662e6a89cc01b022544de85089e2a26b3f2c89a8b071332280c30989caa26b44c43ba8455134e3cc44ec51338eea2892898c775140544be3ba8a14a25b27d488fc9ad11f6277a88ecb070551446e4e688fb133544666c58a28a22f085c36451118a1212fa885c9f1220f294c4ed88fb135143d652890f393b223ec4d350eb944a2a244c550dd947e073c4c550db93c6401c2a34aa38546062c02442ad87ea0fdc156819f154543664de8693137d434e14d827aa1a306c40dd8146a173402c5d789daa137426c52a50af942642e480c50a793c61f5c69289cca14b38b41cd8f34a13723ec4ee509786a6249a848ca0b143e3d1c515508d802a005c4495083a0f227fa83ec459104d41ee2ae891b062208442fe506d948a277c515906d132141e65238a11182a28827e1c9ed13ca27848038b869867420486b8fc31a0e30ca838c9a311f62752836c1cf0059419e52b8c15143541865278a9f1435351e0318d46a02f28247439016a0bb197c1275055945642fc829cadb13c94136081803e9693368461c8d7d0c8e192403d4315862a17f2072d03501c22d2407285fca08f063c0c8830ea08725ec56d8990a083029c06550358b3a3c32072c31501c940c629689cc9d03005c740440b88161f0a815c84103d540864f482e313750a364fc862713f90686461894914061dd4146895282f711542e885fd0502392c2b587fb0cbe1e040d0817a873b1d241ce501f87562e4a80ccadb13d9405e56d89e0915b23b42f388ac84b31f9c12c501586ae35c212ccbed0fd609645268a6314b61cf45f487ef13e52fce02a8825111a2fca808c77f08b61b3a5f9ca730a322fca801c3e507c634527fdc09101260fea70fc0131c3d148629084ec9fdf0a7c16e4c498c5618b453988250bda2e0e1d487fa8b5b089c3c085ac95c700ec01c86d285af0b5c5c143ad875a31222f2c2970bc9109621287470d6112de3f38a56851b31c478c8791178e2a44269828d030613dc57184b6835b1fa44cb4187835a061c0ed46258a4a1624343442790f6109a12ccbed14be1fbc5f689f30fce1fac77086ed0e2226ac86c8625140e29543f58a5b0eea1a6c3f789f30fce298c4b6892d11ce41c41ca83cf0ef243ac8078453043e30e44c7804706ae09641fb81c5039629cc41287430ff118964d58a63138a03bc1cd82e30c4a41c27b9c0671ee50d6e1ac835b12e935666ac89a89d9327b43ba89ee845b036c2ae41a385d20d7463781a3015208b23acc101007d1af635e87591d913b4e34e86ce9a8f038c6a346259da6263c1a88e3905fa286405c86249fd30e6c171837a9fbb072c4184ee18d760392743ca0913ee179c4fe4e3d85c226cc86389929c2f282422a8a2a9aeb0f941f180149ae717443fb4d478bfa) (q (ReplayFast.packedGroup 6 0x133422d83a71c393e0e1168ca51f0608b409d8ca51ca240841b1847d0fd6384c51f8efd11a624644ac8a1f0d3603ac2968be915b61f0c3a287430be20bbc178883320fa15a2810c22d194a39447098a1f13a614b45d7869b1bdd39467288f838b4e3fda728ca0f229a278a652c0ef21ae43ea241d021072a394c4dd447586ce2182159d0a1139a25fc1a0825d941e38c44bf413b84ba11d409d858b045a2a9c530413b88ea286c12e822d14c228ac5278a57102e04ec2418a088277205c2d087e302760aca23ac47513e2329412e858b0af203ac23a822d1f06276c728898d18de270c7fbc3670fbd31be1748c6e9ca30d0471b4ca588ea292c23a89f108ea294c728847519493e5e1b187da9ca311d47288a52905f0ba41a0882e9ca309742d08475045a39447c1c7df06c6417a728c69308ea42e263cc4490a26127a5bfc9bf134a26248868a0088eb097440b822d08ea162c3ec4b53835e076a23ac25d1f063fdc40b822d16a60d8c1b2847513d626c44cb897b221a22e44f044759f062d4c7b4836506c609747fb8475148e288c4df89a51312443456f8a01082e168463c44759f062d4c1b18395062e09747fb8475124626f4487c2e31ca511d612e8817045a1f647c18b5306c60e544878f8316a609742d0836306ca3fdc19a8817045a2dfc4bb89b308ea264a5a9c25d1f060cd45a989eb200e27247288367136231d489489969ca327944f6822d12f63a5c4f085a105652d4e7c1833516a6275c51183c905d22a244c4836721212d4e838825d1f063e5c5a983951ca20d9c4874e51939e42144c04b538d263fdc2968e5106ce31d43e1413b902e14945a9868702763a54253840f210d39461168e510567205c292868f0d0e064c0ed808705653e5e12e8f831fee205c11685a10b4a3e5c85785a10b4a394689a82e9139639444ca51358a5a38427fbc9e31fee205c11687d89fef28442c585a51d920d8c7fb510d86a2003a857c9cf210b0f6c4ce4b7f872a0b8c5bf8f9792fa120c4c04f8384ba08b47a9c8170fb53b264bf90a1139a282c1748341151133761ee8cdc9c4b27b450989bf22d2262212ec25d1c4a19dc5308a4113e2417c19a83631d0f384c8ad4e2584ba290412e8a5304ba3a1c7128a609d0f097411687df0b1e3e0a712c25d142e292c51388e312d2375a12ec25d0cee38944f480ef06c61fac6854e2584ba3894527901306c626b437991649c4b0974712833506c6144470989eb1392265c79587eb1d9114468ad89e284bb097452287eb18650976288825d045a3a1c4fa908f138e33a458589909d0f0974712d1591bfb179c87d45118cee097428889f51436293c51589c70d2624de29688808a23097411685b50fbe24dc2f385110b4e45848a8493793c628448aa83950bda17ac5f4874905a5097612e8677a15e295a12ec677045a09743ef858f0b261fac7e58aa30b9e24dc2bf8f1f03fa44d46198a4f14121bc454f4aa3910e0c3c188903d154520a6151804884bb16d46fe89f511d624c44b88a1b149e28ac7eb908f0d2614b43e18d3d00b6158c17482ef05e22b5c075845908b6277c56e8aab1052209c164885710660fac7128391033a0dfc12e883e9bfb2f142f3915885a7231c4a68b9310a242fc31383cf05a6169c8a642d3a17e3a1c86084550f820b4c2b54bc58fd64202288d15f0a212c0e2f38c6721420ba458144838d26108c3788ac709061ac43b98dfc910f02cc0c480e68cef1744443867704fd221e2e891528cef42142e8822d0cee15dc3ef84491ea627ac4438363132e27243798bc49ea703bc11686770fbe17441b187eb2102293c4d686f320ad19de842858f1ea603bc2e8867716f2293a33bd10d0cee3d2484287d50b1e164c7cb8ffd14121bc48b2c7eb20ad3ff62e88ada95171f045454f97861e065c073801b1f2e043c679847315560b247fe51598fd644d28a8d15122a9453e55a8562a10b443484285d122aa08b48b2914f0fbe0d8c0778dd522b227928a7d155229e45428b2d10d210a17448aa915122ca0d9c0775165845a1f7a842c5d122aa1f548b291510ba245548429160a2d30b8c1a45161a2ce43ec8b0516795b6271a842c6771e920c3c1868197210a039a8b2c5a70a22169c2e8915e95172a2c1875163a1f627d28aad15513c545865158b8d1321457e8aa8adb22af28ac7eb8c15141144362e8822d22a617443ed9157190e1f642c9910d1ea7278c4fa89eb13c23d4c8aec7eb13dd44368868adb13be26b41ed8990a2b74284853510d86c644348795157a2a6456c8ab915304fe03bc1b3914ea2b71aac1b180ef1baa27944f19159971a25ea8abc8bf128a27944f189f513d6375c4f4515595b6286a8a8c8bf128a45444f24d0b9476268451f8d0b13a5454e4f68adb14ad45464fa8dd713d5453e8a68adb149e277c51586931b170ba46c5514d9436452e4cd8e4712fd451607789eca23b1be44d1422d8fce08b2887c10f1df944360778dd513c6265c4f0897b08462c5c3e08544a1e727ac03a89bca13f204c879422d82f608b45295099a21e4262849c7eb0ed5068e1e481a2994b1fac83f8a4b144e28146cb8ca49f071fac60b422d82f608b482f4c17a052305c5254d3793ea29144c889c70977423c67443c1a23a2e6a116c17b045a1bb43f59144845b0f0412c83631a6e3b846a38f730bfa) (ReplayFast.packedGroup 6 0x1a4c34e869f0fce0f3c1c782e3125a25b44738a6317d22b6c26b85f107ba41f2298cd4318de14c446d89ed0d36457246dc7e70f7e18fc32086550b6a337449188db12c221bc52b82ab212a2b6c5f485ef0be20f747f4883710d207c2491c5b50c3a195466e869b12461fac5128c15140524de5108c1513fd248e2da865519ba18fc32089730b421a6c17a88170e2a1f8c49189370e761d3c5f48a5c926f205c38a852516821eec3628015053a0862491c3350d261efc527895d11ae45a449181a983522f62298d0db1a8631bc31f86410c3a14c44f28f3513c61f9c49b911f982a278249bc9f113ea2d04299c73b14f514c63f38c6f05c619542da8cdd126e2544465891114562b6c1e7838f0bde17c43e185330a6215041ee837b060220cc0f388269683205c38a85251681443e729898699bb0b8c4a688c714360e3c56d83cf17d2135c66e4c6f98de443c17a9144a21f1a6c03a915ca1eb1fac51247b98f72325c3d950db9426288c49b89eca15f004c00b90aea197150417e50bf8026005c00a88a0a15f005447650878b561f72637cc6f210e1f9c4fa5087a10e31bc3f38937145542ae1c782e31ca634ac4ba508798de1f9c50d44e589ca14aa637c7f305ea31ba842c7f3217e2b6a6a1c0a914aa350c0548a1913e60b8c88c507d972620cc540885d017e0bf4180834b041d350e34d8d429fc3031c2f4854680631bcc0184f718032443a6abc6491aad3d163888f44958f1bc45634cff8a5e3dc241cc02f10712fce69f8bf28cb3024432c403199fe00c20d4c039035138f63df8e3c907b116c41e48c18df223022d6c6f30b591de634d877891bb08e446e4b4986c22d227a8c2e3215520e615388389dd713ac7a842b984720ae2208c50b1fc10ff62aa8eea874310441d0402f854e00ba049c09101260ff232cc1c90cb2453a838c1c90cbd41be16c83f8a0af028c15a5021a1de27f44d98ce912f9403686589d69ba727c41e7900c998f1eec672852681531f9c0544ca58846278209dccc7141502a611680a90276162c3ec87df0af2205c19a80eb194a0d8c88489f0994b02a4116813b151b162c3ec881720bd04ee09d8ca506c62a34054813b1ba61f542bc80eb194a0d8c19a86770a2239444e4899707aa08a41904e519c2639426e9c0a9045a1f642c7813b194a0d8c3f58dd314ae3a1e50490570df226b26e9c22d194a04ec1b180a90fb2163c3f58dfd066a374c33b4dfd9bfa27826e9ce871ca1329665290128907375403a848313c531be07790d71701201e50286f9135104ee63780a9027608b43ef859319d6374c4fa8a57148a264450481cf2042450440389aca043447c52b4dd3845a04ec0548ceb18de1f7c2c98dd313d22b6c5f485d10e762a8c8384e51947a38964e988fb1341374e116813b01521f7c2c98ceb18de1fac6e989ed12f627840e78dfd2282201c4cb4dfd93da265c37c8f009ba708b405487df0b26384c65f480783fa1be44034cbf93c6452c5074c6f815208b43ef859318de34dc241cdfd13d2120c4c24c6f815208b43ef85931436278c50789b512fe0e540e7834d079e0fda5d6cc1915152d1629c8bac8a2f0854765439f89ce1b0a054c22d0152145c50d8a2b0a5a2d145308a2b14ae205c1cf8f97109a28244ef8e9713212d1628b89f5138e0e3c1718a1b015208b45a285cd135a38e44c84b458a2e2a368968a568a2f02a409d822d0a2e2a345a283631f2e17343ef8aa30b4219ec2e78ff90fd63dcc65f86c2968b02a428b8a8d13e202a428b8a8d0fd6402c581ca5313b60ba48104a8d845a205c1cf8f970fd6213483783c19f2e33ec8628a8d0a5a0f044eb82e916890f065819021105e43d415487bf132a1dd437c83c0960725e447d8974951b446c509484d8b4a0d9c3f145cd8b4a318a28bd05f015204ec1168817073e145c35587db066a1fac42685cd1c49213650589e5136e45a44c045cd8b9a27844f7899708aa1be44a945cd872a17342968395109a243c4d989c11326398437c8c3e909b25dc171884e8b9b27dc4da897f1336115437c8047109a121228bc22d102e31d42e6851713da284c4df83951ca626242d287d88b9b27944e789b707920cdc2e64517902e1f642d287eb18ea145c4d889c91e4a25ea28bc3950a2e2a344d78e5312f12a36296882f109f2abc4c54517936a27344bf80f718dd0e7e40b88b881fb0a743dd40a9827603f44fa8a5714362914515852d1fae423c3c88a090ac6116422d80a9073e277a054c0fd148a295c515805b01d6286c2968791141202a409d8363127e2b74555847d1c450e7e2968971126223ac1748bff151a264419a8860815303f450d8a2b0a5a295c522893111d627d409d86a50b6a271c1718fd7211e21d43e185e900b61a7434f835d0152374a07ec6771ca203f44f489e50c4e3f0a07ec22d0276394465287eb0b6a2c0c18b83630fbe16ac08e82d31c26234c4ac8a1f13fa28fc296845520fa2fa456d82f10e861d142f88c150ad220ac31d884f01f90b4e5078a0b13ee0e541e786270f221f048aa839f0a2e0f741694b038fd62c0c7098a1f13a614b4174907d955e28fa581ca0f22aa17445818be902961cec838c5cf1ff21b0a810c7c30d3643d27c1c2151525394609d822d194a39447c190d7200e306a70ec9e50c4e401c4a288bf21b62f942b187fb024e)))) (q (q (ReplayFast.packedGroup 6 0x1daa8bcc4130dc130ee61d8a529887310c03f5177869625d260bc3a5182d45d60ee818f032615628b9c693218d45c606a855a862b167c78680e106ce0c542cf836714de01643ef516f943e274c4f4882f130945b6530898d13b6290462389f0a2d7261c4ea89eb105e2882558c7131561459e86384550f7a2e9a8b2c4711f2945865498d9f0432019c21f515f90261f628aec50508263e527bfcf7f123519be3ed866f0fbd456e39d86c3205145664f88d2513b5455e1b38912a2a7411c0ee515188d61b8289dcb75002944de39d8d38a26b0f544ef512f939e36242b1511d8a16143c37050e385820af4371466d8cda19cc3ec509585860b1c37150858cce19ac3ec5061949626344d4910d140941762378dac97472e8c50550318cf21f626e2cf191b89339e0328ce6951f3e5403d8a8f0dc5405e02080430dcd3c1e7838a109b8b37145014fb38dce1b841658792918b3e744624f958dce2e2437045058a12141437041a18dc6143437340a980b6068431e87ef01513cd634d872e9d0f1dbc84a4e5196b239444ff46718ce22922728d11d148d38961ea8d209bfb0a7c3dd4dd5803a367a298d0af11e242fc60a886e8343016c3e287ef0a6206825bfcb7f148d137e65f86c309be01226c4d031139d32fe36382a50d85305e1708d8891c3085c18948df80f23e52451cf351ad6387c44e83db10dd22868978a12912b228444588a3112a238437c86128cef237c49289651061144646b891d12ba20c2241c10906ca42146be405b8fde02a430e8c1700b6120c3f38dd50cee1c3c3f591410a2228f44d2898913da391c52b45118a2233ac6fe8e871ca232fa33bd0170e2a0134154867720c2164c1b3912d1c4a44ec2f38b7920ba108c0e18fb30a99405e8a090e28a230cd480b8510a1c719dc830d017208744dc81090a6a02f44b471285e7202e410a712ce2513d1405e0e7905c9bab305c24187e700b61fbc05486490c8e0d8c3f58dd51f96438c60081fd223e15c43ef86ed0e2a30cc8309016a1c7164c5a44dd586c61c3c28b87df0ae23bf2241c7ef09061f9c80980ef21c63752241c7ef09061fac3f38c332025120e3f787e7202644d449f8482a26b1fbc809805b009a120c2c99134a29f40b4508514d8bce16ca8a5c7bb0f620b0416e5131a26227fa2e3ca3d13421be42e3514994ae26b4504903f13be1be460f5131940244c44cc8f2b1395451639e89c0a1970b841d283370f86432c3fd45b38fee2e042d9873d13790d2617083488a57129c25284e10a55305e60b87ef221545061b38b0aa04325fc1a089cc9ba740844f04c178fde016c3f3881d182e163c57f905e982f1f9c3f780a900b645042c985710fd6305c6e983632291450602687e7103a1fbc02d8aff226a374a88fd11f155544d65a4810906ca3dc4074511f80f62b722d7c8070b5d305e60b8a529aaf191c32480151aad446e79589a8a1eb0cdc19f899297430cdc5d04807900e294a86dc3e307ca01e41975095854e0f12842c07b065d41f601f8041065d3db634986f10f4d3a9e3e1854505da0bac7534d43a07e350a783c9d51f8a3ab44c34ed38de63cb270ec2ed104d37961f2810b15b9350e52b8a4f135a3cac4ef40ff81a603fc05b4cdd8ebe2c623b7c06500c61dba581c063042e20b249bc36712473b6476d830f042e037402449078d920164362405b8f8a1fbc02d48db88b23b4a34ec70f052506a617083370352196617087c2896f196432f41c786ca330a0d0c1a1038e26c21e0c33f17b1071e05489e30c7e18744f689e513e2447c38a84b68343071c0d0869d0782294a34ec0a90c3a1a7434d83c111b60d8c1698a17140a305487a48db8d3a0f043de87eb16051a76054861d07821a741b182d3142e281460a8a268d3b42e41e0c0a90c7e205c387884d096e1fac1e044b7902e168429287e31d863c2a169c5a1120d06860d084b7148e2fa439e82d28343071c3f381a1145628845f4873d21e9068634e81a10f7e1a4c34d8a4f12ba235c56d8be9079e17bc2f883dd193906860d08a610ceb0e543f5904883431a74054863f0c8218742da881711b60d8c7cb90630dda1c543f58c0103fa24dc33a8a9f0341236e2968baf1ad6277c5f48c150e762d044e5469d8fce45620e3c9b7015226d4320863f1c5a26fc30e8de517d21cec4e18b41182a26ca02dc05b13e628645218e13038d0b4e3f58a5080b7236c02d869b22ba016c34e82d30fce285c5208e1314c10b4e34980a91a02327c49187e705a6350c3878f071c3a0d8c66e8e7c9e0f42145154e1d8f7e1ef471283cf1c2623ac4b8893113be26b441e833f1ed9350e5278e131475248e4da87e71245016e02d88db93da284c51e87e71c26295a02dc05b13ca278c4f490070fce27d486b87911c39016e34e88db00b6350c51380a91a02327c02d89c314823c1c56e4d438d3a236c02d90b898cf261c5ff89d4975b2eb43e1405b81521f9c6808c9f0c3a248c6338add01d6350c02d8a449a872b740758daf2109337628b823c98df07d411e4c678c3a31bc633836719871c546614c6798ce455a637cc671456277c756899098cf42142968baf12c3319c56d49239376271c2f3916691b71a744da87e705a7285c2da88db14221c3c50d8a0f22360d8c3ef82d310c2453246dc6a522b11a7629889f3143228a42968a551102) (q (ReplayFast.packedGroup 6 0x22484a80b702be058425e8f5b0fe1043636f80d700ca20443848b0315960c3c76c818b1e9202dc0868475024204641648f62821b11c420880890a0a173c16e87f10e9e32aa04ec709202e2cf40f0810d1f2a004c5478b8908ce438c84a8ae50eba1db43a7875f01ae471456287b9013a1f542b9830f031602da04ec709158a035c5c482b9043e450472483351f1a03ac47285751f1e1fc404e85d120ea42c61ea8320a0eb277c7d8cadb13913e3e1d8838a9f1b02dc2bc81610c9d2b963da87b3102e3652086c709167a2c0c042810d05ba3ec42b788590d5a36547c741e18e12405c37186e70f163e340868aab0ade21643b686c303c2105c858485982b241d22b7c64515c9078638486c308ce2cf48a08b031b2a452c40881e110b239220f0c10d0b0a1f542b7843f00ca07840e08163154542c6086914107ce0fa40df81b70fd21fbc2bc80b70b1647348588a0f148a28b48ffc52f183542c605c854d141a31544bf4fb1821a1b7c11d92011f6131063c187090d8642c43c587891606103c2178433002e1b9c026804904762c6c1b1904723fe31045b78111240306fc56e51ff820a48025d4d1ad0f121c243738b891a822c0c50f84d31752274c1b18f97046e2f043cc86c3216247fc21784331882013402481d3820a074c900c0dd027d47fe20b8a4506c6287c83e810b15ba47f45078be50ba2407461551fd8aa63f7a620cc41085e16aa0b2c10b02ca2b7405b901d01ae139c0244ba9a35a1c244d086e7043e1e2c18b83d5067e08ec28b8367130a29fe07b8320926f087c50f83170e12103c36189a10ebe0cfc1ea832115d203dc49b898489a71f6440b8b1b13a61f7c1b38985143e03dc1ea833515120c843e0821f17521b9a123c7d9102e131c5228b1b13a61f7c1b38985143e03dc1ea89a112b224644698335147647f43b98783048e28fc39e86950fee1cb41108a8900562f1c0c184d308060bb453f51fd8fb2205c3ef8b1b06ce0cd48fdc9d3130a287c07b83d50dc6087c190518d8fde45ba123c783147e1cf434a8d050d6e091c19048599a722cf410a8309202e21647ca801308ce1e2c871918c90b3043442c8578a3f31b8c3da90e3047547de7338b21010e3d028fac3d5174147ce4e9862113a1478e2bd8577037a478a8f8d1e71e8147be0de8f40a3d316148f451ed8ba23ada8f5c7e907d5399e2c28e66a3d347848f48e679cce2a628f4c58523c6479e04381bd23cb2c847b351e39e82044c2ac801b0c1a11028f0c55b1f5202c400d91df9532439c2bd51718b3e45c28eec1af03bd476e2cb915ea3b3085c02451d790220b0466391d5853a0b728e9c01d23a307d46c34ecd8eba3182464c44f08a629d21e8c62901f2209c41f83d1044a0b544648ecd1065473e5088a2f0ba628ea8e6cc2b147229142e98a1aa39726f45178beb1475125624a804c9e073ae4350874a9b0739fc172874b101b1a8c3e1414f829e1954406881d1ab9203653085d706ca285c5fa80b9061e08261c68536829f053c6c141c99d3a0384406800d086e157a0a7c9a90ac247241b287df0dda1a5478186b30ac247241b287df0dda3cb453081c90d2a07f4104830d029e130c00641c98a6a187c0e44f038d4a1c84814873f0e8214d430f85610d2a47240a781c99c5606ae3f489f0829f0d8c47189690e422e4c419814f22ae3c0a0a7c61f11c624a44b4907f1f9a294c10f8223044e0cac197901111b60f1c075883b104e07240a781aa9e070d8c32a804d1e0603ac56e814721a2454a8e4c5b50b4e167c5028a170846174c7db4bb7976e15228e3c48d087e11c42a98e9e813b173c5b98161013a08d480b4cd193ca27244d88cd112f5471628284be9fbb0fd41fb82d51fb9470e0de86508947118421784a2963301244798b18966f286c5158a390ba62cda8e0c52f0a5a2872215c46108550f2e16a83cb1c4d46fe052817f14fd46f6071836316360c4418786bf0332157a8dcc04d1eb3038c1b3859f1eb20522160d1bb0d86022416091b90f6146ee3618ce50f7646e624b8d949b9b20546e6426984d21cc2768ced11431067e10b86c480ef067c0b88076a36b1cec8da8d20a36f1d0c3a28832a36b08543624b2f965e0c6a365c4170dda1b2a8d9c01722c946c676489e2a35f1d843da51ad8e061b82582c1f9047505f60be852d1a7a1ffc20e882b1066211c582831d151203e40644297852e09e236bc6d7063611645825187820a461a776c03b006e3bb448851ab805a25fa37eca5f0dfa292a768ca070846293253bca0f14ee28ea762c2e91d8918a63148ed0a3530e4441251a78e0a3e524b0c96113bd1bee37d8a468567278c1598a1aa34b25d45ff8994966b0c6c59a8dca95d32ba44f451a3947a283c4fe8c15143d3fae5078bf5143d1bf637e89a89eab00bc7aa4b0f949e2c3c52b4a679fd6299c4e251a18f96467e1a789c2a33b1c1c65f519b842a1b22016c1cf068200b28ccca5d0d2a293a8cbc4610829465602584a2963b274c58e8978a327085c6af5191943e2b1c51d518f8f820df28c6cd950f69462e37a86f71331462615d87b4a30f0d841965185809a04fa8c1c2130d891bbe37786f513fd33a652289f519d2271a8c0c50518fa1b0c3b784de868f0d1c3e546bb8d7601628bfca5b149a1cf4531517d8df61bf44cc517b88c2127a3b5c0590fce) (ReplayFast.packedGroup 6 0x27438488171f2e0ffc3f781f903c3362c0f041f98e12205c3ec85971f2e039c00e8ec107fe1fbc4268ac5013a0f9c07f846b0826006c08b87db066a134c3c580170cfa052c0ae81f9071a4402269cec108921b8c10f810c87ff1c2456288171f2e02743ed8335109a134c04e88170e1221345628f970fb216842cb80e7003a3b0422483ff0caa22f44e689d5132a272c49b848c917b21647848cb7117a312c5b548bd917a27ec50185dd18e1312e5d38dcb0c62260a45ec423117a107c7db85f10bba24544aa899f1d32017435b40ff81ce1c2440b8f97003a3b042358449109a2b1400d81170fb61f642cb85a10caa027418283090436450c15287b30f761e2c3c1866d0cf21a1400b880f01fe1fbc42c8c4b1e1326444ef8ba71455312e42c8c4b196e3c245b58ba7130d3c267848a1d19e215a2784c5dd1af231c45014d7988463eda625c9cd13aa272c78a89d089a7134c4ea869513b1134e6de87bf07aa43ac3a88695130d03fe1f381c10296134c8cc8c4b1b160e5407f44d389a6312c6bc8d8b9e12277a6bcc0ff072a362c5154c4b83f20782269ca1b139a278c1ca81f881cf1c2440b87d90b422b1426980e718961c2440b8f97158a1f642d08ec109a711c47bd808909a5039e38488171f2e039c7604d219d3229fa65bc9cd141604ec7578a0c90b332dc8e08a0a83f332d45d441e193aa27645e389de81cf1c246a088170fb60cd43ec85971f2e2b14426809d00321b8437387891712087c0fc81e1032e039c3f7885917470f3c85648599746221c42c4ba993d627d45e389ee9747221c49b467d8c82173c33e81c0926f34844ef48879a4a41dc19040e7813a1c2440b87d90b2e21343ed8019032e2b147cb83350b421fc449b80b9110e039c7c783c7174635e45d44e99945e28e439e8a329af347042a48547188246d42ee832119e228725d1ca7f17462ea4662c3d3194f1524620ca090846293a5d4c9cd02760c825d1c7c123822e8a53fca2f141a25ae4cf8a33093627ea49bc31320e60ebc3cd4197832e0c4c1dc800d0f37148c8a54197860e039c0cb880e83c31c2440b87db066a1f642cb85a11f2e2b14426809d0e761e6c0f087e90fce219430581d50d1a187449b89cd141625fc65b8bfe926f24dc64989d513b2265424d89ca926f27ac4f0899713de126e34a848d88461bfc35841e18e76006474c9101071a1fe44c889df07aa29fc515416587aa274204ec709013a007410a8d3902ca46b43cc87d903c216842cb8a9283c305948d68709013a145c1b1801d042a34e43cc849b0fb21d743af873b06ce0cd43638ba9091a078405c906d179a27348d58a0a83c30c4c839838d05662f340f0449b959a321c549448d8aa60c4c839838d09350596224848d102e0592246c709013a08543638b75003a1f642468a93159a3dec23884d38f120a820b2c09d042a34e43af875d0e761c2428b836706c60cd441688a50faa1e640b2896b01c632020b2c8a502ca038c2ac449b8ff207820b2c6c7082e47ec66287ef20e6473469480b90a9a44bc8d58b72813b1c2404e801b0936205c7a4816516360d8c2698d811dba329c236840f08d608e42d5804d0d8646cc0e9876c89a7126c40b809d0f3231020b2c09d09a611b404e84d3081e126c38486c30e7620442248f49102e059472483671af21fbc49b8cc59eb6331249bc49b0e120274269840f0d861e6476e8817126e274a662c9df198a28aa7adcbcd056535e66bc8a2b143e332c50e44d38e12134a0b2c49b102e1c2404e8f5b1e9216ac00d86c30eda1e6406e8edd0476021408d8164996f470465b4f5b88c2134a7a4c49b013a1c24581895f086a01243618cf501c61f5475fc55d005e0c3a24dc09d0e123e5c3ec87db15da2db42698449081e1b1c36183090eda126c2cb855d1a8e17446948b730ac615ac29a8cf096e726046128a1e893702743848f9709a61f6c20786c70d861db43ae873b060a0c2434e846b0826118422487d916da2bb42d58b730dc61e2c3cd91b303aa126c75f8f48893717ec24d4f498fe228e40ad8d7303353afe2da87f102b6066c2e88cd71456282c8e08c1a96e702743848f9709a62bb45b687db081e1b0c3ae873b08920cd410f8b730fde35e45158a0b143a47046f2c5dd183535e666b89d1141a260c8e08ba6998b264450d852d174d2dce086885993be124e5f489c8821b324c07fc97b13ca401c5d3409d8e12027407f8f970fb2134c249859b0b4212346bc810c89273dec2388b6504760682086c709202e03fc7cb84d30fb60cd43ec8aed013a2c0c2d58cdd0092035c246846509261b1c36183050e762d94009815910b203ac0dd81af198a066c2e890751c6e04344f44b65a1c62d92269cebf235907864c889ad202a27d20b2c36722ae454c8c2410d93c62f344fa40ff902e204404e8709202e2c0c0868087010a0594032815910b203fc07581bb037a042c11d86e30dce1e0c3cc911108e209e43618b111f1e123415987f109a639245b983350ba241d471b8dd113c905960868085010e204404e8709202e2c0c3b680490d8610e426d84711a821b9c11d8de502ca1fc2086c09d0e12405c581811903c204343b680490d8610e48278cab15cb022416e41e18dc606843c58012823346b43c491a6821b1c2480b80d700ca204404e86df021a0d8c1b3823b0232))) (q (ReplayFast.packedGroup 6 0x91c724836701ce175c332802d1a52274450e8a77130500b62e8810d019e091c3328e4906ce039c263809d0ab202e43f587ef22d6229c4ac802d072a25ea453ca250e7a44fa016c959005a362a33ed05911aa01fc3f7902e8ccb174408680cf048e175c72483670e12039c263809d16da320475b80db01c6105c4668d1f16ea229c6f88441167a019c270913b05ba1ed43c18665145e267c4fd8e991a1e1bfc68246658fde19247e742479c920d9c38480e7098e02744d08a3b148a091c5b68c811d6e036c20b88cd1a3e2dd44fe88a708821bfc03384e105ba1ed43c18cf7147d033e07385d1021a131c2cf85850b36199433e8961019e16142cf896a819f175c2cf8cfb019e26544bc89d11c8e1fbc4e440cf8bd617b42cd85850b3e14fc17a8023133a38044fc8047039e4384096402387aa189c0118d3f14ee25d447a897d04420b5c2a18833172621144138b45019e0bb407c8df5015d29de667875092c326444d68a4513be28ac50481cf0682011c07b812a8cfb04342c2859b0b3e1c2407385d1098e027433e801d1d82086c224846b00ce0a9429391f90f0625ac4b0899113be28ac1a08b2507aa1f0454449618b3e16144b587c50bae146c2cf858512d61fbc8b590050e7a2f1c89f8d8b0c4e15ac1ca90768cfb361c60781f5053a0a946558ec08ccb04342cd8585013a1c2433287d50cfa0c2c151891b181e00746c3467d81ce174408684c70b3e161433287d5013a0c4405c867d071a25844b5c9d3130a287c8c680f71d5e28b24b0c5d70b0a167c3e2851b0fde1fac8b589598ff21cf4802451b93a2260c1a0851a8cfb26444ef834120d91996086859b01ce027438487db060e19f433288a7117b00742078ec08ccb19940339143198d19f65de810c8ccb452c2708cc721c60b72263c09d0e122f0426388110b3608141dc8307101200348a584e10ab90816408880f0eca21943b180e30aba081400e84408a3731ec50e8983133e33c45dd410d8ba2039c04e87090a3604341ff91410fce2f0426388110fd21f948e783350b1e2cf4332880f071a19f42e989831ae2279a33ec97f1ae2278a332cba30e76219464b816f16ca0a843b98665118e253448689cd1336278c5068a15215e0ba42ea8695033a1cb418d887d09663bda332c5d312d5146e073809d1476283c4e983ff0fce1fa43f28a2d13d228fc28ac2e9152d13ce3a08055111a146a246c10d07fe131c2c78bc1066a02743f487e70e124504073848d141e28b429782ac891b12344bf8987130632244be448d839e1454112cba318aa245446789d1145e25544f3899f13f60ba437f84230a8a349411083e11a92376c1128e0487ff1c24086914101ce0ffc24691cd0926039c8e6809d0e12450427989871306332c56d873d12f61fb44c544f38e12450467d80e7239a073c27991f30cbd13ce0e784f30a2b3c1450644f387aa134e0e7809595aa315c3fb865f0cca02541fd84d117661884315862d17262454797899e8927264462a8a38891b0ffc38480e7013a04348a087ef0fd630cc4b888eb126226444d689df1436293c4fa91990682088417487c319260f846ed821f044a2a945398a091882145402386ff09110ffe38480e7013a04348a089a1141e28ec52283ff0fde065c2f789d313d20ba44c283411476256448c8ae907c2087c1128aa513fa29dc02386ff090a122428d84f314f90ffe0738a45013a28ec8e68196855b283c53b854482fb31c40be419795b61fdc4f4873d02fb1fb451f410d81ce027408687ef0fd247340cb817d143e2614507915714ee2f920bec197021a1fbc04e87e901ce473442c817d1442282c4c09157150e27e20bec10d0fde039c69487e9032e05f4156897882fb039c8e6809d10b20bd41ea82ad11ea24d4457897f130e264467d8be502fa151a156c0e7239a027442c870906ce455c02685670ac6197c07584490386350409f80b91a42331450d81f9942231c450a4197821a1fbc3f480e7239a34a461280e7021a1fbc42c8d2909190436073809d0e12065c086915703f21f9c5e08d29066a0ab41ff848d943e10865ff89d287ff0ab46948ba307fe27945ff89c887ff34a41ff8bff056627321ffc9cf05d22ebc6de8783165d0ace0e78bff13a2174c32f42ad9a522e8c4bc897b12fe261c4c0898305d235a434a8b350f06262a0fcc09d01ce065c086915705660ab40fc897b1c262642156c09d01ce065c086915722dd07e682a862720d62ffc4b041979746108442c87e7032e078650f852d141d065e38b88590b6a401c6c487c1032e282c5088395067e14e45f48adb06f61cf43a485ed04420ab41be41978a5a4152086c0e7013a1c240868367178241540cb89a113fa283c51d8a7713a627a4174833f12b2246446987c30a922ba41108e371dde1a5c0508225104e03ec41f41978c4e158c2248d4103c230cc8cc8baf13e90436073809d0e1216ac263824720aa3c1c08684491a820784313906b21921a545d7410d856603fe3138dca81cf02743848817109a2b147cb87d90fb616842cb80e70036007407f810d0fd21f9c3f2819723621cec53f83ff1d8211240fc43ff944226744fc8dbd091907e63188dca821b1c2456288171f2e039c00e8ec108921f6c19a87d90b2e21340fc87830dc6087c11d90e30f661cec3f587ed10b23c24086849283f3) (q (ReplayFast.packedGroup 6 0x19942ac4a7d8e1e1a747998e6692d71fb452e48dd94ae291446e8a7d12d6295c2c28a5d14c21a6c3878f33229129f652b8d4312d71fb489649618ab6139c6404959948a23742c287df13221744332804b06d22db42ad809d09ce11046048c290c3a144c68946658cca036c1b44665935a0cd44c880b906d2039c52288dd039e199246ec655019f033c51547b9992227d417489de82fb1ee40be82a08207041c081913b007d23562ba81bd1f29229e061854690a7008c020836309191e962c283671eb203840a28ebb02911aee1b38b131afa06c48a9468f88ce30a46cc85031f6519460b280948bcb36042b8cf3d0dcd154678580871a46064e343868f0326076a27cc50d094d1316302894b152a203a208c4b30eee1cb21f9c52f0a6e1fdc2a2829102fe13545c9882b00aa211c43d889b098a0fcc06482f908223c0c3e143f3800e02941f944c58a5e151426a842308321d2c20880c9014a028c3e1872719fd10462a284d51bce360c5404405800e028c67f8e5909f212e2158cc810ab610f430b427f8d7637aa0cbc59f1eb20c5477a8f0d09ce185a0bec52700ce0b720b8c0630c2d04c602080e7013a04c40cb8a3a826302740208023011a1fbc1b380e70fda04c43f981711d321fda0b8c62118e2437432f4131930e3154517408d811a010404e8bc4811b008c1b3804101ce093c0468adb12f50236612862115b6279a011c04101ce2f04098817104fe008c12486210562279a011c17d0fd61c240208bc1004602740b880e71c9204c413f91410b1e4554316862b080a293c5048c4114ba02344fa908f126225c46dd854508221f04539826506f502361c6808c88270e4c8d4441190a626444fa908f126223ac2da80bd0186055c2a287c11bb6099c1c14405813a01040b88bc48563010456d417d9782039c098804102e209fc31380e7178204c47eb804120a605c60988bc10082039c04e87ef0fda05f40b88a4482fb05f43fb82498c4228e20bec6211d3104c601187090082039c098817d141e282c8a081f9984a25fa0bec13117821c2402080e703f205f4384809d01ce01045e0813103f2092451090530fde3edc21189f922ae2dca124c709013a039c0208e49178204c40fc91410b1e0ac42a680b904910ac61588423184a261a158cc2512f9092660c830e83f329145159141184a26420b4c7ef147104c604e8bc100460104098915702d2286c6208be482d31c2404e8041004605a48408d4108922b6c2b090070ac505a6020809d00461fec1c6830f01721fb45fa81f882632f0402080e702d204c40becadb13d205c6073809d147601040be4131813a039c0208bc1004604c40b88c2512f105c6384809d01ce01045e0802302d2197c0e7897f02e2091e11b81e197a60caa0b8c91b01722fda0b4c991184a2912098c561062e3c1c0988247132104c60988a770fee25fc77f852d0d4e2eb2098c561130a07845ff40cf880a2642011ce490b0a245c5e8870917820104073809d05ea1f140988d290046033c5228a1f145a2b6c4f48535123e3abc2b180eb08922b745f883e520fa246c8ae85530829033e07380411c922f442c281311a522dcc384809d01ce01047248bc117a2245c2c281311a52197c0e78987132225f44c189750dfe14d432f85630892323c6a08cf721b9008e0118a3b032e2912011cd290a7e146c5b98d290a6a33ec06785bd0b7e197c32e84c502e2073c0118978826339245e8870917820104073809d026205a43c4878b0f06092400e82b1002d101612389de8563247c2c28917123602e42a887ef0bca45ac4538c712009092648b8585123e405c6c3823723a6258460c830c82d3247c2c2891702d21b8c37087a5082211c4186808706221fbc15885510b9d05a62c2801d0dc21b8c207846b0492194448f907b0aa21fbc0b485ce8493247c2c28085047617942a8907a826339242c289170e1204c48bc85051e2104c604e8bd11782039c3c18773122e37c4255907b01721fbc46a404181ce027438485d1005a2c6c1b18bc102622f4448b8585123e092404385710fde1fac2f284ab00821dcc46a8c7d0809010637186e1046e104c02048d5a00a229c548903a914f26444d68a4517ba28222f2d0e5203a2b722b8c02d06c60274098891f04921c2448b8bd11782039c2b88bd307ca08dc020891b01c61fc46a087830eaa104c39c85e512860a64186457186c639f456e823701d6246c05c8571114e175c82848a7934232b44c24571930632b44cf4249805a0d8c04e8131123e1c2458d858517a2045488f832f0f1208dc8a88040826300b41b18bc10e12039c04e82491636229c0988570914f455c58d859306c60c448e9891a8ae32c6c2c99157239a1fbc1b1832f046e246c05c87eb1866286c38b8ca68493039c0168363178247343f787091636027445382490ae2192446e832e914f1c2407385d1005a0d8c5e091cd0fde2a8c04e85cf0fd61414453832f046e3dfc00d91c500ce444a453c363013a1c24263913b046e06ec73e44c7923602c47bf424986c6340464f8e7d15ba08dc8a3801b19f9091e7eb8a76821b189c53b40cf932229144ef8a3918b628aa016c5d1021a131c0678e49066a0d9c123802d132226b44ef81cf0492320405c80db0ccb347c5ae8a088493073c1ea8a2b01ee0fec0958249064100b62e8810d019e) (ReplayFast.packedGroup 6 0x1da40cf4bc196ee452a245c48b1f7d1dae384875d0d8a1b0c59a881100222b140738bc106d21e1c11b91610432103c151829d235a203c3b587ba9b6f367c3ed83691b6e17948b0846b209d37c61b385a51595376e4cd89cd0fae0f026ead1d90619374640b8a169b7b07f43b84dbb8e262c626ccc2af0e71362628581bd0065360e2cb8aa69ad7166c7994b158fbe1f7438a881c819b04ac09680a101991e1e0d086e71b0e413c6ea47858f0a1e1c019403d86ca35f461c8b150079352640990629a8706c40d783329a7f168440e4d37931a276c5138d2581ee3aba691c5dd1469195e04386569a43037c0cc85589a3f167c1b380e102893476237911d1ecd34563f78d289a2728146448a4a9a1f14bc5c54cffa396261a67bc9b91716260a678cbeb1385333e0c68048998b165c5f185591be6036606c807e8787408c187891b04220f0a656c3631dfa02140dd8f8080c314bc1e98545083e030c05e8060994f1fac7918738992f1184216849e992300cc11a82750f1a0b3a633c2351a3a1b8a625c46d184715dc3218bf69833019c1378ed907152fde2bd88d50aed2f8e79c8f8497bb00cc3228579178b06bc3444bbd8ab23d547754b758d8a1b0c10b843d00912db607186070ab11d4e3108a0e810718844fe40818dc606843c9407f80fe020c040803289b31e0c03387530f6a13643f68739128639b25b2c20b06720b846114b358b4a2aa2597c78b0f1200ca592c63114712ba62328d1895ab1fec5314aa5946a289c4c68a4114c2187c0e78a978bae197a54ac3630cf929fe1b08d7c92af155c2ac84371207038c02448f19df21b9a476c4731642006c7d448dfa08e076a150cb650541234607088cd8b32390a456c70912e5227605c82fe9127204c4eb889d0fce27443f289d9132a22b438a8893139a165c3028e430fba081618382049127272c44e89d513ae1bcc34988c5139e162c4498952918b14bc79348ad8fb22b142d08597139e362444584551395227640989db0e1e1d7458186c50fb622c4182880e9127204c3ec889313aa225638789da9127275c4e5844f08921fa44e489951126204c3ee87e513b21f644ca83350dda25044808c3112f2011c2bb857b0c8a044c04f8a9f177e378402e48939a5626ba445c6310ac521ce389890b08762ac476184a90cfe2122438c58b22bd1e7e17a838f05f61e7c855912a90df267c6958a2e8f3f443c508476b90261e7c818467d98ce28820efc1df0335199627485568caf02241f6461b884625f22bec363061d02364c48a231426275c4268a3c80f31614233870d1812010e691852a807b45042c986bb021212542be40338026199468a401f8452324a00bc7bf05ca0b9c413896f107e1e0436840158fd61daa009c0150026005c00f8017002a004c01988cd00f100ce00a80170026010c01e808d217e23747408715006635ac478886f0b36129430d887122ea195c3f5867c8caf005c00a8013007a240c2aa8657021a227230dc017002a004c437808d217e1c5401e80430b36129421d88dd1d02129c28988f1006635ac62d8d45113a234477487e90c3521be0198d6b11e2005400b8013008600f404690bf11ba3a04476886f0b4e213444e486f802a005c00988ed008600f404690bf11ba3a0438a8bdf094e046428980a912ae174c0934079811a42fc00a80170026010c01e88dd120601e4552858f0152193c2be484d81ee3742046c017002a004c445808d0026005400b88cd11e2010c426908d023221bc22a80331ad63cc4114833f0f7e2f62426c0331ad6004c00a8017011a23344788e1f22e62314437408d802a005c00988ed011a1c240548957112a224c43780331ad6387c42688d10fd223ec439484d8a5e3c52046c015002e004c47688951126108c4268811102e2f8c45688f710e202a43f7808d214a1fea426c017002a004c0198043109a21c476080a8909b005c00a8013112a224c47684230a5e213474088a38ba61512426c015002e004c70f803311be23443f4887314fe38b4073884d114529fe0198d6b05d20cfc00b80150026225489e889291bf005400b801311da14bc44a8f151125225600a8017002611dc021811911be1a740198017002a004c44a48df802a005c00988ed00860464054895711be2f8c2ee852f12b3105c2a248df8e1e20443ae86c3087e1384033914a8a6310fc361408f83fa22a2045c7091a8100ce4818079155638b400a80170026010c047803d011600cc46f889d0a62256440b88dd0b2e42fc3ec8e1f0dda1c3c449820b14fe1fa473a8be294ff240c03c83eb0665256646f889d1d02073c0098015002e240c03c8aab1c5a0d344ac88d123d60cca466c5851199256619983c71f3d14c64818079155638b400b8015002623b42988811102e2f8c75e8e808a63005400b801311da240c03c8aab1c5a237c44e80c5069a14c44788c87002a005c00988ed1c3e240c03c8aab1c5a42fc751908d0e1e4582462c04300f21c243734531802a005c00988df113a240c03c8aab1c5a010c2988709118914c62b08015002e004c47680a912ae18c45c680a912ae005400b801311da010c01e85d31d0214c446ec5a111b9237e1b288de91bb1c5474646658f960d6470f4487890e150c53a43ff8cca124c3f78d3701520ffc5304493948a4734249466591ba29843848e4912b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2842635c99f0a5e266a632c97f0a5e260a28dc8110a36357401687150e1231942c28aff23c2399c087811118d61316302894b098a3b8c7314c6b8a3631942c28811092e00b457f87e90fba0cd437687c10f7a03bc4d889eb18d621fa632c8110a3635743f487e7005a1c24376849718ca0d8c57f891f0fca165c54e821f1cd607d45eb838d194a14d44cf898313ce40545164ca594462f3c5124c658fd21f9c24b81850a6a28bc4cf89b91a56279a5f0c0f512dd146e0168715009a125c28d8bab95ee2c5e774810a95ef2044618810a8a37204401687150e12125c37687e90fce146c33e91e90fca16143ee8335115e11241028af713ae254c4ec4af797461f0457b8a47146228044d289ed147a26245288621039e3c0c1fb887d05aa0e4c1f088ef9b5223bc4b34205805a1c5424b8605040a252a57bcba30f822a144c0c953134d22be2bb857b23c606f47a0855a8cfb273c4ce8a2311f6279228dc7bd0a6a27ec4cf89d1218e28c223cc9cf0a6a27421e8c999133a2e1c4d2410b805a1c2437684970216268c4ea8a470c263432085c02d0e12042c4df89a50fd206b669589ec821711e408587e907a1042e632810b05c200b437683d517422a1407581ad0b161f944d390fd0af506b607781ac88f3264c4d788fb0fd226c2085c02d0e2a1c243f482a90fd200b438484970216072e4d189eb13aa23ec523410b8fd2042c3f4802d0e12125c0e5909088431f947e541cb8fd2072c1e8c9af132a34ac4e441cb8fce11543498f31133e264c29a8af6830b2884085cd6313c902364ff89b313c234ac4cc402d8fce20443ec808d0b0a165c694859f0b361f6c19a87e50fd2125c3e2810b06c606140e583d121be00b45b943d18a6a0f44210898487a314d4751853517460f444bc89cb039e1e444eb802d0cbd0f461e88c5b12f50f4629a82e917fe22bc47a893512fa1bfc18e82211dde150c6d483d08397146c5164185944219f429a8a2e821720443ec808d0b3e165c2cd8585092e1f943f487e71a52061408590f2830b03bc4f2853513cd042e0778f7b136231ac4f289e912f6278479e81cf0d6a11e42b1408d90221f643ed87e50fd21f9c24b808d0b4a0d9c2c9836521e6216407789b103962722046c8110fb21f6c19a87e50fd21f9c24b808d030a162c085836310a6453c112c853109e08944f5898113a90896429884f162e08944bc4b179302329458b422593a6174c1124b17930227a454ac5d311ed260629782e91c59213e4cf898313ce27441ed8a30821720443ec81850b1602343f487e7092e042c3e084f3109e28bc4cf8983162e2832427c52f0ce3213c508410b99fe213c33889fb133e26e44c1810b162d213e4da899b1a56278a338c671134227f44c2910d137519c65d58dd289e726e429789b4839727bc34a8658830b213c04688110fb60cd43f284970ce206144bb897f130e25d44be86950dfe341a0c2c4970fd220443ed8335011a213c007818513fe26cc85589f6830b125c3f488110fb60cd4046884f001e06144de82e30f3d06164278ed510221f6c19a884f092e02343f4800f1e8e125c3f488110fb60cd43ec808d0fce2164427800f0dfe011c3f286710b564434211893d116e26e4279814d0726030c2ef81cb030913ce34a86550f863d6c39f84f2801f26c44f189eb132e003c4f0484f8fce216404688110fb216ac3ed87e50fd2125c1b180e711263f2c5d789e513d6265c4f0917313d90ace4c0898b12fa2f844c4408d90221f643ed87e50fd21f9c24b858f004221646948f8106c6214c54a914f011a45bc159897b12f20ba442742b390b20acc86f4f81902200843ec858f0fd21f9c07789b113c627944f489e712f6174c5c64f7f810e02143cb4f7b9bc61a5403a89ee9eb71a547ad86ff02162df44da4f5b932e0b8c4c94ed592ea266c4ce8ed513253d261e789e69e7b265c37f89e09cbb269c4cc8ff1133902de05b807e9bc7378c4de4cff99fe2842085c2e313c644344bd403f821600fa716cfcb0f853396511863114611dae72e8a2e892f1c3c40887d9092e1c3c3ae88110581125e24b870f0eba1b1414e86c31022165c7168219229600747e044978eba1c3c40887bb0f66125c04282cd05961f9c36186c503fa1fa471687db0fb20cd48dd8ac50b2e169433c88591f82203c00d838d022a0ccc63a82fb12ee26e44db89af0c622ffa24bc75d10221c3c67287b30f761f943618e2d0fb21e5c24b91bb0b2e19e43b542c1a3760b043624f2f984a26ea78ac58f0e1a119c53c850f17ed104e2098a729e233ee47224cdd8e223372785c7fb0b7e0e340a5838a9e13269c39e89a29e0f10d4364461b8c3625fa735ce6b1df92a7673e8a9d15553c1664f83eb0d12021c2944bcb8c0a2f2a2b8c5710dc13c0e1e78e269df3189c4db471f91ca460438f85ce9def1f7c3ed858b1039010e02185768a57163c3898c2908ce1ab4281852a9d8300747c14ebb88660122751c99f0c3e4692746c7050e263f42740c4492282289c1b385170fd2365c6c086e705961f947d9808707d62b742f2476b90221c3c3ec875d0d8a1fa44078ca10ed6475a160c2c123a902c67c3801b016243a48544e2d8eba204438787d91606387c8dd82c105b9384e06e8e129c3f2054458914b101e148c0064e1386c20c3a702c89b0e99035e06b807e8ed3) (q (ReplayFast.packedGroup 6 0x28d4455c7ef20bd02064d489db13860204525820b1152417c1d2845b8fd22982040c5b513b6270c19b82e111de22ac68e891f14c2204c3f2845b01d615e45ec864f043e0214040491f9702305c478c5d11c0522ae4e188ab20bd23be00e846d0bc922ae54981fd0fd222ac45448c38e1a119c478489386ca164c6d08a71118633cc44948c38b2629c42378da1037e120a0d0ca8f034244741948f8891570e9453048939f4215d4659488b837e2a3a43ec0e11d5520462cd8b148f4f36cc51e467d965e1b92338d0d513a512862c981070941131678a8b08896f1684554449788e23eca22dc9db23ea270a210d0b913e10f6e23686e087830654151830b077909061648240868b003c5208d4913b50cc66158b80856747344bb89b91376188479742a993c625ec4f08997221a27aa102c991143608145044243844a45dc4bb4225869a0d5c4c94205938e26b48868a4e839711cc27f8087032506b64c88b8b143506162e98d128217003c50b408d8e12205c2c580e706d21f8a016c4b31ec1003e085800f005a1c5438486ed102202346e7818506c62bfc7b885850b1622ac4fb899b12fe283c0fe8946830b00b438484970fd242443f48811021602346e7800f005a1c5438486ed092e19c42c287dd23c20cd420b8e67021e04443f284c5035a3f2c0c241ad937a27ac4c38a3b071e35c20c2c18501de265a0c2c6b52096082c4bb89c113762f3c1218f02811b1fa41e087e7005a1c24046818513ce27b479389e4830b023400783c10fce00b43848185141a284c7938a0a830b02343f38497035a06146b08a2e830b02340d6802d0e12125c8818497078202340d68f27030906b6408810b1aba0f043f3802d0e121bb424b836315fe247c2cb87e5153a34a410f8e6b03ea2f5c1c681ad170e32920d6c9a51312405451e408d8216003c01687150e121bb424b8811140227dc6ae808d06c6247c3f28a9d20d2280a085c1ad005a125c38a804d1756042a0d6c1ad001e266c4e688fb0fd2278a0d6c1ad15ee042a0d6c00f005a1c24509810b0e2a013424b8b1682170f043f3802d0e1206b44eb89890216288c6728bfe821706b401687091022042c0078a130fca29444eb87e913da0ba43f38a31134a26241a287151402125c52383c10b0a1f741028a3d0c42073c43e83cb07c238ac47741ad82161fa41e087e7005a1c5438486ed092e06b43f281cb1396224c4ec91f3170e254c33e84490b0a22ba0e5c02d0e121fa438a82a90fd200b438484970fca0f0438a86ed03963f2c11282291f960acc1a2833108aa324c4f243319f963cc2112cbaf132d072e0168709092e06b43f28fcb0e2a1bb42c288af08923cc44c041ad8fd2003c8214133865a0cac67e80190479020e0998330801f1f9c0168715001e27ec0d6897d039627f404185d31849072e0168715001e26640d6897d06ae1f9c4fd87091402125c4ff8949118624241e088110caa1fa44f090ef011a072c5b48aff1b22272a0e5c69311161f0c22d845905e20bbc4138f210b5a20fa0d6c02d0e2a003c24b81ad0fd22a7c04641ad805a1c543f3800f13f61c2424b83c1102227f404185d30fd227f450089ff0d26266446189e1011a30c44fc87c30cba16b417882ef096d003e29f83c10fce00b43848811001e06b40e58a31044a30c454f8a1d0f2228b2112c7e70fd200b43848a31133e108c29f884f06c630040fe8b90839714fc00781ad084600b438486ed092e2dac0e58363180207f43f290328397072c5b5800f0fd20f0401687090dda125c4088ba3084208942c588930fca1f7419a83db131225d46c8897a87b70f6c5d789ec87b70f6c4cb82e915350f6e1ed8f00844b003c3f487e70a7e2dac0168715092e33ec3f2822483972dac29f800f035a0f040168709092e1e9c0e58421005a1fa438483c10e2a1bb444987e505662ebc4f68e9713c91e9e29f802d0e121bb424b836318021f947e587a70772303c79b8a9c96d714fc00781ad078200b438488111862072c54fc8110f3f169459441cb9a9e28f47938a1e835b1fa41e0802d0e12125c4088a47039606b48318dcf14761e4451041ad9022125c3f3802d13461c243768987008e06b43b59078835b15844d1898706ae0d8c57f8c0116d607f46e9400f8a7e00b438a84971022042c0d68dcf153e26f44d1898706961fa43cf800e953f204408581ad1b9e00b43848a9f137e26948868988953f0f04408810b035a373c2118a9f13263a3c4ba4a9f9022042c0d68dcf153e25dc01686ed07822dfc47e893d0fca27045df8357008e108c2a48de111823e4a5bfc42317212a7e8868d2b0fd225ea0d6c7e7005a1c2424b81ad145e267c51889b908463cfa0d6c7e9005a1c2408583c10e2a125c40881850c622a7c83190f3170e26fc0d689a4953f2e1c5bf479f85c60d343cf451b84522f621e0c7e7005a1c243e0851b18d6343454f8c650a5e274411483c098cb2a7c01687090fce146c68687c11bb52a7e01687090fce146c38a8d07092e33fc63588590dda20446e78c65008e358c279836315fe30042c581fd153e283c1ab8dd3839e1dc254fc7bd153d358e3f3851b005a1c54683849719fe31ac3de86ed04162a7c3f3851b18d6204442c8dcf18ca0d4424b87c10fd21e7c4f147538ea62832686ca310a5e284a683c9fb0a5e27da67fca2f0a5e) (ReplayFast.packedGroup 6 0x358600789f09a931d6c5ba4d1f81be23cc361843d086a347c02445fd8d8a2dd410b80e30ab2183c2fe87f09a6f160c7994d2388ce16246114d1fa3060352689c03f1a1b056405b4d078a5213fc321857699fb0d5c7ee40e9912603a2619c7f318652bee2b08afa882300948df416b8d36104206dc6051b9901fe06d807e82bf057c03f415982b201fa0b1c16300fd043e087807e81a3034403f40d581aa01fa069c0d300fd059e0b3807e816702cc03f409f813e01fa00dc01b02d5006600c816a8227006408941158032045208bc019022d33ce2e990709667037c3038b3299db28e4522861f14551e963d28a048eaf01144c646818eae1d3c3404ce587aa26ba1a4ca61008a270c4c689db0692285a652c0451549322e0228368975729140e78990967f1c4c6b54afba01a430c2b38b8701ee25f257bc60719892a7e5308a4113e2263485e8e3094df08540fd425d943609744f147578fda29bc3ad87570e9e2a7c1b191bd0d7a165c40e87da953f2a7c40e8ab1237245b254fc59716d929be3ab87eb0e9e1cec53087f71157348c50b48a39f76284a414cd371469125607789c882c3058403f423f8a2e035c18740ff885e45ea040c589167d011611f8045140a03fc2d28593010202a45298a41144e227c51a40ff892a03fc4ed8081047e02a451a8045140a352452980e90f4903fe24a8081062e03fa3d2cf29144d1256040823f015228d450b8a610bba14bc08e89691252238c24a40e982120d940268f710d7603a224ac3f30a8d08fe3d2823f0102276c4e1833705c212544d447d18172305a3d2c045047e046a1a2cf590091046e0708367009a3d6408d83451dd210f474d882906210d163d28c308237347c1b3859f18a606bc8b88ef5023508fe2cf8345047e29bc4e1423f868a167c3e88a2719ea357411f8da1008a3a840268b128fa30114502808114a6115417a859f06ca1f7c376895314b21a063f6905e878714d47e843458b3e0d943ef83c3010201141a28a271dc228d429a86311fa1102e070902287870114040859f06ca1c643ef43458212399a11fcfa51b4107262cf87de81cb07d411f404593520204529804513b608a45fe80e515c211d44e140e5808a26a40408a5313b603945258f2b0fda41fa080c33f05c244a2022c0e51352011449f81011386292c105834b074a020452986f311450406040804501ca0d944d48a53127e292c3798f2d15ed0396040910b13e225cc4e183670b4e020458d8101146a03940544101808a1fcc49f85a713e225cc4e18b1b06ce2b6c2e885dd142e03841e1855f093a3d62022c08114c2072451389a9008a270c61887e9102627c401e89db05d20cfc24a404594c20d1440981c9144e26a41a582f50b4e020420582e113b604241b2893f0202116c19780e91616292c10f80450dda082c12b440b94c20d1440980810392289c4d4834b0b4e294c24a8365127e116c5858a4b142e1bb4349820b0815125652989db17fa2a1222dc10906ca29c457d849516150d165308081191603fa0e4ca611302053e2b085a70102294c23a87e9068a292c4f888130d2629040e480a92172053c51a43458b4e2ca2080c01902023bf207fc7e9221502061a2845b1386455c1b380ff0b4a01340408c530d023c32040c45b1386455c1b380ff0b4a01346f88a4b068a204c5308a050102289c50b900b08462f942a485dd017228d40a481450fde07640eb83c30236006448d40ff88b60d145208a9f0fa22eac525881d1156285c4e191570102289c3f380ff146a3a04646c0eb1d5d2eae54f808108b629044558a171386455c5028a27084647245f28a350fce3f1a54fc08108b62904455900b142e270c8ab8a0506ce289c5658a4b009a108c5f285491f8e02e475583bb061d22ae4e1836722ae0204513859f062a2b2c0268a351496053c774445b85ea0d14040845b14961c1454f8a17115628d45d585a522be36fc5304bab944e28d450b8a4b0e0a290440e85d317ca105c40086c2953f0bd4040859f15960d944ed82e115960cd454f8b7f843e2f6254fc7051e661e1a22dc2f520be2a7c22d4afb865a051c0a290d101be077254fc9a90696082c1a282f520be1fcc1d2881d1c5e1a942e686ed11473a243f68d02868b02045138a9f06ca357457d87e1142e292c5028423068a298477f906314810d1654f83650fc22bec0408317068a292c5028d5d142e108c80588a2953f02044ed8bab14962dfc19a83671352270c1708a9e98d71a546324b7f81022eac5258e210fc2285c502842318d629843ee85a516fd31ae0408bab1496388450b87e1140a108c5138c6b0b4a3bfc5204c6b8102276c5d58a4b1652270c1708337225226a2451c7e7114628d2454c20b1151319610586b2977f1c143558bab95661c146dc859f15da36dc6cd87868103020433ac70d098902062c98a0501022ca48a08705009a292c3d28a170cea108c4098b7f94822a5467647a586ce164c78687a50d02314a33ac08122821c145308a1716fe177451a87ef0cea27c25bfca6116d7292c8518b698fda31c452c4b178fde27c257bc7ed14b1020644989db1386164c19b80811596292c4c08a61074a247c3fc8a17191a432a040c8930b2602044e1889313b60b8419b89a90b262acc5258a9f8416251c54eca6113031fa482f4947874a0bea040c7d30102))) (q (ReplayFast.packedGroup 6 0xf44f8800f026227d20eec363122e167c6ae80e108163a74026814505463d64629810500920774409903c93c30d8c1958aab03763c3a49dc363046e24ea4e4cdeb1e721fc4108827103f524ee1958aab117f06ec08a488798221ae23ffc2b9066512c62cb8aa910ed053e01e814f13c612c42cb8aa913e104a60238559017204a23d4c5971d6e2db474284e11a0d12c60a789e3007a27c402084b10ffe16143d447ff896227244f8800f13ea053c4f1803d008226c42e887d18fa215623d4c00f13ea00f4384859f0b361ffc4f787a91cd91ffe01e87ff0f521e1a3ffc997136227ac39e86951e7a3192258c9e913e2003c4fa85d713ce00f40208709029e278c2e887ff0b0a224c25886491aae2cbc6d547ff829e278c4f8803d13d201044d885d1132e1ffc2ae85570172167c2cd897b110e27823ffc03d13e21c240a789e30ba201044f4800f13ea175c4f387eb077e1ffc4248787046e22fc21a859f0aa624ec0b0819b23ba02da49dc435087a2124384876d105a0124160829d0faa32ac08c8e69188522fe01e814f13c627c438485d113d2212402089e11362265c2ac87df01720d944bd8887839e2d7a3ffc9f521f22ea23d4c21f19a117ae0fa8218829f14fc0a786551ac2435a0a7c03d13d2053c07389f0829f00f40a7870913e1053e4d889e9007a053c4f2858b10e2312c4fa85dd13ce18f457c905d01d617ac4e48ba3174117ae01e810f022244ec4f8414f8bd6169462f814f12f517ae64487d8829f26c456f893b082e07f4363904a80e72a143df8c1e807b053c05489e713c622fc4a2890513e2003c4fa85dd007a04741f9403d829e02a44f389e3001e27d42ee803d1ac614bc4bd85eb13d22e2c03989b08bd700f4202c817004100f601e89f081d3164c074403d880a053c05489e713c600f4007870f13ea17742f589e9102e2b142e68f9713ca25ec5c689b08bd7053c05489e713c617ac31087fe8bd7053c4f180a913ce003c6ad89f4880b053c4f180a913ce10144f485d30bd627c400791628d3b1cec16045eb880a27a40a789e30152279c31087ff13e110162f585a5080a00f22f5c03d0bd6162c20245eb939225ec4f089ed13ca459c4cb414f807a053c2cb840593e20c7e3878aa6829f1a7401e87a9029e0d8c4f8870f080a2c6a0a7c9f113621ea44f089e9132e003c4fa90f9063e167c2c2897b029e279218fc00f13ea43e44d8803d0e1e265c1a587a913c227a434e87df06ca25ec02381cf029e27948f08e191ccd053e0e7834b117e251448286270cbe17b42f5831f07ee0f640a747a98d3a00f449f859b156210ec389804b0952129427f88310f522c42418c4e516211a764f88997139220c44d8803d0e1e27b411488870b36242c21d8ec30d3a12944f78a7d88922bba443c997139220c44d8833f174627b4114803d13c2046c37c88870b0a3c0453e80eb064120c64f68997139208a44e48ba315c110162cb89e90b0a279431389ed13c211540bd89ef0fd6227c4f3417b8ad62cac577414f869a29ec7cf8bb307ae20c207dce670ab500f60a7803d13d6265c4f689c904521bcc4f288bf128a16b46db822101f603e455a8b0c8157158c2b58b0d01562f820a7c03d13ca27b40a789eb0d2622fc4a2817b0b2e167c2cd89e912f6278431386f108aa34cc2b1856b0a862c3405580f512de265a0bdc997007a27944f889ed029e101440b89e9001e05ec4f385351b9a0d8c408879113c105ee4f889ed029e00f42028817001e27d461b831506c62c6c0bd81339a02327c0994c3793d61bcc4d8904b21f20d2c7268c370605101600789f513d622fc4a2890515fe35743ec89b1209625ec37687151cea278201ec9f1001e27d40a789eb117e251448285851ae6279c6dc803d102e3d3457f8d5d13c239444d8904b1cea25ea01ec9f513d2175c3108dcd007a10126e6c9f513d2175c87d4db993d627b44cb86f313da2724114814f0b0a27ac6db80eb0af611245864db793da27241148ba3067e0c826b9c14f13d627c400789f513da1a4c4cb86f30fd627bc39e87e31d6e105c35847e38e7a35ca0a7c9e30152279c0a7897b0fc627a46d9c5d318a91f8e3f189c9015227b44f389e31b6e278446289e50b1636ca6dbc5a11b6727c4007881713ea2bfc6adc5dd21f5322640b89f08fc727b405489e713d6278c2978693117e251448289f1001e27d42ee87f718ae00ac3a38ea71065053e05489e313ce14bc4f689eb0d26053c2c987e31ab627a42e986591362450464489f10e2a27826adc9ed0d2627c440b8b290cb226c23f1c14f0b2627241b289f11ab6330c40b80e8829f27b405489e313ce279446289e1029e27241b28cc313e1053e4f689eb13c602a44f388c513c2169c29786930cb226c41b387e313ea003c0a747e393d622fc4a289f11bae1c544f488170fc5366e30f8c1498bf35844fa48838362317a43bc58f0096370c614870d08ce010c3398dac80e714fc00789f5026202a403989e68fff14fc29785d30a8a003c4fa813100e6278421189eb0e1e3f0c8a08405984a25ea039c655001e1c540398404897310a443b8518880b27ac4fa852f13d2175c60d4073801e27d429789e90bae15141e988bf128a34f420e8c7118ae1ffc5c98851110614bc2df85bd080a055403984b89ac718844f48f4d0c6227921f9c3f307a5) (q (ReplayFast.packedGroup 6 0xd8c09b845501823f2c59880a9062a2cac0bd896514921bc46998f090156011c5d842278faa2f8409b845508ee03047e5817d1a061fcc40b879f15fe2cac7848ba11ca2165c0238c1101523a646f087e10c5e18cc28882270da51f8660a81368fab04dc23b80c11e1239443f080390faa2cac5238ff11491291e598873d0416259473a47d59e1204dc06087f317420e942b086d70416291c6ae87d505f61f045c34a4781821fcc60880a910b22a1c2ee8e988fc3030423b8e51026e11547e586d28fab340c40b8c42888b3a443e342a98bc6336a09bca4701831fcc0608937026e2f847788f08826f1fcc6818137026245fa09bc0c10fe629b449b40c18fe604dc7848ba101821f820bec7470e862922060c7f317420aa4681873b186e1c245f080c1007a0f3c07788170f660b446fb40c19a061c2415480c1144a1b8422487f30fde335c74c40c1818211145ef811106663c2436e832d010a11bc154813708ee340c3f98b43112630dc2b78b2b17c230c40be8d5b039e1f544f187ef0af23a6430e8a9696870444196833516852f7e22280c1026e340c3f982b906660cac62983350e1245fc6028f0896871fcc3f04445888a03043f9846f17be00cc1f282a9026e11dc6818ba118be30c40be8b431035317e08887f30ade35825efc2a904721b8c222cd030fe61114384917e968730dc01e8d5b17c12ba6321864500651f86602917e8183340c15487f3088a03048bf4445826e1fcc22245b381d604245dd8b2a888b3c245d08c0485530aa46818445186e2f843f98c311ab6278c2d985d719a10aa66818445186e2f84597813713da0e9423b804d055204142d2836503ae051a154cc1108ee1fcc5958c8905521fbc29b8e98826f340c50181370acb1e2457441379406159462f8a251a061c2c09b84611f2a111461b87e11862310c07789e307ca0cb41b28b2b229a073c60886630b36144c64b47e191ba1f8402544458fe633fc8bf41379406111409b804b16561fcc5a18be117be34645c7917e9a33340c46e803d1ab630c25efcd030fe62e843f78e990f9645fc46e8c311753175c5c04b439a061fcc5d08c371ac104de681870b17e204dc0698361123504de6818565026e1fcc5f08ba9065a0d945a1917e97531fcc68c90f901de2ea25b3cb2f00f61b9209bc13721b60cb209bc70b17e22d9c19982390066058c05b8139026e03545ef4b6786460f9433e444594062d9c2224d5782c60e2a68ccd030b461494385873b1aae0f9468c4d57965e3a4c0194d1983ae06fc34485d121f51f8640b83650fc12d9e3f98ba1029e1fcc6b044458892280c3f98ba1088a358462f8a251862340c3f98c3717c2356c4f18c4319aa3342222c04b1a061cec3f9852516ce1bec8bf8b410b42205c4f680331d2a06cc7dc844496cf340c02587f31742358429285a1102e27b45b3456598be1fcc5d08d030e161cec68c844908ca11846ab804b0f9645fc61b8be10aca2d042d08525102e27b46c48b679d2a2d9c343456581d628943f98c311ab6278c3f78e990c3e14d42b24d57820a44ec3ac4d1998be1fcc5d08d030e163464082804b0dce0c9c3f980eb144a340c6ab88dd1ac31f2c8bf4d578fe6340c75787cb1d3245fc4088d569a33340c5978d1898bf340c385846717e235840888c5e9ac31fcc23384f1165615ec2c78af322fd1bee3f98cfe8ddf1bbc37d4a47948e1cf45284d5b85ea19540774c3786c6008a593c6031901235e3e182eb00c11b5e3e286d711ae340c3f983651ab630440548e990bba1fec8008aff198601347288c3714051b5e78487f322fe291c49b86d704520d9c5f087f3126e389457043f38bba0fca46bc5a50b26167c2d380a9164d1b5e7f38a471e121fcc49b822922fe356c60880a91d3217747e58ba112ba235c48e8a491c4a409c3fd86ed07522c2c8db86d71449356e6818bd1148e3f2c2cf8e210392330c40b86ed14063f9c8138b0708b628826abc0a910a6349e3f78d0181de278a67fcba10f9533463f78e989913416c7844c6582c642d43f84c5f965e0f6c0874c5388da11bc088913b021d2036175880c820711b42378102986330c451d45118a2229243a486768a231d1439e8510988715843138fc518631cf451f4a25944a1cf45104c11942a1cf45084a0394061cf44ff4b27964e420a5d0cba1066a40a460889ad06b20cfc1a5917f126e271c0118cc314ae01345048c1f143602a46188817148a1aec6938ff49863286c618879f145633b460a4c1197420cd48148f0918220d6419f834b22fe24dc5f080231986291c0268e5113fe307c0548cff186e30c43cf8a21164e2e1a61bca471f9640a440b8fe70d762c1c5104c119e122e8419a90290e7a0d6419f834b22fe24dc5f08023198601345018c11142a307e070859f1aba3d6440b8eaa98231cf452890290a7e02a474c8c11102e1aec4628a24982330c43cf8a251b3628fa5d0cba11e120d5c5954be1a28a26f25d0c9ad06ae2642595c98b0e7a261a57bc70b0a3a1ec256fcadf036a006256fc0b5036a006a55ac9cd18062742553c58108de15da4f7c4e70881244e2c68a708023204c008414f86ca244a01ec00f13ea053c01e813121f527b62cb8aa893c7278c4d8814f1ac22e044fa49eba2ae046a4f4c5970612085c36089e79e72157a4f2c6c516ea085c10a8af693c7) (ReplayFast.packedGroup 6 0x40424c8b5b1026417c75b841709f11266022858b093236b42bd864509d213847a08b2689d312646d686450c8600cc2c58acd0dda0404022871909d2181c30285cb0ab6105c66c878d0f59172e02b8c2f215113a6022858b1d6e3a7c77186911f72341a24cc58b159a040402285cb09d2048c38c8ee308de1b7427180330aea0ccc1f184991e223ada24cc6050931172e2c58e4e89f31fb43d644e98b161f746458101808a162c0808acd0fba1ea457f86031e72181438c84e11c8a11b436e855b00fe0c2489089c889c3162c6d6857b0c8a3d0489c84410ab504062c58045020236b42bd86430c8a19ac0198e9f1e820d8c58d871904723d8c27c86ea8203204c2c5804509d22c6c5ad84e10b96174488287ed102640a40808fcb08b629822e5ceb723ee3a7a270c58b09d21f7c625846f0b963adc74f8441061201fc270862f98ce2f722e5c58b18962c6c4098b6d008a17442fa866b0c063ce454c844115be156c03f8f4307d2306488244e99026162c5b6804509d23e942ad8deb0aae2a6456f862f02461c64553846d0dba00cc2e5807f07c62722317cdeb0b162db454c8adf1e860fa438c85cb9e72204c23686dd00fe30644e444e98dda204c02284171c8a103c033860309c213a474f805900fe18bc32186450aea11cc88f86dd05be19dc3f684432052172a33bc3e719221fc2317c58b16da2a645a98eb28aa30a6c1c54539863e0112294c5e3106514468b3898a89f30b3440c4483a27211ca223cd2b1351089e5bb8528838f003c529417d8f0e05f40448085046a45948d3840f1b3d05f66ce878680c317740304101958a292a018c9d513b21a54055803d020205f41b48995038e04c44eb80311396166c113403193a61a54480894108b61ac45da87f7139e19c420d85ed006214e45c341c7809627b434a81c70e2a272c223845b8d621fdc20b91ec888f275c7f889ce844f1ac47d387f6838f27b44eb8817159a273c3ba8953187e112446e89ca82fb04044ea803d132a27647458f2d135d04064ea8101132a1bfc37989cb122e275a080c9d501560da44ca86f30262275a055c03d023a02ac4ea810102fa071c1b38a7b1255071e5e889d70de626520beccc3023a0d9c4ca8e8b1255040605589d5023a00f44e5810106ce265449586ff1d15040605589cb13aa00f45e889d70de2046c4ca8e8b135d02ae2cf803d06ca35745e887df1986205c7e586ed009a307c05580c10b3e0d943ef86ed1cc226fc583845b136d030601e8a7a815727fc4cc8e8b136500f63f98d030156280c37d917f007a2cac06081c7126d03063f986fb22fe030401e8b2b0dae05f45f081011e1105f63f986fb22fe00f459580ab1406169c68187151fed00f60558a031a061fcc37d917f0e2a05f4608859b044e205c61881cf088e188474c862f0fe61bec8bf8d0302fa304411388171862073c22386211d3224dc3f78c470079111e0558a030fe61bec8bf859b1a061c543ef83351862197c3fa85d71d32111c71283f6888f166c31742278fe61bec8bf8d030156280c2cd8af482fb04740558a031a061fcc37d917f0e2a030439d817d0b1e089c40b852516821ec402584f90f2d089e3f986fb22fe030429f80a91d32177462a8c3082fb1fcc37d917f018214fc0548e990bba340c512863102fa205c6128c3082fb28943f986fb22fe030429f80a9023a02ac5018d030e2a05f46188331109a2f847cb893682fb1c5429285a1009615420a3c6431cf1048e3228b50815711dc06087f3015645fc37787c681e70d8474d40ab88ee02ac51287f3044e3a640918147088e05f45c180f282fb03042e885d719023adc61891f71cce47bc6d640f38fe6048c49b81371e1208a40a38b2b068205f42418a490e923cac71287810efe19dc07983208907030423b8e5102461cf481344478fe6089c74c8c110bba048c49b8b310a5e051c5958a8712ba03047e5891d14921d1446b41478fe6048c1138e990156289423b80c11a061b5c2c9814717c22ca408d88171822353c618414781821b5c3f98123126e051c357809a828f04dc06086d70de23f2c35a820b1e11048e0558a2508ee03042418147024636847328a708247120c35d8be1074a02ac5128477028e04dc0608fcb02fa340c595834d0da630c440b87e10882111c7338acd0faa03ac08886ed0c863c2401980471a660aac4b2816f0c0e144464081c50172048a4b2c057190217443fd47e180ca148c2738e848fab3d9c20781ca8da7120c35d8be10fe6089c5d48e9889071fcc1138e99015628942c285930b162cac6188c2b18a9051e0558a2508ee1b4c6d08365021229c402681470a1606cc24146d38d762f843f982271d3202ac5128477018247846df8c108d771fcc1138e990156289423b8d0315fe205c0268c310d7618842eb8c25165516ce2c287df16360d948f042278e76340c0558a25018202a42d982268c5f2c6c69345b3958a016602c8dea844f089c0558a25018202a423b87f318623c245d0862f0b66399a317c7f30156289406080a90b0a089c5d08f0918623adc2ad85d101722e045f08b491656073c5ae42278fe6389449b81370156289406080a90b0a3f2c7848ba104523cc4561832081571fcc0558937026e11540608fcb1e623c22055c13708aa1fcc1138c3101563ac474c40ab844e30c431387d517c2)))) (q (q (ReplayFast.packedGroup 6 0x1fac69447bd81c213fa3c0c0b903660502097c12f1ccd1ba673d89e28d7714dc35d83d28d6302e42be46ad839e0d5c0954677959602741b4462f8a46180c7424447880a22e438989e31496111c4e145698112021432944998b420c7a209c95b0b790f6e40e8ab0861b03d40788a748567166c7d6426186ca0722113c81d156507ce2978aae8357007c529406983e6289c0348a610fce28d431885350eae06ac5ff89da83e701a4530830d10e229043f38a3503e6285c2e9862103ff30943ab41f380d229843f38a35061a41fc4388a410c4206ac4ed8a590ef61df43ab804512d2238c4948ad1066a012c1b480790fd228144f18da905d224bc1f08412835701a45308757061a089c8ed8a4103e6270c6ee81aa83e701a453087e7146a0c3411391db1482188452c877b0efa1d5c4b488e312521fa458d89e30b0a166c6128a27140a17642ea85351d5e3c8407580f10a8620ec5398aab10462e4c4d4821f0d46098417781ff03e5089e186806914c21f9c51a8757142e089c7cb88131b662902113ca9d00d301a450b8757044e270c8b483a513e21fbc29b8a34844f01a450b907f061a1dcc11382b318d2087c1ed87ef146a10862978de487b71d5c4ed834117fa4562159c757044e276c1598a2701ee01a452583970fde3abc51a439794b21a5421042b3949601a450b804520fe21dc502842314b21a543f9902916b61ac2113c069044e1fcc8148a5914961a541868b1b142e2f3452085a1140a2d6c5be4227861a01a43f9804520fe1dcc6c08227081e456c361876f1dca32e42be422780d20c343f983631dee402c5138b1b1f2e20742d0907f0ee6360422484710566089c56e42b380d2285c1868fff0fde379451a422781d615a2034c7f3008a41fc186877300d2270c1cb87df0fb220741598a2707b612c45b681011b0227945f1846f13d22ef465f82270aaa18bc03f42b380d2270c186839716362ff44ed907f0fbe0cd43ab877301ee0acc51a85350c620c84374856c85671fbc186839700d2270c58d89db0fbe0cd4159439780d2270c3f98757061a16142cb8a27148220740868f9713b501a63f9804500d216142cb8aa50fde1262034c30d20fe1f7c24c87ef146a0e9417a80450ee60da43568d8118d2112411b806919ae289a186c7bd072e1e043f38a3520fe1c343828a4b0eae0c3440985970202289c3188bff13b619dc57f89c2861b41fc4d4875706ae1c3450280470f7a0e5c3c087e7146a290431081cf061a276c0868a27090f04b4478865e861b29041868a2714b21df449489690eae1e043f38a3520fe26a43868a05008e0d5c75780f501e203ac31088e30f7a1c1452586ed090e080c73f825715fa270a186c75720fe1c345028a411352011c3de83970f021bb44c08585039e0d5c57f83631b0a36f418647bd8f021f9c51a907f0e1a1c142978a170a6a289c0808a410c421d5c4d48969125214ec29e87bd14961bb461285d10bb2175475b805d19790e5e50b83970f0220644e187e913c60ba43df907f0e0a292c3868a0508461bb44ed884d86c620c65db86b4872f296483f8705072e292a40cd07f0e0a1c3450b804520c11f562cf917501aa05023d6c0f51dad1e063c08b1720fe1c14530902917d11e06530907f0e0a292c376878114b240a43ab8a05135228d41ab80471d161df43bd875712d2238c49487f70056300c2f185e1105620944238a73038a03323c6c3670b3e3d6443e47818e1a41fa37dc59700b21f7a377c3631da51b9638288ee8daf1c1436144f9946a161436b8a1707a613e405c8209841215f235dc0b90d751b5e2c58a408da71fcc2c2858b1f8e16142c58c2b00b6010469346bb871a15f2357c34b05aa0f5c6fb46ad949619dc8248a608cef1fa422389e2893325cc4f140698b0a1fcc03486771be642ec2ac40698b0a15e42bd850b00d210ec73387051566222c40e856f0066427424c40698b0a15e42ab8cf50d5a421430b806709d601a2356c5850e0a1c4c8f046778cee156c67a8057217519de2e88435021e2e0404a44ff8622085c474830e800b032c0029056894b10ec389859b0952129427f88308c1f2adc23384a7064e1e8c37245919b3e1b1c36181f50f3231a2287c8b5077222d410b8313116a085c30788f30aaa1b22083cb470b22119c3568707020e15dc2878f9c8c3f0474279c00f0ead02560468347138902364d790f5012a13cc4db861f1372270c0468d268c3f0da404a89af21ea13cc4db8ce512ee16d44e1800f1c9202344e38585137630ac26989b489e725dc4d780f71d5e26e43f782b39c6e278a04ac36912ee26bc33b80a9137213cc1598095136633ac4db82d318b226ea04ac2b3137e25dc4c989af22ce26dc04a89bb0b160c7c4e1409592ee26bc33b89b5015226e487a81cf0ba6270c00789c719ca0252159c677015226e44da8993135e26fc1b48977137a187c4d99167084626dc159858b152a26ea159c0a90fbe1f7438c8817001e0aca30fc3690c3e26dc2c786ae8c3f19dc05484f3137226d44d7804b12ee03dc2b48449138623744dd861f1d5919de1b486770b361abe71487de8cef26bc4c990f5137e08a44bb89b322ce26dc2c291e11cce03ac672832089f328d4678875689d322ac5c0449986d22b2a080c0450b16040424c84e90cd6180c3038a991ece395c6f4855a89d3) (q (ReplayFast.packedGroup 6 0x964586891c84b3096449683538e1e24a212cc6cd0f8a0964149c9150a6a390211ec70708ce2c2424f850317ed08be1758e1c83e333dc50641e99df226ea049c6ed0d862992037ca35001e28da036cb25145501ae363840f1525014e5158ced1b96286a027c04f12710146287855d087a0034189404f83d20a4c4b4822f06a624f4049833506ae0cfc49a8941198625240268c1f129a02a44aa8537067e25041ab8935066a01ac036805100de013c029822f12ce0e345eb88c512a2235c0fa8c3881270d4c49e822f01263fec1c68395078e25140f88bd70afa39f456e81f5047a32b485d82c307161fbc0c4801a87330d8c7654381886a117a1aac42d0aad08be1aa896d045e359c49e435586aa0a4e149897086ab08bc49e8353874a0d2c0494293801e25a2117cc9912da25a4007813112e107c61ea894083d332644b641e78e9e0a4c3c187eb0e72136c7918d40834b18e431a8a1c830340fc58741578eb202da09fc4f50cbd029e05385e30bc220da053c7fb0fee0ea43a388368123012479c8aea800b105c2af4003800613645fd839b0ff6135c002828f004e0244171892d079e3fa456081e702ee20dc4158b931132223c05387c31b4617ca053c28f0d521ca43a5400387360bd43fd80030bda0e640538d2c800701d417a8655014e34b41718091000a009c1cd87fb17f6135c0f487c3051e20dc434865505fa1504459813f0b6e000c486822f0569029e0028bfb051e0e6c3fd84d7004e02441719097079e0d4c56082fd073232741d58541014d04fe0028bfb051e0e6c3fd84d7004e02444748528819704fc0a185a30099029e2db88b2800b0b8c1cd8301004a31cc0488bfb0ff6135c0c080050d4a029c065882b193a215c42383ad06aa1f0c394837b0702069405181f102ad0eb626c839b128631ca1d5cbfb05c61f0c1e787291fd1032e17183cf07b9029e171839b06021fec0c08bfb18e613640488541014e0eac3a2828507ba0e040d285b702ae215442280cb06aa39c452d43ab814e15040c084d7004a20ac42383ac800b0b8c1cd83010ff606040128c7309b200142a080a707560eb6065835506a226aa1d5c39b0ff62fec26b809105c6210c423885110560a141ee838107be16dc0ab400585c60e6c18087fb03022fec26b802518e6136404887c3000a0d5405d892d149a3ae480f400585c62fec01e872107360c0463984d905ea00144938a4c83e314dc065400587361fec0c08bfb09ae009404882e3075639fc415883710ae211c4348005056a17741d6839b0ff62fec1718541017e1f0c0ab81a51fd22b0444881f091d30e6c3fd85e317f6135c04882e311e207a43e1422f97f614fc3a2839b178e1fec2e884d70caa02441718ab915420bf41cc88b3017246dc6c6855910ba1664474800311ea08bc10748e989ae02441cd82e311d223c43e14943869626aa474c6a30e8a23a2497ca110bba28ba495c92d11ce29d2493c3531a5923a66c6872911d123c62db8d7703ce3d42474cd53070107a61478f9103d1222e88e888a9147165c18f489180e2055a437c7090089136653d88910d4a00f43f58b8114f61cec1e78fe904b625cc44886a5007a136456086a505c60bd41b9886f11d2424226cc7090f0639b46a08ca700ce136415e82dc912325cc5c083cf158205dc53d84d70e760b8c1ee809107361fcc4788ab915420bf441b81fd11321d2c390803d1a72224429f854101522abc451489194f60b8c1e783dd1702135c0488ac102ee23c455c883711321d2c7f4872900aa22442f9cb81079e2b040bb8a7b09ae0b8c03a87c30caa16dc2f948f192e60bd419a834b11e2266c12189a30b3e31b2478cded06960bd412189a31342169418f48ef942e394c3ab409192720f3c048839b06960fda474c69311bb16dc3e141e98d5207a2117c35107360b8c55081fd1c7239dc493822f1bf2243448e87cd18161bb4677890891af30e47118d7c905315542a784fe88bf143c22f47b9901e39cc07188f28c47188c6794795905620cc42b8827080638ea3b5cf6321ee0cb2295c2a3032a01221cbc2770a561c348ab82cf10ee292c41487ef0fd60e5a347c76b130e27547568a208a5709dc50b80a9146a29842ee8a6115b6278c5b48a4a89d31fb468043e79f7a278a13bc2770086417c3f78a6109d2270a13bc0450096010c38982cf04ee14ac05487ef07ce18564f1898d13b620bc513452b8e26010c50b8a35084229821f3c7130d1d0e863f689e284ef1c4c02182cf04ee011467d87ed07421c4c10a86c50fd61cec4f1873518d2087c3dc8c9315690e863898043059e011413b87eb0bca119c41442df99c2282a167cf971a7e2c6a13bc7ed008a010c34087130d8a1b0c10b8215059e10e4054804b13c609dc53083a10e72329c27e82de8743143428182df95b6129c2d08c2a859f02a41d087ed059e09dc39c82cb059a0b7a13bc94304ee0b7e73e910a859f1e546cc427d97ca105c32e8c791b95010e3f4804281cb1c4c56440438086278c3898d1101dd010e3f3871308ea1da46dd83bb00862f5c362880101c9010e3898043085e1b0c389847510023e5c072c7d90b1e20a2021c7e90e261da43f2821504fa36ec1dd847501ae15f416f8d1107ce20a402587130b1e010c295846301ca185416780331173381c686487d8e1e208e3b68b749033) (ReplayFast.packedGroup 6 0x20ea553c7ed14650916357827b048a20ea34ec70f0fb2195434e8a7a954b2acc2c98bbe953b1f140374a9780de28e236ad00f0da92a4e8e886c483cf1c0c0f34a81985e157246acddf18122adc385878911a929d63b1880e94e70994131802c83633b8c0d881af065929b652b8a3d1312391c4d24a6591462982113c585044d291e0758bb88fff47c4733427380660f8c5cf87ff01b20654139838a8fff172c72b87ff08e528961b182171db5280e02a887a93ff15e45558add0af606fc6bd49f98b2e205c57f49f1821e3bf24f4c07f195a3c3a4ecd1e71ccd27266408eb701722d3473349a38e1e01124c0c59f06ce1ef24b8ccc312df01343c6434586ce072421b849d068925b632791e482e3019c0b8496980fe15624b3c81d1f2e033a4b2c089010a45924aec93d130d256e1b48ad092ab0c2c2ae495184ce2402290c60d0ec610dc290494d987624a24a4c46d1aa1149e8a58cc715ca149a4a2c98d144e28d462d89da928726245188c5b13ad241e48389fc928327e437c8a22920f1be451e47c992f2272c5dd89948eb71f6440b83fe8e6f0c9c05b46dd80c646bc14e882c89ff03841b0858709fd1b6607191170091172659e8b2f1b5600ca186c26504ce0c32152c2a5003a086a2b9c59d0abd0e262fa83891caa12fa1c4c5f521310e1e0348a5e870b00f43fb42c59a260ae213dc7450e8622420b6c5c50b8223c42ec883282b311bc236815900fe038c4838215058a1b1c36480850dba1d6c537838721a50566237846d04f60e14547870502b2043c826857306de13fa0acc46d04f60e1405b838902b215740c685c902d9056613d846f08da10f40ac86d8870b381c684427b88de08547ba82c50626014419a8085037606fc1f48385207a15e436c8587114a157413d8a6f046e0dba13dc8a500c609ec39b86c50dda1f244a0898e920f01fc2a982c5037606fc2bc42c5806601ec1628a6e8db3012410b831320e6014414c82a716ea241c36c8ca70fe1250621e846f08da047403180e30ab215cc0ac82151eea41cc1b7832314de0b1413d87371a72297a0acc0b70316056418986bf151d24f60868a3a92730434516493597fe1d5a41fc827107d24c65188b8713f524be42189f8925b26dc29a89b8925722fc44849299496003c527492781ee3c9475789b8924b20ec4484073867e01ca374c92f0dd108be4db89b91e5226ca053ca23146234944c44035806a08ba027c04f014d2486027892a923b013c64e4795806a013c3ca43f3806a013c1f9430d806a013c186402d809e00d40164207809e00d410348c9806a013c4644061806a013c0304411806a013c2084017809e00d400b4919806a013c7524915806a013c67e4077806a013c03b4911809e46da486c0351689242601a8ea68353013c0d441a3809e068a482c03517e5240e02780351891240601a804f1aa523f601a8eb891f300d40278ede91eb013c6eb48f1806a35da02ec035009e0172474c035009e39d2005c0350015209e01a8826917f00d454048b3806a013c539483f806a013c41f483b809e00d441d482b809e20aa41bc04f106d015602780549067013c4194825809e2092448c04f172521d601a8874911f013c4b74857806a013c5bd4843821a25f2414c00f13b51f8637c8b068e9713644c946f5935a277c5428a568dd326f45c08a4e8d5329a43e542f3806a0bca340d17d1ada268a32dcf190be7293c2dbca1b2332310435a44dd8e721374653456b8e16348a281c5a3232913d619788bf0655136e79c89031e750eb61d68556890b3ce42ca895687bf3ce474f43ad8fc211021cdcaab1cfa418c45f435393b61d5c6928a3486a3276c00789de8527346c4f94259837e304a09bc7ef13e9039610b88290d9100ee3218aa6806f03640ac819a806b23e401a892d006e1f2a01ccb2f1ef900de01a8359125900d601a8911006e0394490892913da0e6a01bc3df006b03944908035007600dc48e80391b86242447c86ff026e24342118484826f039449080390b0a2c044944039852624c449488f9006e2474072892100721bfc33a8908807300dc48e80e5124204c447e8039122a3a2c3f58136807313d45d48918806f0964281803901ca248444988f511f200d401b86ac84b3096401c836311fa0394490889311ea1c1401b8ab3159a162c4868c0d123100e64808259066a00e401b90b084b30394490825901ca24843828ad106a624543f78905161623d448680c505c623e43f383510dd224c21a9c0e512422b2c2c589190e0a2c2c47a8ad1121a03944908beb04b323f404e892881cb15ac26d825912220eb41a9856b01ca242437c88f88ad7096448883ad06a62b8c34d8693124a247434089290e1e2b1416087d88a53190c7d543ad925a23e437b85290f910d4e1a98529075915062c18b2c8a5324b41ac88f8875b38541a9c353123a00e401d83ad16190d4e1a98259122200e401d89290e1e2b1407789e315de1fb4492435386a6140e48c84f5902e24a21a9c35311f209644888035006e450435688f489b724741d6c6f311f10eae02785d719961fec2de85bf0522132c0ba8c9c8527003c494425985260e6c12c892d0ac20eb448483ab07bf3bb448643ad8dea1f1a1d5c259125a196c5ea891c84b30964366839b1252360c054439b9232189c01b803b0ad5096601c803b0dda))) (q (ReplayFast.packedGroup 6 0x2fdc89d81030faa4582249c9ad14c21c3c52b849322822c2c4e3833506ca1a744ef4493932226b4530870f158a2eac16983570926016c2c28b1b138e1fbc4f1908f1739124e530870f158a291409b8a09135a124c2d98e6701d60e7a249ca610e1e2b145228249239a3092169cac50eb616140548492853716145b6836317c627c421a8f72847b084c8c1829b03f508d65668ad10cd6190c32281a50066425411a8a6f06d104de53081370e26309c56282d3127e0d8c4c889c7167e286c11e84170932473482244998e26131402d423d967e04dc2c78713158a0b4c49f8bab184e3da4522823d1b6a02a428991cd04921982169c1370e26163c4ef91350eb611d44e382e1135a04dc3898c27066a146c4618a56826f1ab424c849d0d5a02742d082d30d4a3f5c52289df138e0b8450d8a2b11d603bc09b88748d5b09dc2d0c2b309390b4e24e82b305a60d8c4e3893f132228ac50d8277080a2e340778137826e4732169c49d127e26445158713122e1f6c1698a1b103a291404e8533938e2e348e684bb8fde12ec4f1449d8e2612742d084d30fb11276299893f148a2eac24e859b01522cda24ec533127e264451587131636271c79980a9143612745c6453394ae277c299847510c226b44e383350d3b08a45ed46518eda3182299c0cf0b420c7c530449d8ba221248e644658b4e318a213c2c316090e7e02386ac851b1d7c1cf41e9893a157a063c1e91a5102fe05f80c7125507a63f789e303d219c421387f3103a1194077813111f63f520f4c1e90fd641920f4c4650fde278c1ca861d0a6608b40548fd504c21a6c3ba8003178e07a47e283631216145c1468efd195a1be43f08f0f12a6383c3bc88cb143e027c31688c88a671fbc4f184270fe6207461b807503d1109e213881920c9109e69485330ce211947e984270ca207a43ec81311faa02a4309859b0df20a32328c2f51a4d14ce2138f971a4e34a228ecf9722d911964d086271339109e68a861d1a5208b43848fd2877f27f48c88a3c800b02e4002400b8f7e0b9417386b50016109a0b2c4650a3a129a037c16513c6267c0958a2f0f8a01bc51c83bf1372082c171834b128d0efe0f88a2d146a05944f1899f01ce28c41df8a0d13f223ec4e843bf946a07c451680e71462205c3cf840513f60efc0b2812b145e213c1b18f6c877f1f14037899f0a66274419f816513c60ba47a481f1145a0efc51a80e7150a28c2299ca9d02ca07c4516812b077e0d8c29983c10546246c6078a35102e2bfc2c5839a8a6707c45168a35091b0d8c40b80e713f21e7c60041f18caa05944f180ef146a053c506865503e2260c1b3897083e31f140378a3902ca278c723899e82cb1f140378a39025628bc0b289b9074a1fb45e38a3282cb1f140378a39146a04c45188aa7133e04ac51787750dde3cac4e8414f8f8a01bc51c853f0caa47340a789d1025628bc4cf8b81137228d42468a311e561dd43fd8a33072a0e820a7c6550a7e053c54e8a3903e2260c8e6816515b626e44f183630a66008c27cc4f917dd14ce1b1899f025628bc51886f31e5a2a9a0f8c365161628d438a80e8829f1f1450e814f13f601bc0958a2f08463bfc51c414f943a04ac51788cf029e28c454e88f51471053e32a853f10b21f140a7853306c607c403791cc8a67053c38686550a7e1f143ed806f10b2473440e885303e1069675b87ff19010596062834d074a151c3e082fc8257069454e8a39133e04ac51a870f102e28b40b2809d1372164420b8ef113a209844498a0d1dfe28720b2ca350e1e04ac4cf8a310ca214cc8a08b0b13720d940b24651946a1c3c095899f130209840b289b88a67069454e8a39025628d440b8a1d1a52473442c8b81126211d44dc412b834a1a7409544d3902e2cfc13b412b953a28e40d2881d0e1e1944095809d1372164426984350a66046638782b3013a34e447f81e70fe2046454982371a3a17246ba8efa8233027469c88ff04320a8c14e811907ca355a08cc70f02321724655412b8ca2260c54e812b147226e42998a31034a28b454e812b133e03bc4f187ed14661a6c3ba881d0e1e318436189fb008e1be45838a1d1cce0c8607586ac82cb27440b2822915c104ae51881a5153a20743878a2d039e267c1ab812b13a2059449c8a1d0b0a267c114835711f60c844f180eb0fda15ec53e8a328257267c3e283631636145c77e8c7b01d6011c0954651834a2a7440e870f130628b40e7899f06ae28e450691cd1d7a26e4429891f0ee208543288363184e3bf450e8d2901d636ba3b8c99f13060d5c51681a5153a20740e78a0d239a28e475e89b910a628c448f81fd13f6011c37c865106c61dc2328ca9d1472267c1ab81cf0ca1247e3878a9d14720e64328469d902e28d2269c98313a23c9448f8a1c834b1f140378a9714621a744c181a5146a267c2698a1d1272459c20289fa89a728d438781a50d3a28e43ec898306820f54566858b0da628342698a2c952f1a744c181a5154a287454e8a39152e249a552c7c500de2acc2c58a2d0e0a2b345068a391d7a26e454bc13114691a7634e8aa514611a764cf81a507aa08a457089b91aaa2bb20d2c7c5152e274451a870f0d563e5c4c189b90d3a28b420288a3158a27ec5068859143a3c848b489e3143a216450689b9133e233c53d8c57154e1abc13d8245034a) (q (ReplayFast.packedGroup 6 0x81204cc005143601740378a090176295c4628a2b009a002c07889f506ca164c0848d7d16263bf4197814507c603a40c78c6f14c2123404c40bb817628240028041149e26b437f8a5d2112196a078c05d06e61fc202eca09000a0104527805d135a422437f87eb0b6d02ee029800a80bb002c00280a900a730dc530400b800a014c05480bb00a61fbc4f1805d00161694077405380ba002c2d285931fae00145158041149e28244d686ff1436014c60a844914ae29844298709211235042f9405d935a01744ef8041000a282452786ff01e2082c2f98a610e1239b410f833917b503c64e3805d000a02ea02ec005143601040058c411fb60014054806f0082286c620836716521f7c38c8817152a2912005c9df0082001450d8c411412293c4c883410016295c054806f0a5e03c417689ad008e2e444608de100ba176c2a240f18082001450d80a900de14bc5278e1114ad002e002800b138e02ee4298a608017277c4c88005143601045278b6513590016005800514c2040c2cd87150eb5002e0208a090176040c2c28005001606941ff860309c2112452b8a4f13be1a4c79889ac817700144ef8041149e002c52b86931456431c4d640058082293c0058a5714c20014522881713f200848448a09135a02ec5158b91082e37ac037806d08b902ee5308005148a205c4d68041149e002c01089f92112165c0818a5723c2105c5c84005800a28ac05d800b14ae010452785850caa29844d686f30206012c5d58715190e2c6c0f880f10fda0604666866281e3161453087151636321c0f887ef049102ee0028a2b135a040c4c88a09008e02ec30e8321153102ee0818991000a28ac32a89ad06ae2eac0058cc9139100160058a570082293c002859b14121bc43498d330206264447589ad039e1bc43138357008e133c1cf812d176203c407a8409111e017412b40058206264432a89ad06ae002c52b8041149e1bcc5d586270ac2197c33185d10a2602ec5048e17008e04b40028d6e8177040c02589ad0016295c5308041149e1c5474a8b1b082e3f62005c1030096010452789ad00161bfc5048a610e12166c3ad8d4b132227b45228bab122e0cd43078363138e42247eb80bb017233242ac40bb8dfe04b412984cf145623ac17f8303041a389c3e083a307ae328c482400b94c227b4384810313220104527804b026e277c61b8bab138e422469589f5001616145668ad10402183c50486b5082e156c05c8b5e801723ac0208a4f0206264453089ed148a012c09b89df175630dc4e3822521123f5c51581690b3614fc0058663099e258c17d82ff0a260e8c05d8e951122105c47e86b4801711dc3df86b50d661354433800a82d304dc4ef8a61186e271c0208a4f1a5627d40b4820180821fb48cc41698206264453089ed148a04dc4ef8bab008230dc5279089138e3f5c50486b5082e2d7c05c8cc90ab904de18b8a6113da1c24081875b0b0a033a03cc079181230a4386866c8207040c6ae816903e21fbc09b41f18402205c8094137826e040c6ae836504c2167c0f88da114e204246be82c58a160cbc0df807a83e301bc52b8041145614d46ec8a090e32205c3c88a4482d304dc52b810306ca167c020831501c2102c037891b042207d461c8aab145601b407585350ada385c408834513cd04de0818d4d04c1040e09b810302d2376408d4169935a277c0f88a56826f3534081c9df135a167c0208a4f039244d419a8367138e42241708103145604dc52b867514121bfc43f8d2b23321fb44fa413785c22a12081c1c906ce167c4ef80410fb20cd4530881701de27d44d689c705c205a428d8d6917b2295c7379198808301045328a6100820b1459a80e7026e040c38287871aca105c85b42c58082299409b810314ae28ac5048a1b015223140374041820628ac09b8a091fae010452b82c50fda40fc4d686f91c950b1609b81030082295c70b82c5019e26445158a451b1e423c62280eb19d20d8c28b8efc8083124c1628bab020626445228fd70fde423c32f8ce900822982249c2c51756040c5228fd70cbe01bc1628103019e28ac6c785d10926259c1b185170082323477e449380de124c1628103019e26445158137148a363c4e38ddd13ea12742508787046e35945308553086a3abc08c80eb0eda057c05b44a180de040c5158535026e3f5c641449d80de040c51582c50a6a124c06781371412363c3ec881d093a3c9c52b449d9be61e1c08c8559046e03643b6449382060b1406789911b1e29145158137143616ac58d8532858b040c5158d8f058a277c3558261103a286c24988530b2203bc20b89f50fde47345f24493820628ac09b8a091fae419a162c493058a26b2249cd8f148a040c515813714122bb44c0881d0e2e02743c88a56858b0cfc6c78103026e271c17081f114ae2dfc3c341f1938e0b8419f83d5062e1b3437a410394c2124c04e81031322271c3878ac5148a12ec530870f158a040c4c88493013a271c52281f1058a286c24cd1cd1a1d0b16530849302061c3c59e85850eb62fdc2e4846d02220fa408c8cb306661db406c82c482072984249809d138e04dc026870f158a29142c9889316162c044ef83350b220b8420b810303e22f648fa821f01d63b7459787991a722a540fe8a1b05fe1e0454c410391261b942c9870f167a02740268ac50942) (ReplayFast.packedGroup 6 0x39c2c5853f015201bc2ee81df017506b6033879a828b00a429f808d01ce02a4037881715fe300c046802901ce14fc054806f0bba14bc3f9803d0fda278c29b8b791d8a362a05ec0850112023401480e7102e1e7c0ef80bd0b162bfc0a2861d1b5a120c2bc41458a7e02a403785dd0a5e0e142df87ed028a278a05ec085011200a404688170f3e14fc0d680bd06c6447c08a84c6817b00a4046853f01ce02a40378c030052023407388170a7e02a43cf806f0bba14bc0ef853f163e151c2a2868f0c361a9c2118749017a030c3e189cb05d624620d6c53f011a00a407380a900de177440b81df1f2e02ee05d81ac83e32b6c4f141ad9ca244c46bc90268207190c82e408d83e206b4046806f0bba040c1c241f1835a01bc2ee852f011a077c4de8a87136506b6046817d8fde278c3f58173807a2fa2081cc070741007e0148173035a205c0be8029035a007c29f8b350152040a00fc7f30a7e0d2401489af02e607c459a89bf132643d400f83a083e300a440b817302fb3b9c2c581f10fd601ba0b9c08d005205f40b989bd135e270c59a89bf1cc23cac4c941738fe614fc1a4802902fa023401e81df0fe614fc59a80a91f963944374806f1d1605cc54d417d8a7e00a40be81f100de02a43f789e3012a0da44b988ad1ea505f6014858b02fa06b63f9853f069105f640b8ee6811b02340378dbf1afe0234037802902fa2b140d6417d811a01bc2ee8103068626da046c1df0a7e00a405487ef0fd61c144f190f9011a17340be874b09b222dc4d989c1136e25dc1e78adb17d214b479085ef0e8a3bbc48a417d805214fc05487050fde2a32046c02903be14fc05487ef13c61c140be8ac5008a25cc046417d8e0a05f20f8c5b51b7e26dc4bb8927135d077e014840503be278c4b9853f0fe60e5c4e141df8fe614fc01481df080a0e5c3f7806f0bba289c4e18045171a26320efc0291e9a1fcc29f802903021fbc03781ad8bba06ae5c089c283033d341cb4175987a25d20b9c2e1132905a65018428829f2404179411f86ae26a202ec70f183500a629f805d0052053c3f789e3015205a402e8029029e1fbc2f390a28053047c02e85e70a5e00a43828c1a805301742f387f70c4214bc2de84cb0ff60a442df8175023e1a940b981810052100c02a887b0852323c6a28a53075611fc4a9418180ba14bc7f141738a5e047c02e85e70a8a1c3c2f38b3a8147028c0b98154823f047c02e416990a603ba08fc5e715b6047c4f141458ff60dcc1ba90191c222de209bcb81135d04b625a8034823f179c078c7ed070901b63f6803c80bb290402e853f00da03c433a80a881e30174036871501e2309c1b189bb020736fc03740f193a6040c17489e301e226ec29f8853147a047c3f68d0a823f274c08182e913c61fcc29f805d0e2a01b407889bb10a602a43088c2b1606337476c8049189a450461386c30d8a10bc10a830902be22e40ef41038a7e017438a806d01e226ec4298c271e9e274c1ea8335063503c602e871500da274c1ea8c27066a0b8457088c31e9d02ee56d83a080db01b429f80a900ba02ec4c2853f185601bc50f83310ff63abc4dd838d01ee274c3588fea81771c542328cc313a60d9c4d08ef1137501b605d853f10a601b44dd40bb8a7e1fbc42989e309b226ea02ec05d137601b43f7809989b2278a036c53f06610176036805d013a290202ec06d0a7e02a40378a410e1e14bc6158a3d13fa234c02e898501320d8c5d6841f07a615143fb8c570ff62b6c34f80bd05221e5204cca410e1e28f402e853f130a02a40378c2b0d4a27f446989d306822684045c0471bc214bc20f83d30a8a1fdc3fd8adb017a0a443ca891d05d62aba02ec53f22820172036c53f00da02a40378c2b0a5e14fc156406d8a7e214c520405d818e468a005c05d0082278c00580051026003c4e18a050fca1f9c52c806f00da285c04588710b161f7457f833513b626a428a89290e0a06aa045c00f0eae1f9c037852f14b2289c3188bff13b60d8c7cb86ed1d1a292c2118695106101b640987e7001e187c30285970f522bfc1a98a2680bb01044f18005001e0b8c1c78757069a017430285971c36156202ec38f05c623ba020c7e90009004625a84ad04c624aa005c0050016427c40987e9088d002e008800f0fd2441c4f140058016298402e84b7000a010402e800b0c3a29e47eb400580ba002c00286750e2d0106005806d1322169c5228a61000a017442989c70e2a286c0208a2b00ea27d43f791cd04f90106036899114c2001402e8853138e002c0208ec71126466432c89de80db2914530800500ba214c4e38a1b09761264037405d80162984202800500da28ac0548a45049247340058a610e2a0172036c08b05ea00140548a1b00de14bc52b901300da2abc4b5406d8116001405491cd143601bc297806c8117002c2c78a610e2a271c58d914105a501b60058a610e2a00140d682e108ca277a02ec00b000a286c13e865f0b4e047c4c840538bbe151c0b985be8017002c0298365009a298402e8593021235f45388da1065e43446bd405d813201740028a1b141228ac0368c151b96295c224808a80a7001402082050016014c02e806f1412001450d8a570016010452786f106c631042978693106102660028a1b00ba01bc297800b008231045048a4f233226b437f8099109a))))) (q (q (q (ReplayFast.packedGroup 6 0x43046568efd2176330c787431b800a0c2602e8a16860711246cb8f67144d0bfe37687d90b362d6a17dc9e313e50bce25a84ad12550b4e14482b2859b0cbc04b8efc856720944444139821236842bf846d195235f41998cb302721cdc0b182b8855f133c448408b814a022a156c361001a384c6ea427d846e246c56980d284af243442d425388de19f2124c8c90d9d079e3a787831dba079c16187ed055e34e2118c5250b12064a112d0cf061d082e06a807f06e108261aa8968840b1ecc33987b484030e9457082e1046107d629287110f61072656c896882b72ba47d5406f80de28dc3e58359133d045e105838a819f1414260402f8e0e3ccc2ce859b1f6a34dc21d86c7162208143b681c9005e08540fb81f5022e0db47ae82010fde033c89d864b02b60e2c0c881c0840303bc100402f839208143838f330b36167421d8d9f16221db4071855d005e422a0e4c707162208143a7876d0eba10ec8ce81c90412367c0718d470aba1fc40c6820b1f1e0c8c1f2820d965e3b72105d09504f108263838f330b3a166c21d86c7042a0dc2102c7071e6616742cd843b233a2c4410288f3116a1574071820906e20722104c7071e66166c588820511e610ec8ce88b50aba038c533859d0d8e07f404a87e918ea2272102c7071e661674025820b0b3610ec3638b11040a08541048d490e6a038c2ae802f031a0c3c05b86e3064e0dba105cfb508761c1c58884a3232e13f427242098e0e10ec3638215233a2c44775876f0aba137c8cb807e840b1c1c799859d087646743638b110bd6367c1028eeb0ede2a02102c70716221cd4371420193e626c45c7897a819f32c43838ea9059a1b9c230846708762c4439d8fb51e661cd42ce87930eba08040678a7b0129080628b807f1d7d072638381e10876467438386c7162208dc2f58f330b3a012c75f80e300fe10ac024419f86522f4a095c7830f6902ae0de8bc480630d440cf81c913b600c43f582010256275c0cf89db102e00840558979039208142e881a5139e26544ea85ad129e22ec4e884790bc2178c41e8f21124908160cf89db039200c43f68fb08403067c0e489db00622654055897913a6391c1d0419f815604ac0e48b3f139625e40cf89cf13ae11544ca86f9008e276c45189d30ce233ec0e7865f163a35bc2e88e5e833f22540e480ab15a20da40e4812b01562cfc0cd8e6701d606941fe8ad1066a08047aa819e840302ac0e48b3f1e721f244e9419b95a216148f0855b06121b1a09bc7f30016003c252412b93b604ac055800f0e12277c02e813112b62732095c12b0156274c3388137010a276c007870913be04c402e89cd01de278c3f789d10bae080433b82b30f0e197c6b2823b03ea1fec0e1854f0aa620b41c6815b033508064ed800f13be04c402e89cd040200c209bc9db001e2cbc4ef805d139a04dc0188131040327b42744137801e277c02e89cd13da1c2404e82b312be360476e88850dba17ac69c873b013a003c4d78a7b13bd04ae005805d139a27b44ed40ab825602ac4d7412b82560724705811a815704ac44a899505ea04ac37680ab13aa20a44ef8e8b126e276c40b84e8825707242cf81370fbd02ae0e4859f0fb238341a881c90b3e1f6444a81c90b3e1f64594820108ee1c64055812b09d108060e4859f10de1f62095c1c90b3e2ca44d787d910de04aa0e4c9cd00ba0d4209bc59f0fb204dc0e4881713b504de09b89da83bf347c2ac41c986ce1fbc24a4137801e277c02e89cd0b3e27440e487d906ce205c4e985d7026d05f621e845e82d31d7455f8703042e387a003c1f314310006003800102d105162c484670e162fc4625810f0af504ae00b800a81771c4421d85950a4a012c25440a1895a176c2de4099839a197a046c4d31561005e00b87ed0131005e060808d0142228c4b989e305ea1fbc3f680bb02560e942cb8045131a29641218017017b07141ec83f6802f005c42487a4802f1a6c4d488e3190237ec05c8a05100e0bf44a98d33089e005a05dc5d11701028604688a314a5023602e80a914262e0404680a10e1e22aa050c05d141a285c562840514163ca44fb408d80ba285c50880a9141a2e042f085e314260e9446382f5133644ac2028b590696253c4fb882b108e23a463b406b863e285a02ec05d03be00a403580a10b16011405d806f0fde2be44f18b5b0fd6292c01e80eb00ba02340ef853f1b8a07f478f833506c6442205dc5dd00ba01ac5b540a180d601740ef853f1496281421180a111563eda050c06b02f9022e050831c80d7017404681df005214fc05d808b1be21c1476085e5089226344ed806b20162e9c513406b80ba00a40468df103be1c1429f8ec10bca01ac10b87f3017a01bc45591fe817b162c38287eb15f218f438f408b80ba011404540bb80ba0114046836301761fcc29f805d005205143828acb0cde19ec05e870506c61fbc3f58aa32302173a0a2c53f015202f603786bb011902ee046853f00521e7c05d8705015201bc045836315fe11f42c58cad1dfa3c3c85d82088117077c02e853f015201bc67d85dd0d4a26a44c68a0511c6276c0458a52817700a4046879f00ba1f647cb858b084201bc3f7861480bb023429f802901ce02a4037852f0bba017405e8029011a205c3cf80e70a7e05142c580bb091a0d8c6378aab0736131a05dc029011a) (q (ReplayFast.packedGroup 6 0x23459f8019023602540898087037a11cc7b340958b0a477a00cc08d167e1614060806d0032478473389d90225006604680b3042644841378019018201b4120838b054e0252059c0b301822cfc2c28049087a058c8f089a30d8502ce04687ef00de1fa400280c100da2cfc00c858500c633d473389d90226348406f83df12da195c1c581f7047a1cec04ac9a30d89023600c858501821fb4036808d2176381c2a0855b0ab2025403186010332181c4b6808904f20fb41c54095811a42ec08c80490f5e023485d87ef0b0a4134060806d0fd200141588017012902362c280c1153215ec2858b3f08e500662c280c1003202cc05a854101f5006604687ef15be00640dc8a98818301b4060812d03421cec08b8227005e1c1436b86c5087a10d447f82350b0a090c1c5815f23061e3c667855882bf045c09681a10e76089c06087050d8a23fc036802f0dae10d411a824307161fa456687ef02be08ea121cd1d07d22a3a11dc58515be02cc54c82b10cd6156211aca930f0e08be4b2823a844f06843f68226822f06843f68117044f00f4020411783421cec09680c1005e1c1436b86c5087a10d429582a304320edc5498117190106860d087ef00de08bc3f48227000908be096806f001e001411e81a180da03044f68597025a06846458aca83431fb406089ed025a068437689a914b2270c6358a4a834301b406089ed0b2e04b464587de825b03043f687e9000a0684117812d027508be39d803d0e0a27920acc0f70ead04b609687e9018206844f6806d006208bc2da80050fee174411a815914ee1d5a11ac243018206844f6859700da27ac3f68df30e0a25a488e8235092d090e3f48005197201b40d080c113da04042b48ae70fda3dbc2cb824303722d842ac4243818206842cb806d0716109c2ab86e30dd64494556412d8fd2001406081a113da01b401887ed0b2e21cc4f584b1070a178c2f087f900d20e9c52c88e3144e1d5c52588330ea204b4548422f834203044f6806d13d6187431881590962289a0acc0c1034227b451380c1034227b42cb806d13d62a647b3810116da23943828be302b227941d78550844f332c52041a18fd200140988a41027616d406087e9000a01b409889eb0fda08bc11381a0845f01b44a241ab92ea316c4ce40d981b222e209dc7ef00dd0306060805d00810306060810b000903063f987ef0182473450b88530651030603680310fda1fbc037813b142e214c18f80c1136906260988a168277002c02e858b0b4a282c09d8eae82c713ac33241198b0a2582036c7ef00d9045e0cc83c480db01b402040e9947e28f450f869b2199039e05e8005001e3f3205ec005001e2532046c189031a3202036c0bd011a01b407387ed01d2040c0d0806e82073f2c01e8a3b147a2684379845a81d300f43f9806f19961e9c1df823d06c6204205ec7ed0fe6023403680e7017a0f6c52980cf94b21fcc03788071482175c40e8d5d12a61124067858501d2040c2bd40cf900e254c3258302817b0234036806f01ce1c3c1308117019e1e9c51f89fd147a02f42c28f29143d02f651e869b130a27f44698b1b048626ec4d083a50d5e241c05e8f571c1e092208bc70f1ad5033e03785d701ce1c3c130806d019e16140cd8b1b1cce040e0758b81132625dc1cf89b2819f039c387826100da033c1b185171dfa27a418783b110f9033e036806f0bae2e0411789be80db02343f9806f01ce01b401787050fda040c61b80cf0f0e08dc6b2843502321cec3b0876d01b2057c0b18737016e175c0cf8117071a1ff20b1c245147d033e07387050fda257c06781ab0b92252477d8119046e1d8441c8163022d09164dd83a50e0a09844c2802f13fa268446980c7143e14d43fd8f210bc60912081c7f3103a2b34652406d80de02340368103047b332c3fc83a5137506ae38480e715a20f941f1832304a6004a0d0c5d70709040e04687f301ce0d8c61b881d05fe1fb47f68a58811b039c167808d13da292c07387f313da165c01787051596098458d87ed02061e1c11c82370646359421a81a10ab217440d541a1973e068406c81350d89068666f8e87071504d647f81350715040e07385970e0a2c6c01782610246040c6258c23034209cc15c83df066608f4087408d81ce165c00b8309063e270c0738597063e0234403836313021fb41908f39198a08547ba8edb087a3adc8598e828643019c512430981ce005c16789bd13f2292a167c6a50fda039c03782cf1f96005c01e830913f210144df8b591366116c4db892d1e4d0c2607387ed059e165c61d8308859f1a9401e859713da0b3c184c6a5007a0e142e885570ff2105c1c688870f390b3e3f986a50dda2d6c1678a7b138503a627c800481cf1fb43f480050fde039c074858b061207e602e881715522bfc00b89b481d3001402e91cd0ea6017450b80e90b1e1c5458d832881d3017450780e903f1039e3f787e90642001402e8a0b066226d40738a1686631fbc3f4800510b2017416f83210662282c50a8a170fde01bc3f4800500ba205c010906313ee25fc75787ef00de00142f1805d1336231c07a8245848a29ea198c05d1416285c0738329970226d2073c817004227dc50a80e71f2e284c45083278dda30fa190c00500ba0b7c42c8a15239a285c5c089b506c604c463887fb14220e3438785170afa) (ReplayFast.packedGroup 6 0x1bc79489b680f3004c82f809b0026278c1e780c100f2165c05a80a700622c6c382827f1b2e335c03740a78eae004c4f182e91511026e06080790136029c03780e5144d029e2da80c100f2039c0538a2681cf03044c085b5002601e400587f319f6289c04a87f081cb165c6f5843d0bea37cc1288013008a18f43f58388814f01142cb800b0fe6004c5b68be300ce341c05387f0818301e4080859700161fcc0098045144e030482f836316361c6449d891b00fe06c44f0823901ca01bc84986fa81cb004c4f1859700163abc56d80eb0ba22b740e48f0480f301e405ac11f0ead01e600580b500f2245c00989e31352292c529894f0b5a1a4c4718757072a0f3c2cb87df0dda026c5e3904917d2428c1fb87eb146a135c2e881c5009e082448a886903c61dfc13586cf06fe115c48040798026278c04d836300622e8c7618367016a002c3ab88e31352292c1ca80c100f2294c1fb82d7223607145f490a30efe135c48a40c18026185205ac597001621cc01780171385025604a858b0026278c080804501362db45f180671a0e029c6a4919300621c1473382e9148d029e2c58b6d17c6085c091836316362b2c35e88df0536039413881fb0d1208cc574409b80260f9a04ac01313c6002c2c589ed158a3d344518817002e1bb402080310fd6373c57f806f12ee26fc86c89bd21f2264c45b89b3129e0f3c56d8d330bc201ce78d89148083205c5678f4d13da002c18b80410ba2010a036c01313c60c5c036811b01dd01b618b81a50ba2003c0028043802607c2020c5850ab23adc09781a4803307dc14b401380821fbc037801310b21fb4060801918fe1a940368031205a437c3188d6900ba039c18c85668083010c007800500e61fb400c86a5007a0104036806b1a1501ce021800f000a010400c86a5002603043f6806d0062165c00b8817080a2d5c89890df08aa254c4e089a716521442021c7ed00d2010400c806d223600c2020c0c114a6004c0608a2300321a943f6806d0062003c00280410b2e005c40b87dd137e00844d28335165244c44c480f71d5e01bc2fa812880831fb40608a510032003c002873d0026288c0368031147a332c3fc810d00de0e944c48315137d0066020806d00620f5400c80a7008601cc1708b81066e0e947788ae11572026c77982010ba20cec11581a9041e1f4412b8e0080e71fb401e873b00da00c41ea8013018226fc4db89c318c2264c87a8e3d1509010e00c80a70fda00f459f806d0062006405387ed007a2604060801319f6010c034880700e62e6c0638094808701b43f68019007a00c405389810026228c07487ef00da030400c80a70fda00f445185c71302004c03780431286288a021c0c1114601b43f685c71302004c01880b5113e44cc02140e9925e27f205ac6f90356171a053c7ed007a01740368031002603043f788c71426216416f81a9136a43043f7801300da11d465b401980da00c402e80c100261fb400c80b5014e1fbc50688c7142a284c50590090fee1fe46b48cc10e5a178c1d382ed05e5029e3f6806d003203048138a7b016a006407488a3138601ce3f7859700da00c41ea801301821fb44c08873014e01cc72e40e994f602d400c804300da00c41ea80c1137e01cc4c94043818201b400987ed0062260459f8b9b01d204344218043187e262205ac05d01821fb43e2838711423f9c451806b0f4d010e52489811315006602e806d0062030400987ed0fee1fe40c183a700321fbc4508a0d118e285450590090e5a178425a8d69006a20ca00cc7f9074e1fdc0c1838d0ba229ec37687f300da00c400980431d3a00642cb859b018e02d43ed830f103a00a44ae8a20816b004c060806d00620cd404a80b39282267204ac3d515f629dc3e08975150a262200cc6ed00321f62021c5d10182004c3f683731cc226fc4e089bd136e22dc34d8f3510921cb44d984c908aa22448158aee8033030474e8019109237cc40389691e2e00a6071887c8033004c03680311442292c4c388171279004e06087ed00da004c00c800f000a00f401490270dda1fdc56287ef19f100a601487ed002600640078005007a030402186ed158a040c035cccb0275010e3f680190182003c0098005005200f47e5845a80531fb40098019001e001402e80c100da453a00cc0410026292c3f680c100263f2c0218c3b007a116a009c0130032002c2c5805d00d5006600c801301821fb40368043001e00140148a151426266c4fb87d7011b1be45e740438fd20c6a00ccceb066a006400987ef00de03043f6806d00620da43f48181000a473402e88c7142a284c4cd8a0f19961d4c28d87450ff61f0417582ed0752007e17985bc8033007c00c861f0009007e009808d0fde01b423a8043000a473400f8328811b164c29c4043801e010a00cc05d00da004c0608a130fae266c4fb80c100ba284c37c87ed179e2852009c019003a10d400989811346367a009c585003237cc2e884350ab633d403680570fd200143f7808d16c23d0c68b864f00263ce413683af042e0e2c62682be811b006421a80c10b0a33d42ad8057167e066c3f787e91be600743f6808507d2023454c856f03720252046c085010e1fbc59f8cf510fa1fa42ad87ed00da23940d781bd011a025630b817102c609e4364830b0715023679c84e30fa63dca00cc0c100da))) (q (ReplayFast.packedGroup 6 0x8403c8a6d200a00a4059817b08aa25f4723899880530054036804300b200140188041001601e40108013200a01744f18a6d0eea029c02d86d51e5a087c7f98aab1cfa2784014839900be3ffc2be91c31e9640f425f85ce80bb1bb43878f2d1fe500c602c800500ba008c005801313c6285c40e8069012e16145678aff066a00c45d182e90201025e034800b00b2207400a8013000a01740368043142e00841b180cf1f2e04cc1164069802a294a02cc05900da010c00a800f0b5d016601187e700de18840218015001e01641e18a2680870054034809706c6242c0548043001e09da04bc069012e003c59f80e4812f012c0348097026e09da04bc00b07b609da034c0150046004c4f180691312025c018834114a6003c7198004812f01a41b180150016025c002805d1022284a04bc015038d01a600a806d1f96008c00989e301ce01bc04d853f00ba174c2978005001e01a40748363059a02f426381e3012e39f427a81bb184e0fac15586210f860bc46578af11cb216f40a8840709ee20fa074c0e700de026c00a801300ba0014007910a81cf01b400989e30fce05cc002409b8b6a039c074859b16361bb438a806d00d20d8c2da80151f96002c00986d10d9e087c2248aab1cfa3ffc0dd864f1ece045404d40e98216010a073c01501ce044c4d440e780262e8c67d801313c6364401840e5800a039402e902080db005403680a90fca010e0058005239a010a036c06d002a039c0748113801e004c5d1800b000a278c01882e919f6008c5368101950a05d2073c0e700160d8c3f2881081d31f943f580e90009039e3f28101022601b400a858515fe01040734113802a002c40e80410201040e3f5806e820301b43f580a7800a008c03780150026278c00580c714da175c5b98535113e0f44723897c8043004c5d18cfb004101e60098015066a0d8c0208ba3004101b6005801313c601b44c087eb008a003c053800480db01b43f587e50016004c4f1800500f2029a036c01313c6002c1b380150c3e00140368cc3023602d605480a7a39a2b6a036c015001620747b5401580da005400780a70e0a45043f380b5004601bc3108a170ba630944c640fb82da17542e040b58e0a004c3f28585159a20042fe40a780da00540078023008a1d5c43b81cf140a029c05a89a9008e1f9c0378621090d03063f3806e814f0054007806d008a21dc50b80230fce0614037406d802a003c0368a26813b1cbc539872c802b01b400a80c1144d005604e8705014e004c002800b01d2428c2e880150fd630ca00ac705002a3ada074c013004601bc2eb90a2813b029c04e40e799f6002c0098a9e81cb001402e800b0026278c850825c813b0014005801313c620743ec86d315b501b6036809d000a01740c4409d80da003c04e806f0046189c50b85d303fd02760368853008a1f9c0368853013a15840058397103a421a04ec01313c60cd41b1803102b238da036c0c1013a01b43f5801313c61f9c8148be900090276036801301ca002c04e87050fce207428e406d80da01bc009802313c61f94092800480db004c03680e583ba27aa036c56100da03941b18c371276245c48d80b90eae008c0e780b513522d7450240e581820d4a036c06f0a6a008c313809d00da24d4018406d813a1c140368c8d15b901b60098fff19ae11247d9402380162904011800b1342004c4f1806d147a03bc1b188fb006101b600989e30016003c002806d0183003c053c131000901b600189ba804701b408e800b0026278c01180a7143e2904007800501de01740638131141e29b44088b8713f9029e00580a71482002c00780410b1e2c52053c00b1482003c384800515a20174507409b923627a477e402380162904005800f000a01745078023147a268440889fd120e010450f853508aa01bc4a98dee8047002c00989e30136008c077409b80162902036c4f300da001203cc2610b3e002c009878d01c2102c026857d1e9607a2036c00b130a0174507859f0026278c00189bb06ce1e343ef804d0e2a1d5a02cc3630082201c00989e3135202d43ab8a05039e011c6b8838d1b7a2f5a020c00f000a0164020870f0026278c568800b00da03ba02cc05d0016004c02c89e28083003c002805d0016004c4f1804100b3283c0548cd315b501060078005009a002c020819700b228f44d289890026391c4f14059801e010402c801313c60f3c026800b032e1614728801313c6001403c87210fd627fc03781112072049400989e30d26116c3a3839d157601bc00589a1049e16b41ca804f0ba2178c4348eb71122105c4b686b509de0a0c41d809582a20dfa03cc01313c6002c081803d1f96116c81b405980160162036c36300b301b401840418016005e0098d008017002c02e80170026278c02084d91369010600b800b00ba285c00b800b00ba266c020805912fe0d5c2c5801313c60f3c09881f9214e284a02cc045102e1e7a020c00b00ba005c0c4801700160174020803100b20d8c50580a9059a32340374059801601746e890628083005c005805d0026278c0208dd10f3d010618b8ec8802f004c2cb807913da205c3ee8335002e27e41b3803117460104010c01313c600c41748a831c6e364c86240178016004c4f18be9001601e44f68017137e205c01089b31146165c3ee83350fb21cec01e8059012a) (q (ReplayFast.packedGroup 6 0x20cc2a1882682ff034413680b302fe07362e980c082ff00b413680b304f2017c39d81cd02fe0a04145828f04aa00a43e0873b0a8a105c5f387c10a8a105c2a3873b1e3a0cd417b807923362a2c1d981a502c509563e083c7025235f40848a7f066a0394199821f0bd615143658254839b1f0426a854482ff0474068827f04ee1f04067874d04fa226444d889710be0734431886d0a8e151456b813f02fe18b4315841907ee0fe4459803505aa0d7a13bc7c101a2033c13b427f81a2033c1e3812914fe01e43e082779fc209f2136c279005a0344063873b00521d143a185e717021fcc05a80d10bce017c063807904fe01a413b80e5017a0bac114826c84ff1c0c5818b3d2296041c6ca427984f209fc03c802d016605b404d87c10ace1fa407580d10136049c059816d0a7e017c17d8163079e0d841568ad700be033c014827d19ba0a2c1488101009a2c8c1fc427f81660b8c07d412789a2135c093427d80aa381213cc16d0136034406380cf0e8a1d0c04c882b108e3af42f38099023a01e413c80bd05da03245fa42798bce09de1b087c10f7e2eb42a387fb05f201e20e3c6ed0e06071a136c7c10a8e151457787fb0802104212ec43d12aa236200fc0c701661d143e080d1019e0b8c17282e705f604ec2eb8621003e0aa405942018f8218842df402d8d4a04cc01680fa838f184c03441398272071c3c58daa805b031c39f87410d4a04cc016825d04d9071e10081c7006509c61b08a7f038a30e40848c9f04f909be54384f1015109b634a826b9536030212ec25d018d09862f488a684bb1a543e080d1019e042c06085d30491095e3e1853b06fa25441bd425382c61f0a016c6a5026600b4060425180f202f40ba833c849f01a40028ac682a33094068402d8d4a04cc04b802d01f71fa417d409580f20d2c072402d879e034406387410e7e033c01686210ef61df4392872304ae176441288b302a217143e08382805b00b4352813310060f3c1b980d10c42031c3a0873f0d2a033c04a873304ba099413385d901f620dc1bc837710d6094412980a9206a01b46b881cf06ae41ba04ac3cf01a2188406387410d2a033c39582611c5602542dc838305e20bbc179409581a218841e7826106e616fc12787c2805b031c352802902661d0439f869501a2033c39d87e90216030417d83cf012a203c2e8825704ba1cac1308baf0b7e38ac05e8151049e00b41bd838f00f203cc07283cb00d909863e085bb0705097639985bd04ce14ec00542578ef61df439185c102a2053449240958fd20bec060810b01a20e344058251001a0f3c3a0873f019e097444882570e4a025447c42578e82033c39f83cf04ba20dc435869504ae02a481a852100da12ac6b881cf0e660d5c1fc826505b10976715814d231d095e3a0869504a61f0417882ef05e61ccc1bc85c484a71cfc3a08833104a1a541bd837d0e5609941338151120223c4459841b08961032128c2fb079e1d0439f8695019e01e4171825111ba0d72128c3cf05c60dec1ae885704ce14ec480424f85f60bbc00b4249849212d42de42498f8639641778900848b1ec42c4805c848726a43808a048483141c10541898d361ddc55e40bb817606243284059901a2abc17682f300b108f653480bd067e0392106c07b041908ee0848a71058a36820f0c70b03c1071661c82c914fd01663e08058813317b404c41ab838a06aa0cfc325033d074e1b081d2846b16d4329422d8b6a185a115c5b50fe1089e2da864e844b16d430c401b8b6a006a10ec5b50981082e2da84bc80df42d4037416782ce01ba0b0c16100dd05760ae806e840f17fc03742018c9201ba0ffc64100dd07e631f806e83ef18f403741f18bf601ba0f4c5f900dd07762fb806e839317d403741c78c8e01ba0dec01d08da15c20ddc01d1525014e2978052835f0fc418641ab8c661eb20d4c0650c5d069e20791c68123165404840bf899a12e2050c52f0141009601280be834b0d8446b41a18a06127a013c027040d066e812809a83332ba423441658e1605920cbc78915ed06262ce8b3281ff1c1c07f4185881e122a0c1c5cf00dd008e8268022800b00147044181800a082a0bdc0050449001e002800682eb00145334171800a1bf20b6c0051f91058e002829282bf00144904093800a024a0acc0051731054e00290fe829f001456a4137800a3b42099c00522fd04c60029002825f001484d412d800a4462094c005224d047e0028c9a8237001462e4119800a087208bc00522290456002836a8227001438e410b800a2d52080c0050b5103a6002836e81cf00141b840e5800a26aa068c0051485033e00288e6818f001452d40bd800a277205ac005103502ce0028a628153001450340a7800a16c204dc0051451025e0028a1880f300144e2406d800a263a034c00514a9017e0028a4c80bb001438d405b95b61fb417d40598b7a170c0d38dc6808b14d46fa85be808301fc02040438aba40d4220404192d227bc2ad40319d223f92014c00514bd008e06880b6804302b425a84ad029d005e00288e713e6296c0a9814d05e500560028bff1451004e6ff8738801f143c3dc400b920203ea002c00b002e002c00989e3002a00841b38029001e330c0028023016900a6022802080470084005896e80430164002800b002a010c0188041018e01b4011801313c6) (ReplayFast.packedGroup 6 0x85c05e82fb00ea025c004816901660e5408f80f70152337402480d71c6e03ac05b87fb0bba058207bc2fb001205a408f80b3072a08f410a80bd01ee034c71b80eb016e052c65a411f8e76002a07bc4770e760024381823d05f601d405e806d023e06f404d80f71c6d047e0b480e9154601b45f38ff9047a02f417d83c902c62dc418e80f7013608ac0fb818280eb02f4004873b02fe00a408f807512be1c0c69c80c51606085411e807f07be05ec7bb809b1db201b407b82fb02c6208203ac11f005205fc03a80a9017a0024034813f02c603940bc8217042a3ce4876806d22ce026c2c08df312d105e608a83af0762236209fc069017a04fc072411f818e1cec00480bd02fe00a40c480b300f2047c0ba80bd05c21d1435280cf0e760f545358c17128e07f40f28d3900d20fdc5428179041e2174488418997961fa406081271c860f040ca8abf105a039403486ed0c2505fe004873b026600a409cc0c1179602f406681278b02166408cc09b1a4a01b2066c605102a156405c80cd01c2041e0d4800c819b0e34128407580121cec2ca8075026600a406d88150c0a2f2c3f485250aae1a442ac819505f610dc21681b3012214ac0ed8299053e035407281fb0f761edc36d812e80eb002405d802880473bd421a85871dea3c34273822d114a063410a8022805b2d3c8738da6804f00fc199400b8e0622f43614009805a033400480790e76017c00582171a7200a2005c029005a002c04b80cd004e1cec02f87030d86105c08380750e062cf436180b522960b040c28bf6820f017c39d87030d86105c01388f7018101d65f2809a804f03442f385d3018202ca004c029019a00b40638009001601d417d8097023203440bf80e5024e025c0688db10f861a8c393802709ae17a40e6402780be1c0c17a80e5012e03445c585bd00da04e40838175037a02a40d18fe10a8a379c2a3865d0902009c012847f0c99049e04b80d1013614b40938fe10312073606785e712c609f20d1c05f0e76130c298418981a2033c04d816d10e9033606682fb018e01a4005809700122abc08cc52f0275033606380090016025c03481f301820dcc005809701a202cc2f38152818b10d4361400b805a017c06380d1018a02cc066806d001601a400280c10fd20bec08c850f00ea01e208cc1191c6a02a208cc69b019e227c04d858703be3c3437680790d9e2f3c0c48449089e068c5a780bc8017033403680c5016600b402f8009018e1fa4017873b001622d43068029157e1c0c14e8803198d002e17d815700f20e3c1e7802f01520344067810b018204640e6809b19ae11341bd8da90e560a14133800a839b161c0e88b4f1b4e04246f980d508de32cc12c82268233030408582fb02ae01e41c783cf005e02f40ba8bd9043e0dec08c8f1d04b6099c0e6858703a237cc2ab81df203603520e6c0a901a2033c04d85431b5224020abc02f01c205f41c0845f0a1e01440e882ad042a1afc1178d86819b0314059802d01a21fa417d8099079e073c1fb8393170a033c066829104f9033604c8d70818b00b402f853f0012034406380cf0e7600a43a28743019a1fd42eb85ed1066211442e8157039e073404c80c4839b03440e7834d07ee0f3c0b3c13b05f5055e29f80c700be01b40e6807904aa01a434d87c300060bec8208c1706020bf405e81fd06963c1c10781e301aa059c0ab425598c21fcc05a895f0e0634e4663829d0a4d0336014802d00be002439d80cd00da007c0e6cc6101521fcc05a80c700aa039403480050df21a6c583809b09fe02f409fc129047a2a12066c0c7005200b402f853f01a2033c39d81cf003e0bd404c87fb0752031606680c501c9033663080a8818b1d143a18833108a011c066409986ae039202ac02f0399007e08f87fa801300b4063809900da0394004801f04aa03440e780cf00aa0f3c1eb82fb0fd2031405987451206197a02ac2f50a7e0d5c06881cf019e098417d87e9018a02cc3a287fb075220cc02a8845111a0334023813e84c303440e780cf170a098212ac09900da039401680d1019e135c12a82fb079e09861ab81cf176638c41fb839304f9095606887e904f202ca0e6cd3912be1c0c12a417f8c4204ea00fc07901de0bec3f4801e818b1d0c046c7e90165002604c806d01ca0d5c06881cf005a025c0048079018a2ecc04684d709aa1532046c0d11d7a09da004c029005a017c04b80d10f821cec00487030d86105c0468fe3016502363e080d1039a1512004c099012e01b4072835701a2073c3e0802d019e00241fb8291170a0fec16a808d04c209f2046c5e712063092004c069005a0bd404c809701ca034403680c7019e0f3c17d87e901660f541e787c10e86179c7f185470186029413d8911106a21e400481ed011a10a204cc099005a017c0bf809701a20a0c13684ff00f20b8c17d813b0fd22ea4059428382fe025c016805f0e763184014426d813205fc04b802d00be09b43f482fb05c601e413fc17d055909b6068809902fe025c016805f0e7602cc05a802904da01e41718b8105f609e62eb813a84db03cc2058361071a1ef43fd82c10ba21afc08d409982fe025c016805f018e1cec05e816305c20bac176807901c21fa405980290e8a1d0c63080a9016a09b477a809884db10f483986bf04ab085c293409981a2033c04d816d0132)))) (q (q (ReplayFast.packedGroup 6 0x4a6004873b00fa025c0608059003e205440780610fd2022c04d853505f604dc3818abf017604a209bc13700f104f6004873b00fa025c0608059003e205440780610fd2022c04d853505f6233407083c100f22afc09bc2e3011f05643e1408b8b0223542ab812300662cbc0bf85c9047233647cc83ad1c8a0714650407d803e1cec0048815101e01f41da82a307720bec55f807900be020e69580e480fb14fc39d801f00122054407838d00fa149429183b7001a0bec03c82e301ca0d2c60e805f0e062afc5f385eb19c501f639d801f0012205402c80830f6e1eec59786db1a861a340df807c81071cec0048815003e203c030805922960b743d08085050e08e4040881f1f463362040c68d0d0e3e2c09e808280c3022428f878900af3fbc3db401f80121cec2e880570a3e007c40a860503d2025c29780610116065c09b40618012016402b801f00d2031c03081e90ba222c43028097011e18c404d8815010202a429782810fe6033c0ad80e50a521be40368357008e378413e84d109aa12220adc0a9150e025a047c69b0502033c07d808d8a5e02841244061818e01a434d8009003e07a4302809711620a0402b85d10c3a190c046805f0e7e14bc06781a2803f002402b851f0e7604cc045806900c2199c0fc8643003e043a045c0890f121c0c3da86dd05b9018609980570112021c02c8009018e1cec0348005011e19ec00f806103923ce40878dc1033211248c186ed12a5018600480c700b2015c0998069000a023c33d801f01521a6c05987450112033c04b808b0a5e1f0c462809b02f601840ad806c82f707b45ca8aee811717440bd401f8266002402b851f0ba2016439d80bb02a604ec2e881530e220224045801f05ba1ed428684a7093e012c21c815586c2248a00fc01f0165023e34d851f010e174439d815502a6067404d808f01521c4409d808b229506762e880870a3e05540a980810152067409d4081810e02040848230833b033c0598745012e17441f981618a5e1a6c3e180610a8a07b45e7847b15dd05560e480bb021e369c2c08192821f02a4058cf290135015e2e8805900121cec02b866b0cce19a405881c90c0a180c79c8133043a02ec054810f01fa026c0aa823481fb1c0c07e8d3882ab031c03480051efe0c9c3d8410f8166031c574864505b605fc3db87bb00d2001416382cb0dda1a6c3678b81089201e46a8857b14de043a058c00900ae19a4333866b0c3a174402c80c7019e1cec04b815503ee2ba4322852f050e0674458860905020b6c3db87bb165e0b1c16580690d360ccc1958109016206cc02f40b18e2206f407380b102c1067639d82870166054c78582c705290556063800900ae18740aa8097013614b42e880cf033a22c4046828100be05640d9c73f03450676063809700b2035c05941558ba207a40bd408b80ce018c112405780ae022c0d9808d0166026c04b85d100b2031c06b8adb02cd035e29680cf0c622b6c17d8131170201e43fd838d075209ec4288f0b0b7e16f439387c3015a05540ce8ecf006601b4161836121e20c3a046c0970136002406380cf03d222c430587e905020bec31883cf011a01e417180a101ad023604b809b0a5a085c046882c8367015c04b808b013614b42e88009018e033c099805f02b207a439f87410c62068e3f4824905f5022e02b805900121cec0458133031a001440a81590346048c7bf86790489068e7d58815006608c4034805f01521bc445882db102a1b3c22485770cf201743dd418d812e07a429785d1028a04de09b85448117015c02c80090e76022c0c681a30e0605145f38b6f16e1068e0198111116220543cb81f503461edc33c812283470a7449986c8831b016400480c7010a05fc034869b0c1222c40f485d10fd20bec04b852f012e22042a380790172058600688e08117016402b80970ba20024063873b0166068c0b0818d006605fc15580690d3600140a9813101160b1c15d81c10aee11240d981bb0cfe1eca0e0c67b0cf20a52045c0cf011506f653780e683771a6c1558097019e1cec0d9808b058e4622045c52f1e1618d431b883b011506ce37686ce831b002439d805900ae068c0b080b30ba2021408881b3031a0894273815302620ccc63786c8831b17440c641b380b2044402b8009016617440d9818d83aa06340e0813115b60bea0d9c703034605841468224834717440338063044a05ee09d815280af174402c80090e76072430286071e7204cc05d817b1b4e16046e0812300ae05fe38185c880af11cc5908f070ab6085c02b417b8176026c05480b31e522e040348079042e34e20bccbe7209e46b20b0c1dd03e2012209fcd350a1213b2094c1bb05460862047c7e101c90236381871100d22e1c0544059811e04ec0478059011901d603080a880b301d404b80c7005200f40478373047a0162045cc5704f5016609485dd0e8a14bc05e80cf0e7601643fd806907522f9c13d880d082e21442a5808b05e638ea02cc745017a033c3fd83a904f6214402c411f838e039206bc52f1b621f0c351872912020e0a047c02901ae01e417d808f000602ca047c2fb01ae01e41c780bd01ca047c47d8069011e2afa08fc0e505f60e3c05e88a900bd035e0b18075012e035c099815904d5035e17d873b01ae00a469c80f7825e039206bc02901ca0bec097823d042a) (q (ReplayFast.packedGroup 6 0x1a44588abf03fa085c072807905c60d2c5cb408180e601a445887650c0a20540408abf0e062f9c10980fd030a15c2040c7e902c607a430280970a5e1c8404740739162181404b81e90ba2205434d80730a4a02043f48281019e0bec0b1808d0c3a18c404d8589024636840c940818d3607a430280759536025a039c69b03d2181404b852f0f8622c43b287e901521a6c0f48605012e22c414085d10e42000406782fb02c60234171861d0c6201e404d83b91f56325402f82170d920ff4189405d85f6031c000872f04ca1cb4067809d0966005c1c98e3f02bd0166823876c80af16742ab402197c6037c1ef4001800200a200fc459117d0066318808c8003016400480c70e76007c00c805d006e02cc3a2800100ae018c010809680c73eac05d85811d3e048c6f985771dc611cc28f868880430064002873b0012016400f805d006e000406380b30e8a015c7d5806d0e8601a40108063019e059c1ca83cf01ca0d5c0394063818e016400f801900d2017439d8009006e02cc000874500ae3eac0368005004201d4577806302cd01d622484530aee1624054406392a60e541e780e506ae092c1fa40219f5601b40598745004214bc7d5806d0d36033c3e18063024615dc0bd803308c601d2031c5dd019e16240b080a8804302cc3a280cf0556008431b8635107609ec06183d2804302cc2ee852f062e033c557814f074a16f472c80e50042383c3768c1a80af00dc0598069062e031c067861d15d207dc002802d012e001c29785dd1b7e054c72c85bd07c6008478581ed05760b1c80786ed040900b60fb864315d2191405d85811d3e155c6f98b21005a42a4119822b0886085413940018032031c39d800900b2007c02e8037016601a418b800501ca018c02b8001012d015e17d809b017602a422a80568003039404d80690d3600043f080a8800302cc072806305f6026c35284770a4a1c4400084490342105c2968f130275000606780690166026c296869b025a00041ec83d70a5a02cc067808104f620f441d408198ae02ca000c7430e8a254c5778c5704960934111827b1bee0fd441a87f5014a00042a54063813601a434d80cf072a0f3c3f080a90176025c0968c5705e20bbc13d88bf11b61164577824b049a0fd202bccd7027500de06380690d36205440787e905f603040318037012e14bc02b809b0f860b8c03c88c51e8a02a202bc8150182031c40787e900c600dc04b82fb071a3eac036808100ae1a34291800d121e01e202bc8150d0a3e2c0428f7f00ad02067d581231f161a2a01bc81500d202ec0878581006e3eac6f981ca80c703040348063017602a4058806f8c8600fa031c81501821fa417d880f012e001c1718079001a0eec7a28523035a02a437688c5179e026c10f8ae918720a1c6168e8480bb1cec004801f003204cc031805d00f22054407838d018e017c3a0873f00d21a6c06787e901820bec1e782e304ad017628f8089102a203c00683b9035a0b7402e8501027e1eda031c0190e7600240998815003e203c031879700de149402b406f80320024099873b003e2054037880e80c7006402c800902661cec00f8815101e018c037c81500be039402e81ad076e003417d8d2b00f1018e0428815101e1494143806f0f6e0b2c031406f902a14941438085101e0af4031c081018208d42c483330d2204247c5403f902a203c2c0894b0aae065401b8b21012214942478dfc806f252c0ca8581102a15ec48981071cad009e3f0809a8033009c0998137006e1c0c14e80670e76002402c813d010a0064073801f007e021c3818be7034e103c09184710a4a04a43da403f8e76002402c801f004e04cc3818137027a00dc0318b03042602cc07380850032021c5f38c7d007e039403c834b03fa031c06b8aa105f500fe04380c5007e01bc63280b7030606041158131065901be0ff81b9111604d41154037826e1cec0048059004e04cc381813d010a0064073801f02822f9c037895f009204a40ea8bf1006d01be39d800900b2009c0998703026e04f404380b301ce021400c814117ce31f400f80c702522fc406b822b03fe060c0ae8ebb00dd035e04b808702760f942ee838b01ae06e40da857f013504a60438c7d0dbe056c1f281290715056e11581ff0306057462881b7066500de06280368223021c08886450afe069c34541418e0604f4042808705ba1ecc3da85250d06048c0bc413d965e36ac019851f23aa1ed209bc027226e04ca094c1b50665039e01381330e76039c69c41218e062cbc8d68dab0242396a073c0270266016400f80090e761c0c5f380e7167a05fc0888645024615fc09481a681cf2f9c151870300fa021c63e80e70866103c02486e7031617ac76c822b03fe060a073c2a317ce01f404380610e0604dc2928cdd0a5601240c88d13042a2fc412381a70922039c0558140826f021c8e9843f007e04a681e8ce702620c14196407d8e062cbc8d68dab0242413c2358f7880c31c0c05d895f018a34e4151852b00920f7c8e989651a260b740198b2f0a3e1ed2013c059003e002439d8815101e018403e80970fd20304045813d025200341dc84850a4606a44af813702b60c1c2ae8431209e065c01381ac832f00cc5978cd8804f02147b282dd0f6e1b6c0fd91fd004d056e18881b10d1a372411a413787720c1460784f50435) (ReplayFast.packedGroup 6 0x33c04287c30bbe0bbc1788010801b01843f482fb00a2031c00c800b000e2054060800d05ea0194012808300be1d7455f8be70242203c151811103aa0ef2012c061071e0b8c00580970a5e0f3c028809b0c62020c02f875d17ce105c03a86a30d4215241bd80a104c60092006c06100a201e4072816900be002c04b87e901820bec063801900022054040880f001a06b43858072810305a402f81590016025c0638001102a21940b780e50a5e1f0c24d82ef05e202a400885250e161dcc150406f8b1a0202030cd3100a201845f6875d00dd01860308444810329fc1b0823a80c3001c0288061010205143408fe48103001c0288061028a1fa4138868106b61f32030c051000e030403087cb1d5e335c3e3833506b603ac22486ed0d020cb429285650b462d9c445888280ef2f0c4cd40078fca1aa405e8051018e001c3f4823d05f601dc03488fb01c901de40a875d0032203c1c687e905f62afc0b481fd18e601e2003c6a9018e002c03b80690fd2058c00380c080ef1aa40ac800b012e01443f480770136031c04b805f000215ac04040778a5a094a037c7691c3d01966508a7480c3066c510405180a2018403b806f0052467c032835b055a1d9c21c80931ab101963838d2f06b61da41568065163101de11e806f8f9600a2030c02900bb05c43e340578a5e34ea028c029007f090c3e380288063115c257840c80171fa402e800b006203bc17d403180a2181402b881500c2252c2c08123007e01dc0188ee30eba05fc037868a807f252c3028145010e051c01f80df10c900c6030805100ae1fa40058077006201e402f808305f501de2c086050aae252c3f4881514e214a406f840f08e621940458bca8063002c30280610b02155c02b80510246252c40a83ad1dc6103c348851f032e00c2030c0570fca0144302800b00ee1d745e580611a6200da043c8150c0a1654046407780161fa43f2805d00f2026c17d815905c635a4060405d801634c202bc00b0fd2044c00591a080a31814005805d0b32014404488150fd2036c292869103b2075c4328bcb00ae0ef46428299054610b446685010f6e03545c481fa80a301742cc811d001605d430280510fca20543f480c118ea2e8c04380cf017a02a403c80c705f601dc04d81d101be21940668bca80ef0e3c32a863123ea03e45ec835d06f60fdc15b814d00ee099c13181c305e61dec2288da509f5021e028805d0c0a023c005859902ea021c005860503a205d404c89bd1d6a26ca047c05100ba002c2cc81750c0a021c00587e918ea03043f285990c0a023c2ac80998fd2002c63a81750172037c4328bcb071a0bf2047cde31ad226da028c02900ba16643028051001605d4043cc2103bd0146005817500a10176302805d0b2a021c40a808d8a4a3a14348818f0ab1021e1a3802880bb0224046808700ba0302046c8150c0a002c4a58581035202343ae880f032a14ac74285cb157e147c476408d8b0218142ab8815075a103c45740898052021e00581750f95017608c80bc80ab349404d405196b61f3a023ca3b002f2f0c4d0400b8016021c3e5400f81c20232005c7e50016003c2e88605040e22d41dc80f301a201b40e786210cbe0342007c01711a200a403680170002031c04388150fd2030417d83cf001e0e3400683b90776202429181a9090a09742c080a902b2026c7578cd708a211340d783f50e5e0b44627400f902a2f2c007876510ca1d8c07184db054a0c4a00bc00b002e102c070836101e609fc0e882a30136002c0608eaf01d6023a00bc029008e3b340ac847701a201b40e780cf010e1fa417d80c102160f3c00b809b0a6a38ac2678ca30cc635c416983fa802f0bec1e780c70002033c46a8583000a1564104895707ee1cb405c81e305020e4c25a82f3002e0174178853d01da02ba023c0d100da021c023838d076635c417d4047808e017c05480d100da073c043805101722d740724051815200042ae831301ca105c0fe86ff0d71011e05480d100da073c00580870fd20bec0728047174a156405383cf018203943ae80a901a201b40e78001018e033c028855d1e2e1afc21a8b7501b2027c0b7817f00d2001434d83f70df23c0c3968289179e088c179400b8fca00a405e800b0182049c5b688650271002e005815900aa081c044809b1ad21fa40b1408980aa22d41dc800b02b2000402f80891dea105c35b81fd16c502260688055040e18842e88c2500d9015606880c700160564000805f017a033c0438055013605b4086806d0fd2030481a816305f614d4314856301522f64715809d08922ce4127405581a2031c05e83d50016056400080cf010e3ebc03681cf0fd20304085816305f60f841fb83910726027447c82ae80171f940638029017a021c3ae81890fd2058c5ec80e5045201a408f815700aa002c5ba80e9100a08fa043c08706b6022430680e1011a021c0be80918d021f1a046c4370ae50226043823d001a03cc1ad4087847a023419a808701d6022420580f30546023e607832e811b09fc0444087810e026c04680e10111023619a8311061e0a8c45a81d10113026403640879d5e0302008c7210002033c39680110e5d021604682631e6902060728073893602a200cc721010a056404087e905f601cc03488b10502181404b81e90ba206340678019013502163f482fb00e6))) (q (q (ReplayFast.packedGroup 6 0x1b4018809b00ba2fa456d87470bc606ac4129011116500c60058039003e01a4072808305f601141ca8031012e14dc02e4031801601b402f872105f616040818051007a00e41ab894f079e0e5434985d10bc617842ab8833082e2e440428203122a23c40188078803f002c072808305f6017c045806f010e025c00582fb00a2002c01c803d00d21bcc3498425013616b44a785f1104a007c31d86391165022e00580f6803f00e4005803d013601a43498be915b61d243a385f1025a22446e582f105de007a02ec00b00ba0bea041c03900160bec068812500bb040c022c00b007f00e40008be8807b002c0674039801600f201bc73b0089002e005835b0f9500860408082801b160404e8036801700e4006800a803b0084011400d801a00fc00e80391806285a006c73b0d521f1c3768039001a05c405286c30872090a01fc039007e00e402e403f811600fa001c6d9000502960aa800281473ebc00140238046000a020c04100050286079800280ff01fc001409f8816000a04ecb6d000502667968002812341cc001408f822a000a044ced900050206071800280f703840014073860e000a02cc3130005015e1d7800280a7085c00140438422000a01cc053001a00e43e3808100ae010c3544057800600e400680530f8e1bb404680568087000c381836102aa3b2c3af80430279015e022875f1792248a010c0030b1a038477a8021087a1eba029c00d00721aa40018cdd02a9013600181c921d9003e001840b01e60a8c1d8800e8073024401c86a8808f000c07081d10ba203c201cc003001a1114385803900870f948c3401d827600363e5801d001900de2c08be2803b1f2c534800300861f2c19a835b003a00dc381808d0a2e011c02680530ed608340cf81d703a6032c3b6804901a610cc5f3405380061c0c28b87891ffe46b4039832c808f000c38185170a4a168c01c80ff03ae04140698142806f1f2c021801d06b600dc0488003066a1c2c29285a30aca00e4123876b03ae04140df81430d12034c2e884611a82015c3fb401d8006010c3e5833500f60d6c00e8703011a3b2c023804d008a1db402c86c101ba052475f8100808f1c0c01b835b1ebe023c044401d800601ec3e58335008600dc7af835b01120384079840b1236011c029801d046e0784220811a80f7000c02187cb066a0d6c6be81c51ffe327c0848ad300f5010e3e58a690f96010c01b80030f9602741ad8335088a1f1c37680810dee145c5818cdd132e012406e81d901961d6404c873b17d102761ac89a480df01bc00140438f96010c01bc359006d010e3e5809d1ebe010c044c35913420fbc4cd40438f960d6c04480030f960d6c079840b00a6011c070833512360074021409d80061f2c1ad81a5038a29fc00e8fff193e30d204cc711197501160228bc10a4d01e62f185e1112201e4016409580061e0c2c0803b16da048c3aa819708da010413a84dd002501ee0018a7f187208dc03d80d31fbd02365818002801f000c79c800f009100962ca808d0126012c0b28061004901d62ca85250e1601d411b913b1a8602ac344888b196500962ca85250e160724012807503fe44ea049c0030a4a1c2c2ca8c971cda00e411b807500fe344c79c8755228604aa046c003005e1c2c046408f800600bc046c0e106c2091c48d408b9696000a044c00306c2102c07980e1042a014c77e855d086a1d62043c00301c2102c07982a31eed02161e68f1a8107208c0014081a316280438089a480f30bc445f407789ae247203ac0030b2a0822016c5e10bc62244480802c80e711ac3ac402d90820ad2001c0031a620252001c0030f9601e43f6802d007901962c08557087a37cc74f80630c86001c590820b0e9e1e1439c82752151000e3e5803d00f2000c17d402d800229ea003c0070059008e003802280c3001c1154057800e2e82029c0071e9501460038152808f001c81e4045800e02d201ec007016500de00389ac806b2f3c0f5872e80532244179884104d100960e48689030e060c081850518fa155a00bc72f0e5a07ac25a803517b10046081803c8017001c53040098fda0002003c7e5002e001c00580c10032002404b80d10c4200940348005002203ea012c0970a5e03442e9875d12b22f9a00bc0c10012002c00b80250f8e1f2c3528359134e174c3108046804b001c01287ca802f1f2c1ac899a8013001c00b80d10016025c06080c700be056400480290ba614bc31080c7019e01a40028aaf192a080402980ad1a7a15140b58f350c46197420e82b303de097c0af40298016001c068809700be00a42e9852f0c42033c366803700f22e2c036826f0136372c0228e7f1a9e104a01bc00701a2002c04b85d30a5e188402f82f500a61f0c69e8d4f0a8e16f40a880368053174c2978621019e02f45d789090a8e215472c86230145005e0608029000e002c00b8a3b142229242e987c7008f14bc2a285bd0cba100c259847f017d005e08b800b0052030403b8af30a5e1a5400b85d30f962fe41a780530f86151c02b85bd006f197405284b30a320324425888c802f001c00b4029818218840038046804b0d644d0401980521f2c006c3591351001e3f28061018e014400c80010016025c00388150fd20bec0068069000a0304008861d0c62026c31280a9192a017c3ae8036802314bc063869b0002) (ReplayFast.packedGroup 5 0x1c0078013013600440548003000a039437f87ed018e0024000801f004e14d431880810046005c0a58187003606e42e280250aa6103c34487ab0d161e8c3704027801600e400181310f1211ac37583230131005e0058001018e017c37f838b04b6009c00b8024804f002c0ac80010e62031a012c631095610542248cd4804700e40398098803f01fc005805f003b157400bc4171a09004e0058011000600240038005007616040918131013a2cbc01981db047233646d58f99066615d402087ab2246010c79c4011801600e4004800500be000c2ca80930096059406387e300e9003e09d80068013002c01c80d1000e002403540078016001403682fb000e003c05e8163002220bc04d401180720f3c1ca80030b0223545f4817315b60dec39d87830ba2096c009400f801600e401e82fb079e0e540728007000a01b402f8003004a02a4007809b0022040c7578cd701ea2b6c228802b0bc22452008c1730071003e0058003000e009417d8095007d001e005803905f6001403680d11c8e0392002c00b007200f402f80e5000a01340038373001e02f411e801101360884015804f10d20074063800102b20e146b485e30bc20bb441988910052005c03888f8803b1fb400340118072011c003400f8016166403d800f0142027c054808903fa1bfc30187ed0abe000420b86b8800f002c01c803d000a013402f82fb072a001c0b18011013635a456d8be90d2a1a5c34c87490059004601c8ffd0145001e0438005801600e406880070bae03c4002400782760016005803905f6034456d8be90bae0042001c00b007200d400180970062000460140038072002c01a801f00d2039401880c70002001434d8ccb01a202ec05480270072002c00f80350062000466580d10176008c00e800d00ce015c3b080530122023c00183fd000e018a018c7ed0047002c01c80350046025c2ee80508047002c17d801f00d201741e780450062026c0058035003e039409780230b020164091878480bb002c01a801f00d200143a78c61015202c40058005003e03943a7877305f600d40118581001a019c0298f0700b2023c14c8739194e017202cc01f0e9e00340298f071abe019c2c08c61006a048c032855500b20a6426e873900bb09042bb40238072002c06880231c8e01b201ac13b00b900c60058039007a0e5435287210e9e318407280a90fc21efc56d8be907ba0df40bb8076803f00e4005805f00d203944a786f30062007c005837300d2017c34987ed018e00040028035070a00e201ac039007a178c2f08891108200d2018c13b003f002c01c803d00d2017c34982fb01ca1bcc4a785ad003e)) (q (ReplayFast.packedGroup 3 0x177402d4003801600140018703011a0024006809b000e14d40108631001e02f400a8f7700d9003e003800500061c0c04680091e7200344af8049004200bc2ae84351b0e08dc689807d0e9e1b0404880608013002c01c80d1000a000c381808d005e001c01b8cca800f002c01c8007000204ec5f482fa800f000c0f3800580160014036800f001202f402a803900160024002800700be000c46a87ed0152039407480c70dfe0262004c00b001e001c0018013013600240088c8d19650046001823707ca335c2248f9a8013002c01c805f000e1fb406387e30016001c3f68001018e017c00880a901ca1bfc00e800b00be) (ReplayFast.packedGroup 0 0x6401c800b0006025c01a85dd0fee00040058039012e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h56 h58 h59 h63 h64 h84 h122 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 Z3186 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z4107,Z847,Z847⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1812,Z2477⟩,⟨⟨Z503,Z3949,Z503,Z503⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),Z2667⟩,⟨⟨(R u6 Z651 6),Z4022,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1453 u61 61) u157 157),Z2250,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z900,Z4125,Z900,Z900⟩,Z1705,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1847,(R u57 Z2505 57)⟩,⟨⟨Z530,Z3967,Z530,Z530⟩,(R (R Z1347 u59 59) u155 155),Z2049,Z2700⟩,⟨⟨(R u7 Z691 7),(R Z4040 u84 84),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1492 32),Z2266,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u84 84),(R Z4143 u56 56),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1742,Z2412⟩,⟨⟨Z433,Z3912,Z433,Z433⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2586⟩,⟨⟨Z575,Z3985,Z575,Z575⟩,(R u32 Z1381 32),Z2124,Z2760⟩,⟨⟨Z735,Z4058,Z735,Z735⟩,(R Z1530 u96 96),(R (R Z2300 u61 61) u173 173),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3500,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1011,(R Z4163 u56 56),Z1011,Z1011⟩,Z1775,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z463,Z3930,Z463,Z463⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z613,Z4003,Z613,Z613⟩,Z1404,Z2170,Z2792⟩,⟨⟨(R Z791 u96 96),Z4078,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u63 Z1553 63),Z2337,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3193 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4111,Z858,Z858⟩,(R u1 Z1656 1),Z2369⟩,⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R (R Z1825 u44 44) u164 164),Z2483⟩,⟨⟨Z510,Z3955,Z510,Z510⟩,Z1309,(R u71 Z2000 71),Z2678⟩,⟨⟨(R u70 Z664 70),Z4026,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u125 Z1470 125),Z2254,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z4129,Z907,Z907⟩,Z1716,Z2389⟩,⟨⟨(R u1 Z379 1),Z3900,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,Z1851,Z2548⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3971 u56 56),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1365,Z2060,Z2707⟩,⟨⟨(R u7 Z706 7),(R (R Z4044 u56 56) u84 84),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1497 32),Z2270,Z2899⟩⟩,⟨⟨⟨Z164,Z3418,Z164,Z164⟩,⟨Z957,Z4148,Z957,Z957⟩,Z1746,Z2421⟩,⟨⟨Z442,Z3918,Z442,Z442⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z579,Z3991,Z579,Z579⟩,Z1385,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2771⟩,⟨⟨(R u32 Z749 32),Z4063,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1535 32),(R u125 Z2312 125),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1025 u5 5),Z1783,Z2463⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R u57 Z1229 57),(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),(R Z4007 u56 56),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1422 u84 84) u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2797⟩,⟨⟨(R u1 Z802 1),Z4082,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1583 u96 96) u127 127),Z2342,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4116,Z876,Z876⟩,(R u65 Z1673 65),Z2376⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1829,Z2487⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,(R (R Z1319 u89 89) u122 122),Z2005,Z2685⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2258,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4134,Z921,Z921⟩,Z1724,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),Z1864,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R Z1373 u123 123),(R u57 Z2072 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4049,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2274,Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z964,Z4153,Z964,Z964⟩,Z1751,(R Z2433 u127 127)⟩,⟨⟨Z448,Z3922,Z448,Z448⟩,Z1163,(R u6 Z1921 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1389,Z2156,Z2781⟩,⟨⟨Z761,Z4068,Z761,Z761⟩,(R u32 Z1539 32),Z2329,Z3095⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3587,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1037,Z1794,Z2468⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,(R u57 Z1235 57),(R u7 Z1962 7),Z2650⟩,⟨⟨(R u6 Z635 6),Z4011,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1427 u84 84) u96 96),Z2203,Z2804⟩,⟨⟨(R u1 Z811 1),(R Z4086 u56 56),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1601 32),Z2348,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3312 u96 96) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z892 u84 84),Z4120,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1695,Z2380⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3816,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),Z1837,(R u57 Z2497 57)⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,Z1336,(R Z2034 u56 56),(R Z2696 u84 84)⟩,⟨⟨(R u70 Z679 70),(R Z4036 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2262,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4138,Z942,Z942⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨Z421,Z3908,Z421,Z421⟩,(R u7 Z1129 7),(R Z1875 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z569,(R Z3981 u84 84),Z569,Z569⟩,Z1377,(R u57 Z2080 57),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z727 71),Z4054,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2285,Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),(R Z4158 u56 56),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1760,Z2444⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,(R Z1186 u56 56),(R u70 Z1935 70),Z2626⟩,⟨⟨Z607,Z3999,Z607,Z607⟩,(R u32 Z1393 32),(R (R Z2166 u105 105) u122 122),Z2785⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,(R u63 (R u32 Z1544 32) 63),Z2333,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),Z1800,Z2472⟩,⟨⟨Z490,(R Z3945 u84 84),Z490,Z490⟩,Z1275,(R u7 Z1973 7),Z2657⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,(R (R Z2219 u105 105) u123 123),Z2819⟩,⟨⟨(R u65 Z830 65),Z4103,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2358,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u125 Z3187 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z4108,Z849,Z849⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),(R (R Z1820 u44 44) u164 164),Z2478⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),Z2674⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1454 u61 61) u157 157),Z2251,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4126,Z902,Z902⟩,Z1707,Z2386⟩,⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),Z1848,(R u57 Z2506 57)⟩,⟨⟨(R Z548 u140 140),Z3968,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1353,Z2051,Z2703⟩,⟨⟨(R u7 Z697 7),(R Z4041 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1493 32),Z2267,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4144,Z952,Z952⟩,Z1743,Z2413⟩,⟨⟨Z434,Z3915,Z434,Z434⟩,(R u71 Z1148 71),Z1905,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z576,Z3986,Z576,Z576⟩,(R u32 Z1382 32),Z2126,Z2761⟩,⟨⟨Z739,(R Z4059 u56 56),Z739,Z739⟩,(R Z1531 u96 96),(R (R Z2301 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4165,Z1013,Z1013⟩,Z1777,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z466,(R Z3931 u56 56),Z466,Z466⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1405,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2793⟩,⟨⟨Z792,Z4079,Z792,Z792⟩,Z1571,Z2339,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3194 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4113,Z860,Z860⟩,(R u1 Z1659 1),Z2371⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3694,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),Z1826,Z2484⟩,⟨⟨Z512,Z3956,Z512,Z512⟩,Z1312,(R u71 Z2002 71),Z2679⟩,⟨⟨(R u70 Z667 70),Z4027,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1475 u89 89),Z2255,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z4130,Z913,Z913⟩,Z1720,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z383 1),Z3901,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1852,Z2551⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z3972 u56 56),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1370 u89 89) u123 123),Z2061,Z2710⟩,⟨⟨(R Z709 u143 143),(R Z4045 u84 84),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1499,Z2271,Z2902⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3420,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z958,(R Z4149 u56 56),Z958,Z958⟩,Z1747,(R Z2429 u127 127)⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,(R u71 Z1155 71),(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,(R u32 Z1386 32),(R (R Z2142 u58 58) u170 170),(R Z2776 u56 56)⟩,⟨⟨(R u32 Z751 32),Z4065,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),(R u125 Z2316 125),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3550,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1027 u5 5),Z1784,Z2464⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u57 Z1231 57),(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),(R Z4008 u56 56),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1423 u84 84) u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2800⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1584 u96 96) u127 127),Z2343,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z4117,Z878,Z878⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3756,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1079 u150 150),Z1830,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3960,Z521,Z521⟩,(R (R Z1320 u89 89) u122 122),Z2011,Z2687⟩,⟨⟨(R u70 Z674 70),(R Z4032 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1484 32),Z2259,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z935,Z4135,Z935,Z935⟩,Z1725,Z2395⟩,⟨⟨(R u65 Z399 65),(R Z3905 u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),Z1866,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4051,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2275,Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z970,(R Z4154 u56 56),Z970,Z970⟩,Z1752,(R Z2434 u127 127)⟩,⟨⟨Z450,Z3923,Z450,Z450⟩,Z1164,(R u6 Z1923 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,Z1390,Z2158,Z2782⟩,⟨⟨Z766,Z4069,Z766,Z766⟩,(R u32 Z1540 32),Z2330,Z3096⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1041,Z1795,Z2469⟩,⟨⟨Z480,Z3942,Z480,Z480⟩,Z1237,(R u7 Z1965 7),Z2651⟩,⟨⟨(R u6 Z638 6),Z4012,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2205,Z2806⟩,⟨⟨(R Z814 u145 145),Z4087,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R u32 Z1608 32) u160 160),Z2351,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3313 u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u84 84),Z4121,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1696,Z2381⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3817,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),Z1839,(R u57 Z2499 57)⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,(R (R Z1344 u59 59) u155 155),(R Z2035 u56 56),(R Z2697 u84 84)⟩,⟨⟨Z682,(R Z4037 u84 84),Z682,Z682⟩,Z1488,Z2263,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u84 84),Z4140,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1733,(R u63 Z2401 63)⟩,⟨⟨Z424,Z3909,Z424,Z424⟩,(R u71 Z1139 71),Z1883,Z2579⟩,⟨⟨Z570,(R Z3982 u84 84),Z570,Z570⟩,Z1378,(R u57 Z2081 57),Z2753⟩,⟨⟨(R u71 Z729 71),Z4055,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2294,Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4159,Z1004,Z1004⟩,Z1763,Z2450⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,Z1193,(R u70 Z1938 70),Z2627⟩,⟨⟨Z609,Z4000,Z609,Z609⟩,(R u32 Z1394 32),(R (R Z2167 u105 105) u122 122),Z2786⟩,⟨⟨(R Z786 u96 96),(R Z4073 u56 56),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u63 Z1547 63),Z2334,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1054 u69 69),Z1802,Z2473⟩,⟨⟨Z493,(R Z3946 u84 84),Z493,Z493⟩,(R (R Z1291 u58 58) u154 154),(R Z1979 u167 167),Z2661⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),(R u63 Z2820 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4104,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2359,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 Z3188 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,(R Z4109 u56 56),Z854,Z854⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R (R Z1823 u44 44) u164 164),Z2479⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,Z1306,(R u71 Z1997 71),Z2675⟩,⟨⟨(R Z656 u142 142),Z4024,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u125 Z1458 125),Z2252,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z4127,Z903,Z903⟩,Z1710,Z2387⟩,⟨⟨(R u1 Z376 1),Z3896,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),Z1849,Z2541⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3969,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1354,Z2054,Z2704⟩,⟨⟨(R u7 Z700 7),(R Z4042 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1494 32),Z2268,Z2896⟩⟩,⟨⟨⟨Z141,Z3415,Z141,Z141⟩,⟨Z953,Z4145,Z953,Z953⟩,Z1744,Z2415⟩,⟨⟨Z437,Z3916,Z437,Z437⟩,(R u71 Z1150 71),(R u6 Z1909 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,Z1383,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2762⟩,⟨⟨(R u32 Z745 32),Z4060,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1533 u96 96),(R (R Z2302 u61 61) u173 173),Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1019,Z1778,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z468,(R Z3932 u56 56),Z468,Z468⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R Z2643 u113 113)⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,Z1411,(R (R Z2192 u44 44) u171 171),Z2794⟩,⟨⟨(R u1 Z795 1),Z4080,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2340,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z4114,Z863,Z863⟩,(R Z1661 u161 161),Z2372⟩,⟨⟨Z315,Z3696,Z315,Z315⟩,(R u6 Z1074 6),Z1827,Z2485⟩,⟨⟨Z513,Z3957,Z513,Z513⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2003 71),Z2681⟩,⟨⟨(R u70 Z668 70),(R Z4028 u56 56),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2256,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4132,Z916,Z916⟩,Z1721,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z385 1),Z3902,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1113 7),Z1860,Z2554⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3973,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2067 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),(R Z4046 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2272,Z2903⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3424,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z960,Z4150,Z960,Z960⟩,Z1748,(R Z2431 u127 127)⟩,⟨⟨Z446,Z3920,Z446,Z446⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2594⟩,⟨⟨Z590,Z3993,Z590,Z590⟩,(R u32 Z1387 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2779 u56 56)⟩,⟨⟨(R u32 Z755 32),Z4066,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1537 32),(R u125 Z2318 125),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3553,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1032,Z1786,Z2466⟩,⟨⟨Z475,Z3936,Z475,Z475⟩,(R u57 Z1232 57),Z1952,Z2647⟩,⟨⟨(R Z630 u69 69),Z4009,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1425 u84 84),(R (R Z2196 u59 59) u171 171),Z2801⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1585 u96 96) u127 127),Z2345,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z4118,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2378⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3811,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),Z1835,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,(R Z1321 u122 122),Z2016,Z2690⟩,⟨⟨(R u70 Z676 70),(R Z4033 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2260,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,(R Z4136 u56 56),Z937,Z937⟩,Z1727,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z405 65),(R Z3906 u84 84),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1124 7),Z1869,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,Z1375,(R u57 Z2076 57),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z723 71),Z4052,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2276,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u148 148),Z4155,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1754,Z2435⟩,⟨⟨Z451,Z3924,Z451,Z451⟩,(R u32 Z1168 32),(R u6 Z1924 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2161,Z2783⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,(R u63 (R u32 Z1541 32) 63),Z2331,Z3097⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3632,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1043,Z1798,Z2470⟩,⟨⟨Z481,Z3943,Z481,Z481⟩,Z1269,(R u7 Z1967 7),Z2655⟩,⟨⟨(R u6 Z641 6),(R Z4015 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,Z2214,(R u63 Z2817 63)⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2356,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3314 u96 96) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u84 84),Z4123,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1701,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1841,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3965,Z527,Z527⟩,(R (R Z1345 u59 59) u155 155),Z2043,(R Z2698 u84 84)⟩,⟨⟨Z686,(R Z4038 u84 84),Z686,Z686⟩,Z1490,Z2264,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u84 84),Z4141,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1736,Z2409⟩,⟨⟨Z425,Z3910,Z425,Z425⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2580⟩,⟨⟨Z572,Z3983,Z572,Z572⟩,Z1379,(R u57 Z2083 57),Z2758⟩,⟨⟨(R u71 Z730 71),Z4056,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1528 u96 96),(R (R Z2297 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3491,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z4160,Z1006,Z1006⟩,Z1769,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,(R (R Z1210 u84 84) u96 96),(R u70 Z1940 70),Z2630⟩,⟨⟨Z610,Z4001,Z610,Z610⟩,Z1395,(R (R Z2168 u105 105) u122 122),Z2790⟩,⟨⟨(R Z789 u96 96),Z4074,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u63 Z1549 63),Z2335,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),Z1805,Z2474⟩,⟨⟨Z495,Z3947,Z495,Z495⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),Z2662⟩,⟨⟨(R u6 Z648 6),Z4020,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1451 u61 61) u157 157),(R Z2221 u123 123),(R u63 Z2821 63)⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2360,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 Z3192 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4110,Z856,Z856⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R (R Z1824 u44 44) u164 164),Z2482⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,Z1307,(R u71 Z1999 71),Z2676⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u125 Z1469 125),Z2253,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,(R Z4128 u56 56),Z905,Z905⟩,Z1715,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z377 1),Z3897,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),Z1850,Z2547⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3970,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1356,Z2059,Z2706⟩,⟨⟨(R u7 Z701 7),(R Z4043 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1496 32),Z2269,Z2897⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨Z955,Z4147,Z955,Z955⟩,Z1745,Z2419⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,Z1384,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2770⟩,⟨⟨Z746,Z4061,Z746,Z746⟩,Z1534,(R u125 Z2305 125),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1022,Z1780,Z2462⟩,⟨⟨Z469,Z3933,Z469,Z469⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,Z1417,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2796⟩,⟨⟨(R u1 Z798 1),Z4081,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u96 96) u127 127),Z2341,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z4115,Z868,Z868⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1828,Z2486⟩,⟨⟨Z516,Z3958,Z516,Z516⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2004 71),Z2684⟩,⟨⟨(R u70 Z670 70),Z4029,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),Z2257,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4133,Z919,Z919⟩,Z1722,Z2393⟩,⟨⟨(R Z391 u137 137),Z3903,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1116 7),Z1863,Z2560⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z4048,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2273,Z2904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4151,Z963,Z963⟩,Z1749,(R Z2432 u127 127)⟩,⟨⟨Z447,Z3921,Z447,Z447⟩,Z1158,(R u6 Z1920 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z593,Z3994,Z593,Z593⟩,(R u32 Z1388 32),Z2154,Z2780⟩,⟨⟨(R u32 Z758 32),Z4067,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u63 (R u32 Z1538 32) 63),(R Z2324 u105 105),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3559,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1789,Z2467⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,(R u57 Z1234 57),Z1958,Z2649⟩,⟨⟨Z633,Z4010,Z633,Z633⟩,(R (R Z1426 u84 84) u96 96),Z2201,Z2803⟩,⟨⟨(R u1 Z809 1),Z4085,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1599 32),Z2346,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,(R Z4119 u56 56),Z889,Z889⟩,Z1693,Z2379⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3813,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),Z1836,(R u57 Z2496 57)⟩,⟨⟨Z524,Z3962,Z524,Z524⟩,Z1322,Z2022,Z2694⟩,⟨⟨(R u70 Z677 70),(R Z4034 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2261,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4137,Z939,Z939⟩,Z1730,(R u63 Z2398 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3907,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z567,Z3980,Z567,Z567⟩,(R u32 Z1376 32),(R u57 Z2078 57),(R u125 Z2735 125)⟩,⟨⟨(R u71 Z726 71),Z4053,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2283,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u148 148),Z4156,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1758,Z2439⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,(R u32 Z1174 32),(R u6 Z1925 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1392 32),(R (R Z2164 u105 105) u122 122),Z2784⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,(R u63 (R u32 Z1543 32) 63),Z2332,Z3098⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1799,Z2471⟩,⟨⟨Z484,Z3944,Z484,Z484⟩,Z1272,(R u7 Z1971 7),Z2656⟩,⟨⟨(R u6 Z642 6),Z4016,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,(R (R Z2217 u105 105) u123 123),Z2818⟩,⟨⟨(R u65 Z824 65),Z4102,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2357,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4124,Z898,Z898⟩,Z1704,Z2383⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,(R u70 Z1097 70),Z1846,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,(R (R Z1346 u59 59) u155 155),Z2045,(R Z2699 u84 84)⟩,⟨⟨(R u7 Z688 7),(R Z4039 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,Z2265,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u84 84),Z4142,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1741,Z2410⟩,⟨⟨Z431,Z3911,Z431,Z431⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2583⟩,⟨⟨Z574,Z3984,Z574,Z574⟩,(R u32 Z1380 32),Z2117,Z2759⟩,⟨⟨(R u71 Z732 71),Z4057,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1529 u96 96),(R (R Z2299 u61 61) u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3498,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1008,(R Z4162 u56 56),Z1008,Z1008⟩,Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z460,Z3929,Z460,Z460⟩,(R (R Z1215 u84 84) u96 96),(R u70 Z1941 70),Z2639⟩,⟨⟨Z612,Z4002,Z612,Z612⟩,Z1399,(R Z2169 u122 122),Z2791⟩,⟨⟨(R Z790 u96 96),Z4075,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u63 Z1550 63),Z2336,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3644,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),Z1811,Z2475⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),Z2663⟩,⟨⟨(R u6 Z650 6),Z4021,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),(R u63 Z2823 63)⟩,⟨⟨Z846,Z4106,Z846,Z846⟩,Z1640,Z2361,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
