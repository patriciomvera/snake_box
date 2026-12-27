import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477895 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13577312605488510992432) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3424627) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665325) (lf 136354877866086) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930377)) (node (node (lf 385055) (lf 17114833137) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3244321) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3457353) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 62129722712109))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 14362402902) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 8302034753247350751392)) (node (node (lf 118209782210711) (lf 3522857) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 128653061865496) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 66527500738601)) (node (node (lf 2214846491) (lf 3490133) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 126457259802696) (lf 66524279119897) (lf 66524279119897)) (lf 46734814781461) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 12080021509) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441184869865881632) (lf 12839492372788972978204)) (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 57731139018789)) (node (node (lf 119307280490633) (lf 3424567) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608782356) (lf 131952670539816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3375461) (lf 12819095707) (lf 12819095707)) (node (lf 833265998702641304) (lf 119861129461846) (lf 833265998702641304) (lf 833265998702641304)) (lf 990910679573102740) (lf 62129856929895))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 15301640197) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 117108257235091) (lf 3277077) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 14228267092) (lf 7449468971) (lf 7449468971)) (lf 110514274869385) (lf 1892455)) (node (node (lf 87421711769747) (lf 3473729) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 138550545711156) (lf 34638307581975) (lf 34638307581975)) (lf 16040714443) (lf 59930565173323)) (node (node (lf 1335331) (lf 3342701) (lf 1335331) (lf 1335331)) (node (lf 4094124077) (lf 17047437402) (lf 4094124077) (lf 4094124077)) (lf 123709622509781) (lf 140203907735759)))) (node (node (node (node (lf 9518817198302440767492) (lf 13577312604388730732592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 136355146301546) (lf 139100905971869) (lf 139100905971869)) (lf 8265118743802991411352)) (node (node (lf 1302673) (lf 17114734817) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 11275395112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3195173) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288703017) (lf 2080913) (lf 3288703017) (lf 3288703017)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 10805813403) (lf 3391821) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 5839167571) (lf 68726792478797))) (node (node (node (lf 1122437) (lf 25233924200) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866551) (lf 14967070923)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 1835143) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 6778806307)) (node (node (lf 1253401) (lf 3457325) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 17046896664) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 138551887888456) (lf 66524279021593) (lf 66524279021593)) (lf 1531270608053633044) (lf 130307900350637))) (node (node (node (lf 79791760533807327459983364) (lf 2089147) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 12482723845) (lf 100616656707747) (lf 100616656707747)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 10201735192) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3178809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3506533) (lf 14966841503) (lf 14966841503)) (node (lf 1116994424494424216) (lf 128657222615126) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1540282755446358038) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 16980484285) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 15704342533) (lf 26940786663433) (lf 26940786663433)) (lf 55530505183301) (lf 1826911)) (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 14630920282) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668906181) (lf 13208364209916567371846)) (node (node (lf 120407060603027) (lf 3490115) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437233557518980268054) (lf 116560447045686) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 58830516477995)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (node (lf 33539064504349) (lf 16107962480) (lf 33539064504349) (lf 33539064504349)) (lf 123709622509769) (lf 140203773452495)))) (node (node (node (node (lf 1204359) (lf 16175194345) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022027194524) (lf 138554572243056) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 52233044189259)) (node (node (lf 1433735) (lf 16712081633) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 12214919222) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 15101321433)) (node (node (lf 100615582834835) (lf 3211559) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 102264782405656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173263995074) (lf 62129454243881)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 1105927) (lf 206716307046456) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 1106053) (lf 25841275035683) (lf 25841275035683)) (lf 1144019321196298398) (lf 51133398294605)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 15436144742) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 109962437656616) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 128108608659657)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297269) (lf 15034122324) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237781) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 1144052859522465978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 14227767301) (lf 127005875314855) (lf 127005875314855)) (lf 97322144410151951708749891) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 12080783412) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077023300) (lf 130307766132901)) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524836) (lf 117659824472116) (lf 103366442524836) (lf 103366442524836)) (lf 7449862223) (lf 132506789159081)) (node (node (lf 10625473221738958618640) (lf 3424615) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11584834534455804051498) (lf 17047404630) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122610110881943) (lf 13503521126143398363182))) (node (node (node (lf 1679493) (lf 2089183) (lf 1679493) (lf 1679493)) (node (lf 89464347790445215167578120) (lf 16643981317) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 13208364209366475784230)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (lf 12396576851988690042896) (lf 13355929156955920744490)) (node (node (lf 6644129827) (lf 3408241) (lf 6644129827) (lf 6644129827)) (node (lf 4094074925) (lf 126459138850916) (lf 4094074925) (lf 4094074925)) (lf 119311441666201) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597587) (lf 16175177937) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 17047715964) (lf 4228341791) (lf 4228341791)) (lf 52232909905947)) (node (node (lf 1695919) (lf 139654890127584) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 13422878792) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 15101305049)) (node (node (lf 118209782161559) (lf 3408169) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 119856968712216) (lf 797232803100295312) (lf 797232803100295312)) (lf 5167996997) (lf 66528037642341)) (node (node (lf 14832345237) (lf 3375445) (lf 14832345237) (lf 14832345237)) (node (lf 3825639449) (lf 117661166649416) (lf 3825639449) (lf 3825639449)) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969646010416) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 16107233392) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 10330428900450345582600) (lf 3506485) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661834773) (lf 15033761832) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 131955623329876) (lf 101716973658265) (lf 101716973658265)) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 630801) (lf 208915598770236) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 14630469637) (lf 127005875364007) (lf 127005875364007)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077006856) (lf 129757943210148)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834533905444192282) (lf 128657491050586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122060287959190) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 17114587327) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 2080773) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 1237015) (lf 3408159) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168982) (lf 136351656640566) (lf 104465954168982) (lf 104465954168982)) (lf 132506252353743) (lf 1941613)) (node (node (lf 11476983971) (lf 3506545) (lf 11476983971) (lf 11476983971)) (node (lf 8389107741) (lf 138553766936676) (lf 8389107741) (lf 8389107741)) (lf 123709622493337) (lf 62129856946225))))) (node (node (node (node (node (lf 286739) (lf 111225344864161882050265136) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 3473779) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399665309) (lf 138553901154406) (lf 103916399665309) (lf 103916399665309)) (lf 123709622395033)) (node (node (lf 647199) (lf 17114833121) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 10200743943) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 3277089) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688749) (lf 16912449553) (lf 62125695688749) (lf 62125695688749)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 6241361941) (lf 3490121) (lf 6241361941) (lf 6241361941)) (node (lf 3825655861) (lf 117660227125306) (lf 3825655861) (lf 3825655861)) (lf 8855378520966094717072) (lf 68726792478821))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 11732412989545260630046) (lf 12765561280206010400794)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 14630469639) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3162411) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 131951596797976) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 57731139051561)) (node (node (lf 2214846487) (lf 3539285) (lf 2214846487) (lf 2214846487)) (node (lf 3825541145) (lf 128656283091016) (lf 3825541145) (lf 3825541145)) (lf 51132995510293) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 2072763) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 12080685108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 123709890978005)) (node (node (lf 84672462880915) (lf 3178765) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 2080775) (lf 12684992683) (lf 12684992683)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 132506789388489)) (node (node (lf 14966579355) (lf 3391845) (lf 14966579355) (lf 14966579355)) (node (lf 1116994424628740264) (lf 15034138710) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1761367) (lf 62129856929871))) (node (node (node (lf 630829) (lf 2072813) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 9298167940976811278492)) (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 57731273482279)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 93694038668630720082395158) (lf 17047126068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 2617548835) (lf 3162479) (lf 2617548835) (lf 2617548835)) (node (lf 4094124061) (lf 15302656100) (lf 4094124061) (lf 4094124061)) (lf 119311441764553) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 16175194349) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 138554169589866) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9150593986187843141784)) (node (node (lf 1433745) (lf 16980582641) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 12080021511) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 10537361557) (lf 3457357) (lf 10537361557) (lf 10537361557)) (node (lf 3825655849) (lf 126456320278586) (lf 3825655849) (lf 3825655849)) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 1220741) (lf 206716307046456) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833775) (lf 14967070875)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 7181492323)) (node (node (lf 18143619768341) (lf 3440943) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 98967321215016) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 4228112411) (lf 3473751) (lf 4228112411) (lf 4228112411)) (node (lf 94300641405253634983526424) (lf 17047289928) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 12544200348022960848916) (lf 139104396091621))) (node (node (node (lf 79791760605864921497911300) (lf 1925339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 12483338298) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 46731190509587) (lf 3293453) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 11274616849) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 102266661453876) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 128108474212521)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 1540278906820018198) (lf 61030076833871))) (node (node (node (lf 1679505) (lf 16980484285) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 15704563818) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 1835025) (lf 11879702699) (lf 11879702699)) (lf 119310502109321) (lf 13208364209916567371814)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 117659958689846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 13355938164705535475786)) (node (node (lf 2886000675) (lf 3309935) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860085) (lf 16644833400) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930391) (lf 140203773452463)))) (node (node (node (node (lf 1335431) (lf 16175194321) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3473785) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 17047617648) (lf 1564735) (lf 1564735)) (lf 51133398278219)) (node (node (lf 1695879) (lf 1144052860462170336) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 12482723847) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 15101321425)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 109961363914776) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398212802) (lf 66527500755017)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 73735) (lf 16712016089) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 1187845) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 68725718605909)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 15704342535) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 10330428900450345598996) (lf 3391797) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 92484965266054652776169490) (lf 116559507521576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 125358553464916) (lf 101717107875993) (lf 101717107875993)) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 2072701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 14228168788) (lf 100617059360931) (lf 100617059360931)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 12214255633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 50029859676187) (lf 3277117) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442524820) (lf 119858847760436) (lf 103366442524820) (lf 103366442524820)) (lf 100949364644900102929465414) (lf 136904835670185)) (node (node (lf 88521357631641) (lf 3457383) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584834534455804051482) (lf 15034171482) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 119311441649815) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 2089151) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 16644087928) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97926681115943859833552900) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (lf 12396716465226540220432) (lf 16040960235)) (node (node (lf 87650737709102135901454371) (lf 3441009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094074909) (lf 128658162139236) (lf 4094074909) (lf 4094074909)) (lf 136903762043033) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597603) (lf 16175177905) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 4228309039) (lf 52232909840411)) (node (node (lf 927837191354318982) (lf 139654621692128) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 14227767303) (lf 96218878664867) (lf 96218878664867)) (lf 56630151028807) (lf 15101305041)) (node (node (lf 100615985488019) (lf 3424553) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328720) (lf 15033630744) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 14832607389) (lf 3391829) (lf 14832607389) (lf 14832607389)) (node (lf 8120639541) (lf 119860189937736) (lf 8120639541) (lf 8120639541)) (lf 1744981) (lf 110016382146554406048989228))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 10201636888) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969646010400) (lf 68725718556749)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 125355600674856) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 136353669906516) (lf 136901614280873) (lf 136901614280873)) (lf 120960776315028) (lf 9298226494919463764140))) (node (node (node (lf 237573) (lf 208915598639164) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 14630821978) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 139103053717709)) (node (node (lf 83418980840616371454885892) (lf 3391763) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 13422362641) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 50031738707987) (lf 3375425) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 128654940913716) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 725166411895472272) (lf 3441003) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 855787295844155546) (lf 131956025983066) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761685827734) (lf 140203907735783))) (node (node (node (lf 253969) (lf 17114718431) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 2080901) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 30238247673875) (lf 3522847) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3375433) (lf 2214830101) (lf 2214830101)) (node (lf 101167352037526) (lf 138550679928886) (lf 101167352037526) (lf 101167352037526)) (lf 123709085556937) (lf 62129722712165)) (node (node (lf 93469629776035) (lf 3539313) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570810925) (lf 17047519332) (lf 68723570810925) (lf 68723570810925)) (lf 136903762026697) (lf 62129856716849))))) (node (node (node (node (node (lf 548883) (lf 13577312605488510795824) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3506547) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 17047535718) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930329)) (node (node (lf 647215) (lf 17114800369) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 10201653272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 30238650327059) (lf 3457315) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719401) (lf 16912621692) (lf 3288719401) (lf 3288719401)) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906966672) (lf 59930565189709))) (node (node (node (lf 303109) (lf 203416228479026) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 12765570287405265141786)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 3244331) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 136349643374616) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 66528037642313)) (node (node (lf 4228128799) (lf 3359063) (lf 4228128799) (lf 4228128799)) (node (lf 8120639529) (lf 131954818023496) (lf 8120639529) (lf 8120639529)) (lf 1531274456545771588) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 2089195) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 12214255621) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 2080903) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 138549740404776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3424613) (lf 12819095703) (lf 12819095703)) (node (lf 1116994424628740248) (lf 125358687682646) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 47834326425623) (lf 62129856929839))) (node (node (node (lf 9887797121271134814212) (lf 2072797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 14362484822) (lf 7449468967) (lf 7449468967)) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 61030076801099)) (node (node (lf 2885984291) (lf 3211631) (lf 2885984291) (lf 2885984291)) (node (lf 8389107771) (lf 15436873830) (lf 8389107771) (lf 8389107771)) (lf 136903762043093) (lf 131407411994831)))) (node (node (node (node (lf 1335429) (lf 132507192107217) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135011022429913244) (lf 17047568490) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 9150593986187708924056)) (node (node (lf 1695889) (lf 16980582625) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 8412670170696942895236) (lf 15101321437)) (node (node (lf 84022336846697872777953286) (lf 3309861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703085) (lf 98966247473176) (lf 7583703085) (lf 7583703085)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 12684861595) (lf 3408207) (lf 12684861595) (lf 12684861595)) (node (lf 3825655833) (lf 128655343566906) (lf 3825655833) (lf 3825655833)) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 25233924152) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 15301927012) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 13745439023113) (lf 3211569) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 100066832859176) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 132506789404901)) (node (node (lf 6375596059) (lf 3490135) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974313) (lf 117661971955796) (lf 101717107974313) (lf 101717107974313)) (lf 1531274456545656852) (lf 132507057823949))) (node (node (node (lf 110512261243017) (lf 1925307) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 13422362629) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 11275477032) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 136905372803273)) (node (node (lf 2214846489) (lf 3359079) (lf 2214846489) (lf 2214846489)) (node (lf 34638576115755) (lf 136353804124246) (lf 34638576115755) (lf 34638576115755)) (lf 1540282755446259734) (lf 61030076833839))) (node (node (node (lf 1286277) (lf 16980353213) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 16107044869) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1835153) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 13208337187768711561254)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579116744491030) (lf 119858981978166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843434569) (lf 13355938164705535475754)) (node (node (lf 3422871587) (lf 3342703) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860077) (lf 16913268860) (lf 68723570860077) (lf 68723570860077)) (lf 123709622509721) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597575) (lf 16175194289) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341815) (lf 138555109113976) (lf 4228341815) (lf 4228341815)) (lf 51133398278171)) (node (node (lf 1433759) (lf 139654890193136) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 15101321377)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 66527500754985)) (node (node (lf 14832378013) (lf 3244369) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 17047175226) (lf 66524279136281) (lf 66524279136281)) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 188423) (lf 16712016057) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 1089553) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 15704580202) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 1876069)) (node (node (lf 10330428896601853558792) (lf 3424565) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 117659019165736) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 86441664369572614550798358) (lf 3440987) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 126458065109076) (lf 136901614297257) (lf 136901614297257)) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 237585) (lf 68726792364093) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 14362001413) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 12215001142) (lf 3288719403) (lf 3288719403)) (lf 12101532526851584983048) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3162431) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 15033860148) (lf 101167217803412) (lf 101167217803412)) (lf 14027448523) (lf 9150666052579048063176)) (node (node (lf 123705863954589) (lf 3539303) (lf 123705863954589) (lf 123705863954589)) (node (lf 11584834534455803985946) (lf 125358956118106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 17114718431) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 16912449541) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 128655075131446) (lf 105015642742935) (lf 105015642742935)) (lf 123709085573325) (lf 15906726091)) (node (node (lf 11208532131) (lf 3457393) (lf 11208532131) (lf 11208532131)) (node (lf 8389107765) (lf 131956697071716) (lf 8389107765) (lf 8389107765)) (lf 123709622493385) (lf 1974385)))) (node (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 4228309023) (lf 50033349713947)) (node (node (lf 1187857) (lf 138555110064352) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 15101304993)) (node (node (lf 118208171532435) (lf 3457321) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961229026295952) (lf 125354526933016) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6241787981) (lf 62129454227497)) (node (node (lf 8117414157133615939732) (lf 3424597) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 15034024008) (lf 31339638497305) (lf 31339638497305)) (lf 51132995625029) (lf 110016824868412175078228012))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 11274616837) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969645944864) (lf 68725718556701)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 16644104312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 101715631349911) (lf 3359031) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 126455112319016) (lf 33538661720085) (lf 33538661720085)) (lf 1695823) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (lf 118761551593620) (lf 9298240007367613317292))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 1835013) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734143692867) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3490067) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 13422960712) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 10404224882845128286226) (lf 3408193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680295) (lf 131953475846196) (lf 34638307680295) (lf 34638307680295)) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 1008894837821505680) (lf 3457387) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 132507192058063))) (node (node (node (lf 385041) (lf 17114587327) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 1187847) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 50033081278531) (lf 127558852591782)) (node (node (lf 4093911069) (lf 3408201) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 17047142454) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 1351717) (lf 3359091) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 128658296356966) (lf 68723570810909) (lf 68723570810909)) (lf 119311307448473) (lf 62129722499121))))) (node (node (node (node (node (lf 548899) (lf 13577312605488242360368) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3539315) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 131957099724906) (lf 139100905971885) (lf 139100905971885)) (lf 136903761928345)) (node (node (lf 9961593105864873607174) (lf 17114800353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 11274616839) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 3178789) (lf 47830836371475) (lf 47830836371475)) (node (lf 7583703087) (lf 2080785) (lf 7583703087) (lf 7583703087)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 85837127663781805736280084) (lf 3342667) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 15033909306) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609772716176) (lf 59930565189677))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 14967087323)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 1835015) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 6778806339)) (node (node (lf 7896026205551422750854) (lf 3309867) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 138548666662936) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 66528037642281)) (node (node (lf 6375612447) (lf 3408215) (lf 6375612447) (lf 6375612447)) (node (lf 8120639513) (lf 136352864600136) (lf 8120639513) (lf 8120639513)) (lf 1531274456545771540) (lf 130307900350669))) (node (node (node (lf 79790579942186610048679940) (lf 2089179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12214902838) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 10200743953) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608667668) (lf 17047027752) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3457381) (lf 14966579351) (lf 14966579351)) (node (lf 1116994424628641944) (lf 126458199326806) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1540282755446358086) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 2072765) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 15436128358) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 102814874558611) (lf 3457347) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947542) (lf 109963377180726) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 61030076801067)) (node (node (lf 3422855203) (lf 3244399) (lf 3422855203) (lf 3422855203)) (node (lf 33539064504365) (lf 15705309290) (lf 33539064504365) (lf 33539064504365)) (lf 119311441764505) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 132507192107185) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3424633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429847708) (lf 136355548954736) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1794139)) (node (node (lf 1302663) (lf 16980517089) (lf 1302663) (lf 1302663)) (node (lf 58827026571307) (lf 12214255623) (lf 58827026571307) (lf 58827026571307)) (lf 8412670172895966150788) (lf 123710025212065)) (node (node (lf 87421443301523) (lf 3162407) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703081) (lf 100065759117336) (lf 7583703081) (lf 7583703081)) (lf 1053962173398221003) (lf 62129454243913)) (node (node (lf 14832345243) (lf 3490127) (lf 14832345243) (lf 14832345243)) (node (lf 8120639543) (lf 131953878499386) (lf 8120639543) (lf 8120639543)) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 206716307046456) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 1144019321196298414) (lf 1810525)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 15435874311) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 18143619768329) (lf 3227955) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840803) (lf 102265856147496) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 136904835916005)) (node (node (lf 4228112407) (lf 3539287) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 119860995244116) (lf 101717107974297) (lf 101717107974297)) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 6198790635083801870468) (lf 1794235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 12080021521) (lf 15906218149) (lf 15906218149)) (lf 57729796874249) (lf 130307766132933)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 116560312827956) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 136905372803241)) (node (node (lf 2214830105) (lf 3408231) (lf 2214830105) (lf 2214830105)) (node (lf 34638576050203) (lf 138552827412566) (lf 34638576050203) (lf 34638576050203)) (lf 12617996332616565440534) (lf 13503521126143666798638))) (node (node (node (lf 1417349) (lf 2089199) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 16107217008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926090784102505085681668) (lf 1576312102422429726)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 13208364209916567142438)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 15033876534) (lf 105015777091751) (lf 105015777091751)) (lf 62127843418185) (lf 13355938164705535279146)) (node (node (lf 6644097059) (lf 3375473) (lf 6644097059) (lf 6644097059)) (node (lf 68723570860061) (lf 2080992) (lf 68723570860061) (lf 68723570860061)) (lf 136903762043081) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335443) (lf 132507191877809) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 17047683192) (lf 4228341807) (lf 4228341807)) (lf 52232909905995)) (node (node (lf 1695903) (lf 139654890193120) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 13422362631) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 123709890961617)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 117657945423896) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (node (lf 3825639465) (lf 116561655005256) (lf 3825639465) (lf 3825639465)) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 319495) (lf 16711884985) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 1187973) (lf 30239724216359) (lf 30239724216359)) (lf 4094107697) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 16107044871) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 57731139264549)) (node (node (lf 10330428900450345598984) (lf 3473717) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834789) (lf 119858042454056) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 128657088397396) (lf 136901614297241) (lf 136901614297241)) (lf 120960776315076) (lf 9298240007368016167084))) (node (node (node (lf 368657) (lf 208915598770268) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 14362386518) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077023240) (lf 129757943210180)) (node (node (lf 50029859659795) (lf 3309887) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366241058964) (lf 125356405981236) (lf 103366241058964) (lf 103366241058964)) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 123705863954585) (lf 3359083) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584825526706189451290) (lf 126458467762266) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122060287959238) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 17114718399) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 16912523388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 7822230220957885309060) (lf 3522845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 1946378261) (lf 3293511) (lf 1946378261) (lf 1946378261)) (node (lf 104465954168998) (lf 131953610063926) (lf 104465954168998) (lf 104465954168998)) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (node (lf 8389107757) (lf 136354743648356) (lf 8389107757) (lf 8389107757)) (lf 136904298930389) (lf 62129856946257)))) (node (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 14362001415) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 15101272225)) (node (node (lf 118209782145171) (lf 3506473) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961228892078224) (lf 126454038577176) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 125357748158536) (lf 66524279119913) (lf 66524279119913)) (lf 51132995624981) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 11275378728) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969377509408) (lf 12839352759550854397980)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 16912449543) (lf 11879686315) (lf 11879686315)) (lf 7896134315035445444742) (lf 59930430971941)) (node (node (lf 119307280507017) (lf 3408183) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 128654135607336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 17047388244) (lf 136901614182553) (lf 136901614182553)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 1835141) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530236715075) (lf 9298167940976811344076)) (node (node (lf 99516071190675) (lf 3227925) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 30239992635415) (lf 136351522422836) (lf 30239992635415) (lf 30239992635415)) (lf 14966972619) (lf 1925227)) (node (node (lf 1008894837821472912) (lf 3309933) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4094124085) (lf 138553095848026) (lf 4094124085) (lf 4094124085)) (lf 122060220711062) (lf 132507192058031))) (node (node (node (lf 647185) (lf 17114833145) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 1105937) (lf 128104447385737) (lf 128104447385737)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 30238650343447) (lf 3211553) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 29139809902627) (lf 3391859) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714816837451367415836) (lf 131956831289446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136903762026649) (lf 13577312605488510992464))))))
set_option maxRecDepth 524288 in
private def p2477895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29e2347c8d9147203e407681470b7617643478a5c992b236451c80f9146628b400f80ed029216f42ed84e100a5247667988d91472009c01083af0772291451e8cb114da2474676882d14ca283450988b1116a266c4c08d71192a295468a8a510bfa35ca64accf311b228e42f88c950e56293248eccf311b228e41dc8a3d075e29146588a6d004e0084676882d14ca283450988b1116a266c48e89811952295468a8a5101da35c46b78d73949a1cac26a8ceb092608bc37f4d718fb629e26b7cd5b14c21c846758d6d845e1be26adc4850b7932a667980f9192a32a41178d5b0bb5325667980f919d608bc64a4cb1804a0084393830f196135ae11782709ad308bc1bd49a5917626942e34d678be620ea6b2cd5f122d358e0de81dc99e733cc5384d61944224624d4ca111351316e62d85c69abf28ac4d24d5d861e09da696cd2d14c923666798a71074e2362696ccbb14c1339e11287450db1236646c8103148a33cc53880f914f204a40128023105a28344588933133634545288a5d10e6339c6968a409ab31aac3868d37893a1ba2673ca33145a007c1bc837f075a08bc51e804f19d61c9c39587210e0629b45268a610bea15fc65748d981f233cc5388a5519ce2362696c34711060fd453a4ce787420094011882d141a22c449983431046339c52e4ce1804a008c1908ce0998f08943a2879f0db123666798a71074e29546ac8a45148203e453c8a5d0cf622245368cc714ca236469b883091b3284c45a898111b2177a663c67b004e00843868c2d141a284c45888b51336260469685e9198e29324ddca19137523660138021092612d446c8a4c99db08ec6764d5b804a0084676827314ca1cac25a8a4c9ab333cc07c8a71072a29540138021105a284c45a898114ba35642f48691149a29e444485df14da124c46cc72509a922be04388af11b135665388395105a297450688b11336295453c8d2d999234b45284d5787d60f4a6aac4530981354e19083429aa30ec441d4d4f8f5a01e2490c8b91241246e508891a9a9b351442d4d4b99aa32326a4c77910b132ee01380251975351e24286d69a8b30c449a4d43986226726a0c6a30dd134fe35186ec9a7b094437c4d3b9386246269cc4b50ded34de3938a3d1a6b094466c4d3385f2026a679ccf314f134c6697895c91db23b445b8a15105934be51089329a5b33d452c8d2b8ce217624e1ca21138534a662389169a4f20b409c8d25942a348e4df88ec92b712042db493d927a28ac4ad4d21985a347e4598a0e91e328644784d1d87ba10ea68dca0f1422257a68cc7531999345e3c687051915345601380231a15344e1288a649a2308943a586d89a1f284c4e986ea9a1b121c03c4d0b8b1216a2684c3b106f1341e1f2885a9a0b22d448e4d0388f616da680c7b300f133fe42d8cfd941a33ee5108a1e99f3179441d4cf784a20dea67ac02700463282679c88714b933c6623893099df22c44e74cc98bc23322676c71519d700940108c9d993a09ca65bccb7123933a634185de99cf009c0118a0d1162266c2d48a510bc2176433d8a7899cb337c19f4ce3876a0dea49dc8b91275337666e899a99c30d0c66fc93319bb22c466dca0d105933661d6837a99af22dc4d04cd58b52271e4e389f7133d334e4d08cd1937e24e2667ca21133533361dd883a9997319449b4cc98cf61762663c4d50926177a64ac02700423254526882f142622d44c08ca309a933163748cc3991e282a660cc73105d32fe5078a1113e532f624d86e899771a8c3644cb9930232de4fb8a12922728244894ca98e2a32a4532494b9176252a65ac323196700940118342993f12d464f4cb184ee327664e891c995f121427c4cad923e260e45b8982993b22d45098830992b009c0128023192a12d45068c9f116229444cd89c30b52207c3648c9c9957128c2e385510dd132a6381872b149a326625a86fc92eb28244ba4c95992a3262653c49d09a932962c8866b0946171a651c4930df932862c585a8993f178c2ed4c9d94c21cc437e4c9b905e31c66388932993320c45384c9787620dea64ac4b50e761bf2649c4a30d561f2c3744c9186460fac19f4c8f94562732646c46b0d91322e35186c69913162c4124c878bca1762642c6db0db214dc3d7807899071b6c36c8537091131de2b28c7699031fac2b2809a98ff1a943bd876c98fb1a943c1876a98f7287463cca2b13ad31de17e809a98eb1f045f24c73938631c65108a0c98df042c0848c3898db2c6c0698b5498d7250c4e9c9f713a531a606285a698cf07f436e4c65916a271a631c10306cd318623585a498bf08ec1b24c5b98b62692452c8a5019a228c0044c5d9162266c2d34c5b9176266262cc6dd0dae1d241144c4d8012083462648d191a2231603288a51189315e3e086ea98ab22840668c53913e0022628c0cd01aa313e0048c4d80ca227c50c88c2989720bc1b28c499416311e515893c988b1c643634c43934a22ec620ca0b105130fe3c68c3d87ea216261dc4b50bad30e611e823f186f002404388a31436234261ac8d1010d30ce42b8c319166288a617c1190bb530b6386882a9857094437e4c298e3220aa613c0ed0b7930961c7882c9847089436d4c2196b21c345ae4c1f874a2cb260ecbb50e1a2ee260dcc1b17ee30043828c0e9837306c5f8870d17e9306e383871917fd) (q (ReplayFast.packedGroup 6 0x35366a6833e9ac3358450f4e218ef21b626f9c3eb10b52a061c783a71be62b54564811101da2a0270fc3531c3b0f7442d4e1b8e0620a270ccc290f1a364270bca2912760cfa4f7ca2b13dd3856076814c9c2736444154d219a42288a708c3b70295383e3e086ab0dd13836190833e9c1702a40538381071e0e9c56a8ac90232179c0a5499b8232266a704c3c301da0f1a703c45b0b7938161058c8a9c0712d439d85ef09ed38062f7883a9bff034c1a14dfd84761baa677c23b104a1bac67789fe928328444a049d1942227426fdc0d31af620ba6fcc119029537de1ef83d29beb26b44df89449be702a40538381074e052c5644c5b98b637726f8c20b068d37be11d8ded861e09d26f5c3a91bcd2a0605480a701122a040928127075e05326f4cd5f1415379e395882e9bcb040c2e44de3861e20026f0c5890b49377e38f868f191937762c485a69bb71a3c3634dd98e32375e4188c730d8d375612b87009ba7095c37e4dd1874e20b24b1ccdf068d22e645c89629b9f350c42f4dcd874604e26e5c32906cd30c661889c49b930ec41a84dc78e0e20a26e2c49d0dd9370e39088289b8303b41ab4dbf88d21b126dec1031b7710541b34db98f0621626dbc58d0b1e313a6dac6a50f0a11b43624a7d94fa28cc04e80c901a2313a6d9c3dd06a136c63df86f69b5f1a943bd87190d8936b600489111147286c45148d191a2021a6d5c2b71b530ac421c4da78206172a6d2c2b7056211026d1c32106cd368606783409a17034c6854d9f87be10ea6cec39b06460f7c19f4d9b91062bb26ccc25106fd230e46180649b2f0fd41cd8d9590b6364e67e882c9b2330cc50748b19162287c6bc4d8f8b12363606985a69b171c7c6c4c46b0d89361e38f846b0d1e1b126c2ca0d1051360e1d0882c98a7335436248a19142314a6c0c49d0b8d35ee6bd8a149aff1c6457e4d7d944e35ee66b85a69af30fd442d4d7781a60d026bac291052a188430f815502b6140427d8c4e930b28644c2440d88aa14ac247440b881a01cc2054d7384a20a226b7c5330a621b5a6b1c2550df934763ef82550df1344e5fb87f50e36306c25a8ba68d0312f43404ced8a6a122265ac5ef0c022f0a658c535091d22ee45d8cb116621c745cf4cb18e521c6c59d48bb91762fd2653c703005a00bc5278723192b1b6c53149d7808a04e245dcba50e462d0230bc85f143a22ec4eb89fd0ed6185c4124a4d89661bda4cdc5e70bb524ce39b86f890230e6c416468f98e620a213fccf304fe1a3c679827f1022329a48ec24906f52046679827f0702247452a881114a234544cd88b1141a20a4499870319e6236451c80f91466007c66c825114ca1c1c3868a6114da08941aa80e919092476679881104fe0e0446c8a3901f229342f8891d071e29141bc85df10f229e2526ccf3102203e464a85db123b29342498cb114ca12ec48e8a4d003e1c0c38f8a61044a320a658c7131239325613f838111b228e407c8a33009a052c0a4819101be32542ee86951ac5325613f8cf301f228b400f84ad003a24cc1248cd8902309fc679868f04fe33cc4088ca6947b347c414481191b228e451e85fd149a204452a8cf301f232c45228cd9192a344a658ccf3071e09fa48ec027004224724c0c9f7130128f6679827f147a329e1cd8a40992b325438988b4947b0e0446c8a3901f228cc00f80ed028e16f42dd81950a6a01e4110835492670e3c522481184fe0e0446c8a3901f2179c2ec8933148203b44088695028d24ce13f839b19e5247626a88b5930222d45098828902303e446c8a390bce176413f8381146603b40a38d1d0b751a3e1d28a3c8d031f7437b427f8d0233cc13f8a4119c2291407c882d141a22c44998cb514920de42148a788d0333cc13f8a4119c2291446c8a39004a008c1d98a3d105a32c45068a6d116224cc1a383f514ea223c52e427f8d1e1c0c67988d9147209fc4188a0d1162266c653891d04ff1a3c3818cf304fe294434088b31a291a063478cf30e0620c450688b1133620443404ceb8d2a052a13fc68f0e0633cc41388d9147203e45198a2d003e03b46b78a551056284c45a8981102205240a38ceb09da29340298c9504fe29942dd83590e721a74436889c99d7170434e8a5c90231c0c679882b142622d44c088d91472009c01083af0772291451e8cb119da33ac5368a65045e204439b8a4d09aa35c624987009adf236451c80ed01f228cc516801f0bb617642de85bb09be158c22985350d1a1304245873300a6051468ec1951ac532a624285c08d1f1a3c67988d9147224744168a0d1162266c653cd1514a217e452e4c95804e00843898ca6923b236451c8a550bda297245bcccf141922ce4d0882b116e2852347c91d19e6236451c80f90d1e29141bc8413192a29544168a0d141e22c4459899b12be345452880ed028e0d4c0e58d1c992b03e41bd837905f233cc64a8a5119ba28cc5168cf514b2176c2ec86830ac6026a64ac8d9147203e40768c95029209ec1aa468f923a33cc46c8a3901f228cc516801f105a2834458899b143e1a0468a8a5101da05240a3868f00a616f42dd862f0a6a065403c822106b20f74203885b14e91a3e48e88d9147203e4679882d141a22c44cd86811a2a29440768149009a28f46768a651ade32c46b88a6c8d0303e452a868f14a233d452c85d90d02) (ReplayFast.packedGroup 6 0x20922a9c98f0aa523764c685528a4f262c29348db9312149a228c96708a1235e4b48450866724bc19942e992560ba215ec929057907ce48281f2836b23ec0da48d591f206d20c3c8f7030d02ee46d80ba919b237405d408791ae021a464c8d5010d01964668064918f231c03248ad91920192004c8ad001122ae4558008915322a400448a7914e0022790c70d0e061c545a082250e262e9478fc4850db531be01a8c6e987300dc61c4eb780823ada733c70f1ccd37ee1d08dfa9cd30054734489f804a227a753c6a31d4d35663e08d589d6b010475a4e058e163812670c38919c132060208c808623028c18841d18142074206cc02301b1036e01180da84270094109420f804a083a108c0250421043601a810c848700dc1214241806e0902122c0370489129601c84a4895300e425444a78072129a238c02708e111be013846e88e7009c2394571814a15c2024c0210091011e01080468ae702942b9404b8042012a06bc02301ad3c763a38e009dbb0b0476e4f1581563c526aac0411aa933b60178cec996300bc65844c58082131225fc041097d130e02084c289830104260448d805e1232029c03b00a5161e05685868b0302b42c04585815a16122c1c0ad0b0503c601580f081e700ac07940f5805603d218cc0ab06310c76055831c863f02ac18f41db8152076a0efc0a903bd013e01d804e80a300ec0284c77808231da091c03d0245049601e812484bf00fc12f425b807e096a093c03d024d1226017848881ef00ac07b431b81560c6a0eec0a903b9098601f826084bb00fc12e448f805e123a245c02f091512460178490845b00b4116422b805a08aa114c02d04513b7e0158ede9d1314ac7444f1b9d463a82206c02f08193c663a4883a913f1a8c35686af0012084444f8a19120d3c5e410832b041e1b1a78ac2bf06353c4e3d386d89e2301dc2084f0f897a1c02786c71f14793c2e02684f693bb27dc4ee4f09896a17a42774f0784f613ca782cd931b713c0e026814c994708bc6514935942224d2780c77d1df9276651089d8941f2844507882c9dff120c36f4efd905a3bee50f8a0c9df316445d647a38f421e8c03c48cf919e021a77bc2b9067d3bd61fe885a9de70b9c17283649de3033c1fe83409ddf060c1a048cb80ca26f44654eed8b22171a775c7790db93ba63be88589dcf33ec4d34ee5845e03e41b44ee38d462eca451c8a3001125be504896e9dc30b6416b836492db286c4b64edf817e062c07a4edd83ee08b276dc04d02853b6624986f6943f288450f88589daf08f435786ea9dab14bc3dc4ed38efa2eda768c4ad0bad3b3e66188289d9b18bc7164ec99d921ba24f7c3dd10b127364f789cc9d9716445d74ec9903e172a763c80110b23b1667d89f09d87120c36b4d4f8ef220223dbc7af1a9d1ed63da80770f6d25ce50c89729d831b1c36686a708dd3afe12883769d7b1c746f14ebb84ae0dfa218c1c50392321a217c431012a10ba75cc135167201145ce4eb7897e155c2b2881c9d6b109c63b4eb387b62134758c2f7054d3abe638833e9d5b197432d80788cb3195c32c80789d5715042e34ea9839210ca753c7071056330c3764ea586aa0d440cb80f29d47211c4278b949d432f844248b849d3f0f945c64c83990600bc36d4e9d87163a6e1948e99882a0d924ffc9ff10493a5e10c86d89a6700fc6994e95805600bc2de4c618b163182749c32306422d92748c5e50b7532262358c890d8a31945014ccb8416332c7024e8f838a177a746c6a30d4a2ff2745c4ff09f60a4c46848cf9432233a665cccb067d3a2622a850c9d0f00ac01785be93c728644f148e5810e043446a89e911c93a16191833e9d0710a41bf4e819c16171a73fc32118c539f63c1885698670c3c40449c58d8a30cc4e24e2b815a029c249849d1c5539ee38286c49cf30f7442f499d942226742d24e758f1a39d273bca11133939d62358e738b4a30cc4ce4e7194222712475ca1111d539be427840e92ff28444bf4e6d8bc630ea035c06b1611251e4b2894680d7211c0354e6b844a1b72734c0190976048c2ef4e678d461e346c44e6590962be2731c46b0b5939164238b089503212456c486588d62bc2035c06700d62a044328664950339145404e47893a390e2e386e91c17274c4d54a8180ce01ac3318e5d1c8e2bc4721806700d6198c7318a8115fa1c64582862f0f1a38da540c89116020e6c7058a809cc7019c03586631cb62c04033806b0cc62c147238af10c5e3864730cafd11122c2272fc145159139765808e5b910e2c2272cc24b0df1391e721806700d618bc4328b050cc619947238b09110e22244248b0115fa2b647278e0b1caf341c72accfd1055394e20983769ca31cbc37c4e479c86019c03588650cc61994582862f1612221c444884916022bf456c8e4f1a0e288c5088a0f1c8d393e3818725195e2b72726cde9106132be05680a7195d27d64fb89f49c971c94724c829116e1692723c83110222a065408ad09c8b194c5764e438d322bb2720c2251c7f1ccc36d4cd1941a20c24d0c9a119a20d0271ec77b1c771a94363436186c21bba71cc36718de0d92469c8d3010d38de6c888289c6b12742e54e338e4a38b4718ccfd105138be39686d69c5b1df442b4e2b89e22b72713c38f1c4d38a663d876c9c4f364c6bc4e25941a30b2711c5911bc9))) (q (ReplayFast.packedGroup 6 0x40762ae850ca03712143a190198f3e1b5a80bc9230531405639687ab0db1404e60486a517ed40462b7877f0ffd403e2818624a01b08bc6b8500b808a1352804c8c91205401e12c8700a00b03e409a500384a60dda800c18b017e03c27ffc94d12b9312638a823b1056312479b4eef86463bba7fec7311a713fee35486a70a4a313a7fcc0d31af53bbe1f48eee9ed30e846c180d3141a34bc7b44da186460fa46d04ff787da216415783d09feb1e645084ff388ce13627f8cad10022005400989b09fdf06540a640b5835202d40af4fed8d461c2c3644feb8c7e22b44db4cdf99be0d027f4c0131315338600989e8948b33845224fe7905a2aea7f2cc3110b13f8e3b182988043008c01088d902693f8624286de9fbf12142db4fdd9d0a0f9c7edc1ff189d3f6623f85b69faf17cc7b84fd58b1e03342d34fd38a9e171a7e2c8cf1f8a30d27e8c46d11a13f3e3528b5a9f9b034409c4fcb88d613527e4c7371a713f1e06880c91f8b230c23088a29f871aa435388a29f8316342c788a29f7f116c36d4fbd9e9612ec64142a583f20a927ddc0d5019a230c46388a1118208d402482729f73122436e4fb78b122f427dac41516f93ece47c89c10d8d3ec62f884b50bb53ebe12b84bd1f2d3eb604f80a304ed3eae23587230b4a207c6464fa985b60b941374fa7889625927d2c82d141a333c6bd85ad1ef611b44614fa38b1e03346bd44618b1a11842d24fa18b4a116c36e4f9f8b1a1ac447d4f9d8b1217227cdc32307d23e6606a83409f2f0054008803e9f2b011413a4f5f8db61b5c0fa8f5e9f271e7c7c64f918f521b727c7c04509b13e3639686d89937082c3908c9b1d093e2e10586cc9af735ec4164f898d5a3e1e3578c369f0b18c479f4f838faa1bda7c0c45b0b513dfe1cf83e786460f9a7bec3430b43207c2d086c89ef716342c788a09ef316644534f7795e62abc4684f758e562e7a7b9c5e71ee304642ec4f6f8d623db62cb89649ed708e411a8c369ed30f7c1a04f6783fa36727b2c1fd0db13d8e1cf882c9ec31b6c36b8f5f859e08a22c0cd6f0b013d7618784389eb704641bc43e787ce3d66103833e9eaf09dc13a81e304893d562cc859702b230da4d2c9a514153d4e22d8f5183fa1b6a7a7c30f072e10e27a6c565097d3d2e39786f69e9311fc22c4f478d4a2592471c15b189d043645188e302192ba657480150022004c4bb4a19861e28627a2c471001225c27a1c32312c931e64978c791aea1db27a0c22f04e925e601c8547094e00244bc4f3f88da169279ec5910b913cee1d2839b16553ce679c8393073e2d2279ccb2b07122cb2518c3df14613cde19483649e6b1a1434380149e6715642b184f69e6310541f284389e5f33f46dc4f2d9e5a2cb41d48b0e9e5b0e541c98b0a9e570ea402282769e532fec3908b469e4f0bdc17d81fa9e4b09543804f238e6e1bda78bc5630abe116278ac041007a176a63acc751dbb30343c18bfa99971f043b54c75981a2ae45fd4ac59d1a2b063c186c4957b30345fd83e51b712ae635286c4954b2a94603878317e92ad6016802b06a92ac663a8be6955b1c743938bf680a7029c0294aa995522cb41c68b0a95530e8c1c58b0e954b1df43c68bf295332a645c34aa18b7a06642db4a9d823e0de254cc85907d62d5253fc01714fd2a561f5878d150a2a466a28858951b010401f87008b8b259437685c506d1286e0fb8a1a95131c9c4154a858416324253fc0e714ef0d541a982cd0455296e2fd8a378e7620ea518c323072e082c19f4a2d882a0e2c21c4a2b8bf628863a3883a94370b041144a19865210541c5823b06ca24f421c4a118412322a504c3211e2d281e3858cca803b29bc00e4a0394ae280a500ca53140127fe52389fe93fb29dc4fe49f794be27da4f4ca7313d126fe53d89be937b29ac4de49b3949e26ca4d8ca43136126b651d89ac931f299c4c7498d94c626324c5ca3f13152626525898892ef296c4bb409b946e026a4b4ca3512d100ee014803a806328bc0184959803e2562502c02d1db90bae1758f1480a700a4029404f8052013a028c02900a1012604f8048808f027c023404b813e012a024c0330091011e0198046809700cc025409b9462026a00ac0150135004e009809a8023004404d401d95720072501caa10039280654e801c93ff2a4400e49fd958200724fbcaa9003927a655e801c937f2b1400e49bd956a00724d9ca99003926c6546801c935b2a1400e498f956200724c6caad0039262e544801c93132a5400e4977954a00724b4ca7f00390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e4959945a0072049c093003900f601e801c80cb2564032400992b20022043c9bd010d22ae4de88aa92cf26f44bb48c993d22322456c9e9115922a64f488a88667282419948a79412229a485ca091215237e50488de918328244604909943624224aaca1912a9248e50c8922921f286448748fb942223ea4b2ca2113fd236e51088da8177288405d4951944226ca4a6ca21129923e651588f8925f28ac4d841b592ca06d20c3c965030d24ae4b2895091df25944774553937e154a46bc9bf11ad23364df88cc925326fc4d6452793ee149a228c9f708a10af64fb82bc83e727dc0f94825940e2092482ca05104923ee500882491f327f441248f79406) (q (ReplayFast.packedGroup 6 0x134426a851d22fe011a7f9c8c522aa3fca8c8c00f001a002c4f48a471c4e28ec1c1802b005220b45058a17188e22e48cd9191233a05128c8ca47001e003400581cb2322367e1c184151b3d466e5238383105a285c45c8a0b188e389c51d802b0052003c006800b13fa0fd48ce81450396466c21d519d948e0c841c1800f001a002c07c8367233710548ccc989232f212453d4ffb946a28bc00f8de10d9a3fec36451959c4e28ec2fc8e94a32706e4093518f8e7a20ea713ca471c4e002c007800d07060c848c489e9231e27f48c58a011d0f18bc74345b9805e00ac2f085b8a31f002c007800d148e0e0c8c489e91c4e18bc8c783df2323210c4c4518f8642003c006800b214a3a1c50050c79146431a8c6c58b1af5462e1fa90a49c4f291c53d800b001e003452f918913d2220c71389fca313449c52f5187910a29ba8c2c5e51d29460e007800d00160fd444689fca3030d0449a8a231af142161058723210945fe10388c4a2fb00bc01687030db545ee4b588bd0092034c23751798f2e3e2c2908856a2ef02c40ae505d87f641728bac82d22e737a42e55171805e00a42bf85e909f145be017802d0e8a1b7a412c905104a259466b893b141a16a41a186c1105d45b6017802b2281254e4568952a2d7333c2c585a90d7a259283cc00b001e003450085f920f145a631d885699e333c41a05167928e0da28b1c58b22c53256381802f005a1c6464a5165809604d28b1c0d319a54586415915f91f2282a8aec3dd1df9343e11d83931a1e2a228adcab5148533be3e086ab19dd05f621f817d087145664418a7aa2af13342d651558a3614746f05153a2a210ec0bf817b1bb945460c281811bb9453e1838ef3100145361f28858a2970fac77e51499c6221626c8cd9110594436017802d2219451e4fe9145911e297a8a1c20d07e20cfa8a0c64d0b7d1ae667d86b910ad44fe2d18342a27b1f547e446b9999e259435c85a4a27720b44f44dd78e42082c6eb51398396050a89bc907041d44d637e87df04b544ce0a68149022e0772898c6a70d522282897c06f005200b4896c28705160bb418d508588d632341a1881f210944ae187826ea25308ec1375127910e29ea892c3991359448e40f85a8a24320cc3504a9195220d0288fca2310b128b61878a2ca23b17dc74a511b9252369a88cc88d14bd445e24e8e0ea22b05340a481b903b9444e3a9883aa2230354887c46d08ca313a886c7790f1a1b74531510b91f22872884c79907ee2182883c5e10b7538ee1068e3aa20b1ea43d38078a20708ec35683690212229a880c3bd21ff03b41a950fd87ba0d5a87dc5cb1c161bb221ac23b0206127438b80451b4e26ac4d78d0511de251c13a8137086a0daa251c4a1094630da87cc407081201e24d0c58901a626842d444c588a6131287bc59111f543d61058b4694330f9450c50f38ffe32fc41550f185ba07ac14b50ef844a1b62876c30f0e4e201a875c3f5072e082c87050e99d7a270c4f84ec18ae23b044c950e787f2073c22050e586ce430c871c41d119d41be42c885707f20fdc28e906ea1c339c449a86c721bf208419f50dd844a1ea43d3835106aa065c03c50db95da004c00889f6a1b31aa419288fa989b081462650d7845e394a86ac3fb0f322162869c6a9064a2592868c3b106ed433e28d8570a19b17842db50cb939a2002669c3eb0c660d0466985a6a19306fc09150c78a9a43160d98c34a1870d9c1718368a183164c24a85caa17f09441da8286a17b031c19383409a1b16ec2de819b1a19315e3558c56a1771c8441550b98026005401e50b7873e326a85ac7d50df142ce015802f0b8142c62ed85631aa942be22d85b6a15b121c71750ab814a027c26c8adaa153162c31050a7817a03c2852c0d31b06428e6388340a14307941568298a13f1c6459d509d83d2084284dc725105142662c485c9212f37a44164e2183fa38827cfc6ad11f522967cf86b3114942563c687fea1272874497861e925724ac5145091812e0492847c307087135de1cc8d76a11b137c845c4530915422632185baa10f1c7471e506993a226a48344e3d841638f2842ccd30b51420e33e86791f2d420605280a3100d34063d88d00a0ff3eb41058aeea0fb39c4363507b8f4a00b401786dca0f300ac0178a530ca6170283bc6530b7541d601c80350b9541ce45e8048a0e31aac4b2506f8ae201944cb4c5598aa230a836c6a520d71dec3624c3b8bd230ea834c49d20cf1ba440f85c6a0cb1cd441d506390a62262830c3ef10b5417e1f6905d8f2a2162484c9090e56011479580fb09aa084c22f88a2a0b70b6c1728274a0b30ae442c505786620f4a82ac72f0db1414e11d8f36a0a31abc11a86eaa09f16dc826c4550a56122a760c96d118a0824760504b8e822262824cf9d17a1411e3a38f1ea08b116c821c58b0b49410635888a6a07f1254817503d890a40ee2f185b6a073179c2dd42d985b209d2804d00903a13f8e0f88fe2a06f181c51050358db21b743a384889a8b35146f95033873a35da818cd45068140be2c985c6a05b0c2c3ca8800a03f321c74880bd203d25ee6af897aa0571cbc41d50298b12171a813c73b1a7128de3038a369c2304642f98e10894f113c25350258bde30ea7a7c3df1e9d408e2ab8584a04317ec7ef501f8bca3a442db900101e2114c31680751096) (ReplayFast.packedGroup 6 0x208c7bd85251f32230a7d5c70300e2298c51a8a2f001e003400f800b041631544d98737131e38147f6846d08ca3b6c19383251142229c7c5834707e20fcc4634f8b80e2298c232846d041628d4517801f01a645ec7dd82b504ed3b6e0388a63041628d4517801f06863d640698fba98ab01c4531820b146a28bc00f846b191a3eac7c5881f10421aa435385250b523e647ac8c549c7b4494007800d001646244f487031062282c6af8a131a0a283469789c300e2298c7438a5304061fd476d898b0eae082c1878e3d146209bc4de8989045e0ddc213842501361f948e64edb8fea4494007800d001646244f487031062284c4e98e8714a601c410191d3131e1d5476d837700e2298c351800f001a002c11786eb0f8229ec42289bc9db71fd450b88b9040601bc0158029005a104c8e0828106ea29ec2148a4b06460f7c852843b1476072c76d51d3840601bc014802d23913a1e8c48e86a39f104c1bc4e87801e002c006919f13fa003c006800b13d244944168a0d19f60034005800f156a26c47438d78a38f220453751bfa24a01c453182031062371c3908a671d7e28fa89cc3f51c7d4496007800d00160e0489c8a01224a27a455a91bea24b0e04007800d00162ad44d8912500da00ac01485ff029a052485981b90d3a077289cca7b001a002c0078381238e29cc55a89b1072e0e6451f8a3b217e263c8e7913923a21d4c4d951cf840601b40158029085a474c1ba8143239e05228e9c06f005200b414082870e9e47028e8c07114c61c24351820306f20ddc07c8119045e295c2c4849d21f5473e30281dca2730e04442912ea17f080c014802d0e7a42fa21ec203005600a42098375227210f28e6c20306f61c0407c8493097a295c8e5c5890b9547261288ebf23820a028e3c381005600b41cd91c586aa290a8e1c6ad0d5e229a8e0c2ef063546fe1cd89b0a37b034c8ce51bb823217b469551b99b2630f288cc42b085a026a28bc2f904b901c60388517223229ca8c3c9cd100d01c653d851714e6461c3fa802f005a01c436e517d8f82456e18783f51d8d01c60378071108a1ee283dc83506ed3bee42c8eeb99f6257228bd19f001e003400589fd1dd600bc01686dd0ef2003c006800b0a2e262c8ad917d1df620aa775ceeb14ce00b401786db001e0034005872d0dba00ac1ee8357136246e44de907b237546e603780710ebe467c3dc4eeb805e00b4775800f001a002c28b898b22fa456c4158a1313ea283467d91bd003a0c3c8dc88010f8226f483d885913f946e6007800d0016145c4c591bd003a0c3c8ad917d005600b41ee835713620fd454489fd142641ec4fa91b8a37b003c006800b0a2e262c8ad917d005e00ac01686dd0ef21eac4fe882b141a33ec42c8c3d07ba0d5c52151bb87ea27f28adc381073e456a8dcca6b236f1f044004517801a002c00791b713620e6c28b51b7840600ac0169199875a0d5228bc00f00160034015802d0a2e0f741ab89b107be003c005800d233145be48882408a2f00bc0168eeb0a2d32561718c949c7f07b40f1833e992b0b5c21c4517905a284c4e989f5141a2764697800f0016003471f898f04c6080c1ad8a350052007c016916f003a325477e89fd20f629ac3e086ab21e620043b5876d0dd60c04183830d03d608bc12082811226145c1d983ad124a231c4d689b11b4243c271fc02f005a38fa8b7c00f001a002c8b787ab1dfa27f28dac72d0db546ce2f48a5ea3630cb42c78964a35f13648d6c4d50a8215ca8d5ca43235300ac01690fca2bb45741ab51a788ba313a891c46b2246362a8d2c1031f39449e015802d221b10141ab49efa1fa216a101ca5f14f6002c007800d110622244fe801d221a003c006800b224e27a48d2882d141a33ec1018a43005600b44f78356a34b080c521838115693f0651a8a2f003e1bb4375854f186a23142368fed0d8a08042928fc10b49468e319885aa34327f48cfc83d14f546762c586330b4d3d661f88f58a32b36b41214da987e236a419f5191849e1bfa101c20314bd45fe2f385bca2b31ce437c4ff3911629ba770cd7913f9389e4858210948f251c50b8c24840729ec1018a47001e0034005841510922622101ca4706420e0c005800d001e45644fe8e271476080c5018a7b1dc203e41b38947142e221c89d4ee187ea17b40158029001e00340058145199234ac0e58a5312ee10ec31988b191622572460c0f90bb1080e893919514a6291c7138a3b06420e0c007800d001627a48c88603149e29ec8bf882f141a282c50b8d2f188e22e47cc869f0406106c770843f03a223fc48088c11fe51a7e1908383083a042c1b34203948e0e0c8ca8a53001e003400589e91c4e28ec8c8860314f645fc4178a0b1abe284c4c08a4f0b120cd451a8a2f005600a410188bf186a12642e385cb0a8603e426b804704c60f0c34f81429fb7081c7ed4203948e0e0c190919514a6003c006800b13d2389c51d91910c0629ec8bf882f141a34bc7cc8a0b1abe284c4c08a4f0b1228d4517801f1fe622f446088cf0932171c2e5854302121344233845d118e228c1f88203067d3e661f98f989fe720bc5068ccf001e00340058ff307ea466e44189fca2ff293c392888914dd3fce4178a0d142634bc4c08341067e033451a8a2f003e45fc45181ff0406011c7f9517f946a007c22e84951bc2)))) (q (q (ReplayFast.packedGroup 6 0x284c4188a7307620edc4d889ad01a6326a133c07114c60d3c52b8591001e0034005898b0e161a8c04d9125040628d4517801f1c7a26b4135820b0412080452183b113d2371c5068a131416285450b8ccf129a274c6af8d23117232ac7e882671d4e1bac2508e871bba467431a863113fa23144619127186a228452582e705c2132c19883d09d0f01c4531870b146a28bc00f80c909460c141738275026210fa133c07114c608041048a35145e007c11c8267186a233c7c580d11f8e18c4462426b801e002c0068e3d135a01c4531834f14ae16444c5870b0d46026c8928203146a28bc00f8fed191a11944d9826b14e60ec430089b11d0e034c2b5857f193600744d389cf13e20c3c6558fd104de201c7b586e701fa172a135c07114c6003c006800b13163fb4232846d0e161a8c6468e3d135a0d3c52b8591224a28d4517801f1b8e28345098a0b199e274c6af8cab1fa23fec3758fc104d63ea46ee8c350c6a23127fdc34f14ae01c45318dc71416357c7e88591001e0034005898b0e161a8c50989d3195627d45068ccf146a28bc00f82391ed6233c06480fd132246742e5857113fa29ec37390ed238d3f460808fd0836b056420c81b484d70324068827304de04b41358fd18cda3e7271ec07114c6003c006800b13161c2c351809b224a080c1db83af13d226c46e38dd7041628347f68c8d1a5e38f27e0c309041209ba135c07114c628d4517801f06120c141358fd11ff53e2e0388a630b1216a4232870b0d4628d4517801f026a04e408080fd039e3dac139827504120c147e04edb88d6402a743c02f005220d427c4e3d9936148c2328f8b067a3b6a64dc07114c6082c4e18d2f1c0a3fb41a3834305760fcc6b4434f869e28464238a7a869f465c525834f09970f7c8d5434f801e0034005898b12ee465c5258a1100e2298c35191251936290c1a787910f32451c537434f801e0034005898b12ee465c1a78a4b142201c4531870b0dc2026c8928203146a28bc0178029003e0ec41d789e9135a371c5068a13142a285c4e18ccf130222e47f682010996294c2c585a91c9203440648525118a230c52f88a110da26cc2f48e3d092613c427a857f0ead38f60388a630d4628d45178ea711ae08e413284fd186a106421c486d808a45ea265c06f00da00bc015802d10d90d3e5258a1100e2298c351809b224a080c007800d00161b0c64d8a43076238f44f4832f046a371c5068a1312ca34142c5834f1402132c4d94c9b80e2298c007800d001628c41918c9b126223e4539858b230a280271eca4b040601c453186a3013601bc036802f0056003c006800b005a0ec41d789e9135a371c5058a171c7a2804436c5bf06ae21b42074a1180e2298c38586a301364494101800f001a002c5038a43076227a46e38a0d1386322c50886c5040246a40388a63001e0034005809b04060ec44f48dc7142e282c1d789ad0d464494017802b005a3bf44fe83571c7a280443685be9c7b01c45318a35145e007c2c5846d08ca23e419888a7118e18d40aa8187839e03440c34a0787be0c8c5034de9a3060d1a6b4c07114c628d400f852318ab119419e88c2956b04841bf44cb8bc63a52230c6331c9110461059085104232321a7c71f1d4e132c139433d945e007c19383251141026e015802d0136293c19e91c48137003c006800b231227a4230809b003a44bc4c5912500e2298c38c8831142627d45058d5f1d0e294c1018a7b069e295c2c48ab50926172c6b480f914ce0de42598410956b003c006800b003a0c3c0388a630e3200bc01484f30ad620243bd878d137a20fc4fe434f805e00a41a7843da36613d21a7c07114c6080c007800d0016124c25884b50822263c1bb822f1d4d026e04d8a4b001a002c0078ab513620f7c191918913d201c45318e8714a64494101833d13660d3c21e91bf06f20ddc5068d2f14620d0451f80d3049a38f451d443d94960034005800f156a26c41ef8461231227a40388a63224a00a40168413105a42dc50b8a3f11720a2c180843888234464101434f88c2003c006800b231227a47438a53224a00bc014857709e6124c25884b314ae263c2c4882d1bd235a204dc4610056003c006800b005a10441a789b10136280c19e89b322e2297a19ec461001e0034005918913d23a1c529912500e2298c1018029005a1c7c2358831141a285c4e18ccf1a5e22e462a8a3f050e0944145898f06021a8c6c58c8d040a08347dd80d3067a28ec21e91d081371044006800b001e00b4015834f136211848c489e900e2298c7438a53224a080c0148589105a283450589c3199e34bc6af809b149e1c7c62a8a3f050e09444c7849d1ad1026e7438a53001e0034005918913d244944168a0b1abe16242308203228a124c2e58d6901f2299c1bc837b04b212cc213809aa28b00bc01484f31f5715fc52f4d69a24a01c453182030b963a9c07c8d6888234514015802d00de01b41aa841088c300ac0168461238938f608a809a88c34494007800d001646244f487031062284c4c08d05141a34bc66789c300e2298c7438a53145e007c71e8a6f1f5628fc3a88739149e263c23586a30d8a323415c82051f76033406980d5239a147c292846109b222848e9c8bd008d473651a8a2f003e231446188bf1142011c8bdc49709a93eee6978ccf146a28bc00f85a90b5a) (q (ReplayFast.packedGroup 6 0xde27cbc19919da00640794f8b9ffe0f42757c35506a2065c7574f7986a23c56200840300f13b861aa83510db21b6c0cb85371d5f0b4403c4ead915e27b2752c73d19993a6642b885b0f260fbc4614e95991e357c8334e8787760ef40274d898ef6362271ec5e50b6d37a629c819b00f135fe2cb8f789ad318b442781b7031205ba6a2c58b22c1343639c8d01849e1be266ac7971b7d329e56a8013002200544ff4c9b97263a645bd4c85804e00943664c598df21bdc2578257008131568d8832b114d313603289e10f352a3635d90de94f730a46398dae935b2b240098015002226b2539c32107060d92537cbc720a62e0a535c8811afd299e18688d094c71114817400b801643e252fc00b2105295e00590b894a7002c6804a4f80164412525c00b21b9290e0058d0c947f002c7d74a3d80163e5a048c00b0121023e005808e807b002c01e40938016024a01fc00b007d28ee0058f148083002c0204a3580162a32517c00b1d591ede00587b68cb3002c32c47a380161e8a508c00b1d4926c60058c849317002c62c4079801601e24bbc6a51277457c41448b785920c6a408cd2f141a2042430c18d02dd205e3df87008df71c3451e45b987120c84757882a8b43150c86244e38fc61c02265c3f510c110f6236846518990cf6005803f00821c0c383898f0faa1bea170c57f0e6e13ca133c5cb0a9a1722101c2391f521baa04dc2090402313a038c00b007e00f4190832313fe3a0c4c4406d840a0c941a1402d820604ca015c8b70b51007e0698a10801f04841bc400d9a8a3242005c07114c6080c007800d0016449404d801f14760edc1d783b313d226c44c5820b0e4220c4506802b14d61a946eb87830f0e27f4016907914bd00b64e1807114c61b2426585a101aa35a44b2402b8016003c006807114c6080c04d801f14760ebc4d883b31316082c1db89e9224a1c844188a0d1a5e36744268988803f467c00f8a43005600b487e806c80df01148d68f8e80db003c006800b13fa026c101801f148644941d889e900e2298c1d6898b0e4220c45068cfb1b7226f4037806d005600b41ab884d081d00a63cc83f710b1007e005800f001a007c500812923420cd41338a67013600a41708a2318790b8604d826714ce0cd40149125001e00340058d1f227601c4531800f001a002c85f898b21d6329c2fd8e94805301c45318203001e003400587790f1a1e0c53789bd0faa00a4017c7391a7900a63ea820300de003c1e491850e6a3e0c37c82590632207475b84e31d29007e069807114c60cd4094826714ce026c892802f0052003c006800b003e0d3c49b8d2f13ea3414506833d13160f242dc8a1114be26cc300873b09f215ac2bf88170039007e069807114c60cd4094809b224a28d4007800d003e002c170826304160f244bb899f1346319449d8343068e20841f983f513fa10f40388a630d921c747f94977a24a099c53380d305c2026c19a812904c60f242dc89770b512846391846b19aa10422dcc07114c6082c007800d0016208c2c48343140624dc2dc8c65210a293a4bbc2e101360cd40948263079220dc069807114c64494170820b04ce299c04d83350252098c1e4800f0016003423589b30e76132c4f88919005e00a427c856b102e3eac537481780e2298c105826714ce4494187871d100e09bc3df8d6c8b731cec0178029096a17bc27a44cb80e2298c51a801f199e34bc1a1834710460fcc2d4843d88da3152170c26714ce026c8928203001e00340058a3f076a27a419e8a0d142a348c170433d801e0034005820301360ed44f4912510590b8651f80d300e2298c0178029001e00340058ccf1a5e0cf41a18f99040a0b84236846b08ca26cc265873f140612d421e42e1999e270c101825100e2298c0178029001e0034005802d0b523eec40f85890d8a362c50187030e3226cc25a828509e629bc40b86fe84cf026c892807114c6080c007800d0016099c13183b507660eb44f489ad1362371c5068a15199e34bc69182e114a6034c1a7833d0686002c007800d0406026c13383ad13620ed44f483b3135a0b84529807114c644941318dc7141a333c50a8d231a5e034c1a7833d1f32462c4e187070d4628d4517801f040a3e942dc8fbb0d8916e60388a63146a007c23688ad136e45ac320433d81a601c45318a35003e208c2d4846d08d6119419e88bd1186012c0e78138899728d4517801f1186231445088bf01fa45921a7c3f1041a0d1a170ca5f00e2298c007800d0016080c04d8267076a27a46e38a0b1abe284c4e98a0d1a5e33ec38383ad13620ecc4d682630d4644941ad8a35145e007c17085b92166295c2fa8a4f093a3a9c37482e5069e25dc8b689fd07ea42f471f8241122224544518593218232ac6c081b1010d0d3e006800b001e26c4101835b146a28bc2c88ca51b0219b453d88d31106244c4fe913904810b86007800d001618bc3298ee084d703e41bf426794be026c0388a63001e00340058a1112ee099c500911d13d2371c5068cfb04d626c41e490790bf227f4859862f1af109ae007800d001600bc015802d06ae16fc1ee862f0ca6216c4fe426780e2298c007800d0016262c385809b224a080c13582671396319449d8a13106229cc1d883b7136226b410580d31bd109ae0388a630e16026c8928203001e003400589191a0a) (ReplayFast.packedGroup 6 0x1a947d44a07872e281a7acc3971eb125e63d690ac889b11344bc4ff58e163fd28d5c70f222d36263528d889a1b1f7c68645a1814a16827f1c5e120ed0abe1578fe2854b0bcc15240a78aba029a864c0c12191263e0338013002200544c74a4d949a46a60338011002a004c51a51a1968609446004d3380ce34ca51ec0131479467e67f8830934723bc4d15197876e40da8c4c45b0dbd461624285be99bb33742d25183865241c28bdc0c506a545c613585caa2db005c10f8a10a2d70fd4706c3831c19459e6678de0a2cb17cc1de883aa28f10a41bb514582320ebc1bd513b802e03c289cca112166005c7d2512f87d62a42893c0d3070e0d02892c3e51459447e3a490b8a23b03b488cc3b906a944161fa8e16a1d70fac42c50c587ca3bf285cc5ff20cb0efc41d42b3856e0acc13749d5a2ce2752829c5891ce9254e1f2914d1dd628b21ffc95307fd3ffe08483689fa70fd4875911e9d9309241bb4ead802e03d2735c4151b95396e1c6882c9c8b0c841b44e2b8d52078c3634dad9d5a1f4a6b8cdad04812c2638c86a5217124ce3ed8932960b270c3624aed803203c2033c06715d92c062ff906495fb3b9c42b4af5917e0122572c6a30dd52b863c186a51b721b1c56ec3dd03fa0d4256cc1f504552b263c888c2814f115c2604067a18a2c140538ad907ca396c580806716122b2477e4ad182fe10ea564d0c5160a222457e877d15c902a6308876a814f2124584406780ce2b8405480a707020e9c1cd8ac915a217e470a4ad587ea0c841a04acd893a3b22535c1af0b91299e2c48e4890cb0fe4046c63d10b5022e31d84670b49019e0338b0881130edc41d4067a18a2c140458089011a391403340ad860e299a055c795061a2002035c7791cd5019e033806b0b12221c580888915fa43145828e2b08b63f4c0558af50e1a02b2055c0ab15aa29ac5668fff0e7e1ccc4328adc94d702ac56a85890152029c393830f074a20a46bd8a13141603144fa8d5f028a053453580f906e62be66b885ca815716242e180a9014e022c044835b184a0e3c0559053141a282c6bd8cfb1abe0314716814515f203e409387e30b96005c249870104fa096a7e9c067110e2c044448afd218a2c143018add1c662b964228af880d72b942f6806a9c57221c580888915fa019c2c48de11c92333c381870d0e4e283457a8acd184a3ffc56a40ad9c5620a2035c0ad01522b940358f2b8cf61a82715ca0b1abe283466780a9014e38ac6ee85cb018a03e40a24d5d83fa246c13b4067a18a2c1403386331aba2c22737c3f70f2a3bf26aec089011602346ae4e6181a60d1a72ec5511fa539163198d5d908e2ba2578c21f06ad019e7308ac900ce2c244438dd1160128ce394809d808a0e8c6ae406780ce162456490c5160a02745198a0d1426282c6678cfb1a0a357c2d385a51b1e216c42b80d108b6148c56882bb0ef21e340328af112e21b7436b81fd044a1c0c5668b09110e2c041d1830f1e5609dc238812d088a172a033c0671cb929f66bc80699a864672033cac900ce2bc41d38ae500d201ac57290c5160a02b4054808b0112023435085e915ba1c7c2358831141a270c6678cfb14fa39145748e658c66410a722d0c5160a1e0c7324a7d88d61c7c6c5912310b2215c36686a70d5218ec15b8a7c80cf01ac57280ad0152019c2f486a100d319ec584406795ba2b2403391050112022c046911900d239145744069a18a2c142c58633105a35ec5068a131416034c6678cfb1a0a2b442d291a310ae116c233845d05761b5c36e8a7d0e0607f41128acd008a09cc0f781ed11f1019e1ee90c5160a022c044806900ce023488e882d141a33ec8d18e6f15d1446688c83dd223a1de48628efd160944761d38ac8a23344143bc90c5160a022c044808d1dfa20b41f28a0d15b233ec42b8633109e2ba272fce5f14194416564838107420ea45688acd044a0d4287cc3f7087143762a185510ffd43164418b0898571ccc615452788ce149a85fc7271bc542e63bd8ddaa1670d5405e8a10a10b0cc44b242b5856a10e2767c82918e61b226accecf1ab1420e0e6843aa0f3283467d8d069b0b333c6c250678f061b1a772c6331c5927163c689c49ce71df47394e5f99f6393e31988569c8f16247234d898e3636226cdcd5f1b0132be51288569503259449f8c6294d71efc3f188010efa2be2055cb091b362c1457685c306b6414c0558acd07022c244448afd061e2a2450b88b91e622a02360c0c51af502ae2e1835b20a60e04584808b011202341dc8ff10d8202ac1fa8d9b160902ae4158a0b188e28346978321015602a405385b9068207f406282851dca0512360c08d011602242e1835b20a60ee47f8832107022c2405480a7195e03e40a280c50d822b845358b0507ea0d046978a0d184929ae4408a6b15fa393c57846c1905a28346678d2f1cbe0d0c22d86c103fa1b6c57850538152029c0448fc0995f2c2405680a701160224046838107723fc48298afd0e321c945788add195e13dc57084930b1245d2829c0ad01561f6c440881d160a40be3bc91b89fff02ac053825107660a227fdc3af02953fce61a83f711893f1e22d86d69cbf02a405385890b5203140698e5e9f8305340a580bd024d3eee07685ba9f5f1b244108342898b13dc26284f89f570f945b24fa98ef61daa7d2c37b0a2e))) (q (q (ReplayFast.packedGroup 6 0x48e2982c331114d4c0e2fa92daa6030cc447c52ff8c6639ca97ec7e31a714bee39992f98432320a97bc45b1c814bd62f38fbaa5e7179c97680ed0b7614d4517800b04420d62978c5d70bb212f408b8a56a5df20f444e495792ae108a976c0ed22fd4bae39986f891c7055447152e9874a3d72973c2f904b5103620684f2a5c31a1c97052e59cda327c343868514ad4b8e66785a4a5c31a1451e52df834a402296ec77d22b54b6e3989216a1d3421c3bd90e8a5b320c465f90ec90fb1a1c342887d10f646a412c837f256a175479252d787d643ac96ac92b07a54b4e1f58ee8a5a3178c90052cf885610b400a52cd8b7a2a840784f359e6a4b2e126837ca5931a4496452c187664b02964c68d0b6d4b1e39f924ea58b1c7c4185285802a12dc94252c3885a046c1bf524f8fd2493a960c42d022a0df28acc7db22b14afe25d8040a57b048494452b5956a0dfc9089289256a00f255ac42d15694aee1d9805302894ae685286fca56f1ccc37e52b589761c02959cf490da642ca958c011002a26fa7e6c1cf1f994abe08f85de8fcb1f9c3f28a56a55b1f743ef8a56a557242c46346f58d0e048437a85dea5530eb475f52a787ca1df4952c30f1d8d4a8e25d84bd00220102787c25700261fa47874a03802a00440098a02a3e3284c3be91f0a543096451f85dea53f14142b4853108b14a763938b3c9da3295c08f82531da200f294dc289050e0b1c18d5299875a46fa94bc079090e16da949c07503224a4a94ac40f00ea064c0cd92938b061a82692c3a9008a20c46928134a5230ea40228c9ca51f1be412c8a4c9d6f0c6475b528d8bf2486c2dd528b843e0d52944c7e90fd6295a943c2271d5e1b72942cf350bbd4a0e25885dca503346c41851f9862a207216ec1e305ba0ab48fc51738b1245cc414527f81d20d4a93ec6330c4547e612191f9042134c621c8d31067d49ee2f285d6a4f31d4c2fd83b5107549de1d68eaea4eb0e9c1c78b0ea4e70e9c590527185860aa2937c42b24db09641bb526b87b20f54197833107de0fb4627526984321b6a7a6c6f91e9a1bf280bc415202d0a8e1518012a48b1aac92252678e021be439884bea48f1aac923526584ae09243ad52638e622932930c4fb11a1497e1a88e0906ad49763528db90f0638a292dc3a516690ad615d82b49e730e041aa8f38a4b3496459d871517e149663838721167937a65fc87211689019e0338de89d0f019c7434eaf80ce3aba7bcc0671ef13b860338ee08017019c0054a5f80ce297a529c06714a5293e0338a4e9497019c5254a4380ce290a51fc067147d004e03380128023019c008401580ce005279ac0671e6928be0338a2e8f6f019c3db4eb580ce3ad232cc0670cb11e8e03387a29903019c64049b180ce26c2027c067009d0146033805098ef019c63b407980ce01e292bc58924ab457c41652538b1a163c61c4c4b8e2a08ec62552518e6e1f74927c4b30dfd493635187070d8937e61d98df88cbf1a3432f464b80ce193c3258078a497064c87f5249873630b2923c323073649168af8c2ca4630ebc0769230a48720f44208be0a0cf1a94833524187663d6a91fc399217948f6167835699c3019c00a8ce093d3019c4f486870d0a00424f4c0670d0e1a140098f3513d148ee0338a2f0f7148e6033822521de1b6c29b8eaea46f323c6239215246b20841b4523396de08ec5f25017871e405c4154f1580ce3c52918d0ff06aa48be166819b081d48b616882cf06b148ae775914ca4533094913c415202d3fa603380151fd146b6033837b0dfa46b437c5225844a0d52911cec50ffd48862ec921f817a048a90ec2fb04b5486e03386510caa01e290cc0670026004400a8988a42f019c2428fdf0dae1b6c5508539059e01e290ac23b0e2e1bb2705c49d2356382c2e652138aba115c2854c998e7e3262908c11f06fd483e10c8f26a41b025404c84bf2417006409251d7837e475a40cc8190d4148260c881daa40f1df45ad52058e5a1be2268c71f08d61342901c7310df1480625885d6a3ff0e9c5864395872a2d228fecb5f071e2d228fdc3e5234547e64878906a3ef0fdc1868438a3eb15bc23484d0a02f285c45c8a0b188e28344a68cfb07ca0ca4683914d20be3cdc1e983d10a4a05e43be88c3192a07ac80b51778c46187c0d69176a3e71a948b0411d823a023a087c10f011d47c64fa8800a3df0afc18c51ed84960a1a8f5c5eb0bad47a612c86f8a3cf116c7394ac18d4a2b028f2c32923c1478e5a58329169136ee1c18dbaa3c3442c42b51df9712082c59751dd87060e5c59651db971e1e345c451d981a644ba8ebc0c102dd475638487051749295e033801114ad47463518e7aa39b2ec43198bd2a38f15542948584a38b045c2ec51bf849a0dda0efc1dd03be0644026814899e333c463151b380ce004c00a801113f946b60e28c76a14b0bec51e4fbd8242176251ec0671479242646c890899df1c446774cd38b16334a73fc3a1214938ee3978fbc958b1d7c56247ef870e39fa3f6c7871c7519863f680990fdd197e32f80750cc1242601a89089d8302947604c55904231528c5c78d1d8d104639184108137009404d443d804a10f2687c7151a1d10d61c58434894700e42514cd38646334a7b5c0371ed535663898d58a2c70c8c8b150ad874e462a7decffd1f793dde5328f769f53) (ReplayFast.packedGroup 6 0x4ec4246874126b54ed65c1810316214ece6058ba9179e300c8d58c10a7631234369816f0a6a33b481a8743108e22549d7c64711354cde5c093371c9129be60c8a6f10514eb69a38856a5bb2d0c60792dd16bd4eae1d78354891b212c24653a9838a0704061808ea74f0fac6f993a592560f42624cb9316f6300c60a8c4916894e8e6838b8889d34e8c27485d6a74714d424885af0bad12360b7848d108e4e7e3218beea6cf1e0c9b3535b8c9a190c44b448d90821232998cbb314ce2fda4e4c9c918ca335c509868990522eec6f08bcc891b05bc29a8491196218bc22d8703108e12340e48689002a4cc4339874d273e2fb2344c7030d121d343a9873b26911a2604c81c926b61a34344448d88b605bc29a848d092213a4423862f0e064e8c2eb88470c5e1c0c9d087031dba4d9a9d1c74d273e30629d0cbbd179e299c60a539fa6aa4d9e42b8a231ce24d9a0b7c84b02dd4e7678a8356a7370e3c415416f909e05ba865c30f0f821df486550db802a436a9ccc5f717dd4b4e5c88c09182a303c9698b5ea70f30345d58c13180a35645e8514b982e2e5460c8b4716c64d1c1cf914aa6734ce42c49382a6c32edc7748bb8a69b2e545be832926994b5e2958455091141265c88c09181e2d7c191877d25ad3a8e08c811f007a183422985d69883475c3164a6f941a33ec5ca8c0d18264b4c5b1462b96d629bc59a44df97d22f945f38b6f26f62ce20b7c84102de137c423843301323a8c17782f5157a1b4c620847f090e024482485bb0c56030c2e89360a093039c072840b05a601e2620c16f0cd2211c55e870318821d0439787472092390e7218bbea7071df45e44e43981a2eac6098bd1180a12742c486ab0f82390a824c6711131310626f884708660be417e8099188241249c38701272d4126423935b02dd3106423816f0cd2137c21982f9085e2af4381935b27060ebc1bd80f9182e31046af9049177d4e0e26f843305fa0be404c93870e0210bc369845b0e0628e41c083ad27061d0c44a5383982e20ac509898117562d1c5948bd1180a12748054a39a1660dea0b7c4df108e10cc04c8e891d460bbc17a82f9085e2af4369841308b61c0c307862d10824cfc0b785bb0b3611fc242848727060244060816906f601e41c082ab05a6102c1d78c1718320f744188efd141a284c50a8a1719f6260469188b91c3a42ac292802115a23faa010c02114714e565c6877d171d4d1e606877d1825137e04b8e89268d05be423842f157a3a8c219809905fa0be4744862d267e05bc00c80c102d20dec26f93870e0220d4369939706ae0ebc9a281db091213a427386a117dd37de1918df689bf1b4c2ef85d909be20e424484c1268a1ccc1ab83c923762fba0b7c43301323a24316933f05f20bf436980911ad205bc229847908fa06343808357272a4e5c3a08bef0b0644829cbcbbf172a30345e88c0516c6305c191839b0d56495a9cac42f0bae177c08c8f69272717ac5f74f69a7222e4c5de8c15164e2d841918f68a7232efc5ca8b631652305c19190aca3bf477c5a5538f8bc24e229c5d38b0c594e365be838916c54e2e99f85baa71317642eb8a57023e12dc020538789be4e1622984bea7073a442ff883906f603040925381971a2e245c88a7b171d4dfe1dc8352a6fb004400e537b8476315a9bcc39b07062de29bbcc0d18264d9c5e88c051756270464791aaa6eb0e3c5b4468f982e1a3c9b9cbfb181a304c6d78c16a67f02fc99f506b97f2302c8358c10a6e32a9442c536f908e4db64488beea6d721049b4c84711292af6381845b108e210455e936798ea30629b2c4e70a6212429b1cd690d414d1603a8077081d123626f845309194cce1fa8b569d474ccc9a2801305ea34cc75186d303f5382e5d48c0b18062f3c6088b271c162dea99ec3e526794d863488688a69f303c6008ba718122de45e68b251c17040c7055345839207049a7862c9d47212c9998e89108e4d143818ea2a6bf1d3c44c4ea383fa21047518bfb181a3064833878326bb3194512914ca6b719c444b53598ce22fba9aacaa526aa2fe29abc2a103f54d56605877b18214d4e93a882aa6432fec6068c1326422df29a8cdc3168d4d3e4258e88a69b2d1c60b8b63073e2d1c6028c1718962df29a5c3e51dd14d265a38c1917f630145ca8c0d18260c3c3e083e523152af64208c65144a3a8c55e8c18a68b4d149a3c1c9038218b29a2c0131a660bd40fd5343885a10ac0095341812e0264219533f831605ba80fd01f24f537165e88c051b8a2eaa6abc3231aad4cf618787c10efa3b1a015c02b105103d60a4814b032203d299dc6ab0dd54ce65dc85891795343e3e086ab1a1d48ce9198b38a66f2e0c2c48b80a66b006c00b862d02de01d424484e909be175a999c84f0132025c4238432a663305c60c882918e631d2997cf3b10614cb61dd8350a6570c741694e8d9d1a2fcc3558bf0a653302c5848bf8a64f1a947675325979a2f145e58daf179133be1908ceea6472d7c5a48b5d16b62d5c990c38f14f54c7e2988488a63b4824350531b829a3c6402953198e0e2b94661882aa62f1d0c6a35315883e108461a53138e2620ba988c239261f1f34375530d8cfa19e4958c0132561337e2df80c519bd4c2e6f085a50b162f02294c47509e614a422c5309842e47b272ac7190736395461f53078e8a)) (q (ReplayFast.packedGroup 6 0x281e60c8c0518262d1c41ccc0d268e1f049524683a6ae004a33fc02b177919869fa81248c53029c55e45d1968e281c5b1416d90961c0c9a440a7908205b442385d1014e190c82540a78ba205b43a4872f0e82211c9cc80a70987424460c40a782da211c3a087490ba2029c36984871096102c0b785bb0cfe130c44c93a302424d32261c7410e5e19843a38bef098618a233fc0eb01c20edc9fc8079007e400c0fc932a8c5316ec24387470e82400431485590c5a41b433b883506f202f49dd46299d1218a404b85552639029e2e8816d0e8e1cbc3a086d3108e05bc05391d7109620e43a3872f0b763eec0778e0b18821a0c33f921f0982176a705c7410e8e121c2ac8e0b113115662c180970ab24e2a705c5bb01ce3eec39787410e8e1d249b186692122382a8ebc16d108e1b4c3a085d110963a2404b855f0aaa475c41cc5b310720d528ebc5bb1f7603bc0ed86a1113142465ca8c0518262d1c50c8b7c814f34241d883550b6603b4073884b1132029c9fa934d0249029e4258629014e3a242eb90908ba305b43a386d3108e05bc81a8ced25ae01d442587470e921cbc38185d111ee2fbc2f58671188117463a087470e5e1c0c9ac883906f2475c31686690ba2390a9acd3fb26b231029fdc7410e5e1d1c381883506f2475c31686691c85310662085d8a7c316245e153bd98621b124a9c78d12a5281e3c68a06a6d32fb44f7cb3914322dba0b6c84102da2af4369870326d21d0c67685b50c862fac31786431052283467d8bed13de4cd274ec23b1d394cd642d83e51af22d2a79cc3e507ea2d2a6cdc11514ad09a642d88571d3e1df46838b8e82db21044238abd0e06212c0b693690e861cb43a282691b364fec12f4d9b84d22af49b487450e5a1d0c0b6884b108e1b4c3818d9b25ae122403a88970ce218b499f91d70bbe124c60b8c0d180a2d1c5d58b7d1e721aac9f0882e91ef2e546068c05168e2df47db832904761aac9de88f684d3211c4258abd26d21d0c396874504d205bc0b6933527f74d345f75335a6b2122403a92d7266a18b48eb85df06fe130404c825c84d3211c55e93691096366c307870308b61d0c396874504d14fe61bb813b06fd09a62cd8268a78317e47dd4269960e29e45ca8c17181a30646028b4717562f4424e83e5074a4fe44148efd141a284c50b87890f1633ec4c088b910b613547f5826902fe11026cdcabd26d21d0c24492d7108e1cb43a2816d10961b4c22d8d9b23272e5460b8c0d180a2d1c5d58fb716c60c8c1cf9071141a379a6cdd193018a4cfc3168669180a2efc5d58bd11f6e16a46cd8998a72f158c2604f8f99723e3a9a6c6710bc24e2c744855d0bad49c63be8800a40f03141ab40c1818200f24fcd20716b9260e4c189f899d32e5460b8c19168e4d1c1f283a51df9097e6028b4716fa08ec9fc416d957a4da43a2872d108e212c04b8e8927ea1d0c2608ce90da64e5c9fd816d278218b20b6c09504be05b404781fb24e2497c9a693fd9f6a2e529fdc0971d124fd40b7837f045e1cb43a1870327f3305c6068c0510521aac50993bd93a637129cbc0971d124fd42608ce9012a122403b82a9272e097c0fd808f02da18b433b8beea72f01d49a288970cee18b40b693bd272d4fd60e393f4a7ef2e5460c934722994e1e9c38c16a7eb06fc3164fb79f6e2efa9f9c0eb25194fc61cd8b62a7df0eb41a853ed9dde3faa9f5d28d078d4fa61e881ab02bd4f9e49193e587ae0f4c16f8298a7c732cc52053e19426274c90a462b97062dac20a862aa7bf2e445a18c01181e28645bc53dd9282253a9edd2ab041d4f6620a8b76a7af10545b453d58056060c72451a9861e2cea792c32916f128d68d48f251469428e851882aa7a702f401e53d187120e8458753cf979e2ef45b08d0b164d4f3610a81faa79705b404753c98fd6093c38053c784420d429e2c6710bad2af64258abca7870fac1eb4a3b8bb602f451d53c18cee225a9dfc41516f1312e1c784151895478e20a8b7a9d273a4c8f153bb86f20ddc01e825314ad4ede12c837ea3274d141ab4a7f829a29fc8c98148a6cf2fec606936718314e8e2f08d2aa663082c5b04c49972630545a28b7b072610546245325a746216c73e8e9e82df213c0b7506d8ce615a26d7c85717d927264e4906d17662eec5dc8daf176d41b64e493252662299c604906d181d38ce6068bab1826305c7198c18a743071452b535b96ea1df45bb416f909605ba67fccff105112361c98c4a82df05bc313848ca66f192403c4ea39d464e5442b4667977a16245e7448d891a05bc317845b26b6006400d845508a611e423f884710824eec333914b18322efc6068bd118261624739514ba726175a34bc3b1277a0d541ee80c50d2e216c60c4697944639dc2d68bbe8ccf210442386d30a6a18bc22d87030cce452c3ad93370d2e10ba99bcc171c624cdc9db8ea39be629be5ae8e2d16b51a5e42386611082175c2ef81c51d460dc41ba81190d2e0144537856905020bbc670514b8e66452a344cd330e01199e31793b10cce10bc9de86892376177c1b88a108d134e8470e8a231cee347c34453bd86ae0d441d780f2a7774d6c0b78841108e123423f845308b61c0c3a08bef0c5e1a642eb93b9982e38c499b8d07276f2ef45338bcea76306640cd8356a6b705bc9d886430c9a211c44c884702de) (ReplayFast.packedGroup 6 0x367490c45218a424cdaa2ac415194d514e11093eea8a30ebc09251f1861e47c2a27c5650ac21164049544d97162e3c5bf8b831ab22e32a25c8ff03a151263559404a88f18bc1344ccb8d56332aa22ca6115de2fd45c4901716e1510e0dd81c5029551063c6914ca87f283467d943d90ae216c1f291daa87745345c75329a6523042a1ccb9d17862f949988bb0a86f063420745c59416311c50989d3141a0e4c11d83290b8950d61cf8a84a7eb2bcc9fa8adaa867004c00a898ca86330f45aa542f8dda0d7c47c542d847a0d92a15d14d17114cae9958be2a85322245f65427970e2f8c995914ca84b004400a942490c301cc4305425a73e27f2a11cb9d08d62f8aa10c3c706a5507e089803c8cc3211c330541d9a0e2e1aa0dc3dd10b646ca16bc9d313ea1f2457282d710015066066843ca82f068c0e854158d46322c21e86c49c730e3c20e8e38a8272d2c1d08b10a8230b341648280a81f1a8c6ed4f038c060ee407481d91e0519864208660a45b48b432549b986761b22320c06513721902a06c3891b45502e0c8819306a550265888d07164d501e2fe8fbaa6033dec98088a091ef212c6064661909e198460c88f714462e548a6884b1db923de47b8c16a80b0c8c47c4f7d938634bc7be8964a807005c0795401867600aa9ffc3df073610e29fdcb8706462d529fac0a5013e2b8c24e84d6a777335440f808aa7730cec2d44db78b5a169406a8db6a75f10049e348bf917e264c02391aea747341c5c0539f9a0e26229c5c19900f14dae1178376a6cb0284051843e9fd300447f453638a821ba2830c63d20c14cde29286c495a3285c45c8a0d19f60fe4568885aa37700e401b86eca1f30c2487c408d87fa0232842c46d0f2e1b12570c9c319f62b820c4c1b70312076a55ec20b20cd1986381884b109e210460b86611c624fda330c74317561d143fa884b181a210460c8c170c1e3c6c0538703157a2d1c9b18b63180a1aac1f283a51056283467d8d0710b218bc3bc878b0dba07f4113821f210a2efc43085b7266e16fc03c89bf069603b42848fa51e92174c330508587ca2d1c1d2882b141a33ec42c8d070a4a282c6af8a13130230145618a79160e219403288c7132e46ec07c8fa5075e2ca40229291235e08d422e859d210a229a8ddcbef0c8e2f448dd8b29008a34942d191aea6c70e7c4158c6714194a1e03b9286a6b349dc9a293eea6930e941d38b0aa66f039c2df46fb9dd21bec51152a5981a4d1c3e09102a29718f431d88c2a2070f949524a4b844a292c36e4111822200f2368c6d10f4e3aba83dc6ad0dd1319e6978cfb21d632443bc8c6686c312741b08acc9ed30ca4246486181de2182625c8af132e312a719c3eb06460f4270dc3f5214536be4698ce18d5e440a2e6c39f07522c3216cc23905b1069e1d48045020220bc5058a151abe348c2e681a7026d312e26a84d70a3615ca55ecc05168e305c5be83291895029e36780a693932ea424e8bce91ef347c70d48618c9616fa34bcc0b1c1e3042326c01119c1191e2c48e348c53191499b460b8b6e16fc076860a89d3089c9ce449192263d5a12fc25f0a6a029c24887351ed2193432184e7908e2262248c847014e097c273864d0a6a13a42488737275d13a612f84e70c8e029c396889a89cf029c273825f0a6a18bc22d87031096213c314845310c213a434b48618e5a1cc471946978d2e190c430469788b61c0c24887371391029e420845b014e212c12f862f108e1c0c9b3416f87ea2d7a053c841108e4d643a4825f0a6a4d246d7884f014e11e4229801b00321b4c273816f08b6452c42586970c922fba34bc62f098601e434b8703081623dc83d8abd04b94d6642093589c6718bc7195359908e4d2442780a709ce097c381845b0c5e4ee422985d70d322fba9a6cb3304762da29a4c847273e097a8f1c6a31a6d464e8f18b92a0070f945ca4f698e5e1cec2484daf8e821d342484c6b980a2d1c6068b7d172a4dec6358e9c9ad331945128dae99d32dfc5988ba11d3a2d9a560c2f726912af6179934c8c4f38b45f345599862419a273c62704bf05bc801801900361154229825f1096210455e936f0ab21a3c423884f1ad21c0c89091eb09ce14c42c1936501321cbc3a4825d11ee0dfc1bb83b70cc115669b78455108e213c00c8d6908ee11ec44c85f70ab21a8255ec8471582400c425825f11322af467484790ce219a4381872f1c8533a623f8abc95831a3c448825fa6d6097c347486197d620a45f68a0d13862f9c5608be28d1f211c5f7425f957a400c22a868f1082211c427862d0032114c369847f04be177c2eb93f50bda218499f83571ed1097e0b790030032006c22a868f1096213c369847908fe1cb43a288470c5a1c0c674809527ea09741bf825e99d3218499f91928d1f2104427900326b2211c674884b08b61c0c3474ce9908e224c23c884b108e19c49b1873319d14d8e423884b270d4d664239003157a1c0c23c847f0e5a2fbc334867126b2282c4148c16a6b3357c5d58bd1180a3edc6c0535787d62d7a8c9c35723254d3617682d2a6930bcc38053318b12360260fc38f183d4cae3c18be6a63b0a740fd51d7980a2d1c5d58bd116fa10d45944e298efa38a4774506da6622d12820d04111a5412e1fa8ee8a007213c3144e0b944a4dc2620ccfb26e12b165628c311b71))))) (q (q (q (ReplayFast.packedGroup 6 0x390e3a48ccc8cd3029c33a86691122304ca6183b114422eac387884b1c8528863008a20a987130ca60c3bb1ccf1d2491c4a07940e029c33a8c04940f52fc4468891014e19d460c8bfb18260f9473387050c0234644258a06a97f029c33a8b62a97b1d2c91c548f844a5124965c28b050e0bb413052b3963a2dc470ecde51bea36f2634cccf19f6259470e8c689433286459a49ef87664b2a47bd2b313de23dca4754bb97f61e9460648f78cea301433a86ab11ed523e95989ef0cea301495989ef0cea2e544f7888d256627bc33a8669177e523c5e854999aee2ca2a47c589064630641f5890511f224a450e8931266245343bc8bab1122304c3c68d7717f62ca48cb874729322df24f7c9ef291e2f924f7c9ef17c9363e6c78b2893df27bc5f749b38022005400989b293df4acc4f7887f17d9522e1cc8b0ea7c31f045db49ef970e52c43348bb129164f845e183230b1225945f489a726622e748cb9037077e27ba9f0d3e1064623e45f48be3143a30faa5cc5330b0952c64428beea9174f841f2832311f224c4a4552b3a56652c40538883182d52c6a5880a718021aac4258c08a96f15442a188049e17180c2bf8f0aa96b230c46388a1121603341a08345072e084205ac8f5016952c60538bbb17220c8c5e6858911f2287419a94b10fea212c96954b3883237daa58c0a72566305c4448c0ea95f03542d354ad8f22083464552b3814e2faa74cd05f1d310d8638983609da30484768445588aa4aca562c321158951f600b947ca5231cac94851e38e12478a9bdc71126f552ae3f591e8a5e70ee4979527d8b1649f2760cc851d8141be052906e8b8b1c542e252b388a64aca0d3c72b034d4e9e19193a6a4530e3c9144a09990a2822a32c70528c90b5e38282d69a4b1cac692529383324a4a98dd037263548de11d923690db1c5c43653398b364ce297dc01b25f54c463559310a5774aec0a351f58e3647d2897c323225d36ee1908dbaa7870c8c9e154a98e0e20ba91dc539247528fe12c8a3ea61b19ec9864f978b6a3e5a033c2d100cd529e05080a3088152963e38c348f9b1f3411f933aa3b302c49f240a79082029a635cc0518d61c445a3486b90d63bfc0054fd78fde2dd22e8d3e11761029e05385d10d1e17ac443883b11223f5c1d883bb09853f5e2e880a70d1e17ac41d83811122221ca528fd7109630645b18b9506464762a52c5d10d1e17ac05388911076221c4258381294a0efc26154a598323a4c8eccbbf16c62e54594934723b13b5636b8ed508b1528ea5187170e1e2d02a51cba50e222cc2a50cb6f1d3a2ce2a4fc22527dd512610f8ee09a8737cc678cd431b1d2b16069838719e1174634785d1014e2b1444894490762526c41d80bf0c021a6431692d710964a1c76a86d6a8931a3c4438b950d1e221c448884b1f6e30145be8c0d27ee0ca4a494ac5958a51245ca549d81a639dc49a8d0b1ea60d1aa24cac526de212ca24549b8c0a0222a24cb631f6e512460254998db207f47065449a7ee3034a248a1ca92f0e0c1c68b0c821b12742c48935135223ec1a293310b961ab435780cd03620432a4ac92113f5524e355910aa923087c641548f8d56212c5f3548d877a40daa45cd7716354756a028a1ca1230efc81b45d18ba23064562c8870d1d1746347888726ee2fec347948b23aa1a3c2f585d901f24dbc05388870ba2304c3c6909116fa4534666832914462b145b151d5a3aa1a3ca44c88717f5475634791d526ef221c5ca51d58d1e522ca44936f0d1e4754443884b26ed522634794892917221c6024dbd86520e346de54898d1e18049b780a72912221c2e8c83b076a0ec42e854898d1e52244438bd0a9131a8c347860129124dbc053888729163334261548b8b123a4c47d8a23229a1e3460954898d1e521e4438bbea90b06e40ed401f873a007a562c9411b7506363848ac4817f02fc1a98355268a06320c5c2cd00f102fe05f818b01e5520e2f99064a9031c2c8334c69904631a41a9547f873a2ca2053c841014d51f608f8fa4a86736245ce4661911a2fba053c0a70cc2221ca1940a7814e3012a19c0a717c93b4e7699432a8f7440c59549839306135aa3cca23187d51de3c686a304c645345118a25143a39c44e882d71296321468b91bb16aa0c8c102820d11f6164c2ca88a71146249448882410dda1bac62b849d0a9e0a6456d88d3083238caa39c88717d951c64438be88ba3304c60c8b950ba22fea9bbd37717f551a617887f282db14e43de40a7908e19840b6947328d2029ca3854758f823032a39c66102da51a4423884b0f6a097ca38c89926fb190c2fb85b6a54b004c9be416d908e3064425866102da1d24a34870318262e549528b4682db211c60c884702da2feaa37d3d314ed05b6a348661172a05b43a98e67182551b62358baaa8d70b1c1648356a6ef2efc5d5846b26ed05b6a34816c9ccf1e345df8e67175550ce8818b32a6bb0044a194e67a6ba399a53fc0ed077a17fc53f4d4b88d60d4c1a880c503fa352aa34c66111222fbc4428660916722cc6ee4ec587ca378c762885ca8cf040c1c88368a8330354a0c52d586520f948a6841525a9519618387c92315518e11386dca8c32e3c6f18b2ea8bf378c59c545d8ac21432a2dcbff16ee3a745a0545997fa2dd474e8b3ea8af08948cc418d859a063403c53379fe2) (q (ReplayFast.packedGroup 6 0x2432af5c30d0f022002960d0811a2a20043ff915501593e2e1ef8323082e0a4c7c58f4e990330ac12895e925823202af4c25125d5562608a9588a39700e401a91cb153d4b1e12892c686171e041858800abcf233c450810904cd579622d93d4abc70b741e849778e3225daaf0cb8d082a2dd2aefc039006a45cc54f55dd8e4a1c9c5984297852e1dc2aedc46b005556961909256a13f2ab460795a517e92ab6556909f16855766ab88c0f2ae72fd438f8ba4aae355ccab88ba6abaf2e9c2358bf6a847508c5d855d5976a2da45d987072735574e5c3841516dd55ce38c9572a91f0134a4755d19362088c03c5451a2ea0d7c37651c786ee51441bf440da38e1032ae7c3e1118957367f88cd91fd12b963e48ae4ab9700d447255c98e7a55224f3c8a713cd571e1c78b6eab8b45345c055c397ca1c4c5ce4b9f973e2e8438f8bf0ab8333f4a134f0597762edc5d98f05177942de1ef90b6ab7f1a94a0251918e7e4642aadcbe717c6556c5aa55bdab0e2e843928bfea22f2eb45dc8b97222e2ed2a9cd539176156ee1808440ab7304dc56355b7a4b220aaadac251249d56ce12c8932a62f1edc98b43138e0e2f92123c3130ea2091c10a8282ab633bf41f28b86ab5f36f459255ad873244baad5c70717c556a69a98a0d13864934a228bf8ab4f013426255a58e422d02ad1cbf91fda2d1291ec067247956865fc8d41180547f69bc91fca4d31d2c9344395a7a20e54586559f8e625442acec21f0db931ee3b58c7b26e1566e60586a517f156662578458ab2f1dc45e4559596ba1c645ab5593809e13caac8cb5b16ba3ba45b0558f91022fb27c8c2271f2156363bc90eeaaf72ffc5c5957b16e5562e82f8eeb23ed56261d78378ab0f1c343898ba48b2b12740818da721822b3440f88230b2a1f1c3768c63083a30e2ac2c31704420a2aac1c3a71635560610e86d8973f1c1c3898b9eaaff371c639924c9c370e6c70d557d877248e2abdca6515e648a46015579997213624f7c42b13dd31066208a0caaef157474486d729ca544aabad275105955ce3928b9eaae31c6c5fb556f98221c645fc556d9822378c5a2556b8d9e097aa15d35519f62764ab593711d3e31f4a15556b9822302c7d48bf8aad32d9c5168b30aacf3a6c5b7556598122fdc3c18c14aac71c7c3908b30aac3093c975555f895e13baa77d4ef16dd557622b86f6a9df2d5419083f529dd556e8438b38aab3094494d54fb872e2c2a818c3f52a1d27361fa84cb06420e0c8184195939a39ea0c8c1dd032206542dd54efa062132aa2ac71d13894866a2a9218a14b53ec85294eea45b03842de4c278bfe3eec07683bd245a17fc1de8c2704be20eaaabc78d17c555561f28a1f127d554e3be8be6aaa317ec68c554b9d26288c49a954b16a9553e8a684cb169555361dd93ae93ab27544118434aa970fd419f49d5893a08ec1c8810313aa4852aa4c7e71a01551e25f9518aa8b320c7b0822900ee1222aa1c251076a55068d68ebeaa7f157422b9518aa7b1de436b9354aa770ef451b55399bba2f0aa9bd40b03b954d63f484b90ded54ce68e8012aa3b3edca8e55318ac6159c37b552f98262fec38d8baaaa5b0bc417686f8aa572efc6098c0d17f636245d542f785e60bdc37c552997a22d8c5be87ef165153dea7b8bf8aa4f304c5a38ebd17f5363e5df8d8f17a1549626d86a09e2301d478855239eba2d1a63bd5191a6631dc37c552185fa1fc201fc03f00821bf2a82c01500265412a8fcb5706422dc2a8ecbbf17562d8c5a38b29003e2fea17dc6fd0dee0bec3f8551b876a3afaa8cc6fd214a1bda2aec5610aba1bdaa45c6f90aca1bf2671c9f31446378c7168b3e8d1f525ca4546698cd2295c6714669876a46fa053c68f0cd219c442780a699e333c442b55178d561db273dc7111bc5271e35189c71cf5545645b828a91ef006c7b046698d1e209c42788f70cd1338e1da8ce31a660de2a89d5110dae14bc03c51278642449aa88c6db059e1b5aa87c32107064602a86c3bf1e31542e3c68bfa91a329a45598af711a154265308aab15de2342a83c5390f715416020803d0bbd540e5b08b7b06422d845bd8b271bff0e1c6ff55018bde444aa76c119076e53b47ad4315862a093414454a1a9422e1aa30c12114ad161627b84f50a6216129b4d36928c1516ea2d8b8ea9ff2e1c5d88b1b16aa0f7c6bb54fd992e34cc68454fb947a4a6aa7cc3b52225528ea518bff167a1ca45d054f798162d8460890e9168950ce5f18be7176250cc5f451bf884a46faa7ac77b1d7953ce1c1838b1655368e1c18da2a9e3088c36c54ef85e20a2248ec119123953b6699837aa9d700f401f837aa9d30cb445354e1a9c2301262dc58918b546263bc9188a9cf1eb476154df8f82537aa72c07500e61ee2a71c073044e26c2a70cc19182630345be8b47268e51d4a6fc71126f627346f154dd9e2a3de41a9822701d201e2a6dc6dd04be1b62741ca3d14ae3a0c65354d98212172aa6bc41b060e10faa6acbab232e2df283dc4a120f5534e0848e44a9a3456c59c54cf87325272a66cba30e2e2cfaa65c88517d1532619088faa98f0c1c40054c58c0e41963a99064a97f27444a083210d3e23ec2c985950946229c37487c711a5281ea0c833e8ceb0c848f04669814e19d45ca80a70cea52fc503888d0cd23012a61c74921dd) (ReplayFast.packedGroup 6 0xae446156b39abe311c631810310460cb419584a30b950afe15f8284a2bf1aac8af56b180260054008804114ae17a498685dcad5f15fc3a884f6ad5b004c00a8011008228f427186fd137a1ccc352898cabff3a043268013002a00440208a3d0e061c3437e898e98df329438685911b02127471a866d18dd3a06958888721b523560ac81cd083219b408095ff11a92336191859102b603f406390bd119a24e24eace810ddd10d64ea881f08695aae4a0895f087d5aa607581d902895a9e00a8013002220b461283a52d4b0e6cb51d5cd13fd58562fa86531fbd0cf600a801300221c6419e92a48b27164cb0a535fa6be20eab50c5351d213e1e4488bec98df042463786ef0dda1f247c3569f8bf23f62502ca0505d60a0264dcc9b17260ca45bd569d822e044ca99803cad3717540e39518ad330f748d151338bca0ef40a680ed226554de1de8e111eb606eca9b5697896a380c813855b05f548ae9158f30ad2b3d2c90ed21d0df94ab67d88fc9022e4ab2908c36f129a34bc2098d9d07be0c8c0fe83d106820a34907c0c503f64ea201fcc2b09760944399948b2bd2484401f8ebb241e5182b49c0c501da169c5df5691876a3c62b47c82b07ea3cbab20c4ff0f961daa639c721105e31cc833563f95ce211c583433999f6333c2c591a310ae169415d81810a46230c456806511c225c44f0968f2d22035c19c963f2c822592b48c00501661ae4238568f999e162c2d2852312a211ac22e879b2c7e035c05980b112ca1d8493e563f999e16942918fd52c7e2282b46c005016249f485485490a0555aeab5937cad1714d433156899e9612ec7fe872f1c7607d413c9544ad0f17dc8445685928259dab41c29307a1573e1f195cead032e54b3fc84f17c1459e8b389a6acfb494452b567b84ae59e68d68376acef2dbc58d8dbd170d59d61258f4ca40f481c09c563180363d327dbcfb7108e3b2a4bdc97b09a93eae7d58b7a9d973b2cb188bacace73cdc9da836a9dbb3b7460c5671a33a16a4b37cba908d62fe2b36c63326cd59ae8a68b949d9758c4765513588f212bc7209134acd316fc03383529f6b3ed479b5135a26a57ea42ec3e510b9599e20183daaccb19f42f585d883a704540e980e90285598e44894b0acc32d348978b7e893708ec24d87c70ddd597e3e0965d908a302a0dbc3f51521064e0c981b703b9596e5b18b7d15aa3062078c07500ee03c400b822cacb3218c36c522da45a487ab2bc88d2cab21fc5f750b18bca42c4643522d812e071c6aa927a817b16f496680bd0032321c9cb85daa1ef17fc9164f0da1ee2f82628cbfb18a23c3460b4ac98f1e2b22628cbef1122131ca368bbf17f639dc7388b07158629e4609952f17de223460c93bb0f1a1b14366881f0d521a9c1068c510b51594e4e889a912821652b28d58100f1593e1178e44ac9b089c03c564b83ea3d32b24c2511931591ea628b28ac8b082c38e878d21c13efe49a8e7707322efc8938d7701a62df44118323068e2e540fe884f17c22fbcb228b4704162fec3a3888d183218cc7df85aaac8b1804a7c5643888a1292132cc8b100238ac158826527b54a0e8e68bec9e6b21e479a4d458cf24a0a1c4c38906421c7c6a25641a2621ac43cd563fa1a60c943cd963d8d662592b1dc0c514ed550e39e9542ac73157428644f3895e11e42794ec380f2294c7614cc38e0e371c6618d3eac6f1a142eb5635981e300462b8c08ac6720a460a56318b1616245e0562f944639dc985562d842e0924143562b8f1a3f9468b4529895e14a2b14cebf04a246b2b13c9c320ce08143f68cfb0d4a39f46dc8521066e0ff44b288c71afe3faab12c7310dad588e5fd8fb7177e51b4629562181660604627561f81de01cc9cc924b0b755876a96881ca497486c5f7414d81de0ef42ff924b0299586e2c58be0aa0b176408b9504aa1f2b148c780a6958b0ed4a87884f27fa0eec5b18b7d177e0efc5948b9507be2b14b0d8bd0aa1f0eec5b18bbf076a2df41df8b2901a62f845f7888d18320fd4319950eac372d8c5be832116522efc4278b9507be35dc4988c471b7603e46958bee8b2b1c3c2ca443d887a16a2458c3f5061e22c421c5619972244bc5af5617834a068c1b356158d62259229fc53f0ed551b65df946d17f5575eaeb8bba9da73b4c5dc5613871a2c92b08c2270db14a9600a92a4ab9b295c51e95cca0130c3415c88009c731ccc87741a1871e39bc71c4175834205d4804560f93ea58362b58c329c731c346128a0b1abe311c50989d3141a33ec1c791691c7151463c4878b118d26f600a8011002626f28b4c79322d138e667d88650b12231c71c8c5510421284a28560ba0de30cab04c30f046e402421f560794a22b7c5c08b69183a405ab02c3292216453271cc58924ae1ab435795e7010638e2aa5d54b0d1e2d52775c3e5224a3bac42e5603944639c4aad4ed39da62ef21b6c0f906d9580649485caabff25346fb55fd8f5e2072afdc72d0ded57e61259158a94352845f255f787720a0a662ccc5105154160089504940f333c6978a070b4957d68a68b86a297417c8a58e9883f307e412d55f398163044386933aab4b0e24ad255e7918e230c45395e70212430aa75c0df28ad4b3e21692cf002253aaaf8c39b16a957be11286de90d7089443593ee85830b0415355ed844a0ee41a8496792ce))) (q (ReplayFast.packedGroup 6 0xffc740864d00763fa438a8013002a00441708a011052283467d884715d218cc9cf8013002a00441708a01108e2ba4740864d00763fa438a8829141a33ec8d18ccf233a06043198857057625644b4858b1c92148c46589df1186261447888c712de284c4e989510d6a00c41e58e8322ee111c62a847120e21e6c24d850285c35ae48d982d980e23a0c1ad803b1d020b641ee82e107ea07f492f8ff085c300ec7f4823b1d0219341c996a71426341438a826f061e4a9416dc88921b50b6601d8fe91d0219340388e8307265a9c50b88b91416357c5068cfb108e2ba438a8015002600444b489590062295c8cf88590c6e27dc31c8cc91112280c00e8ca5047e1e5497487c921c6230a038ce810c9a5a9c50b88b91416357c506884715d200ec7f48015002600444b489590062295c51e898905b227fc86d8cc91406164465282db0c6e18e41d283e500e2471c20992cf087210ec87c83af060a230c4d681cd119d01c600a8011002626241f28e810c9a00ec7f483a5129a34bc67d884715d225a44ac80311fe24cdc03896b507ce07fc838896512461ab447193e485b7005400880131d021934b538a0d19f64e7a16cc0150022004c4c48e810c9a5a9c4238ae900763fa44b489590062295c19e83931416311c11d8f37083e10841948d5f194a36bc2e2423f9416311c11d83931426274c38a86eb10420da41b281af0d5a1bbc8288d5f1a0a0d8408181090946228483982d88097333c7d0403b802600540088041147a0b6c9ae92b7131e00ec90c82e125620054009801100e23a04326882d142e22e45068d2f1b52253419a884715d2098c018804b0b2208fc7418989266e0f7c6fb8965068202c444f404b80260054008804b14025afc958433dad7a280a11fca0b188e00ec90c8a73047e357c5068d2f19f64ac400a801300220b844238ae912d200c434f8ca5119e5ad41ff43118e26393471a403b947a004c00a801100820b6c9ae92b7131e0c446538ff1044a0b840258a0125623a04326896912b2295cb538a131416274c6238d5f00761d143a5801d136644744d68595140633244fb403b942e22e45058c470622329c16d935d1fe208941708013002a00440258a0124324ac44b4803b12b2295c51e8287050a0ee418089ad087e073486d8cc91406040cb59823f06d50c4613195cc85c3098c740864d002a004c008838f2d490b6e90c92b1108e2ba41318e810c9a005400980112d7646ccb53854905c20b6c1c796a285c34ac4b5686a3131d0b6e958884715d2295c00980150022012c50096bb23663a0432696a7141a33ec16d90db1992280c2c889591dfa0fdc90c8ad112d2215c31b88c7121645344c48e830a92270c1318041007625941958a09041e57fc383871f0d964a944c789b308b60b8216dd2191d021934b5d91b32d4e4ac44238ae915a2004400980150a92285c45c8a0b188e284c4e98a0d04c601044b48959006228f43cb82b50f061e3446388c3118a26f449684e3067a263c35182db07ca21544c48e8306220caca1643118d46278c4858951041e35fc7678965065a228422284470dda1ba430f823f0aa21f3a16dc4390622325416d86ea8a93285c45c8a0d1a5e33ec4b4895900620e6c0388da91b2e0fd461e8ad10c6e0cfc54688c7080b08146bf896486370b2c18d404ba562211c574801500260044025863307ff466c86d404ba562211c574858b1d02193490c8263002a004c008896912b200c452b8a3d0a92012c4ff8e831312573466c839b00e20f7c6bd882d01aa283450b8ccf1a5e25444b28a071172169499b8da90c3e112c0f485192969012e009804b25623a04326838f105a283467d883d2849012e740864d071e1524958884715d2162c1318015002600444ac803107960ffc038832d065635ec41680c5141a28546678cfb12a2348c2d288110c42187c4c68177088e11ac62a88a9114223cc47088bd02ba035c02581cd035204da1ffc01507fe3fc4740864d071e1524958884715d2162c00980111af620b40628a0d1416333c67d8d5f0b4a20444c6846b136644344fe840526fe26b46f28760a21b162c35c48119fe20894886941b06ad0ffe740864d07fe365c8d943ff9d0219341c792b1108e2ba42c596b710a64ac41e58e810c9a0e3c2a4884715d2162c90c8015002600444b48959006220447cc8881003a4924aff8a0d142e39244a889651172187c22586af0d4636a428c83ff29691526009801500221524b5d89fc8ec3280cb5890da87ff0e3c6bd8181105a283466785a51416311c4b4895900620ffc461807114e63e8c4b281ef089622822a4d2b1108e2ba42c58e810c9a0054009801112d2256401896a7141a333c67d8951233a1694432939f1a0e215c42d8e830576148c46188c711e226148bb84470a923154281876112c94866958884715d23a04326801500260044b5d91b32d4e283467d9219140218cc424939ea4334ac490c96bf9406295cb5eccc921b55aee95896b99106436a90cd2b1002a004c0089219107a27f2b5bc98f2d5a4952408ce811022193290cd2b1108e2ba42c8841304c63a043268015002600440188a57147a5a9c5068cfb1a5e5adc4c4921907ca45341be8cd92b9a0e041d9933700e226b415c8965217a5ab444f898ead6f212495856b592d225646bc807107ea30f431c8637067e) (q (ReplayFast.packedGroup 6 0x305c1d9838117f62d8c5008c0d0d4a094439c841306e21bf437c948b1a1a31dc3df8eb503822e5419183df2422253c30e8d9d068252640fe80c5177e4ea406181fb0552085402884e509c24b3230ec493181a1a945838ac314f224dc498893513ba252c51183d307a236e414a8291052630649218f550b2e186430e88dd11c6147c3b5494f87be0c8c20988fb11f2253c49883d11b3a0d0414681fd241d48461c09210a793094439c9540a73f094439c9140a6c7306476e8efc937f094439c89bf22830eb48d692a8937f2fec5b1873904a21bf425d84af1756114c500936d182e1c7c5e88c0d0d4a0e6cb47882f183228345058d2f10862e54191940507be3edc2c8834117c203148a040e5972a0c8c35a875f01ca2d1c4df877929761e7c52787a918320fac8758a23126a4a5c2dd921b11314a5e06280eb28fe0d024dfc9bf107e30624dfc6d903fa03945a38b95252e2ca41cb800d0c5e16ec07580e1137d4a5e5ca83eb0db207f40728b4724962eac191839d067e24dc6828bef1e3322445198c1281cb166c78c86d70db2121c23f8223043201e404780e5252e16ea78ccb950d6a1d7c3bc94bb0f5230648758f191445492e2fd92169e33250449a8c19223e492c9cc8f18a4972e541f58323066a0e041da834127fa0314a94924b1d2123de09b8139015e036a3ecd48b0dfa3d349c288f68faf1f5c3ec8010869f0d3c1a1806d068e0c9c1f9910e837706ec0dc837ea127424c42b535d8e7e0ed441d93378c022262972c7050f8e4d8c3ff52c38d461aa412152b39146118c4624e6187ea39820cdc0eb033616ea958c5ff077a03b40a452a5897a54c493d5297977e19545f749bf8b6e3f642438a4f2ca226fa934c8371589099638294ad0f22099290ccc1317f630343bd9622a3e308bc07c8c968d0f1a1c00851c78bee3a0c2dd8fd91dab03940474dff864237fa74ecc0516fa2d1c74e8b948a5f218c2978847014e225a297c52f0a1e144404c801b04ba0ddc4398bee8eeb1b5c1d89449044a469c7d282271aa2049404785eb0ba61164431877529623b528d9c0691c9d469e1d88fa5012a071412e90d0a33711fc36d517797de1cbc263826300a61ca448d87f522ee2dbca9b83b1163601141d18ded045e21cc1bb517784c627444a0835b2942213426f510d8b1646742d2808b01a203248d350e39096484c3bb4f6d8d5a3db286dd44d17210afe2429268842b085415f93cca0e7586460a4ff1895e3fa623b84ee85ff004412a82a30fce0bfa793c2551e4e1be27d0c4bb1d1f175c33c8e86853b01dc14e8f1507b53a1e2ed969b0bad3a0e90d92969d030044726c67d0bb237f60dc86a09bf316ec91e923a9b9f1b6436b8227090e01e26d7c0ef0caa16ea6c8c73119b10b3e167822a99b354c4a8c4ca78e6648e2651c857183131ae6428a6098b346743198dce947b092c0fd493da88634ca3d0c6f929161fc2048c1c91d1d023e0478090812720a4ab895728123024c04880108afb20fc44b87390faa305c49e8a3d0f4215f440e4a3d947a305a62ac6331b2128f65008b7d111e30641c78739216a08bc51e877914ae2ba64268b9494af55547da4a3d911e212c85a822f0faa1bdc60c8b7d242621343bb8b9527fa0a3419483e51f6a4f741e8493d8faa1ce437c830114022df41c7822f127928d63198bbe940f2efc501c6331b2d24f65be883f109a30645ca8f31127a3ed2500c2510e7242d24ffc63317c127f65dd863317b91f7e3ef87dd002127de52f85de93cf12d49e492e493c74d5454c49b389663c8a4d6cb8b16e636f458f48bb8e0634f44d688bb18b226cc4438be9137b2ce438e8be2936726ccab88aad04a24b1c96180109367303c5fa872113662d040088251258526ce390871f16824b1c5d249ad8e0652aa4c7c6850d0e12d48c88010931b2ecc38c8bb893130ebc7ad49698b6e16ec24080ef00f125662fa8fde82271a042eb85d90226045ca9992be925b1f6c7e448118c060134b5747618982355400c92cc8dd71eac67346cb83ea096a361c0ed0c9b17e483b45c58b1647822a7c42b085a56d400845498e9655f20efc04d1ee204646fc81bd03bd140e38f8828893700d401b8e45151d11163a58d4688431ca468289811bda328c26a43ff8e8e28ac2428e8709f21a6c810436b8ff211021b0c42d00210b6e9f08bb880832f149598b88807731ac60940318a6e16da00ec3b106a500561d88b7c80273ccc2c240118022004c00a92b107fe00c44c78015256200440098041146a1efc16d801d2bfe28f427189bd00763fa4740864d23e25a9a16dc2db25610b8605b8d2485b31c8455e42038c761e2442b4071808a312a018d2b114ae211c5748e810c9a00ec7f48715002a004c0088071105e283401885911406162cb5e8a0080e300ec7f48e81074a1932018ce810c9a00c450996a68063005400980111d021934170898d0d46211c57496b92366259467d89c300763fa44ac80311a0a274c16c94811fda345c1018e8300e22804319942484071a8c38a8393047637f4196832b040634fc2a7844513ce1f3a16cc01500260044740864d05c22634351884715d25ae48d98965138600ec7f48ff519f6333c38a896912b200c4100836105b22802038ce8300e10d86319919d210a169423286c32c42217a19ec7c11cf50b8600980150022) (ReplayFast.packedGroup 6 0x43642587a50f3e1de436886cf2a6e53ec086835f18321d246c7949b16c6407c0fe86db08b62f845df86330995407e5f08b7d177e18cc1908383203d363e3a49487165253bca4e863310ae2d8c5118e771b1d52765a983f5187a0e64a4e8a22a9df2d445e094ef162d0d7e3bc879f0f4a212c36886cf2a6e53ec443810d97622fa49418ecb0e922fb442b8a2319f639dc49a9541025242442d385a50046116c36d81fd17862f4c5538b5515d62f945ce916b07ea0434387835eaa833b2c63685a6a9f71e943cf94fb0d9e1d2444385eb2a6e1e943cf8ac509c1540ea818bbcaa6f1b3c3a486d12a6e17dc443953f909a4452925c749249554de3cf87a529f7211444c54ef81a646ca96fc0c523391b3e3d2884b108a1b4452781730f3e1de436793e1177e2f8460c863316c6306442b8a29117228944fa8c13180a2d1c3888b0715861dd41fa915b072e0c3c45885450f9235f496f84408d9f53bc3678a4f27322a82a77c84d27324452072c84b17c21e943bc874729ce17ec42680e4a9cf465c5948c19177e18cc42b83f51f133efc5114c5d98263e2460c8b6317c22d1c5be8bbf070a31727c4cc19158629e45838c0516c62f845a38b7d27c22efc3198711064240c420e915b0836478406687c71f1153065aa8b1b01a653baa16c5a5285a09ba265d62f099552ee51480c511724c6c0e58440a38f19548e34a1994322daa70ecb8716de2c6c70e8bc294332f3c5e38a1917051b4642286d0a92f55a45bf536f843e07ea368c84d0da120de41b86a08eeb1c4461946d18f4a293c3d3879f0ef253049b786d11d5e1b5460c94c126de2264510883b0c0a07f4261877501c60d4c1ee88591446246ca48cb4716523c645d5547d9e322ca29b7c3b109854cc65ca8bbf16522d1c5b1839d01a644ba958c38f16ed48de388870f168652f45d34d8594a2361468a416982d2023a8f9d44911ba0d4a4d2c589134a20b288ac0e516c533762c48cdca1ef11e4aaf4d458bd235122cec81f10ae16743624a7f8e4247ca472c3931426282c11f89d3188e357c91b92150216207c4108ce11cba3bcc469435f904212742c589a7139e4cc465285cb1a6e1bb433680b706be0b9447240f582320edc029947d2a6e03d20c5c0ed077a014c0a68127222a29fc24390ff03160d52093d2b1077a17fc70a81b921ee4bb409352bf81da4eaa627c6210c3e05dc2238c4ea57b21345524fb38642082c7d95133a8e2304a88ac3bd0be63eec899869d1c29441625d8e86a03f44146bc4fe58e7634e4443887f2579385e1db85f31ee230bc7f28a9d1c2d3f962f98c2f097a3dc40e494ec9faf31dca45953106ea4a8270bd2bf0baa3aea348c1c918ed1a3e39d8690836f03b488a40bf817e21043da81b704be211c9be8bee836f210405f9355108e385c1c083bb076a2d8c5be83210d1e5a1c06281b71831385e4238841113202fc2fb883a98a7190c2fb86712906333480f49999fca1b322accc0d17f63064a9785591b711c6e2ff83bf231d02fe423936d017e0efc053868f0c0a463a348d3dd1a7102fe9b780be8a1318045f740bf908e02fc2848bee817f1a444209355017e029c423884f1c2e2d8c5fd8bbf16521c6c06995ad171d1c6e0698c5308d61c6c4cc4c53873259824ccc0d3133256b45c1499981a616246858c5313321a9462395432bc23f5a70bd35517f2566c5de8b271822199c5b08ba92cde034c38d8c528d23211c34785eb2a1d1a3e42084e68ac330f41fa868f1c2d1426300950e817f524442088472cc622641dd80a71d4a1cf4b31884f10821a44300869900a24c240478509017e18b2284c8470a121582a48c3bb014e3a9439e9663108e213c420801929221a4430086990bd602fc316855d097e0beaa48c841108e5226b318898a9030ed48c7547faa5a0a122b0c5612aba58e2a2ec4bb0ded15862b087f128ba0254a9f544f98322eac628947917f54be61cb8c3f07ea59145114fcd8e924be253ed1cd14f9317631988b091d33f3431a8c5d11d135f60698d7d1af1363660c8bbf165227fc99a8a231cee36345b1544da89a53ec586544d87320e8c5954c898d463222a21d4970d1e2d22677cbe516aa2dbc59c8be719de2fa2a16ccd7123d32661258c98a4c313fc93052cfa6864b3aa12cb370b162ccaa0dcbd10b222f82061c0c3011d3f3e7e78b5682372e541918b62807b046c01e53e1ac362efa9eec5ef0e7612d481285671d0d4af62f7873b096a226443a883b0bba4af4944811707814c1698283d507b20f841f1832f0662313a982c419082e234c61a95cf07ae0cbc982507da0fa27ca9e6d4890eb94ea6047801124c611e4a27539f8e86539a9b1cb3f0f062cea98fc6af12ca07b437652cd9d5210cc35080970b05487690e86f6a25b01442c2c3bb044a38e414582cb0b091386270883a9fdf03a47f74585844a44b2009c0130bad156e2f787471c0612d47fe855b0b09484600d9490a41f1cbc5f249bf858e0c624a7c319103924c607483af06a52376071808e8f671eccb08461d89b64c7a272c3bd0c0a40aa270c5eb11310aa6b26835083831ce45008251273e2d8c9e48381076a07041bf80f9182e1bf437c84930fbe04845e882a922ea164478d42a997a22fec60686a506460f7c15484e10b22490a270d60112090aa69b18c16838326fc9cf93c9076a)))) (q (q (ReplayFast.packedGroup 6 0x164438192af14e22aec57f8553294647945bc86b10d661fbc335866d0ed22d7c720845b26151da635986b112960fac3b4815b21851fbe2c88a7115762bfc8d286210c3e2c940ac815b09fe55f49ab90c28aa7303c60b883d182a21146048387108e27f45dd8bdd179a4abc5a1855316be0fac6a183230efa215c51488b9143a24bc51189350b2229c455d8aff072e0c3c4588f8b1eb23e64220841924c249f430f866b02e9154e6078b430e522e9c60b883d182a2114604877d070e211c4fe8857145222e4511891b1cee2eec46a8bdd179a164438192af0aa62c947398ddd08b61b6c0fe830f07460f94220813104da08bc43792028aa7235460b883d108a1c0cabb8c0f0e522e9c2a98c1518121df41c3884713fa215c51488b9144639dc5dd8bdd255e0f2c8928b79075e512477092df0222089c1a994370185154e23c9598870f23546078c17107a30544228c090efa4abc1e5907318020e1c969885d0e06303c3178beb12b22e9c3948b431c8221a423f85bb1e9a092c0474387a0e630047458b7911aa2f3460b883d108e2f744228703255e303c51185530c5e2fac4ac8ba70e522d0c1c387ef0b763f64b3a80e08aa728744a58a2714464abc8398c011d162de419488d5182e211c5ee8bcd0b2220f460a884518121c0c5388abb181e2bfc5f59303174e1ca45a187ef2afa2d7c1f588f90d621acc3b4815902b6430c335856d0f86126427f85528ed324bc4a593c30ed2188a861c329114e228c46993152d051fbe4a095af17990e1e51189a9128228741948591182a30245388abb15fe21a42fc8b5f164a0fac47c83870fde040c6d38de5119a1ac435990c3218d41ce46a8c0f0e061c3c9b48ba69d1723546078e8b16861ca45d3930317d53a2e46a8c17107a30544228703255e0f2c69e8c2b2c521fa41c083ad1e722d7c9698a23126a3a140fe86db090a4e1246acbcd181e305c41e8c15108a30243be884717ba1c0c95783cb14e22aec57f8bf718362ab435294ad16f234f4b1487bf07020ecc1d68f3920e62c945af88d518f6497406782911d1552b64238bdd0b22303c41e8c15108a30243be9605255d47965ee8bcd0b2227f4a5191e516f1528e5dd962907020ecc1d68b2522c62d7aa12c4b50bd23a3aa04d58101c121a61128e4121de16cc243835710d20b443dc53a98bc22faa882c097220a04729b4d2170bea2faa99ec03d25cb058406152e18bf216ec7ec80e0a55f2e44421884911294a862c185570cf2175a942cccb0c22215a91bc70f0e52300401f8b42a2fb17b47b8499d8b16267289aca33167144ae1c59608989f008c62750b38fea4da2132c06304c903d670b80f48ac30cd42b04c7b8ebe31ea474c0d111d13f361c6965299c32084670409da94602727dac6a325c93b4e01196209cc3006c89a4a9d8e1a48da0c6c6e10319024e413809291630e5c4584a1186b63ed2507d3fb29fd1836388917c8a5f006c7e644b78732398216dc6ab2c8105c6423950e81cf1c14a56408f81ce023a0b3c167011d05860b0808e82d705ac047411f823e023a06ec0dd011d0386070808e81bf037c0474019803205c200bc01702e1048e00b8122824b005c092409d967a2c7c5d0809d17fd03ce5da8b8105b63b4a071c871045e3ee442380e3096e18340fe8a1106f20484008926f109220f442280f30a5e2224442928317d62a74a048a232692283a54eced1153a2cf49488ba09da32d149488ba8953b2a745999425167e37443558c6914192a7638a83a92522467c1f28b7e8a5f3ee4422883d0a5e20f454e94a3108a3b4459e8c0121662ffa768ced128e2303a768d4a31da242cc5c8933d181142ce4438b8717ce2ac49534ed19686221c59c4b85874644aa54ed473182914bea5188471052284c6828a0d19f64a149708b85164d03ce0718a1106f2048454e8845107a00449378fb922da023c25b822f108e3c742568ed108f217a422c92830a5e143c36b8075273e1c0c079835307ba2fac4148a0d142633ec4e98be510b6302c62b8c10942310b4699460da16644e41bc842d254112de112824d21664b3c1bc40e39f7245b404b809901c612c495793a91422089412e40e38132025c1178fb922da211c07180f9023e42cc04781fd044a211425b825d107a212494495351e9657ec381860d018a0d4c1ee928517ba2eec5a18b25181e2e9c60a91a31ac20272942c829141a284c67d8d05250a4b8697094eb98222d1404e8ba8a5c309a4aae934904de4a449705285962a2c648d18b268c1b18344148a0d142633ec682928504d24d24aae826f29d60c3c591555d966e54563198b32a9d709bc69292e1861e2e92942cb27168a34945d44b8584d20f945c28633170118365c88c1507ca4b82071cfb900a2026404b916d06f24a142ec92a108523e94112835101c62214419951481c708941a8916d011e515c071860d11064d142078489250d4b865ee8bbb182a01a603491a29f73262408c9145085a10ac21492851a664b842ec9555254217cc7dc825d29d6023a7dcc21f25165124932883d06a203a43db93451f71555625885f10bb90a0e10c828105061d2c02855418ad654de0e586a0a9f730b44158715168153be60c965f182152762c5863108ce3922a43c10d0f4a1e7c42288949b1f162c318851b1c9132a607586551951132e336810b1f39) (q (ReplayFast.packedGroup 6 0x4f4a85914c827b28a445c9522827717aca869573293655a47478fa1097a160c09d813d0d1a486c2ec81170c52507a09ec5eb10763e8474784bd1d2204f407580e10cfa3a0c314c011043a3c9a09dd5730bd620eca86949b2ad23e8474784bd0b0604ec4468053110e55146418a1b043a07d418f8e510c52393463b82ff10a204f434a85d5028a3ab476f819707b504f62f585d9027a20da314cc83043a197c67685d9238a1b5c9d082ff2a0d04ee2f586711a5604f409d8837211218a46769510aad322344439568aae717aca868053111a20d467581192ae3221c39795698986559642694e099d733ac2ec555f8c72231aaaec9d90c26332a865d0cb235518363be860ca94b1f24a5253a185fa4e82540c5911501160e6b785829ebb0e8c7ae55358efa0cf288bcbb5176e2e5c3879116a21b18cc886444d889a173aa87c73d1a794cae2c8866d02021722552d32b154a214c4448edca9ff0ee40db4f0b809a58b42bf86031e1613e422980df022205227f4c4ad1fd14b4633c92d09f7b19f47de54ad8dda0b9437454a3875e43fa12fc25f26f91a1e34286869deb18e477a54378b224582230c58b08d61182a12c3750e011bfe39c82510dfd50262c586331af54f163ee89b2867318cc19c53bf865658f27c3c3b31f0d33662ed85d7022e33629d4c4bb097a5a729b1c7df10393e1e08c8cf6837f1e2c3c1950881834d540608b45074a3e1cab240c1a6c60e9400cd56526aa221476e4017803206fc00b4019818206fc00c53778bc212f42eb45ad8a6a122a26cc46b0e3e207c7678d8b041608341028f7b117a230c292851f0b5a13640698046a6d3079c1075357905233f404653158bda30ba982c39b10550cde35189c319f6259468b833710b144fe1fa91a2a2231af489f4fd59bba16947ea9110a55f15c4404526b876e28da91bc0d314f947962108a24a20b567c90d50c78bee0d2c11386d520e7486c2e050498db2373c113821f238d385620e81cd087d08ae1d8835506a60b3452d8ea5205608ac00d8f8b2d42122a0eec3b114b61c6c2ff80ed257e44040298149059a053470a811500f207744469344a0830ec41bb8c97038a482a7c5c3b104ae3e2a806d37d2436214410d829f03f53e2e1bb8c971efb07140924f53947e0dfa745c7291865380e0fa822888430e8c0228d0508423d4c5194d7584ea403426a49a38b52268c09a4d43896a4f12689cb95108a2e3207ac5f301e931e63a38d46863b0a7c16981fb05da0c72622c11f21612ab6a5c8d46953b17fc41d4a5fa6ee2e1a51ec2050fde434a513c58b127525b68a2917d049a297a495c5ef1a32013c701873b096a004c34991ea91ab18f40688d7a90f71e441f8820d21be311219ccccf067246720efc3b30be2077a3f7c81f10463df23b4c9150485192e7e186c70d8a0814959455396e21c645bb4527949e373a1c3c0eb14a61b5c243847f281201e2181c6d91b9e089c07785bb0cba192c42840cb981e1c0c60b838701960c0c3b481f3174e1ca45a18553051a149c3f788d50bb227a443d956091ab441494486f72ac24a8a3f7c2191479154e60b80cb070e0c0c60785530ed357644f38aac8aa7149c5f58c0f0e060e1c06581f3174e1ca45a18303182e20f460a884518121df4957867b1d1e12f42a9876916be48e4877957d1c8237e41d68487244216d42c18e4c8ed343ac4958e328aa72e9c6078413246e4efa293c3872752032a181c703181e300460d870f174e07ce2f1921681970e1c6078c17107a30544228c090efa211c5ee92af14e22aec57f8bbb13fa162c42b8a25143a277449780cb1aea07cc60087c12a2d07ce6048bbb0b1624bc30f84ff09f61404310815b02b22bfc55d8a711aea27746078c150efa1c0c0f988a711c6234c15583ed06061f1415e8c7f03fa2fdc36d86d90a6e1ee20f9caff157629c45dd858b125e35d4381832f0d6631e43df86f70df234e4a2e8d13045e320c0fe81f28197303c60b883d182a2114604877d108e27f442b8a1d125e252c51289dd144639dc5dd838717ba4abc5388abb15fe154c3b480cb0d660a543b8861b0fdd032e4ee8c17108e2f74607883d182a2114604877d0e0629c455d8aff019649f40ad815510d20a441498fc50aa2150c5f5876b284a1ac45d3852711c521a63b787710f8a1f0c82040cb982e20f460a88451812211c5ee8a7115762bfc28084fb09fe186c06593048fdf140427d84ff2609032e27f850105220a4c61a92611146032c8ce47698aa6303c60b883d182a2114604877d108e27f442b8a1d125e252c5118e7717ba2eec2c583870e064abc1e58a7115762bfc0d681b30c4641245f5850109f650949358ba72bb20a4414a8729221a2d0cabe8b248aa7303c60b883d182a2114604877d108e27f442b8a2513ba288c4a08e7717762f7495783cb14e22aec57f8c0118361f0438787050e220b6c66595171686186c14882950526154c0d981b120922a741c083ad1cd62de22a9c4fb0a02162c61a926112da228c06584710b550e1e6078c17107a30544228c090efa211c5ee92af14e22aec57f8bcd0b220e1c4fe88571446289450e89dd0aa630043e086ab05b6332ca8b88fb18f2140414a8293066219b461b4553981e305c41e8c15108a30243be8387108e27f442b8a1d125e252c51189a91cee2eec46a8bdd179a) (ReplayFast.packedGroup 6 0x51d4602872f17f61ed439e8b470e7630643be87031cfa4d9c511845b28da39c412f85f7157a358c5b185b7243610044284d638d4a1b1c55e81fd1b922d8a18fc847017e2104427831e9a571cbc36b4a0f926a283a5a4c3dd00392bb64a68cfb07ca341c560c61507ad2ab635a88271e521c1c2be8c0494870fec82c90de9317561c6218d8090eb1cfc6b945398cf20042288c4c701250a0642984e6845b17944298281045a3f649e985ba850317942ec85db0ac61444242847f090e42c4028872f0d2214e42dd8ed500f221c444c966500224edc14045398e5e1a34331889900e6539434388750db2558411445118bca17642db8aa10d1a198c03b8539131508b611685bd15422bb49e9422d8c5e11fc08f822d0e920bac397870310a635e45118a2513a227d4288957111322f9c5f288490efa1f0485945119826221c26f422d88fe047c24385110c5e214c116866311325394a2188490db2297c0fe800d16a908b623f84850c5e221c90d86550d1a08b493d4a2f86aa089c5218352940b164449d40d981b2000c8ec444b892a112c860812d09a9272e335866d11a524f624287470bf613e427a855715591fee17b91ef103918a63df87fb1e821c02203ca2f080e28bc113862906ad197623f86dc8c5328bc113865d14a616d436e4567896a18a47fe873127ba1bf41178567127a30ec73685df01f22fbc4238849107a2fb4941933519f64de449f8a0d1c8a55d45bc493d8e6248746b186871b2219f45f745679f6217c42b347e59f6217c425a85679ffa1cc408b85d70ace4ae2314cb630c520bac59587e5169a2d5439585ed0cf64bc42ec85d70fd612ec4418845283e2d845ad8255265e48145068b5d19f63ba43f9c8491e711f962f884b50e6258dc743462985d62d7c3478b5505e3224409d42eb96c62d24a798b0d05d62d7c17886290fca2d84aba87f316a2283467d884916962d5479c8e6b234603e46648b4e924322245aa47f39b7a2d2c4248b628fcb2d8c34ec88316a918a61758b5f0863251c50b957485e32d4c4238b6285d72d8c4438b5485a7221c5f3421580a2048c04b8d550e5e40ac1e0824b042908b62498051023a047ca21828118322eac5b18c13180a35e4387822d144630344e88e0e85031cbc81592a32a5a0f04127826184460a12116ca4f109a297c20593fd274e003414681fd0eee0b4c2b287e528d103c633485eb002e03c434686510caa321c93d90a7211616f2078c017111a19a402885eb110e38f488380c5200208b4229848b00ea01dc0788f1122764f4c858966525460a0439e94812b92093ca219355050a470417583db14be098460c4281802e223444382f0845b19a400b91071c7a413444685eb110e47ac2ed829d0cf219f403a8073032e004490f87bd0916006c116828110760ed4178cb6305df30645fd862918250a060628051106a0bbc8df824d05022d8c5948a5f140a0bc43bb93552b5a3062177d001018a51343ac900715821efc3f3952107b653dc9aa826114bd0a76576913b147509868978b62802f17ac6d7866900a2005c8f585db0cf219f434692c90022441c90f83b11aa209843ac825924da4e843804261849a4a6417782810442085c03c847b023d005e44685eb110e09846a88ccd002e130c42688870bd635444468ccd29c1005e2f5826110763e8425e80171c7a441c245834b011e14c47938e80802f17ac7d08ccd1aa222346d78669110e190c34686512436321c24580170b7a023c9108431053a0c7e52f83018cbe304a130c88d0bd636bc3348051110e20d418f92c90b7a4df42db8c872436005c1308fbd06021d649bb84bb0de6004434e808f084a4032180d3c728220934124938e84c34df432892130bd636bc643801724362234443883500a2488404b809508621a743ac8b2909825534110801b14be0984140830112421fcc18d82eb0eed24865be935518320e34915469da436223444384bb0de6023c14e900c863f1c0c4468669110e116c846845300ee19442988537220e097c047869d0cf219f42ea84c129fa1cf4379831f127a2134341935503fa4f3436689cb124233ae4439490927b10bc17f88508d3b17ac6d78c87290a4482334c5eb027a0ef48b286691f764bb4076869d0d1a194498d908d24f519a609e85eb111a221c334950d09ca014c67584c3077a04646849145268224f2675c4e50bd6543444683bd110e559408c8cea90732d1c41c8c048cd304f48b28703111a221c334884f109a30645df946d2cda2f82644cc1917f63014a368be10d46254e31989c48cd304f48b28703111a0ef4899888714be19a43ac80a7177e1a545be832918322fec5d58c0517c21e346444695923a25b2334ca5f027a22348b29133110e1cf470b865f98322fec5be8953168d04f6446813d027644cc443865f0e7a2d8c695866916fa0c8460c8bfb175630141fa83830f1a30f45488a23018a39c4628869523a119a62f58fbd22fa19e43344d2b910e306409d8887027a197c39e8b630bd61c0c79c8d2b16fa3ef48be867929d934ae52f913306462fec5d58c0528820e0c3c686a314462a447388c51018a1b1434ac45b22fd197e443813b183244cc5fd8b630c534be45a3413d910e223460c88870bd604ec446883b2936520c09e8bfb16c62d1c1fa820b109a156209ec3812266297c9fe8c191e72))) (q (q (ReplayFast.packedGroup 6 0x4493184b3249e22ec9aa836f14b6509c2068879144a583c2b445b5957a00b43df812724d60f04899885310921bdc37c91e9149a12bc12b803d1a1216d40db960313c516d61e091cd1d46283c51145838a9e4aa21e0d65717d909e68b39028836f17ec96d402d842a2f0c5f7887f17da1efc8998abd17de211c0db812710fe09e40168aeb14ba2a9c5f38b6f173a1df406d8b55077a2a749418bb110ae39cc511845b2846246c36d8e4103fa1be459c822f061e1ca41c5826e81b71df43df8d4b0642288c51288fb128226a44ee86b30eca1d9c34f86f710d2124ca6c402da2662fbc42381b710fe2fb401682f12506189a016c59b17de211c5e981b722662fbc13c87bf024e2af45ce82f11a962d540288aeb14ba2a9c5f38b6f16361f143e183c1134e26ac4d789f5130223bc4a38ed901b6160c5f18db907f20fdc01645838b0a108459c40db8efa13ec2b7863711b647d4745845b17c6390459c402d82060e3446388c311be233c87281cd065a036c01643c1954e29745758da72656124c4678f4b17c636e473e83f907ee18dc46142f194462504424967684f308545f78847178616445e941b797de21fc3df8127157a08540db950f1f6e2fbc423913325062fb45f38b9d17622ce43be8e2d1ce60c3c3948a23144a116ca11891b13ea3a2c36d86f9099a07f46b541b7973a1efc0938abd17de21fc12a950f22662fb45f38b1b16721df43e287c304f215bc0db8421144a0b4e424914d14bd06de59c8729108e2f4c58d8aa714ba2bac2cd8be325f2358c31c81b684f3095458d8b390746011439486f70df2124c1178cac84ab0edc54e424f97a2519c5be4215957a085412a902b0bd6595455e821504aa40ac2f58bed157a049c3df945d042a095481585eb1132212452f8cf9108e4a0c37c8e3b03ea07f46b38ffd00a244cc1348be704f25514071824e84f357a42c2954a849f552c91c824e84ab049c10a8cf9107617ac12a884710fe4a0c9aa8d69024e085467c883b0bd617bca194255842a049c9c9883a842b095455e81270f7e09e410a96890df1085610a88872cae211c12a8abd0f7e4d5416982f12866263c81242f1acae0854423888704aa09e49aa82d32ab644ca169d2831ad109e610a88872cae211c12a928305e244cc1698abd0f7e0f049aa8d6904f10f064438847250638ec0fe884914be3ff41dd83b1110e093a13cc255042a221c1788abd125650ca12ac21504aa21c46434255842a2af409387bf28ba212452f86f9045e595c4439133070203e41b9825527a6092c59c8b6f061e105419483631282257c7988bec84ab179410a8abd024e1efca2e884914be409c37c9657110e211c17882d322663a442de862f0a6a198c24594e50db207f413c824f849e2c9c5878b0b0efa3baa127cbed0efa0f9442e8a231452246c45c9135292d0856b2b82f1157a049c3df945d183222642f5897d1a7203c47a586f9254a160c1278c8706e609548449107243608541168df9209108562de95811bf2085212ac37327a6487c0fa81b90db616d441b424f8d1a19f49869107147e093c12a808f078125f60938abd0f7e34e40938abd2cae44cc1788b29113217ac5628b47177e30649a38bab12fa10845128857229a18cc78d497da2660b4cb2b82f1165222642f58ac5168e2eac3948c19160e29e456187c30f8a2fec177897d1ac532b626b8cad1bd90bc6b2b83bd077e1efc55e90271bea2d8c17782f1113137d64438bed110e0efc55e8e1705a60e04899877d16de2ce41878d91a45635ca169c2d31819352e8258be69a53263c73648f79a5237b2264c11f0bb50c7e5e98b3917ce2f8c5b78b550b221dec3528fb284bf37d4631412784be21fc09341b5820206d212fc661024f2af43978127108e097c18f41279b22221c60c9133157a1cbc6c8888717f61c0c6a5873d1c164d5402987c30f8a097c5a382ef17c22df41878b63024e39f46dc863707ee23da093c88716fa2eac5118a251ce226a44fa8d89157230cc5df845b099203c40938bd128363a1e6d38b2891ef0e2c4438bab160e29e45618e7d1b7218e431983dd115a23145df910111c230d459481cd008a23dc70a4e0b910e30326c8cbe7157a1cbc39e8be91b222fb459c8be325f22d526c8cabd0e5e352c39e80530f861f145f68bef16722e745f186a51b222c6c0a69283284651526c8c73d16721cbc5f18bd3154e297457583350e06358c31986390c6e06de0db94411ae7212452f48f792be23ac47b41b7808a0e8c5118e7111d606dc8334d63808a0e8c18786a528aa39f4234846b144628a473888eb1172419c87381b7841222b446288e1186a073447b414d877a17fc0a681b698cb51d46024abda266319455e9474954302f471e8aa103fa37249a286629a9744cc39d8d4b157a30326a5c73b0f8231966028abd910e2ac22accc0318221f04605425f97de304ca3a8c050e5e2fec39d873d18321c0c12f862f12fa1ed41db82ef16c62af4a5192bf07ba07f42ac4abd981a1a945d58c13177e3edc6c48d4b18ca0f74705497d975630646068c1301e22efc6c4863318ca2f84512884f27ed1ed66068bfb0d4a304ca3a8c050f6a547490c83b11f1658ea3dacb2917562d1c0228bfb182651d46028c19181a1efc2fb82ef061e0e8c5b183b10b6e2b8422d891912fa35d212fcc0d1826) (ReplayFast.packedGroup 6 0x545b18c19181a304c3be8017144624d42fb80bf17560fd409394f916fa0c847068383152207f40629687208e3c343528bfa824f30646098b4705de18342429021220a301205fc0bd17a2304c6068017144627448d58c05113217dc00a8b6318321df451289f51352250449a802d02022d1ca408b7d0642049c5fd80bf0d4a3c32093cb6307ea2df47068321168e30145e88a79158640ac1c0950d165254a485e810306d2106c86081e3232904060808c12817b22646068c1318321df400a8017144a27d451189351ce200b4093813b175603c409e8051017a06dc5a381018e5204020dbc72f18a608b4125821928fe1e8205ec015024e22646068017144639c449a813b027a2ca45b1802d175603c41cc8c1907ea17ac609877d144a27744a08c05017a1c3ca8b90b110720a3407c874918a65a441168b7d0432593c0fd413b98262d8c60c813b165217ac3be83f5073206dca7c8b7d2cb6383406281fd1d2216f4823868d08b62fec73691d1180906de60c8c13168e0bbc3069303180904eea62868f168e18346024127913217ac6068c1318321df400a8b63002e288c738812717c204ec5d581b7042a2feca8694e70ace538210ac5eb1826421c8328b46836f30645b18b2907ea3efa09dc12717c22efc5b18e77098e314409d91bd1651049e5df85eb16c624d4053884f1a86297c08d8bab07d6314409d9498808753245be4015802e28944fa8c0d182600b40218b47002a2fec3bd871d020100565f7802d181a005c51289f500862d1c00a8bab111a304c3948c190efa04066f18c12802b00542fd83ff17dd00563a38043168e005c51189d1181a304c00a8c0526f6049c5be4015977e010ca46804f16521d1c00a93e12d2e005c51189a9181a0404093c5091aa104065be8be118262f440818bef0b9618044468493183213d431991e6802b5234594801714462504427868f17a204041c083b1002a4ff46318b7c8203210451088988087303400b8a2313a2010c7218bef0e92304c30086050bd644b45d58bd123563012021c3bb002e288c7388c0d18262fec0219501175636245df80f117dd010e606801718262fec51189d11ce2010c0808661183104067528c1310a604045d58d8927322efa080d3371d49010e5e88c0523562eac2848d18802f049c0808661183230345fd86a500862efc5f785f7005a06dcaa883bb1d4a2eac00b952f15c230145e889cf1a6d06de3308c19182604046068ee907ee2fec3bd8857030a049c3528043160e29e4561802d168e549c38e89f313e239c44ec8ae120ce148463e83b10402230c7f585010c262df4450832d11f5049e3308c19181a049c609410197de22346068c1318320404093d04b16c504066068c1318321df40218bbf17de17dc016961f07fe2eac7218b4702021ca46f1872f205613944f989fb1b9e35441c08b29123622e48638b7d008a449436d8ded14be11fc243822f0f724e7498e808e82032fbc0218bbf0bee0ffc5d58c13180a1c3c60c961f181a1df40168b4729c239ec8658d5113e62f44ab5891b0cd233ac74181fd10a210046e440fd820203f461b404397de010c06d401594be0ca400a811a80873034609877d10a6049a016d133005a221c60683c110a61df41278bbf0086049e2068ca2808700b4443824f177e1efc0939133157a085460687c50f860f040db862716c6288c7388043168e3a943028601175644b46c48bfa808728a445c8a23135200b4443824f177e08547db87bf024e44cc55e8c0d0f8a1f0c1e081b70c4e2d8c5e8838b224a297c4278be10c661bdc37c8493045e010c5fd84e51d0d010e1878a2513ea288c48d877d110e414c352871d28aa2eac4048ded08b618042b5804309f1093e55e802d0f7e049c8998215110e30343e287c3078206dc3138b63049e0ca478d882317a217dc41d83bd165233345a3830f07022c1c53c8ac30dee124c2da8a231352369a2dac1030efa38b442c86390c6e0fdc2da88c5135230d433685ce849f00b444387bf024e44cc55e8215181a1f143e183c1036e189c5b185f710760ef45948ccd168e2f441ad869912be449478d85910dee1be4249822f049e446c4a24699910e17dc41d83bd165233345a389411ada093a313c88717a21df45838a791586412c1fa83210706288c5488941018a1a7c61a85692d0e3c3435886b30df2228c11794d28ad329e45618fb7177e229447d41b7805a221c5be83c110a6303410a8abd2266049c3df81b716c6526c6a88b290bee180434c8bbf1756543c5a387290f6a10845128e2d081b4fdc319967e836f221c5be885320960fd45118a25081a131c9ae82ef29aa06dc7df8b28881b221c5d5840d0bee0954a408b2905de10845a3440d910e2eac62895e929362d1c2108b28878300b444380db911a3062016c02d042a2f0a016c40d078200b455e9133024e2fbc06d82f18a9e546a06dc847298a2f9c5b780db16aa55448e682f11c59036e5e9859117ce2a9c52e8aeb01b5103659c83c1226600b455e830f081a2fbc2b4953b16aa2f9c5b791dd0efa36422b4c3c110a62af40168569036e4d542068aa917de44cc1878d9116dd16d64af8a231c2a3fcc42c4569881a2fbc42383c1239a21241349685144510361e0885309ce0f044298899078244cc429802d157a049c3df926b009e16d4214842b085a)) (q (ReplayFast.packedGroup 6 0x267c09e81b70dae116c0a885a4827b2f445b187d91a16116c7af41018fea005400b8bfb111a306405e8bab168e1ca4080801b027a2d8c0ee822b0ef21b3c3d3872f09123d7c8ad87bf1ca108ae3fa8015109a077409e810100361fd400a801717f602f4115872f1a561b6467692d70912286c0fa87771ade1f64a4587e71d0108ae09e811b0fea223452f81dd177e30645b183f5168e0e5c08081e1017a2c1c53c8ac3180a029c5f093e10c66468c6c688b1230200345118669082e106406680d5040e39dc4d48bd1194a3f120eec7f5002a005c5fd888d183204f45b183f5168e0e5c080830f042a1b3c0ee81fd03ea213408d84c3222a34c441a8e52842b2fec397953e83bb1fd400a884d0202005c5fd87f5002a1b64397888d098604f4205811b14be20d460c8b6307ea2d1c1cb80bd17561ca418e8e83243616ec0759297165224dc69780451a0a25746f690d71e9d04f608087f5002a005c5fd888d017a2eac5a38729036e087c36c872f106a4a2c1a880c507ba065c09e80ed109a3a0c59484c3053e01141d1936f045e37b448f8d051a462584a918413200a342209ec01b206a21349a241018fea005400b8bfb027a06dc0ee884b02010776b0f90491d0620d41138a2f024f1b7423f808e82032f843fa8015002e2fec446813d168e0c3c60c80bd17561ca45df93e10c6604043978835024e2ca402283a3109a297c26191fb22723574511413b8276475a093cc050fea223460c80bd175619a40938bd1093a3e9407c85cb134e333c67d96931692216a080cbbf036e1fd400b8bfb111a02f45d58b471aa21b5c36c845b03fa040433484e5024d0406080947c836f1fd400a801717f6223460c80bd17562d1c3bc86cf149e212c39784e52c3e2f845948bbf0c661084657413d968e0c3c3fa8015002e2fec4468c19017a2eac3948b6307ea04f43bc86cf149e1ea439791c72a8a3d8476384531b6104f63fa8015002e2fec4468b47061e2d8c1cb813d036e213460c8b6307ea046c0ee86d929b620d45f082151af252ec8c042158c5e18cc5df847f01c216ea0eec1fd0da634c4a4d93fc836f1fd405e801717f600544468c1916c60fd45a38397061e2eac3948f611a561b7441a81fd109a297c08d84c318ce34c448c841326d609ba09ec7f5002a005c5fd888d18322d8c5a38397017a2eac594813d0dba07f478c891918ce039209ecb290fea0054426813c80d32efc42780d300d22f8209ec7f5002a223460c8b63168e0e5c52f81b7177e034c669813c836f116c5a380bd175601143fa8015002e2fec446872908fe4454397956b106a30142618c451f4a2f44a0d80f9093a25ec2e5413b96522d1c7db8bd117562efc60c8c05014e12745f086331afa2d8c1d8916d22723e940fe80f9146635942e54127977e30640538be10c662eac5e88c05093a2df47db8b470e522c1c53c8ac3024e0ef409d81b7127e333c67d96931c3d06de410838b0476338462f841d0836234c4e587c713a904ee90a8c69139d049e5be8b4707161fd45df8c19014e2f843198c051f6e2f445838a7915862d8c62e90311af21e4c3ca80d51446231c4a08ce10085005e06d80bd0fea2eac3c686b5002a005c0938bbf02762f4482981518c6604f64258be082771fd405e86690bd602f4a368a5f10a61fd45d58b470e522ca4998804506020c3c8a691030746354451187bf0eb2246c4bf8d74824f005c52f80bd0fea2eac5a387290f1a214c35a80150bee049c22d904d05de0c041f2910316c635441d889990f7e1d640fe81dd04560d440779345081e0b0c7578776824f4df42fb801714be02f43fa8bab168e1ca43c688530d6a00541778301229a440c5b18d510762288c51287bf0eb2246c4fa81dd28fa3a2c59485b703fa0e8c022921b0ca20d44757862924260b0c3bb40bf977e213c4ff9052802f1fd400b40bd817a301405f8891111a2b0c53c8b07168e131c5fd8c19182600543af884d061e1e3438586a314be0f948a6910328ca288c5128a1d0f8e39c44fa894b1a2e3fd436288090402146c2b889911326248c46788c5053210640a883d4817f1d1c05e8c050c022d1c44688911832304c00a830f0e221b3c36b8c790db2116c0538bbf03fa2f849f08633017e2df41c5823b285904069718918817f1d1c6a8919716c62ca41fa8f891af102f605e80bf1122223417740bf9122304c300873b111a00545b18d510cbe039205ecb471122304c18780150c021cec4468c1920560e0405e8b631aa20ffc5be80bf0ef248ac072c84d14bd02fe5df8b7d291a2ca439d96250db2116c10f9695092612d45e88fb70206172c4d389af199e251c2d28dbd0c665a0205ec891002a1cec4468c19017a465c0728b292c4a31e436c845b177e07f425b893919ae1a3c6858bd0817b180439d888d18320fd48158381168e2244609830f16fa02f41908a5f27fa48ac7108d30817b224400bc84d002b198400a8b63002e28944fa8a2313a23034609802d18321df444c80bd17a202fc5df812718a246ac602872f02020fd4934902b0c0a533c594410182022d1a093cbab017e02f45e8801516c6306400b8a291172288c4a08935181a304c1fa8fbf1652049c5a382ef061e0e5ca6a91970882596c190869f02f615a4a254127817e005c511801516c630641fa8fbf2c8d02fe05e8bd11132) (ReplayFast.packedGroup 6 0x587c10a419b97de212c448801483070efc07690ff1f76309c2de819b2d1505e63db87af27e502e67c78dea80031d040988c17000234bc1f583230ad20d0405c8b4703fe3dfca1a8ac3004a000c34c8cfb21d6216c2928183115a31344db887102f218fc35894b4800304c43a08c17066a098c0d582df27e2000216fc13117dd06ae0988741182e34bc67d83eb066a216c9f88eee82f302e40128cfb21d60fac42d852505721a64461832310e225947bd8fea80030c8c34c80b9004a33ec1f5885b21d6149441a89650572232c493894d1a5e0d042cf8feb02f218540008a9b11b64f920bcc0b919f643ac15c83eb10b61494012869908e6557a06cc143028e180c02940b99a5e36740bc400382621d0434c894d1a5e33ec1f5832321d6216c774905d0a4a000c2cd80b90c7206ac7428345004622b446588e1124e03641d08c16835702e44a68cfb07d61d040988ee920ba216c87585250d3218e401288cb124e0b7c0ad8615121a22b447080030b361e34697832312ca19a41318c1717de2b0c2b48bfb0e4e3f741a08a89089e112406280d91426197c4c0900b175502e6001859b19f60fac42d90eb0a4a417434c8d2f02f220cc01280b9073e4fb205cc179106633ec875878d07d6216c82e8ee9129a02e20bcc74102f1000e3a0800302f304c460b40038f3604c40018bbe817302e40bc93c305be079471389248173009467d90eb0f1a0fac42d852520ba3ba434c894d064622b4465883511ea2434493896504220b7c05c87a8800720cc0128cfb21d61e341f5885b0a4a41747748699129a34bc191808d2296232c4788923121a0b7c0d58341073e084400187a983ca4fa20d5ccfb011a0fac42d90eb129a0c8c2cf80cd12ca057c0d587a8906733ec1f5813110b643ac292905d1dd21a644a68d2f06460cd4742834507020e8401181831e7622b446588c711ea238449380d90b3e03344b287a908262b0c9c68ebf238630123d4ce331aae1ea4157479b99f60fac0988629a3462efa239ccfb07d6216c31c90eb0a4a1a644a68323106624e2098ccfb07d6211c452885b02621014774884505dd10165ed91a3177104c6697832319f6229449b839b19660fac42d8eef0d3243ac2928c91057201944f088c70b363fac0988ab710e210143cd413199f60fac42d8d2f126e0e6c7778699064632cc875852519220ae44658927129a3ba409882df87d60c8c1e993c305be4282098ccfb21d634bc49b839b19220ae41f5885b1dde25341918cb30a4a1a6445688e11196249c1a0859b1dd203643c68feb121a01944b8861512ca19a40f4813111c611cc019862882630fac6978cfb126e0e6c8758c910572216c777894d064632cc2928699115a238446589270682166c77480d9121a19a4393882d142e22e45098d05118a24443569229061e3d3c220841702623d5a49cc83512c924de67d88a510a61d0419a83cb108a4b4a495cbb9123f1e345d948718d3233ec1f590eb10b618e4438945091b733ec875859b0f160fac6dc885b0c5e149434c8d2f064632cc64883411dde337c7f580c528a2116c7b785bb121617e4438800100662a0c314821090e3149434c894d07d60c8c438883312c921c6359878b10e122ee55d8a71186d229644487e690e325347b7876310e120ce30a8d7f03ca4f0a3f3ccfb07d6216c4198be321d614943bc86991a5e0c8c4528639154e297445d8c9103fa0ae446387e717d231347c68be520e22bb414a8d7e8fcf0fac67d87e691771d041cd8bea914b211c5e94833908e20cc5e9487191c60f5a419c7410d3233ec1f590eb10b643542928beb0c722a9c52e88c7080b34bc1f583230736367454684048e8320cc3a0483585724aac33447418e8233ec5fd90eb17de1e3405e4741906a211c3a08d2f07d60c8c9cc8bbf17de1814a4c4839910e2f4a348d5310d2120de9c18bca906b1d0467d83eb10662f845f791a30bee2efa419ccfb07d6221c3f3888729951d066978cfb0e8220ec1c090eb1c4232423a0ccfb07d61d043a48017110e51c43f3cee90f6b21145f347a98102057a34cc69915fe1d6658386bf910e2baa34cc05900aa01f403f805700f61a64a8480a3014234bc67d83eb21d60e6c6ce84410d7e4a02367c78d0a111a6667d869921d51aee65c93f48d331de41cd869915be34bc6488c6703fa116c24286d90e0620ac509898121551a6667d8df30c6658fa346cf810dbd19a635d909c8cbf12142fa85bc8c530e741f583230682031464881fd206642f45428da11fba2a6c5558629105e37ac3818f1f152d18a65538039142626043148a97090a17d4252c4a51af118a639584d4889311247d346278c72467a28bd1450a2e3d6a2dac715168d15a600b8b47073e305a2b3c38f16f915361d38b288a1320a4261ccbf101112de36b95110f71129631785c0881b12942a3854d0c3d102e35483ff865e23e21ead26d1b360de21e0c0e10b790c76166819700f10c065918b771b7a2f2a177cbd9058718cc5db426f8af6120c27c424fa66e3542116c11d25c9005e00b8bee84572eac5e88c05093a323c6af8dc523e2172a0eec31900ee438a0dbc45b02a33d7c3ec413d81da28ba09dcc51144504061f59180802f005c05ec8911825005e05e8bab168e1fd400a801717f6223460c81010bd617dc30288331f6e2efc594813b0842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e7c257849303fa028c04f81bf159e089c10f807911ba0e944168a13141634146af826d0b9608bc07c84af240a4b943ef41bf827607f4051809f073e3d8c5098d0504da08bc4998b068277015c03f805900fa015403d81ab11a20b7c56781bf15fe04ec58182d903fe2bba16cc39f04161c8416c8d3b1f5907fe02b807f00b201f402a807b035623440df8aff05be2b3c1cf813b160607fc57d902f1f1907fe05180a50e4e1df40ff413b85be2b3c0df8aff073e015c03f805900fa015403d81ab11a2028c04f80a502761c0c1ae8afb068a1cc456d882b142627d4682898104ea08bc26b90ab0926116c36e8779102e200a09dc13b15f60d761cf805700fe016403e805500f64054a84820b0e4205c209dc39f00ae01fc02c807d00aa01ec0d588d10e4e04ec1a2c07f00fa01ec02c805500ae542483f8d3b210d06fe0df8b0311162bec0d582df159e015c03f805900fa015403d88d106ba27cc738908715de1cbcb2c41bf83560b7c567805700fe016403e805500f623440df83f5072e3beca5341bf80fe01f403d805900aa1de482a81be85bf06ac16f8aff068a0d541ab838107ba529c4b089f5089d0d1616f8aff03560d14227c35d07d7598c57d435d80ae01fc02c807d00aa01ec46887f5005a0d721a2c345158e031404f80a113e623ac6e6435d8146029440290810ef21dec38186d915dd0d160d582df15fe015c03f805900fa015403d88d1014602941de8a3701da598c56d8adf15f600b4394880713e639c46c48aef0e5e3b8216fc05700b201ec03e807f00aa0faca84872103560d74581834511a2370c16f8a0d142a0f746678d2306a2031404f80a1070204e456380ed15be4674b1f43eb86ba2c0c1a280c500ae01fc02c807d00aa01ec0d588d1013e02841f58ee1070220b409d8a1515f6348c4d8813901d22b1a1f5c0a3014a1c0c3968afb0efa14221aec3a5068a031402b807f00b201f402a807b03562344051809f01420faca8487210d4a370c5098a15142e341469188b904ea04e456380ed15be11241a883af15a64d941ae8a272c7d11261ee94a687d7031404f80a1105a284c50a89811a4604e456380e914a61b7436c845b0e061cc48554345874a20b450b88b921fa529a16fcf2f105108ae05180a50d9d04ee05180a50e4e04ec54481fd14261b644fa8d4e842b0e041d1883b0c0a2b1a0ffc4c3151106ae4228b0683371e7c80c87d510961ddc29592131f0504ee393813b151105c6415813b996e3eb2086c22f216903c623588b52155036e55680bf8e32304a05ec713105101a6000839f19a1010e02186390c6e232a021c85b10ae0fe43cb88ca806301e490d895a802b2fbc00a86010086005c3308c1900620fd45df817117c2468c5118fbf20ca2ca2021c01717de00543308c1900620fd419a860104c629e4561936d24f2304c5be924b06420e0c5fd878d20ca2ca461e8a911446031406389412112010c602868f17a254a40818f0d08360da47e189112585010e018801717de00543308c1926da304c9258bfb0f1a30f45118e7124f22df4190838307ea2a4406286011c0e4742018c017002a2fbc3008d1916c500565f7801700861d24448801500622d8ca6186d109ca44b2018c04317de224400a8031002e1d249348661183201a45948605293605c48c7901f021a3d92034cbef0086198460c83f5066a00c400b8749112249a42708bd1177e034c1cc8069172a046c8b1912f13422f843bc845b1a56029a021c031177e2fbc00b946d00860e041dd83bf158a0ed45b18b290bd62df41908bd113420fd406d404397de223405e804302762d8a021cc1900622fec3c680f100a22ca45f7801700861fd400a954316fa572439e8bab1d4a17ac94d8bd1071a08bc05f8a57172904ee018944e81e3005c021803117562fbc3028ea516c604ec61e404397de22446098bfb175630143848031014e2efc5f7888d191100c65f7888d18324db400a8c130bee005c0d58ccd16c600c461f953f17f500c600b8bef0bee06ac41d83b516fa33345b1888d18324db400a8031144624d48b581fd0db22fbc4468c19002e17dc0d5883b077e2ca46668b6307020ed45be8321144624d477883f5217a45ac51289f5128239c40cd936d1826098c53c8ac3160e2fec078952f0f1a08343258bd12836453c488810300864b0c72241ab97de223460c819b26da304c5d580170e061d2439e8bfb01e230143c68bd1283608545b181ff144606ac7388b291a2e03b40fe911883ff4db4609801528822ba20d5d36d17de005c3a480f117a22eac0cd8c13111a30645fd878d0e06506c39e8c05042a2d8c3518a79160e288c50e8fcd04562df2018c1ff002e2eac0cd8c1303561ad4a978bef01e22f44a0d82df16c63014351877900622df44468c19045605b64e08a1d0d8e21640fe83dd265900c60d586a3093a1ad43bc8bef0bee005c1a28329172a2234aa6816d00621ef21a2c8f9120a270449486c71b4e07f488e8b2885bf06ac6028779042b1a8c24e8bef002e098c53c8ac3111a306419b8c3d07ea273c51194651a7e39c478690d90d8a0c84193845f1ae107fe0d586b517de03c45e887790bee005c38d873d2902463c7529549111a2ca40288b7d07022d8c18d8c1902060c8461e8561144607f44a0964f050906ae5f785f717f64db400a8a4f021a) (q (ReplayFast.packedGroup 6 0x16636d84531905015e34392f080ab18ec79f4017960e005c35f8afe802f2bac02b805900f601f403f8055002e542404f8719089d027e04f813915f5027e0a4805700b201ec03e807f00aa005ca84882b142627d405180a510121e341154017884604e457d807b00fa015c03f805500b2005c7bb870d026e08bc05180a50f82461c62b4017802e2b2c04f8e3906b9027e0a4809f068a2b3a04fc137045e03c456981490146028404f8ad7082a5aac74d409f802e2b2c1128149013e2bdc3d287a710962c0c9ce81ab15ce0314a048ade813f005c56582250ef204e457d8149013e028405281bd15e61ccc720957d0a6e2b1c136939c837b1c343e090f28357005c56582250ef204e457d8137014602947bc827d0db6121456d87250a1104e611a8aea826f101c5718aeb03562b6c0a481bf158e04e42f081371b0620c456787251b5e06f457d41378292027c0508a151a4604dc07c8474827306ac56d81bf158e11240788149002e2b2c04f80a1014a2b7caba82d91426285457789811a464adc09c849301a6134c97b8ace837f11242038aeb03562b6c0a480171596027c05281bf15be0b644168aef14264adc4c0849309ae08d43928afa837f2b8c0788ad308ee10540df8b0688ef03c45698149002e2b2c05180a1087e257c4a0847501f250340b88ace88eb3324583444980f601f402b807f00aa01647bb8aeb0892113e11a8afa889306ac56d8713029220c450989f521021f04211cb07108a2bda203c1ab15b6170c0a480171596027c03f807d00f6016402a80a500ae101ca84871f105a284c4c093f509ae124c37e873915f6205c23a440783562b6c0a480171596027c052882d1426260420384d70e261c945798afb22b22c1a203c0171596124c24e92b715e50b7e20385bf090e002c1ab41ab95d6028c03f807d00f6016402a80a500ae08d457d84490f7e113c04b8095035623443f882df142627d4402877d084506ae22481ab15e61f8c583447582921c646148cbf2101113e227844888e71c643bd90f2889f005c56581ab15e61cfc2278011249e2c1a227c7eb160d112600b8acb03562bcc39f86f883572bac0d5823591122c1a0d5c149002e2b2c05180a515f61c345758235160630b45098a1713ea22e440481ab0ef21e345678d1115dd108e4418b0287d7457c41640f181e20d765678149068b20b450b88b9035608ae581823515d503c600b8acb075a08ac0788aea85bf052441642d98292027c052846b0e3e55e4417422b958e005c5658149013e02841158aef28ae09b60628d2684572b1c0a4809f014208ac07c88ed026d08ae563801715960eb40a4809f00fe01f403d80590142015402b8d351eee52a450a8d23027203141a981492952285c45c8448842b0eb4a5e41ff84a245620a4c14915d506f600b8acb0e061c7c57787b721dd05260a4838f15a505260a483a7158d05261c080f107362b3a078c01715961a540b8814901e22bbc91c801715961c0c39986bb1051052600b8acb02e20524062869515c62b7c2c4807f00fa01ec02c805500ae180c02681bd0056116c0ff9509042a1d4457d822b160608d64418b06842b015c02c807b00fa01fc02a80171596180c02681ff2a12028c0528f0b15f61424115877b160620fc57b41ff8e9609bc11292770dbd06f600b8acb0e063c2c57d870d2c522bca0a4cadf002e2b2c34a8ae300fe01f403d805900aa015ca2b950901e205249d540f195be2b6c38f80f08293088410b8603009a3c0c0a4807901f204442bd847509f213c4381849322e505c6076911d04424a32034c7151055005e583806915f6005c4408b02802f1d6457f807b00fa015c03f805500b2005c7bb871502e20e9441541718eb22bfc1d28171159e285c45c8a151a46284c682807b00fa015c03f805500b2005c7bb875915fe1c54051809f014209d4117823b15a610fc209837706fe0ebc07c95b882e3285c45c875915fe0e7c0d54069960e01ec03e805700fe015402c80171eee1d6457f8715037a2c0c0b88acf00d206fe4248ad682e30cd43ac8aff037a2c0c03d807d00ae01fc02a8059002e3ddc38a80a3013e028405283a5185a05c45098a1713ea341445c8c3304ea529c21f878d046a08ec1f282130846255448341bd8eb22bfc1d2807b00fa015c03f805500b2005c7bb8715014a20fc46887c125b106462ff8f731c2206f40c841ab87ea529a09dc4770b6d005e00b81ab15fe04ec0fe805700b201ec03e807f00aa5424390826c835706ac02b805900f601f403f8055002e542409d81fd037e07fc38e83ea83ff015c03f805900fa015403d88d1014602947d689191236270c4f990671606222c57d802d0ef6200a0dfc05700fe016403e805500f606ac46880172a121a9409d81fd014602940df87030e6a2bec016877b20fa200a0dfc21515d5005e09d81fd0356028c04f80a5002e2b6c0df8aff0e5e07fc57d802d0e520b64138822f0dfa124c4c1908083ff07fc0dfc01715b61cac09d81fd04d9005e0df813b002e3c8c3ed8b06802f07f413182df002e2bfa16fcafb0e621c9c051809f0dfa1bdc11787bf04e20b66a4a9080837f04ec0fe8263037e2bec00b8aff0e4e09b64148a131a0a09b200bc6bf002d09b61d28fac837f06fc0ffcaff11222baa0dfc1bf25b617d457541bf95be12d457185890276) (ReplayFast.packedGroup 6 0x22ee00b88ba906b005c41a48cb802e313226cc033002e1362464c033002e272a19cc033002e0ce207ec033002e03f2463c01700663f52462c033002e5292461c033002e430a434c017006621a245ac01700664982325c0170066192a457c033002e313a456c033002e2392132c01704c922ae00b95ce9153005c56448a7802e00cc95948a5802e00cc7ed434f802e00cc1a748a38066005c886423f8066005c11f48a1802e00cc637489f8066005c7694891802e00cc6d6488d8066005c887443d802e00cc21e488b802e00ccb1340718066005c0384879802e3f320bac033002e05d2438c01727b520ce01980172bcd205e00b80332255200e01992c08fe3005ca2841a1802e00cc0d04595802e16523dec0172b951ea6019801729691e6e0198f448f2f00cc00b94be815b00cc00b80ac8eb300cc9804741802e00cca0c4641802e190239ac0170066505238ec0170066312a384c017006636da37ac033002e238a375c03322611b4600b90168d9f005c91346bf802e494a35dc0331afd1a6600b8e98813700cc00b809a8b4300cc2d0468f80663382343c01700664392251c017094519a60198f7a8cc3005c0198fdc8c7f005c7f546058066005c7e24601806622aa004c033001117de01988a88be300cc45145eb8066005c7aa45a78066229a2cfc033114115ee0198017186915a6019801711a5158600b8033119d14b60198017115d14ae01980171191021e0198017010d144600b88ac89cb005c4654065802e0192269c017118d130e00b88c48937005c4614477802e3daa23ac033113d113e00b8c388893120429d4423893a316a208d5631eea2cea203c7770a5a438a1aec6032b250b661bd8f7d06ed08ae90d85f512d106fe00b8033093a0e3c472882e8357486c8834125992e43442168124826b3c945c84131a6860dda078c58b12ed028638a8bfe80ff49fc03c4039966a1c9c5e5403596661c9c5dc403381422aec0198a8f071e00d40d580a1157600cc5238a8e806700cc0508abb01e22a0c01c83a507362a1c5458171154d00e601c8a9f1586211c5518591014201fc55d40f19586211c5518039153e16440508abb074e01fe84b907480732a9c561803301422aec33d88491ee62a4c541884511060e9c5598abf11120f947808ab680672b0c0df8a9f00662a5c03f82d9155d00de25a8ffd0e621fa437e86f52a3100ce01c8a87006e00cc553403781420e9455d403382622a2c54d80f100722a1c4238aa30b16028455d80370066379c3958a0d193a333c67d81fd0b4a169c22d846b018a2aac36e888306ae1de473c8abe826300e454381bf153e028455d807f155e0e7c09a849b107a21f44248abf152604c45538a0d1876379c54b413580722a1c0508abb073e06fc54f807f155e251c50b8de7152e24b45448ab680732a9c0df8a9f1536028455d807f155e00cc01c867b18762a5c09a87030e721ccc555846b09aa26045098510826b2a6c0df8a9f04562a2c03f8aaf0cf630ec54b80a115760d1454183a102690d162f680570fd6340209ac8471546162c03f8aaf006600d406989a3026a11ac4738aab188e126c01f842d1fad08ae0df8a9f00fe2abc11582d9954e09b633d8c3a846b1cfc25a85f119b108ae54d80f1108e2a8c2c5807f155e028455d803300722a5c11a85a5133e260426a87030e3e1c945558ab7044a1f6c02c95fa81e3211c551863301e106fe54d80a1157606fc547838f045508d603f8aaf08b611ac7208aaa8457170c0508abb212e472a0dfc5c31536028455d91cb125228544168a9b0702028455d807f155e0e941d3839b150e2a0c54581bf25522a5c93792c7259d06fe2e180a11576472c4d5898100fe2abc0198039037e3204555871f1f9506fe0508abb150e1cacaef41bd81a6104209cc3a7185904de33c917c814b0ecc48e40a38f5a3bfa03fc0a51516028455d80370072028c55f807f151e0e3c7538aab026e1c3438a8ab70dd62a1a09bc0a1157601fc547838f027101fe0518abf014a2a2c0508abb00fe2a7c01b8033026e2aac0de81bf150e1c545618881156e37b46828a13151106fe0528a8b026e2aac0518abf044a219c9f741bd95760e041d383a515062a1c8a2869525e6038c375889a826f028455d80370072330a051c0a1157600dc01c8cc30146214c0528a8b01422aec03f8a9f155604dc1c083a7074a0e3c5418a87151e3ee434a8896826f2aac0518a9b01422aec5618847026e2a8c319919f07ca2124549413981422aec01b80351056284c50589d3188e48d48dd4137908e2a8c319858b01422aec0528a8b0e061c545438225105a28346678cfb0b4a462442b40a38142214c0528a8b00fe2a7c01a81370146282c6238139151e06ae7358a9310922b0a0a4c5e31ab504e60508abb007200dc7538aab014628546918a1313a602945458139150e1c548dd86ab156621145614139806600d41129457223a031409a8a82826f2aec1c083a7074a0e3c5418a87151e1a544c48f7310f2225a052c0a115762b0c0528ac301422aec1cd882b1426274c8dd86ab108a2aca078cabf11062a9a051c0a11fcd01fe56180a3158601fc55d80a58e1a2adc4448aa680ff01fc0508aba8147221c553407f81462a8c2c8807e8147211c56140a1954e027e443801480ff310c83a407d865653a203dc2512281))) (q (ReplayFast.packedGroup 6 0x2e74387859b1636211c5e9858b239a05d45e180a920d212742118e47136a27cc511827901921abc8169169115d05d64238bd30b16166c8e68b9d1cea2f8c3878b1b0dc229743cb876916de09cc0ba47979636211c5e9859b0f0748dc5aa476984c62c6c42391cd0762038c89c914703fa50746b08a328e7b1cbc21046238a0213ec148807c8c3711b43188de08b632ef49418c608b5f4104a3745858a5a265a182c4c3060a15ea2b1c57100ca265a276c5fb22250e0e2b1837b0393072469942f3a8e630620a8c72f0b5e16c46958067003a0542044c607011107e617981f884bb07d412e433d908a4d52176d4d128f50b4e60a8c09181e300435587c11c510a3e60f882c815302a45118bef05a62fbc4428be90efa1ed20baca231c5a1ed2054cbef108a02a20b6c4ed0b8102a63b48bef110a2fa40b68b39107200b45f3877d02ea2f8c75e86a513e233ec4ec80a910ad05d65f3876917de2214016816d16721df40ba862f239a0a3c5aa915b204226da147c85317de22140b689fb009e0a3c38182ed136d0a3e0b68b3917ce1df41878bef110a00b41588ec682eb2f9c3be816d16720c3c5f78885005a38b451289f5100a49c40b68b390e521df47168a2513ea0cf45f2830f296e28a445c8a1d125e24d473b876910722fbc4428a5d178626dc2c8866d051e04a4a9d926b206e2d545b7838107ea22c419090310882106c7ac817b02ea22d4311428f8ed220e45e1866d02da2ce43be8e2d144a27d419e920f061e52dc51488b917de2214429804f16360e8c873828f05db12142fd82ec851f2f0c52e8bb11bc2455422d85710db626444c981fd0ac2130c1fb828f057905b63b4883917de22141c18be502da2f8c3a48bc317d216145aa83bb044a0d7c5f386171cee27448d58b9d06aa28ac06291cd2a71185e3be89db14464a122c2c3350ed22fbc442883917862fa41c18be50b2221145f38d4b0d56287447c846390924fea1afc35f0db105b61c18be504c61da441c8bef110a1a8c0b68be916aa1e343828c3f07ea288c51294651ce227d468b8cbb21ba08145e189d10b2219b43cb88fb150e0c9c25186ec82db0e0c5f28bef110a05b40fe82b12c562fa2158c3e51ae505b61dd838317ca098c3b4883917de22145e185910cda19ac52e8be902da2dbc6d987050f1a1a8c42c9465144628942b485611ce223ec4fa890b006626448e88d171412117c23182b1255d05b6382878d066a1a8c1318dc9233205b41ee819711f22164a328a230ad239c44858d1726d2214c1558849081d0e0e5f78885070613ac2c28be289d7089427545858ed220e45f7813f16de21145f38885005a1ad43c1861b1ae513ae39e8ccd0b0a1b6c4d084eb02810e0e5f7813f16de21145f38885005a1cf4370826317d22d543be83f51a96288c5128935128227741c1916b15aa0c8465986171f521dac3b782dd0d621acc1568369042202bc2cf89068c2f07f45f3876917de2214016883910a613fc30885010c2e1a943598be30db61b64a72853700f20aac10889070b3e02bc343437d819a035403e413f8e7a22141da94ab04a25204178955900a204fca87887706f91da642380148c33453496a8a230c3223ea300c6010ed1186e1f28be30d4a4b5430d8c7a89bf488c42e419597ca2fa459c819509bd1fde3e684a289a313443fb8d8a95272fec6068a7b1825289e1d9811106f51ee602683b91fde53fa2bbc4b30aee13da252c3f5068e437c06286c908b61292144c287058e0a22297c62f19b90e763a88f0a837b0e740de44f59c7a289c74842edaa221b5c27c82ed1ade1ee2176c6d709f213d43d39022828314bc1128e4305da01440a09118951f221c4228d4a907320e400a40f5a32e17ccb488053032203d2176c2250e920eec143828b05da161445b8dc925952a2e2cf88ec950f15a4489824091c7208c6478d5f11c52a160eb810f02892a0eb2586d894af1cb40cd45398a724882527d13b0b7d291e0ed8f2b1129239e4738f56946f0a4c14888b4944f48b48584a218ac64882150d4eb164d0a76008842520020a7476a819705420f6a14ec29d214e3d4c2604a0f811e469c90549ff83ca084a4fdc5ff077a04f24efc4e513be1e724f7c0990fc2253a4f4c08f0b75250e6de894313ea517a4f1d3852a21275604c80952a8d23de5548be9173a559c58d8b39008a23da02bc5e700ad272e07683b924491b7e24386de85970b2c5ce49c19b7a2e624dbcb9d16721ca45f442cb8e2e2f92130c2cb04c126b61259630934701ccafe82c7136126861128ea5077639042d98354933f03b41d785e7145d26663a2898f875a48e21b0c42b06c1260e2d388c892ff03bca31807892fb1d0c7f0497b81d60672083c1070b3d25a62fe85c092c32f3c2f08bec814708941d680a31ef11b7e3d686de92b7061431f49559b2624da49cd2591c2524de5528856925b305c5fd93191809247608c89ef13d124663e494c6920b4f4467248f5826a23e2476c78b0f12126a475c24511cf244c2b4468fa83e17621c9c8211416311c1c9823f0d1e3bcc2b448e59416357c50989d311c750bc2e548db8b4e15a2469c9ad178d17de2fb88f491a3317c23a48cf935246921c8cee3176909ce11d8045072239dc48d89d104e609d476b82b1114501f62cf849a8087158424d4033806601f200bc0170085) (q (ReplayFast.packedGroup 6 0xdbc21387df24090a9e17b82a68a531cc46a3851904ae202c90245198a3220f439892170bf64c0c44d45198e62485c2fd93030a3214a442288928aab4c0c24287311a8e13ccacc8555297114a639884850db6087cacf8d47247653942df95132b32023a28cc731242e17f4242959f0db6351c7018f610a3248eca728a4e8a331cc46a387730df113ae3989679090a567c39886db1a8e094412b8e03242e17f4027966901de023c294807886eb0dd48d6421984321ccc8f644e78faa2072270c1c71bf9108e16f85b30db90f3e1e784228993021c4ab442396de22245b3884516ea0e1c5bc8b770e4a108c5bd8829141a33ec77488491f5511c672e87c50af5111e3518d3f295a2a1a211c88316dd0f3e2fa8b6e870f2df44438b6e870b0e1c2dd435f8e9e42e218fcc1516f6396c59342f1870248e49a442bd942e22e45058c47083a585c21d42b38ff223140d2c439034a1102158ce2709a5093e2f4824e8337066c3ea87fa8503074422042798f2a0acc42c427387523e52127c4b50e6e374c7d084c884471d0c24285f50afe06dc27c8223009d081e3178958836f17d490d8fde832b13ec318861e82ef1c1c15a8dab281d05d686a849a82bb2d6c0698b2082a702bc1b3414b83ae04540a5414188d61c8c55c406b813e01aa072c20b1bfd02c601380230b55004e39d85ef096a221400940a7897a50942ef40899f8e1692035d4b120c602c45aa80a700d6166c42388390112424491b8b1a811302c45aa94b117d22ce40448be5108a18345f3408981122dbc42280e517cd0226423883901622d5403580a70e8e166c0448c6d14f90396a588be90efa2ce442388390b16166c8e680b116aa01ac52e8321070a3f944e683f5116202a406a8d4d083610748498207116902c603580a729622fa42cd948d01622dbc0728847239a054c027815d0ab621140a08bc282bb054ca5880e5016221145f28be916721c445f3802d0efa06520a9c0e5108e166c8e6806b014e1d1c0588b6f291a52c45f48e43044a13ac2f78cb506be0506aa981b68163029c03587472962214c127859b00d6029c1d88f1d0ba202a43a38d51196a52c4a468b1b0d6a2fa42638a5d108e20e48e682b12346288c5128a1d145239dc49788b91bc254e430f8621088e146406280b102ee11c41aa945712d625c40fe8b3911e2019418783a30f2a43e415e8441034a0f3c0ae40a7a9622fa40358be3014e1c0c3a9873b16722fbc158830f2316211455840a797c6166c0a080a717ca2fbc41c91cd0b16054c5b794b117d21c14351878d00d6131c52e8857138a47845118a2508ca11b4195832d006639c44e889f50b3e26547da89070ae21dd4404830d1411054e41c858b29622fa438286a30b3647343c6806b14ba054c1d88d510112380465a8b1b10ae271405482b11446119447d94651ce226a468b8ca51f3a079c07e4153a9622fa43c6806b16aa054ca3c85ef16aa39c470294f91671054e2c594b117d21c14351878d14ba02a461f83f523c2271419b8a23143a5194192832708ca273c4f88e71125e169c39a8fb50c42054c2b44141a9622fa45f1878d00d6166c0a091cd02ea32d43038b1b04e633c45aa4273a9622fa45f1878d0b3605048e6806b02ea17bc65a8607036e2dbc42983b11f16215c5118e772a72031453b82f1291106de58d80a915fa46920bad4b110a622645f194b117d201ac0ba8d5105e22d5497c8b3882eb2f8c2cd8141239a05d40548bc31072162ca588be90f1a01ac5b7884517ce00b435281b7137a0c7ca9d8b1b119e338a0dbcea50cea2d520bad4b117d21e34035885311324bf47008857005a0e0451289f51d7a2ce41788235077653020a0d4b10501022e2fb815c80d7022c03580f5a9960052045c0e5108e20e404594ca81cb214ca44406b8fea214c5aa806b17c630fc5118e7101ca2262035c7f510a601ac0a084e7107101ae5aa87f50b36029c41c858b00d644fc5f78a23135205d42f980f52a1a21146774175815250e20a0cbef01162d5489f8a231ce2039449a8e7700d618cc3078141167222c40ba80f51092574a0bac72f036e4c2a0a0c72f290632049858b6f08b63d448b540e58fea166c4229432811718cc2c58b9d09c201ac1de87f517de18cc2c58b9d14ba166c0a08b39136e05d45e180a901162f940728a23144a39dc4fa85a508b634ac3bc8845005a378a045c6330b16360421189a719f631a442d86af07ee022a0bad16522ee288c072c849283901ae3fa8bef0c66162c5ce8b1b04e601ac73a8b39136e2f8c13c860917ca48cc0ba88f701ca2ac2304c8490e5e4794a0e44e19cea2f8a045c58b199e33ec4a8808b0b4a216c716845d0302134c24d85a7130a5a3213ccb1b10a61fd413c8b3900d61d241da84e084f32e742cd8b1b0fea09e43978421144a418c42391cd0562216a13cc59b014e2f4c5ce8b1b10a61fd491b8b550ed22262139c84717a6162c2cd91cd173a39d45f18b1b00d61e5c59c8609178602a41398b6f07620ac4815885b1dce50e2139d1a5086a26ac39e8be480d7211c5e9858b0b3647345ce8e7517c61fd40358beb02821e0a035cbd30b16166c8e68e7517c6426c7258725141a116c6fd8cfb16aa01ac42b4175973a1c3c2cd8b1b108e2f4c8e68a5d02ea2fac41483a9141a284c7098ccf13a61e5482888a282eb) (ReplayFast.packedGroup 6 0x24a41c3884700521ffc3fc40f5802a21fc04f82f3015200545e188470052164400e81290f6a04fc70e401d813e595404f8b1b0f6a297c179806b176217fc0b68b39077a05344ae8be5003a2d541cb80f5070e0edc580902b22662a545f140f596721ed452f912501e90076a9d801d031505b604f8b1b05e601ac5d885ff077e0d7c9af91330306027c0358bb1298a2e7488f8be30f1a1c6c5f287b514be51045118e7123a2117c22d90b90e061a8c66a8d17143a252c4238029077e17fc52e8b5501ce081437a8df725aa104cae994771d922f0c1e08f7302323cd20a6c09f16360bcc0358bb10dc21ed41de893f29420edc12a801d029a2e7402981910152005444285cf22650536381809f16361d3481b91332aae1eaa00ec2550bfe027c3da814d01da4afc029801d245e05b21dec09f163601ac5d885ff0f6a297c67d800116aa0ef40a689fb1076014c5f1874d288244ca2e7c09f178612743708847005216445aa87b527f6297c179806b00022ec449f895d134e173c07c884b223e2f8c427c6a322165102425c09f0f6a297c59c94a11e9e0edc8e745c7813e2f0c5f28b9d16aa214c24e8847005216443da8a5f0b8e269c00087f88f2f21fc3cb42ed908a1ed452f809f005a554c17644f5a8822fc226fc84b00510636422884f110e21845ce887f110a00b4443884700520d6c3da8a5f05e60f945f38a5d16722fa426f862f1c7a13d422d911f031a2f8a26fc77d0e1e0f9420a832909be21742b78a23144a28744e889f512963b5c70795eb07a6125c37a4861910e2f0a429c0a90ff1213e3fc8263110e0d6c3da8a5f109e2c6c0c594a116aa000449f484f910e0b2c11d82630f6a297c1ad8129110a23da160c1f705812106426884326a91e963d2806b0ff120e654187d913aa096a406c84f00511ffe0548e23178508b676a822c8ff321fc17947b990fe1da20fcc1f925ce0f6a3dac84900291eae5aa8be31fa62ce23d2c09f17611e5e179806b17611e0e5f48be316aa2f9c8748b38868f008c01283468ee7297c5c84769802a305a03ec50109f601f23a9c39b22851af63e294c682a702cc0a942a9875e002c49882a88d0b26241b081190d0a5552015c81f0d7a00aa3a3c0f91cd51cf6076937e8e770c9c2d3473582f60d02391c78b07da3bf238ec21f23691c1607c8eba8007000c712402980522f4a1f9c39b1056285c45c8a0d1a5e017c1f98f9901aa258c4118325064e00ac6bd846b08ba05fc2cf8441120e0c3c10846db8ada1f1c3ff4621839a03fc099460d8ad20cc42d345f38dba116c01540298be61fd441c860d112a2f7c5ee8029105a283467d884517b21df48a68f1a835f06bc0d98f9c805300a431041a9937200aa0afc41507be0c845068a0b1a5e25346238f991b763a6c1a08e3f07a603340d4815f12ca23cc2c685a6869b3c5424386dd069a16fa34ac5e11d051a4e2b091d30e3904f62fc83af027919d61ab8353044a4faa310c60d17bd17ce2f98bda827704ec4f4460d91062f82304c693103917de472882e89d7144448140298bee2f4c01484eb175d181e68189e889d720e45ee83a5074e2cdc0b88b188053166c5e985f7070220e45ee860d00522f541128355018a0e3c1d38b6d16321a5410a8bc11d962e6c91c87030e8a1ccc0158bdb17ae116c6ac8a4b17b100a641c8bdd0c0e20e45ee8609025217dc5e9860d04c6166c1c0883917ba296434a8bc11d9613ac5ed839d173611ac38f882914ce4f545068a130c7633ec4c08029098622fa306c83917ba0e9459b4609871e2db2303c3a7163117ee2fe87b9280d17de41c8bdd07362d4a2f9c88917c117be20e857a8ba338ac19583648b6738ac121455b87721d2ca4745558e96485a2a7c00119b514a640388010572147c26145198d5e169a275c83917ba1e3438c8829141a33ec8a68ea0879f282c6af8a1313ea397486e8eab21e50e56602884717ad0dbe5ea884717f50c7e085836703664262033c7311a8e019c3cf87a5242e17ec9818893108a019a15fc2a707b5019e39892170bf60c7c1ca88492606019c242959f06de351c91d9185057e3b547618892872b1cc4242836f00ce1b6c257855504f64ada18fc36f0e62351c242959f00ce48ec8c282bf079e0e543988691242e17f4242836f1c82351cacf80672476461480080c50bf64c0c3bc95131d8618b4428854f063d0e561b787311a8e1214acf80672476461415f8395079f01d4a728ed5108213acacc43958e62485c2fe848506de39046a3959f00ce48ec8c280c50bf64c0c3bc8ec3214e366418fcbed063e288c54c431f9a3e0c7c1ca8bea863f20b4b0c40678e62351c1b787b700ce485c2fd84851c821eac4bc82bf0bfa567c3bc82a71a1a1464294855b095e3b540b0933d230a030c749862f0c9e03e442887db240a0f3c11791fd06d224fc4a38cfb142e553c18f455b86de1cc424286db1a8e57ec95b880d1e0d14a642784eb2b323b540b380c3038a0f6a28cc7df24c513ae2ae850e80cf065c033918486df1cc498184850db614641b781f512662fba1b7c36f0e62351c28c87b7242e17f42fd84851ec203bc2df806728410dbe3988d470a321edc242836f0a521f6cad98f612bf626cc00880ef095e4cf21b7c7311a8e14643cf87b70f561214acf84eb0a523d8407788610b7e21440c782a72cce)))) (q (q (ReplayFast.packedGroup 6 0xea61d489d6871b0e34310437d80460df2051c743014502e639580b889df0ebc28b435d86ba13ba07ec8d901f90e761d7839c914f009c45348a5804a2292446c027111921c601288708f37009c3cd496ba6a21da22bbc7370aed160e39f8582906b009441a45e38bc63fa24afc3ad2c590296052896c92af17f465449478e6243da279c73109e525162fc96a892871f6c902493d948a33ca499d2b10eb90ab615689fe807300e43a640db81b61da22a9c5530f0524c66c28cf28afb21142be492d931a1d22494d5950e792476ae1809e922f55bc3aa48f7a8261dca47ad3f10ed123ce939879691e337a43aa48ef9e521da243acc1d0e911876229861c8ceb3cec3d54315809a180c0a58251009a0c52144c04d0e7e0a220e4d241039219d2316c62d00510c5639f8cf705120c54b3e428984a221d414491c11d7d23964068b4a917f22fc5aa48cfa2fa4c341268674917f22ec5b188491e722d8c4448c211c62564245dcb6107361d5233ac11907660dea06ed41f01b9004e0098674916b004c8fe48b18026427a457c0131259227600988f485a7004c169489b8026291a44cc013123904d60098134912f004c45d48958026404a065c013019515f6009857c9127004caec48878026436a442c0132c31220600995d690ff004c782416f802605ba305c0130c1521de00992d290c3004c624485d80264dca429c0132701212e009934e908f004c9c8483b80264f7a413c01324bd1ffe00993868ff3004c97747e780264c8a3e7c01324c91ee600991a08f6b004c70443c780260f1a1e4c01307911eae0098b428f4b004c44d4797802630221e2c01307890f0e00983c28f07004c5bc475d8026303a3adc01311251d5e00988968eab004c60a474f80262e9a3a6c01317991d260098bba8e7b004c5af472f80262c9238dc0130eb51c2e0098c008dff004c3aa46ed80262fda2ffc0130eb917de00987568bcb004c60d45cf8b6e116c92645c7a21230c47fa43b589420ed483d45ad811e16b22dec8dd033916b64f485ad0b7916be21a8cda8a07140c5b344ed802630545c98bf9216e2d1221acb870fce2d52202d5ab17c90f062c891e0877f25947b68c5f0b32167c89b43bd984a2dc46e38b7287772204a1443b78e3e11ac724414d829a4bd21dad4ad0f9d0ec635386a910650e1e3a895a686bf12742fb4355802649d4b098b7885e72a94a1842ef80262272176c01313a2347c41596348597004c60a8c0924ba2fda12ac6331c2506464238fb7032220b45068cfb10b6101477482ee8323004c6048c0f13fa39cc5dd418d80264b74604418b88b62c120c1c0132c65037606e80c282db1f6c37f4151802629c45c88c0902b6055403e414da5da14d439e911d25e63c5491741258bfa485a07ac82d01530e6c8ff409f80262faa035c013112900b68278776803b211c01440158eda28dc3b54013813e1ed452f801d025202a459c80152cc62fa40098bc3005a0ec41c396771282257c892814c805b027c5f7809f01520074094966317d22ce4027802d0f2e24f44db883d05da0bca016cb5517c64be43fc4013904e027c0548b392cc62fa40098be503061da2009c8270ed2027cb31801d025202a40278b39002626dc0b64015802a027c0548b390f4a00b467c870301e900b63d2801d013e02a459c83a3024a221452d8be9136e2e74187804500d608bc6f6891b13e621fc179884517ce00b4938406b803a027c5e1812502a202a43d28a5b110a26dc5f4806b0926062c39786fc83171e940928885013e2fa40548a5b136e00745e1815100d6124c271802d17ce04a43da8a5f17c61e0c3bd818b12860e1a0a8c0f902060dec1c3406b813e2f0c00e8a5b173a01ac0548b39074604a43da8a5f0b96269c4d589af1a5e34144c088ef128e28cc8058eb92cee07f422d80c506aa2d542de85bf146205445f14125813e2f0c3d2806b01522ce400e812914ba2f940c68a2b173a0b2c0228435093a0e1c2e3888517d206441178c97024a03e450785cb06aa26ac0fe8d05146506461d18ded122e323c6af86ed0dde39742e586af0d5a1f2407e418d813e2f940548b3917c61c2c07ac87f05e6221407a418b992e04942d7406b802a027c0358be501522ce4b318be903071c440b6c87f05e603d64228be90f6a297c5f3802d254d01ae04f94b1013e02a459c882700d61c0c3978be301ea04fe422876881eb2fa43da8a5f104e2f9c016877b22061ee4179406b813e02a459c8be9061e1ed452f80f517ce00b4b2b82f300d60f943be8bb11d8e296c4db40f5813e20ec41f82f3113201ac4238029176216442f28bc28153005443f884701ea027c09f8be30152170c00e81290f6a297c179806b07ca2ec42f28cf909da463c381874f17ca0cf45f4818d0d4621641c38a231ce21b1468b845b154103d607a814dacae0bca07ad663013e1ed452f83bb16aa00044ae893f076a0e1c1c0813f17c600745f4878d1b3e03d4897413f8152007404f87b514be209cb2b874905e601ac1f28bb10bca33e4b488ccd07020e1c9fd8b55000224fc4ae8d9f0ed222145f48a8f144624d41a080f5825636ea054d663013e2f0c07a8be517d204fc00a8847005216443fc83b517861ed452f806b01522ec493c8b9d1b02269c67d800128822d547338be2827f005400e81290f6a027c5e19677128a) (q (ReplayFast.packedGroup 6 0x266c9cb8f7286970ebca2484ee84b738e43968f8d12861f6c36b821f04b657ec1a5952d103a136c2c0478184a21e820fbcf8d0e5a56040fb953300f2058c1ed467f88fe1b5a2e9c73329e1155e4248772897f1e043bf849a88433434212825907920dda19ec6bb09a50c16552958e829f053c161c83d06790ab63198e56829f211455283ba80331a74422883d1092006443789f9014e4aa43bc8ffd029e22244a1872d06960964a718581129d053e7fe80a7131221f40a782ad256a0dfc55a87010ff24dbc10f85d300220a6c94a835725263a0ca0142ad814e2624954887d0ef208bc12c80110242177c37986d903fa0ab44be89a6829f21f425e87010bbe0dcc071868b0ff10066424883d108a1de434e801d10e64aa400c814f012e026429e87e913f21ad4931834b032210846ea87010dee11542c882c3181629d45c98c110f021dfc18283af06f2044425f82270da63c5c94f807902e629142618417083215ea25fd3ab0dba4afc062845b0cfd0c1641e8ba9168a08bc59388291426341425f42c3907a11541178191109200744148a0d1426282c67d8d051abe0b0c6038a6d16822e943c587890aae2c8c995827304d218e4182455794da04a419c8bb9027a2fa2161c1911052284c6828a0d19f621243be8b3f174612fc1618b20897f1de4948827303fa1ff436e845b01710b0e00e8be7027a0b0c1344455948e2f2a210c09701321fa493187790696108441b801d0b22124c95481910ef220a45058d5f0b9603e41bf8379045e1bcc1d78f65055910869548191179e30445d48829003a16449548b450926284c5058d5f0b9603e41bf83790de60ebc2108b2686971fa42ab95fa829f211441e89f910de053a156c19105e220c44d38a131a0a23720c8d5dd16821cac5d2414f8d3a1de443992a9097e211441e801910920d2c6ea90070e021bdc008822f0e061cc4ac48829141a284c50a8d051a4611541bc83810042053c6088b4517522c9c1878272829f253467d86b50ef21a7400e82690c6e18e442a88dd03fa0ae436e84e508b63a24486819104260ab47a4808f03d2079c0618965029e16441eb8b8288ab0044ac48703045e20f43bc8373007a115436e81fd134e237646e8b41174a4a4459148dd8efa2cfc5c28b2086970d2c00891e904b249b4398837f075e48321a5c779255212fc00c801d2b1223749c2953d0dba1c0c37981fd10520ddc5068a13069633ec68282a104d218bc31988550b7e4d8246ec7312c4a480c25784830db2095c11388dc897f1f6cafd872d23d21b5ca71938509b6253a00cc7790eaa00644be87db128657ec39691e904ae1b5ca7184530aae12fc008939f11bb01e446e933c8aaf155c4f74a4797921df45e74a45948a1df474f8b3f17464ba468d909a948b1644aee8c0b14ea2e4c5a28ba90f021dfc1d2830f1062284c5058a171a0a357c45c92e902fa10fc45584e511fe24345228f3d0b9619b424981d10e0208bc1394a4591fe2ea45a281a3282e15eca758273146f08c410940a786c21fa443e80a693df38e439694e313dd28ae319885526c127e69aa8aa52851269e4d38b2692fb1e5c3be875c92af2f3c3aa89a517791a765aa869d11122d723f9caa522991a764228957141a33ec3fa869d16c21fccac849578e7a1fd44be8b5712ae1a744fc909b169927e65b088bf0e7a007451b89f9108a364c53749f98e660e04b1488b492af2d5444189570fea2d8442289f892af2cac39e8f3b151233f45aa888312ae2d82083c591120e242c2b088c90b92298c083497d8e7a1c644148a0d19f62d544418b61288228aa0a9c1530b4d0efe1b2823d1b560efa4abc7f310b124863558c95261d088e35587cb197906de0db8957262d06de11181b70f5e25f245fc921117d28de5b0862f0c662d544ac8b4e917f22fc5154a319c62468a45fcb5d0d3a2d841f288bf108a2d6a45fcb610e7a2d643af8ee9117e3482515c8491695283e1fb84c293ff397c414498b8b22262a450ca0b0d5a357c64788a08727042c1c949fd8b16442c8d1438b983e1e0c1c587aa8707046461783831ee127ee39b96788a3f200428f880693e71c7caed49db8bd24c34900801085f3451417c898893af076432486a093ab4c348be49cd943a43aa132c81f04c9017602f805c83371cb40cd48e39042238a4dec821222122b624e88ac936f162cb3845b191ea596a1bac9170b61016e392805a836b07340da437186e20dd24dac1710bf5074e1d781d28d1719e49bb460f8c1e1a2a331c60f0cc5214630788508ccb183c332450f8c1e143a285c60f0a15144e307851280534f2c014416982d200a2327c64f005105960b280288cef19dc01446738ce600a2338c6710051192632480288c8b191401446438c8600a2283c50700510ec600e875a84cb20841d8405d80ba0992330c3470cc1066e3cf819a8a53009429448d1904223424d9c01b1505262e263898a91d3162c474464b990a192a079c87501e50d3e013834e935f18ccb4645b1ab3641aa1f9c60f0b61016e02d83f2836b19b40da49aba22e2ee238bc7172195161e9508586934f3b443aa487b873621ea089c5e70225268639b8e60932b57cc3aa498dabaa1d224b8d57b0e1525b6994875491b3511437646dba6421da2018c5f5006118863a295d0832b162c0ca42738e5609ca28bc70f0db5) (ReplayFast.packedGroup 6 0x15ec183841727fd0d461a885f90ca6002c2db845b107e23d454945db8236181a1a8c83f0016210c92188f506a1157e441888f0bce157c2fc86532c2a20fc2ed45e7911e1da42af86530bce40e4062800b116a210c7498b631756304c5ca87250d11179e41f800b116a2d8c53c8bab182630345be8bd10e4a426c1908a0d14162534623869f10864ff49218b95286e164c6d1850f07be1acc08488c28bb742bc36d455f911e1da42af86530bb620fc2f3460d81b61a222f3c00b207a40ec22d88b51525176e41f855f0016490cb0a8b6317f6304c6068b7d17a21c6435283211409157e4478769107e194c2af85e70bc216dc0058fe3018a01441e288b510863a4c16f8e4d2412487c35085db261a19e43b0860d0c0e2d8a306c70303224294ab046078d122e522f3c00b116a20b45058c47108610c22afd2430016194c449855f1fc6178406285b708b6002c3f388b51086214c74986888abf224c45a8b6317f630345be8bd10d4a0c84a1b45399162160c2f24531887210ec0e68a5c8a1f20c45058d5f17562f4424cc4990cd63bb223dd3d9171d10c6594843116f911665d5871f17f510c65ca8dbd17a1002e433800a86a3224c4188a151a46008450b8bab16522e545e881b506a1002e41f800a88473304366400b907a002a181c70717f509ae14d81fa80172fbc1359615111e09ac32985f50016179c2db845b152509ae41e826a84fb116428780970abe39a2135c26b0ca62fba135c83f107a2fbc135884304fa528c2f3800b111e3f8c2f080ef1f7a16dc0ed845b10c60b7c350930d1526527c7ec8303134e023c12b871a85bf14c42c3426b97de09f4a5192431086179c005888f050e20c45098a0b142a34146af8d2300422ca45d58bd118262e549958351293e2d1c4318045146637b40fe822f05be197436e8423240e269c062848703963494966826a86a316446098c0d1062284c4fa8a0b17f62a4c3bd897708160f3c22f86bd0c190a1e3818893131e064213ec5e704fa2fbc42193c116fa2ca45e88b95086236f213ec5e700164bd45f785e1111e16dc22d8a930bc216dc7f180ef111e3f647418a531b9e121c113882706a2161c13e8e4d134e14e213dc0ed050d0936303807883270e9c58e4143874e2c4a005c5e700160934ac1400b8016196c1268a6b07024afc07694a3116e085c2df847b0222030c0c9814304f6289a45bc5e7049a0e9459c46c3874a2d1a143c48112d1093636185e7049a0e9c53e424d801601d403b838114d6179c9a4803100a229c444791c9049a1ec42118e82849b014437f8a6f050e093445b4a7d8bce223c591934903fa089458e8b09107e23ca538c88f0bce29ac1c094a306a220fc0fe88f3269208941d38b2316122c72005c5e714d60e0400594a306a60d44077807904424d22537c0510dfe0a2a16cc24905b129ae1aa86c32b8e0d54361809e94cf571c04f4503871e140c5b84a63823625da52fcedd187a30620d9c1b314d529760e780ac8bdf106c2f74a21812e2882344c3df2145188e3af87e919e61dac311876c82a3548434440158ee61e5c3f4876d05261dac679801509fe05441f19057112d296e3a295ee84c303bc71c87331c82121c23f8079011e092c13043d9929a3dbc31b85990c2a134c2d3829507b1171631985c494b31aec7cf85a6948f17b452c468f8bda4c34523868e94b34c34a824a4f8d8a1b3435482b710e10f061e0874c8fd7042c0848896897b1facab0436d897a522ca98822f06da177a525ce8301d606aa523c5ed1f4123de388870d0f551e963218958873f0cd41cf86748eb741ec07e4125824a585441e87a487d70e6439741258e96485c1f581250bea1d6a1f5c74b090a308a092c01d00ce27bc092869d148e23dc5278a4b07d616445e48bcb08aa30b43868a0d2aba384a525c06717fa2ffc4168a0d17ca33ec766895887d7293c47b806713de1a740928a471092000c52583ea8007301c0018b8c949f23dc03389ef0d3a0494523801d1092019c4f7874d0b221c2c3cb86ab024a292c885887691ef019c4f7869d024a291c00e8a4f0b2229643cb870b0d56212447b91d510ed296634e83a1163e2c8459188490d561df447b91d521d5293e3a683a1162d04963a5812494970c8c3b98b11171e360c386877d141a384c67d862f12b22a62523c01d0eaa2f3c6058c03164e30442c883a1248a0c8c522c849172527e66328c1293df1d2c0f949bfabd2548401f49a7811e36bc9b7829b1d05179e2f3809e933730ac39993850dad253e936894e8cc7198c04f494fa8c20de2341c225075a28e22c0d17d036e17848838fbd1fb2175c90484c10af21a8214ec6710cf24c3433e867b036e178488385b71fb235542c08a3b04a62144341821f053900a6014816b10a123763ef802f23d200442bc89bf1039199639687df005e57ec8f48a4d270a12e475b464580221f7c8034565875e53721ffc3ff0eb101ce03b80730cc9116625d845889ef19143248078898b13dc2b284c491331ac444c453b88fa14ea0b2c1650c59115e22b901c91331acc1be4837803a1da23fec6710bb11fa604f87e911121da23fcc45b1c5d1fa604f897d0cc71d542f3c8830ed10c76166831d20e514d6744862c831f22647b940dda5da11fc2f392ed1f7614d433193b1031e087c06e47a186a60d5c11283c68b03))) (q (q (ReplayFast.packedGroup 6 0xb5440245d58f8a397423884a78ad217c44ba8109094e172a2afc6710bad14fe2a082928a7717a438185e50a4b12d474745238792253a284c5410a8626920bdc3e3088205ec0bf88b28a0b0ffc24d436d835e0db421f4497860e535c0be94168527147c14944738af6158426188a908da47421bbc5230a4a378202ec83f01a2002c42184970ed230345df8c1317f62e543bd86a50e32141402e811b16c623d41ef8a931bb21d04851405d866a0ddc5fd8c13181a170c2638a9300ba30a4239845b142615ac4fa8f0929ea1cfc5a345059826303426387bf18ca1f0c2688b470d862fec6098719181a1a943bd8a79152630a46ec846508da284c50589f50402141461944d1896a1342282c5710eb22642268d191261a30ea24bc8430016125c3b48c0d18262fec7db8a62892f210c06884c700160cd43b48a79181a2efc6098bfb1f6e2e543bd87190d4a20a45848977141a284c505832f138627644fa885d1b6a11943ac89071322083c2b887c30a7d083e2848c33061a083a1bbc6c3074e0e3c59480a516f901766028c1318ca30345fd86a50ef61da438c882b1bb22a4c4578a0d1426078c4e189f513a60174a7a86e91f6a083c4b3964284a7264412940d1907e034217dc9c3199e25949dc8c8c85d31a8c8f1849d09a10a4e2b1880684a722a409942318b163e12099c571015a2022068cc0d1086002c2af8c130ed229e45ca8bbf1756426c3928a131416285450b89f513a6348c45c82530a0a57ac80882fb046230143558223198a4cec2498497045e0a4c2098419082e15ec261805b16c626241bf8377165203e41c080d1039e04ca149c769177e29e414986c3168e0c3c828817d0eb2126a149ca790ed24c545948683074e14c41ef8b628463002c421855f1826094c28282fb06b62eac3b48bbf2136284c4fa8725202257ac50b88b91a0a28346678b9514f21b8417e86c300a62d1c18790ed0ada08c420c84170ad215ec48988ab09863d5c220817b02fe455a118c7692136284c4fa90ed0ada0c3c39290112bd6285c45c8d051a3e29e435a8f4f25d210fc0be85d51156134c040829305d208c447f890b03a2084c51942fb97561da45df909b142627d439290112bd6285c45c8a0b188e274c5068d2f172a29e49fe8b7d071e0ca474d852b168e0bec60282231dae491433486bf09360f8c15e452b871e3a6c194830f21da28b411b843f0ada22acb0b857a85f70ca43b482fb03fa08946ce8b628a0b094c5d587691086157c609800b177e426c50b88b91416311c50989811a0a1c945ca87bf18ca51d43e187c50a0a0d6c17e86c300a62d1c18785d50826106429585691206244c7ab80451652262429d45d5861e1da484d8a1711721c9453c8f4f25d210fc5b181cb24865274455857b039a2ca42f681191ff514163b48b9527fa2df41c783291d3639ac117870125d6124c5a3830f145a3d3c119843f02fa0f84b0b8817121215ea129cbab0ed2210c2af8c1300162efc84d8a171172282c6af8c47142634144fa8a0d1a5e1c945ca8a790d6a3edc3ff8bd10dc2094caf590110a0a0d6c2ea86c3168e0c3c876856d0bb606bc20b85690af6244c2618f57099a4f522edd09b142627d4876856d0e4a0c3c80895eb142e22e46828a0d199e347c8a98f4f0986134c21f88ff1216490c1b6857b03a20a4c1748a37146517563b48c2b0e66263c02c8f6716c514166678769172a29e49fe8b7d071e0ca49df831f22a6164c41942538dc22f440058fb70ed22efc84d8a171172282c6af8c47142634145068725172a1efc72e87c504a60d6caf4801b0d862d1c18785d5082606bc29585691206244c7ab80451652141429dcb6300b60f7c1404505875e0aa41ea83790cae1ec42ba81110a0a14ea2eac30f0ed2426c50b88b91416357c3928a7925d210fc921949d115611c41b6c66d03464262129cbd1199e1da45ca8a7927fa10c45be8129071e0ca49df91531d360c7c7358593102e094a17ec7332bd200fc17e878085f71ccc1b6805905f5006e00d82571baa499c24993410e0a45ca2afc00b0ed2024c50689c32a55143e4168a171172282c6af8c47141a34bc19084cb277e3dbc6d4883289fb0c8c1f48734899f2e2c5c68b2f1a1e2d92225c733135910ce192873a870b0564a59437b893e13f446b42f5882e423a004c1e908ea00242f8830f13c22314400851f0f3909665c795bf180d094e084860082a31e3c6df400b907a002c5f7413785c622ba07acbe30e3e2e72075c4cf099a2ae2005c883111e157c32980eb1fc617847de85b7001630bc09b84530022038412993f905ea03d4525821d03f5002e0758fe3018a194c2f085b70abe3ef4005920901ea58547ec82df0d4220fc9868679108605442608a3b10c61da405482590bb62d8a12cc7031d2e06420a8c259137e0f241bd83770baa05421a8d5250bad03d60758fe30bc2210c32985b7018a1da400580f485130ecc14440eb8ed203ac32985f50b6e41dcb0a800b1086031407ac45b16c623d45fd811b172a183454940eb8ed20d442af8653108603d42fc969f0c9a0e142db80e101d61b4c24387cf1d0607ec14d93f90866075c96640f59086002c07a8a0d1426282c50b8d2f1302357c45c924316c629e447a8c1317a22eac594811b172a1c942c8932b07be36742878965119a428c0f4844b0be2) (ReplayFast.packedGroup 6 0x284c4e18ccf13024eec1718a010faa2cac29280b900de124c2a089910e02401c6ea897313ee12a4221811e85c7002c5ab8b61154a3f3c6c540e58ed22efc5fd8b6305c60d3c45a8b290afa2d1c5be90bb18e203921a7cb63177e22d45fd8c0d1f6e2ca45be86a5069d01b64168a0d1a5e333c069806d0cd216a44de8600869f0c842ed42e38ed22efc3028b63140202a44168a0d1a5e33ec667834f011a2fec7db8b2907ea0b8a1a7c00b069e2fe2302c0a90c0a2d8a306cbbd07ea21fa302c1c10c09181e0058bf9154a30f21a7c00b164e41b49e780d3069d18160058c1917f62d1c606820b18e518062ed88d5064a0c9c44645e78e5a20e20afc6a5105e28344e18d2f147a057c7a145db81a620922e6d2591d1a45822dec15b112d0ac62c5882f1bf6283431a86311a5e37fc89382b70561163e2fa84f884bb0be412e914482bb2fcc5d1815d224516165c48b811b162dfa2b1c5cd0ce902ee194858b02b603ec06480ba8a771c9c5974525961a2cac76d8b4c8a3b14ec4494519830a1902287cb4f0b122d42282c2fb141913be2c58ef884bf097c6f24365898613942f7857b121a0d9411b821089d710546cf843903a20c3427544bf8e262e5a1bbc82d1416311c50989f5141a333c1e784ef100506561bb89df07e23bda045c58b105a28349df83211ede25946678cf500ba282c6af8951097e1c942ea8195082a022a25fc321105a28347b78ccf19ea01742c58a0b1abe311c50989f50a1e167c28284bf079d143e190858b019a3e8c851863107e220ca282c5a70b3e15a425f914e84631e3c23689c7046113fe3f491b70f2d0d0e43d81a9905a2834667805d13860d0c869893b064e22340d444f19eda14644b244ef9de622421a1c821105a28346978ccf04621d4c86986a700570df41a186b70055132610683f11c19129ea6f870a801720f4005449785ea1612071c3ad044a038c8a28a3888cf0eb4653443d97ce2dbc5f29183170d0d063558340884b1a8c38c825323a21b243c882d510e20124876425388ca22342cf830d07c20694129441b812614e4414440986520bd451683d302b61802107c9910ae2083a1c5c7d52409002e0058bee86774a4406b40d1938603443f68ccf0d4a28f43348965064e22342d4833b264d0e0e4908560868328344b28a1313a6282c47191b1277e1fda18fc6a50f0e082436340d19b6a0342017c3a514ce00bc59c4023804e008c0128faf14810c1e49e8a4085fb345452a400b911e002a09bc1b309920b9c09b42e381a648fc21e89628553162c02288e9055202e42d2886d0a3a1412154c46708ba1412144c1b10d25090e232888d0b4e1bd431a88c92151057e6da87ed1f3619a424d412f8416162c352882f14fe283419283271386333c3f686c900ba2232034c3a500d1046e4c483af070503463f6849a80bb162c31a94ae80770e0445a92390715006e1c78b670e3e2dc2005c769107e034402e801b03aa04bc421800b00762efc79d8c13181a30145a38b9513f2046c5b19249248e1c3418783df21462834509858d0b1e035469789f50a3e198201dc12f003600ec06885e900ba131c00581d51826057c9a4804f14f22efc6068c05168e27e4355870d29f60c3c5098cc513ea124caf590ed0abe15ac2a0858b09e25794149415f855213bc3d884832b3904be01d884300360174068800b025e20fc0af82fd18262efc6068c05172a046c5b183df248a39fc2c58b29039319c48be415f815204648be8d45039100ee41f884300360174068800b03aa00ec1218e93116a29e45df8c1316fa30346028b9516c61aac9228c2d0b16057a121c0d100ba006c0ea8843001615241aa9243177e304c5be8c0d180a2e542c58329248907562f487310a4906be920842513a9006e068805d0486006c3b488f50d8604be3a5886a80371da441f801a80c70c3c024817b06da39ec876851f05260ad42b884170b0901263e4882d1416357c652870d142e22e45098d0513ea2834667830f02f60db42b088fd1322012403183e10266110415c81d104ee2e1409786e722e5012624d82d506ee1dd200dc843172a002c5df8bd1105a282c6af8a1313a627d47db8c1314f2090c1ad80d1098e303400d89f9180a1aac3868c57248a32ac83d95eb065e0cc40d785f1060e0c3c8b7401b981a210c0058bbf17a220b450989f5141a333c6098a790486017406884c70e62012410a87b3168e1964761872702e6102400d87bf21da0c2c28482d480371cc48f486f70036293425781d502c216f2024c6e1181a2e544168a171172284c6828a0d1a5e304c53c835b098e046c5b192570b260f7c3598d770682526417a80cd0512167c2f88b47117a2444393830f00923d5a16ad1550ac506be4168a171172282c6af8a1313ea2834667851f100e0a4c2b89153132206bc1718560848701740688243116a0d542a4838a84871da441f80d1098e002c42193fd14f230345df8c131f6e2f445be8b95105a0ca45068a131416285c92288f90b26333c9df89f5188e357c45c91531cd63a6c6de831f021217542d385f10b3e240448884bf092e42fc121408b85aa13fc33582670c4a042404542d58836129c2f74195905a283469783211f324efc5058d5f0996285c45c8c47142627d44ec8951199e50342878da902121dfc27d81950c6245543b7866b0c0a)) (q (ReplayFast.packedGroup 6 0x4a8c986811d0bb106be2c88f4682bf1ce42fa857f1fe232640af84d083532fec0058b63003e30645a388ef1fa6002c60c8b472176283467d90d514f2270c8bc8ef509a634bc10583f5094a2a3419f86c908662fbc22f85f5175505d639b857f0b1d057e64f811d0fbd057626f8aa481eb2a9477e880d1e71039e3098770817f15fc39b87fa805706143638521056e18fa00fc00b00561d54376873d003e1d743c68749017e00743198857143a162c06dc845112a035447c40bf80561da202ac3fb041a4382023c58b09e100ae005801f008e00ac5f1802b2be2002c02a801f00560ec43198e1917d102a6069833880ab002c5f6802b8016007c0158047969e2ecc5de8e55177100ae0158b5700162fe4501836e8057007c01585e5008e007434e839b1056283467d913f001620ac50689c3003a162c6088c0301ce06a2023cb6301ca3954609402b803e00ac00e869d0736280c005801d0b16245c608882b141a270c69783428057007c02380e5017e0e6c01540478016007c5b0892916ba1e340238381116a02a479d83a5062a3e1c5a688290a1e11ac1db8a0d27aa18ec4e18cfb02b9011e0058b61003e2d743c68e19185218cc5068cfb229a239200fc047003e027a023c0db003e57c400f8be3003e011c5aa812f01ea00ae4168a0d199e34bc67d90d50056270c0118054805720840154047803e57c402380db803e2ec2023c01f17c6002c00f882d141a33ec023801d108a162c179959b08c62592023c01f105a28346978cfb199e2d5406d812f21aa011c9f1802b06260152097c00b17d9036e00f882d141a34bc67d8ccf16aa04bc61e90d5154a44f406d802b24ae2f0a06dc82d141a333c89e82fd1042036c02a412f8016007c5f64055869e20b2023c82d141a20844118313008d00ae40f86a90d4e0154015411fa2fa0faa00fc889003d03561918556803f007c3b4408d87fa18f406a9180808f270c6678cfb147a259486a808d064e22344dc85a8803f011c5d9801f176a2d3c0058bbd0e0e29440de8828808f22240058b63008e2fe41cd882d141a33ec000812f0c0d0186319880c808f1fd400f8b6302be2e7c0308047260a1a8c0ba8b9f141a284c4e189811a5a047c67d808d199e270c51e90d3116a0e7c1d084d9119e2c4a023ca65174211ac4148047141a207c35486a71386333c67d89f3277643541be406180162e7c3fa8a75175259bc60186a3008f20a46ef8a0d1426082c102820d1386333c17d8981104613643348061117a264438491af030a39fc0234175973e06bc0ba86a3173e20a49ab8a0d1426270c66789811a5a047c869858909b22e620bacbc714ca2e842c4846b10524d5c1db89f3141a18ec0668cfb05f61bac0ba41af8016199c5d4966f18061a8c17d8a0d0305057e00f82e3003e2d8c0af81cb01ca0e6c60286a314f220ac50689c319f6000451e908521aa02345ca849b0cd22594190832716fa22340d790f50d91072e5b1815f0736180c2bf801f01ca0e243819259009a20441c384f9098a3ccc255848f196220b429b86a1142e20741fa81cb117256ea1c4ca79180a1a8ca54834f941a28f408f415f96c6007c0af42e38e0e30120afc00b183229e46028b290e0e0e844148a0d19f643546679357147a047c40f88210d46015435c82e3163d047e4148a0d19f643544e19357210a126c334893b064e2234a008ece80db057c414401f91121da4444800b003e2ef45a7839b00da20b45068001023d04be4268b88803f039400f812f1406137a072c00b1831007e0058b61148204bc00f81290fea0394506833909bd05765278858825f007c5b1839b02ba0d3c097415f86722832097c00b0bda302c5fc959b025e1ce47c3823519b22dec5d493a907121ff2097c00b17f229d44788b4502be04bc4068b9282bb05745b1834f954a46e20aec00b16c6007c5e78c0b2b36199c00588bb00162fe40ae834f2cde2ea438f850525890d3e00595a516f60c961d9831482bb002c5fc8a7511e22d14836882f025e375c53f8a0d0f0a1e1c19289c3199e34bc46386c90c82168c0c28df081cb2d5c414882d1b861c7c1c08b2b169a0c5445a401f9112007a068c71f172d007e3b4801f177d01b6005860c803f002c5b1801f00da2fe458e951f215901b6072806d16c6007c45a80d11652034c45a882d141a333c8ce84de81a3002c89e8b271752034c9628a0d199e26dc26f406d97f62d8c00f80e5116a0d3c5528307105a3bf450683fb07fa270c6678cfb126e393c31d8671093630ec036815d16261c7c068434f801629d45bd8c0b2b362c9c19080d30bb6162c3388c3b17521c7c9628a0d1386333c6978db50fda398c28c912680df19c461d401f80160394127806f003e29445d98b15177a2e5c6c1871f037b28344458001176e047e4268b80803f093c08f8a010ac610444178a0d109a002c00f8b8900022fe200fc9c3037a00048ef8b2f16222dfc3f7801e837b002c5938ba9037a2d1208fc00b049e047c5fc8b1d154a0e84101d3331df9047e08f8aa504062c8458986a51b0d080e55283a11b063bf45068a1507f60ff44e18ccf19f6348c0ae8203126e0084171c06d0935047e0058a7518162c9c5d483a101a61c7c962815f141a2e4c66789b7101901be00580e5049e170c37087f516c22d5c5a78b0d169a1c7c2358829141a) (ReplayFast.packedGroup 6 0x1d40a283c904de0bac3fa882d141a2854691802101ca02a45df40758ed218941a280730c9a02f40e281170e5a19f461d8051028a03dc1e28219105a283467d8d2f00ea1e7c3db87ad0122203c0b5828b0daa09f2048c163105a2834697945d023a066203ac05101ee0f1410c80750faa05ac25d80910bbe43242e98f8d1d6207f41ed858f07ba18a20b5c11d02d606662ae80c281ef109c01f40758e5a517472c816b023a030c07b8075091238ba0a2c625068a01cc32680bd038a194c08bc67d012a1cb495685ed03ae045c34785dd25f6016402981f5028a481475681990c3d0716312872d0d021f7c00895192a663ff4a2e8d0d2a5a189439681c50f5a12247b041c58c4a1cb440e861d1c5d02f6396868112f2019c2f08fa1017a025433e8fbd148e176402883c5038a06e408e82190c7a044c160821d243606ac03c8607032e1832089c72d1f1a195c40c40bd8e5a17847d086810fbe004463b95331a1a18f430380bd02261edc3d78ed50355044e39682f72a5a34347c6881d04520b3434d860c817b1cb434080112a5a1f7c0bc8609022501ce3b4864d0c4a01cc33080e516c61ad43fa8c0514f22f445d583f50b221c4c24e80bd233e3bf45068a131416285c31b863919f634bc4e98d5f117232946c0866d0b0215a42bd80870ac2130c4f588ed148609622c0c3f5124252b452188ca80e719341a286250cd219f460280e516c60fd40398bab0e2620ac8cf8a0d0c5e18cc6978bbf0bc21604333407381ca15fc3a181b7177e18cc2c5919f1ff21c545948073168d09be090842706f101ce2f4867d03ae045c02686a100e609ba33ac7791c2509be137938b028919a632683450c4a30140728b6307ea19845d587131056467c506862f0c6634bc5df85e10016199e2dd855d818a1572330c0e516c619341a28625036e281a32ec7450e26467c77e862f0ef23f642dd85b71d2e3b5424386208cb70bec11cca03176901c603880450472416c37740a9999e02a48ce465982b6236a32bc6551361002e2f085b7090e3f6488385810cf2002c6aa850b0f3e1f5c3bb82a31475194e42380e48c9b2034072876916c6153c5ca46418e2a1c4c598463f82f24b843a28e968c7b295c50d8f928c4f0cdc0008b808c4b1894444829c8c4b008c3b4461f90261a82306c3db2002441a0d6c1ad0c3d0a76011809e840b39c466a86c70d8a134c102845f0d7610cc47d400b80160a72039c00b00e500a6005802881bb002c06e460780162142302c00b12ad115600584548c03002c8c942cb80160b2a1f9c00b07e50a8600582a085a7002c16945db8016226a2d8c00b139112de00584b68183002c06045a3801648ba2acc00b0ab103ce00580f28b2f002c50c458f8016540a2b1c00b2cbd157600585b08a83002cb3745258016199a28cc00b1f55143e00586968a0b002c4ca44ed8016566a26cc00b2b51131600595a28957002cad044a9801625c2252c00b12d9123e005956c88d7002c48b4463801650aa207c00b29c90ff6005923087f7002c9ac41838016060a1f5c00b27650dd6005837487d3002c9aa43b3801621da1d8c00b10c10e860059344873f002c47843898016326a1c3c00b14e901ae005806a869f002c605434580161d5a1a1c00b16f50bbe00582ee867b002c593433780162ef2193c00b18210bee0058c0285e7002c5d442e380162f3a15bc00b081d0a5e00587ba841b002c5fc420380162d120d2c00b172505460d282808047002c0118bf902a22114552820282a32fec011c02302a22f94005820d108a1c1c34e81510046007c2cd882b141a270c6968bed11162f9a12cc96519560ed421941518046007c2cd820d0d3a054438382971056283415b884904b10ade005801f0046083434e81510e0e0a5c4158a1313a60adc33d85e10bae124ca778d40856f002c383882b0d4600745e785910381096638389c3000234b45c7870704b10a5e444820c82a3002c601888902a10966351882b141a33ec86a89c30f1a386419b8d1710b214841028185067a256a106c00b01ca0834383882b141a33ec5b1800115d2297a106c0e519b6008c5ac83f519f600046dc8b8b109a2ff2105c79910b20adc36341519caa2ffa07ac3f90c4d01f624d807d12460a5a011c0f5108a008c07a869d19b633ec303402381ea1a741058e550016082c3fa82ef04161c646148a0d138634bc01187f501ea1a7400f820d058621140058a0d129a34bc4e1801d2b36302c36387ed03fa08140e088230b22165c35d8bcf12c219ec66483130bae2ea40a884d3148a002c25d801d0dea0fa46d083d7164e0a341a2941f0de607ea0e0c00b03810836005869d168a421cb2e420b8416083417180f4841b082c07a869d003a007c17982fb112608341898bcb0b2221144248b8f04b22732189c67b1cd90bee44480f485e71a744158a0d000222244248b8e85c7364c42282f2841b2114552420b801603d41dd8c108383282ca028a4481eb002c5b180f5183239545fd41a98f2618dc70940f5801606a46098c19038215f407a41bd8bc206f20e5c6430d42062431684df0aba3a242db41c183522d8c0e0815d237107060058b63101a13b20d4cbfb001606a45b1801f182615f40e08c0d16fa1a941908bef14be288c68f88fb1056164438f8bd102be2eaa0dec7391f421f547c195491cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e4248c1280e70fd41cd803d00e621240418efc80e701cc1cd8cdb19f600048258d12815721245df4083909a4d1a039c39b007a08746094009803a01aa001c03d04b2007445f8073116a000c3318cf302de1d7438587830642002400f87490d6a44fc31989fd011a288c5128a292062353435686af128227d445c80cd01a629642cf85f11202241c04180ab0e221b8c23a8e45282e3692055c6af0156084446880c722b502ae8fb80ab018f1f1c2f740838f261e541be400980061c2c01e875d0012179438788f70e9e045c04f400980120964424800304b222fc0398663007a1d743858783064200743a68591116a20ec3b982630002105449f958b18c6368c34f81090106288c49a88fb08ea45aa041c259117e000c331800112ba01cc3c1803d0eba05bc67988b5003a30f477a879309d5002612c88bf00e6000c3c183210e1600f43ae866302de33cc45a801d00120f2c426897d0f2e0b4c61e86ab0f82288c47d8ec713a20bb42cc830d1dae43c452c89248013096445f807300061e0c3318773000224fc6dd80f91992027a001c25900e622d4011800305f600f4193801d01060cdc2c588bf24921ad41a18321248a28347b6896500120f7c057c849034900263579249142627d4190870d070e16e415e90a3019a17c400488c52011020e03988b50046096445f801d007a05141c382fb064e0d0c924832105160b8c081859102f2521c0cc82f3088a080a039c259108a096400e807301061d342c8870b117e00f43cb80d51092524c1d940918c6e18e424d86f527cd020e0398259117e09f433d811f04b201cc2ab827d007a01cc3318259117e00740418749227e28a445c8a1d1296288c49a86330e161d740b78cf306463e6c080838513fa35dc06686af0e5e29644678901025a1eaa041c07304b222fc041839707321eac0c7872e810701cc385803d0eba198c0b78259117e007413e88490cf61dcc7b9872f108a25f43cb82d30766221435587c1052a289406380cf13ba188a039c259117e007401e80af00e60bec19383370e1a49242c588451426274c17d8259117e00f42ac850f0a0a1b940e04073815e096445f801d00e608e401e8259003a22fc0488fb707ea0e6c38692490352467c5068a13142e18cc31c8cfb1a5e25444e988b9175a294482e8c3d2096130c24d84d302fe23fc4c2907b0866259419f84f1106a48fc041812d861e0a02048ca03177101ce12c88bf015e007432d809104b222fc1fa80af003a4924506884900e5024612c88bf07ea02bc1cd801d007a2ffc5dc913f0c660244511919f1646347cade94fb03be19ec8be40af84b222fc1cd802306b6007401e88490516051417d8327034a0b8c386924907be0c8c2c890a3141a284c5058a1702062594697894d1302357c45c948721be0e1417a81fd0dba116c24282f30b620c4426a8ca5015e04b43de41458516096445f839b1092099c0a28259117e0fd41cd8023003a1c3492481a9233e28345098a170c7233ec6978001086a287c4e988b920ba0d1c5c1817f09a6164483d84331c3613c406280af0cbe0c445bf428b84b222fc01e800305f60c9c38692491426274c13e867b050717842eb8493108a143a13ec03d05dd000e12c88bf073621240a2826704b222fc1cd8849007a49245068cfb20962114001426784b222fc1cd821d909208720bfc36b056605fc2614259807a01aa124c67b0bc23ef49c4423f89720442114c74d26561cba080c3230201087601e854f171d07d6399823525f61a3a0e2c2df0d4106e642b86331761048e0dc8122833308ec5068a0b047e259462387c707260da20bcc70d0152228441741578cda042c79e40838b22020c3368157201d05ce1088d528123162c048416b951230b459e41458a9e2e2a08bc5f50aa900f608b8889007a57c404f41178ed22d8c1cd803c817b0924141403d807a222405e809e82271c4c1af407399f6468c03940bd807a222405e4103803a0b8c1a782fb0b221aac0e040bd817a04ba07bc6ab13fa2ec2070c7b71dfe01e205ec03d109216ba054c713286d025e5fe8a6917922dd45d194cd167e22b441740918c663fe201ec03d0c9a03943b48a0716c501d63ef928e80e7189c5a7403d80ea1894039864d068a019c01e80970c7a0f0c04880bd02e602a205ec2eb01ca1da45e88bab16fa2d1c5948c0d105a365c1fa81030642349450686371ede241406388a48153019c39687b70cfe179a048c06700a6024204bc03d0c4a01cc4bc80750c9a0d1435a862102e6195431f830701ca1da45b18bd116fa2ca42be882d1b2e0fd42c88103064230345068a0b0c6e3bf49df82bd120a311c6af878b04ce0d92048c09703ae024204bc9790e5a1f7c2fc8fc103b21edc03c958113461a6c970403d8c4a01d4039872d068a02a405e80f7084e025c1e4967b06f23d8423f803c812f025c033872d01c234f207bc62500e60d1403a80a9017a1084396884d12f21f7c00886f92bd257ec2bc82570972268c7b082a700f219940b38ed50ef2030c1b883db07ba039477e8768817b1894039806700ea1cb432680bd1a7a1f74070c80b133502f631e860681531cb403385f902f219fc7c689b30222237407081d72575024604a80670e5a014c04886cb0fb102462fc872d1362044c0e3894480eb1da4312834500e6193405e81c5022e) (q (ReplayFast.packedGroup 6 0x282c7098859249a0fbc4ad8465093616741ff401f81ca00f492c882b1416311c74e8001007a49644158a0d138634b467d8a1517de17846d78fbd003e008c6028b9517f62d1c59480550d463fd46098e57229a1fcc31786390c6e1de43eb85bb0b6e134c032845b132e3fb410086bb12ca0cc404d8443011e0dec2b980b9175600c424092d1053e142c3bb40238bc2190c2dd80230b6d00f601e80e480af000411082172436093201ec03d007f0c0c602403d800600fc5ca803d105628345058a17138633ec4a68c47117234b46028b7d17f60ca43518f6d04164ff450883bf047a0f9468390670121015670c878d0c5e173a01fc00117de17845ca803d1b5e3ef41d6803f0e0617945cf80310afe4b4411085e300224664123808e807f000c131882b141a282c4e18cfb129a30145fd86a304160f94683862f0c7218dc2db845b0d9221c4197840b03ca2b0201ec00117de17846d786430ce24f0401e85e5173e15fc3508e4d03b500f62f086430b6e116c4158a0d1386137c63a40238ce23ef42af933f0c5a137c744850708ad007e000825d257d000e19a8001807a000c011873d0002096400e83970f5622d41cc872f1f0e198c3ae8c810dda30fc02d8a1c801b21144be400180461da4424801f0d6a008c01f878300061da400e803d0eba1cf433186e10ee6000420a893f12ba3d3c02a87490c6600349d382dd14e50156001801f00461dcc39e86630002257401e875d007e1e0c20a8f4f0f561ccc49f806704fa01543a6844b1b7a3a6c066872e80ab007c001806700461da425e8733007e33242f0868b00ae3e8400883c500a2086408e401f80461da42ab80230cc600fc3c1873d007a1d743768c3f144624d48b592f90f561e3400f83210ed2007400192d500aa224c35b89e70782185447d405580461da400e8663007a1d74376878d007e1e0c96a815b0e7a30fc5118935145222e46cf84fd02de0bd450e894b070a105426489411ce20c8454892f900061b8432588ff122207442d9812b06c500fe0118769007a2124065805500461da400e803d0eba198c0b7873d19e6000c3b98323000225744f882f5007e1d242c591a30c6602345118a1d0202003449a894b01a60e143978c810f560c3c1f3844103a223f447f85610a52130c2a585510f26424a01fc0230cc605bc3b9803d0eba1cf4000895d05ea27c402a80030ed2007467980670e9e09f401f805d12fa1e5c1d98a23143a24d44a58c91070a07f403987ab031a0c3c61983e70f8611042b7857b09fa130a039c0670e6609448cd8f4c80bb008c09f403f800621f4053868b1ee600fc2914055804600f43ae873d0cc61bb461f8a1d0ed2007402a805b8e9a164406d4055804600f43ae873d0cc61bb461f8a2325f21eac3c6829d003e1da400e8cf30006016c4248313031e211402a88850e9e1cbc44a80cf0409016e001803d11625924449402380461a745b1402380061b8401e839b004601cc1938103066e016c171882d1416311c02e87270406039400e80fb0686211434f808b069d01761cd807302060cdc01e805b05c620b45068d2f00ba0d0c1908f991416311c34f8ccf0a4a0c9c1c380230d6a000c37080e5003a022c0ca837680bb01cc0818337073600f402d82e3105a285c45c8a0b1abe28346678525064e008c072801d00ba03ec101830f06da02bc4168a171172282c6af8a1313ea283469783df06460bd46ce84411cfe074447e88ff0ac2397429440fb803a285c45c8a0b1abe0b8c292803d064e000caf48c2b190203ec3f18493067a06941a781c10c0a172c1ef82f50d621acc33580fc81f757a41288c2b1d6a124c8b8405b80e600f4193839b0046000c02d872505e60754097405b80e6040c19b80e5003a162c02d8343064200f419383870736008c35a882b141a284c5058d2f12ca27d46238f9901f60bcca4e812d1eb2126c0a286b1277e22642cf8d53020a1f0c2b690ec820b126c1b281050d0d05161c384c313ca098c01e832700061b844ef914f091e30cc2a287d2825b01cc072801d02060cdc07d82f3293a0e6c02d8343064220ac5068d2f1f32162c4b2838700461ad409683f109a6242c422834f277e22640b9412d80060e6c011807301ca080c25e8103066e016c1a18321105628346978d77067a07d409740fb873601cc081833700b60d0c190882b141a34bc7cc8a0b188e039400e858b12ca000c1c380230d6a1cc425a87e525fa1bf419e858f069e08bc7fc81e90d62391431882b101f6229202dc07302060cdc01e8327070e000c1cd80230d6a04b44158a0d01ca34bc00e8037014e162c422884905e600fc1a781c1034a016ca4e82030d621acc41083df1efe1ea2096c7270e4a080cb2482f28207040c039811f90920392081c07302060d0c190839b007a0c9c011800300ce0bcc392882b142e22e45058c47141a253469786b50dc20694300838907be28b4af18d9c82070e6c01e8073064e008c001806705e61c944158a171172284c4fa8a0d129a34bc1c3810305c6039400e88490b2206941ef832305ea36741c2943703d2047c1a78593025a0f3c2bd85f102b623341eb833d0ece3204247412d83d21dfc15c87630dea0f5a08fc073108a0392081c003007a039443e80a71ee600fc1e482ef0d16253a06ac633108a2eda066c22f25c24adca4589e32435) (ReplayFast.packedGroup 6 0x515c0d883fb024d063e000813d022e2114a23418d908a221a090c00100aa051409e801f0086036cade882b142e22e45058d5f1426274c4c08d05141a33ec00e8bff171e2c8c5d2816f07ca453431780cf0ef2045c5e5849d194a01c45a0822528ae06c409341178002178466481210b6e36bc16f85da81b701540218145022e121406d816b141a33ec4ac80010c5e486c7c8826881b7000402a8043028a2ffc5c78f21040e395a02ac043028a007c2f2882b141a282c67d8c47287a18bc02a818d11b206240e4878d2882007c02181450bca00745c586a309b2036c22d90cc831b015400f801d008617944158a0d19f650f431c86370c5e270c50a8d231426274c4fa81450312063c0ca8a0d19f606320cac0010bca34b45c58b8916222dfc8ed86a31f6a345c48c8859041607f41ee849b27de0d5c2b08b2f018a07341d4418f808617944158a0d19f6063c00f4055803e007402185e51056283467d943d0c7218dc31789c31416311c50989d313ea0514263803d03c2015446c81c1032a07265c7830116ee1d1c66441c1800250f43179406832b51040ca4055828a010c2f2882b141a33eca1e862f007a07842fa84c7003e007431c8637138634b450989d313ea06240c7819520be130c0cc81b1038213d44158a0b1abe284c4fa8a0d1386072402a8bc48393264c9958ca5118a15c4403909523510706a208b1c836300041d682d8833317d433d8cc9024240ec883920906a1065600185e51a5a2e2c5c491db0d463ed468b820b2c1621c20c7cb8f031b053c8a64189a78200020bccc41105505ce688800082df395c5c7415d908a11520a2c04305dd04fe00080ed0bfa356a044c58b011104ae536806d1771040e5c38be928822f8a021c103008604ba089c3f305e50406342800081ff0ca479b836701fe113a06ecb0b16662cbc069c63320f23742021c01f1112010c48e801f108a04ac08080430e06034c00e81f3022603745f24101803e007441681011419044e0f9882d141a333c67d95f50ef2044a095c0430e06034c05c811d97ca03de38a8b3881bb1c545978b3f165a0f9419480f68087007c42280dd0086222400f801d105628345098a0b142a285c67d89d31abe348c45c8be5163600845c395f51cae0f9431c80cf17ce2f0c4768921194a1582021c01f11120374069801f108a00744158a0d1426285450b8cfb13a6348c45c8be5023a0084095812d170e2c6c72b86370c722f9c59c8b9d2bea0f943c593110446033c021412d93320002095c01f003a20ac5068b871cae33ec31c8be72ba62dbc21e95f50f160ca41ec411d803a1d0c0f98b87055a2ec2089c001003a296c22d8e65176102a6094801f003a1aac06d882f1426282c4e98c471abe18ac6748591093a32946c080a9022638d4a56866d06621ef2081c889003d03ee5998b6927ae3da206ec01f1112000409480d3003e211400e882b141a333c08180fb01ba0402081c00102521fd400e83af0206041408880a100da2ec2088c001075e4afca5180ed043e168c7d285bf08fe0442082d3070001040e00083af003a03747dc405b99f6333c319858b277e228c3c5805a82032f0c2c8843c81f7007c3fa801d105e28346678bb119ea01b2069c01f108a222406940db96ca2e0c5bf85910225034e552806901a61c1c8628b8a81a743145c44069ab8220aa011ca0d19f606e200fc0e500d60004011801f180a2e541f2806916fa4ff4194848d168e331c60686ab13fa2efc4e58b2915022fbc5e881b70bc219745d5406987ca01a40698bbe80d300041f28a790fea1ad44cc8b470e2a01a472b8a0d1426285c31b863919f634144e988b917de453409e81b716522eac02280cf01b6232c2618921044615ea06dc309057209da069c6331b2903366a28d32810b000438187150e1a263c5a0402380d6000400f8023068a301453c8b95177e02145be93fd065212345a38cc7181a03349898dd11756156c59440cd8d560ca41f28a0d14162b4467d894d20e2311c8a683d10b1a3cdc47681eb0eb102161f28bbf14f230141ad84df181a1aac0668fb717a220b492b8a0d1426282c77e832f19f6274c6af906111da243c4dd83ff094226948ba81b10cde021472e8cab0de21c5412040cd981a0f9453c81c91652374477e8a0d1426285c3bc8cfb13a622e48308d0711da03345d580cf0e26088c1c140cf8832420a066c62f039219c43a185e90afe175c35084b1031214d436b40b9931e0002011c0010fea007c1a287a50c864f04011882d1426282c682898113a6311c6028bab16522f442188713093a26645a38045034e135c03885450a863a52039c0010bc236bc29380b900e61c6a05cc48700ee1e9c01880011b9e1b74057c2250e35028617e8a50811b02845a0408b8c822e843958b3c80e70004242903d00e60522011c5e10ce2008c3218fd90b76175c51084c080e725fc3178674803f03945fd8c050e0e20ac50689c30d4633ec1058b9507ca36e43f994411cae14845058d5f1426274c00f8bd114f2137c00b8591194a18e44f5896508160ed424d805d8662167a02dc3ed10bd00f600085f50275007e072801f007a2e2402e8bb2807b007c6028bbf14f22e54383803d00b6395a02ec3e51b2a3bf402dc63302b900f63518707105628344e190851c2618cc383882b141a270c3518cfb0416))) (q (ReplayFast.packedGroup 6 0xd0c17d870d1062285c45c8a1313a6282c1c3820d0d46102c49d8331013a080c22384a31b5e00c417a83dd28a5027617d820d0d461c344188a171172282c6af8a1313a628344e18387061e02742e584ab1a7e52b407c88c5045e15841bf841302ee05f445388a923a1027625084a308ee2b92023c05500c60cf4021832705f61c340d28387028a007c00e809d05e620c45068a131416285c4fa89d3188e22e40908337293a03f405783430c020ca405d8f6d008e03fc26982b50a2d02be000832705e60bec3868831141a270c19b80af142626044fa8ccf14160e1c00e80e3040621142ac834f0d5657ac15441218cf60a0c17d409d80020154031833d00860c9c0d282fb028a007c00e84c7013a0cdc09c858b141a284c5058a1713ea274c45c80fd024205241a183b106521d2c838834f290e43ba0a4c001067a0bec19381391426274c4fa84c70e1a0e1c0718203061e21142ac834f0a1e43b4af5853e8243270c00e858b05f61c341c3820d0d4608c4205814f12ca49347da833104a503f60aa863507c6061a04ec0010cf617a41938cc90bae36bc24984ad006201dc04e89ef02921214047928712fe1ed41b982c526dd0276386820d02721a8c50989d30ac61ba2031c04300aa0c9c17d870d003e027403180739062284c4e9884507d5018e0008055013a0b8c021801f05f60694193870d070e00742638073066e060c5068a131416285c4e18ccf12a227d46af88b9194a02b4106854900c6080a06ec51f21da0a4c2b883e1092d02b60018d5f194a164438686a30c36102c92b8331084a017c1f193d505ea090a039c001028a180c02a82fb027e26d403995b7257e528c50681fd0742270c262845b06390276021801f028a015417d81a5064e19ec2f6809d015a0cdc6168a0d1416270c62380af01e60d0c4608e6a815f0bec1068541029e4742056c0010bda19ec0768cc925da4bd42eb81ab08a61944a0f848b02e248f438d9580813b00040a2801f0086015417d81a5064e00740808343065201cc19b8c2d0762162c506854912ca1a8c1064073800205c41d840558002010c00f801d00aa01cc04e95bd105628346678cfb01ba3edc0578055003e03747db80ad00860274ade882b142a348c010801d01a606a450b88b91416357c50989d3141a33ec5da8b81172e2eb458a914d1cde341c1f2849d1c6a32940bf82f5263e1d6a06ec043013a56f4415801f003a283467d8121000202b4021809d2b7a20ac50a8d2300aa008400f801d01a606a450b88b9142627d45068cfb00e62ed45c08b97162a581c8a68e6f1a0e0f94071817f0c720bd406780dd21da126c2b68560815b0004021809d2b7a20ac5068cfb199e01cc02a801f003a02b47db80fd015f18cc2d2885708b61de436e80af0dad03f602a8043013a56f441580ad003e284c4e98845135502b6021809d2b7a007c00e8055025204ac0d4882b141a254467d8ccf015a18cc2c580b11c5a000c8d1863310ae0aec2c588651af6144403288e1130e26bc06b40f38002029438d834a815b00040a285ed003e19ec00e804300aa0274ade8129025620ac50b88b9142627d45068cfb2c0e03f40528b32813b010c00f801d105a283467d812100aa03cc021809d105a283466780a1142e22e45058d5f142627d467d801f003a034c2638bb5170221d45d68b1507ca06d4737914d1a0e06a4652817f0c7202b414940f38002007c00e804300aa02740698073028a17a407980e30e96581c3198d930002563442b40d3971e2ee40698b2281e7051400f867b0086015400e80dd01e605ac5068a13142e33ec4fa88b901fa048631981c081fb03cc00f801d0e4e06a402a8145176a29445c0914d07ca0c3c72b905f02fe1104317954121d903ce02a8043003e00745ff8bb90e2a18cc0b7409d8002131c021807300aa007c00e81290a9220b45068ccf19f60274000801d075e03cc8d183dd22f64672079c84501e503ee66780a106722ee204ec09d23f603ec5da409d808602740b58a131a0a283467d8055171629245c08b65165e1c3443291691bde08ec13c80db89862bd204ecbff171e11ec5a08f6916ed01ce02a8043003e00742f2882b141a33eca1e863317022ecca208bb880ab0514021801f003a015406d95bd105628345098a0b142a285c67d89d3188e357c69188b9013a01cc0e481a90152234c010812120be057472b914d07ca1b3c0bf82f5161e2dac69b8acd20f6329435780fc82bb2c4c4e08b6682432c445bf8b650b2a2e0a054c0010bc233246d78e8300ee161c42282690c5e13842ed40738002027402180db2b7a20ac5058d5f188e01540a2801f003a272c38d805319d2516c09080730b2e164425480a91c6a516407c89450a4d01ce00080551396010c06d95bd1056283467d814525ea01cca2341218086036cade882b1416311c04e945b19d201540a28b8b1492133c5b28b2f00e622b42cb409d8002000c02180db2b7a20ac50b88b9142a348c5058d5f142634144fa8a0d19f6015435a8145003e007409e81210352063c010818d20be06540ea863902ba134c58f8ba1013a2cf44858213008a078c6f641d58086036cade882b141a33ec00f81c1908a09a20aed05f0042007431c849b098645341f2817f05ea07040678561194a05720e0cb1316162c5c97490ed0b42262a0cac001044a) (q (ReplayFast.packedGroup 6 0x2c42037c017008220ac0488a0c80d3005c552804100de01cc00b888900d102562cc809a81232a944e18cfb10b23a7c1f28b890d4a1612039c017029d01be8628b7f0e3e2e2202ecb8d20ce2e22021d4411765005e422806b002e211426f875f008203f4208882b141a284c5058cfb129a357c53c8b9517f62eac5e88e5707ca45342c887990816010c353845f092a40fc3088450808718e431b849b00ba024200bc84509be010400b80fd082200b41568bbe805b2dfc5c084611711005e00f884509be1d7c020802d27fa010c208882b141a282c50b8cfb129a311c45c8a79172a2fec5a38b7d229a0f943cc801706523cdc49383d1192a08cc14c4043908a06f41a2402d908a010400f8bef00021f542f0868b1b5e3ef43d18645097616b415184070059010600f80430082019c039801d108a20b45068cfb04d218cc5db8b8126962ee2020c04300e60074020806f125a18cca1f882c80df01040878095154a01cc00e804302f2384c28c863314a20432020c001021e02540218041116223644158179141a0f7474f89c320ce07f44134041800204840878095154a007c039801d00861cfc4da806f2aea17d45068cfb13b250f49b8943b0c5e3a7c09d824b042e39640fd87bf051a118c63f86130c220102090c09500e6010c00f831313ce22c4034410f8002010c04a8aa500e614e44158a0d19f645340008043012a2a9403985391056283467d943b138631ac50989f5003e0074034826d0b06131c5c18b2f2c1616441e7410d97021b445dc4095908a01ce021806a80df007c42289e7003a20b45068b6f170e2f8c1948be7035e2f0a02ac53b171d011e4588e128087011c44480470afe007c021812100de1de402a804f078e20b477e8a0d07ba01cc02480010e6e1edc27991f280e701bc3bc801f00aa20b45058c4700863bf428c93fd0e6e44f4086967280ab01bc3bc807300aa20b45068cfb146a215a02ac001008e15fc02180730242007c037860300aa1de40a787b7128e076407486491dfa0f740ce8af102d101563bc879f012a28d402a409580021e8c074879f0ef210bc00f89d70cee19cc40d82ff059e4572037c01f0242011c05f860700dd012667d8aa5229a0122037c01f00de007c0238121017e1cdc04a814f0133538c00040958002011c301801f255a048405f80730afe1cdc0a7939f1c5e3e344a3807908b6087c0aa84ef012a18bc4168a0d199e33ec2d293a2812b00040ec80df0d42025418c881d0fbe043c0b081470692067204ac099012a183a0aac9d70cee19cc3ef961d0021053e5528145a0063bf205fc57f0e6e1f542738f83017e54b40ee412180e6011c00f8737028a1de407e8149105a283467d812110ad0526000857f0c0615241dc804d2b0a13e429b8296828b00040398047003e38e407e8aa501ba20b45068cfb264a048609081398c665712090c01f00df20b45058c470086011c037843081bb00042bf87370c060ee40268811261215dc25780dd01be2a1207ec57d003d02b6000921b04f601e2039c01f008e010c03980ad0c0e03f208ac57f0e6e019c08a881d0fbe04e4090862f00a90486000803d043604846e041398002075c2fa921b04f61a8403c81c312f604861ee885914462fec68f896a822b0004076873728d6486c18c8d1d007903f6000857f0e6e17d43218daf007a4f042db803104360f1c0e58481104e3abc33b82c926c502b6000857f0e6e02b4273822b05920b1c41340ad800217d46d787a280e7000400f804700ce010c0b8815f00e602b407e8b2881ff1cdc72c803c81fb2a949fe8b7d17f62e545e88c0d06521a942c8861904bd03763ef91f9002102b6000857f0e6e17d40b88643039636bc01e867700ae00c412587df03f60c5c162860880e700042bf87370bea3fc43ea8e59007a023c90d946b247a139a021c001008e15fc00f8737049e018c0218073009e20b45068ccf19f602b40cd94e3273e13cc03a93c500f2143405784ef146a215c3bc8e2f08b616945df40af89ee19dc0b240ad803e011c4168a0d19f602b4552966a815b010c031857f0e6e1f547c191e909be28d442b877909ce02fc0ee40738002007c03180470afe1cdc30183af00ea59ec04a81d72b12045475481470d42037c31784af128e3e0c552805591de384a021c0630bea010c02a804f0aee181c039409d8bea15fc39b803d04ae54cc0dd84e10d421a4475d40738bea15fc39b8643039600f433b953280c7000412883ad13f50156000857f0e6e17d47f890b500ea095c01e808f267a486c3d1946b09cd010e00080670e6e0c94021404980022e345978b890e422b82023c001003e0d1400e8845008e0154024877904b62a9202ac345108a007c0338aa52b610126011882c808f000c00f8345003256c2021c0ed075e59ec53b401f808e015417d8049003e010c193870d00e50126000805500c60cf402382e3003e00742c88043064e0bec38681a5070e05142638831141a284c5058a171386333c4a889f5188e357c45c81b51b7a32941a1809d066e03f4056820d0092080c11294570e960fec062868c80931c34187804901b9027619e832705f61c344188a0b188e36f400e8a17036a17d400e82fb064e1c344188a0b1abe329450989d3141a16441c3809d0aaa080c4228559069e41ec2829071066211da04ec0010bea) (ReplayFast.packedGroup 6 0xc3c51682370a5610fc0be83e11156585c2bd87c30ada277c6194081802e00dc179804b064e1c9400f8029008220c45058c47034a0174040834280b3000400b803705e6012c1938725003e00a402088311416311c0d2805d0e66089442280fd00b21bf411783888097007c00b81a50052010401b805d05e6250c11780870406012c6f3408780021f6c396945d2bf638e411295f9097a1edc02c822d25450176001800105e60e1c370835b08ce00640538845040626241a7872b067a20c40228a13142e27d468288b9025e222419382a1091e37b435e8c3303c61f0c122856f1222245445580cf010d00de00f80410052005c39884b5006e1bf4416822f0097282c6238388808300a400e8017034a0e1c00f86e1041a01041a1832900960c9c2358c29141a284c5058a17129a27d46238d5f117201741718591286e102c27686a707121804735822f0812042427183e30dd6169c24988a9229e2324776405d803e005c014804b041a0c9c614808905e6282c62381a500820d0c00e83890c0239ac07c80950b16017419b409580820d0c10683271852282c6238e6b01f208bc50b88b914262604506894d065200741c386e112ca102c27686a70812138c1f183e105de124c66491f5066e134c0a989f28113005c106804b064e30a450681a5003e00a402083430652007404482e30b22259442284ec8113005c106804b064e30a450b88b9142627d450689c308d6069400f802900820d0c194801d0112080c422860125d20c3c1a783e9094a0dd41f1880912ee3dbc28d80948113007439f89e725fa0cdc078834e8097005c0d2801f005201041a18329041a007442284ed00960bcc38f943710560b8c5068a0b12ca311c2c58337010339ac07c805d999204ba025c84509da49543ed801d0b223f2417140418006083400e83870dc20d6c00c804105e61c7c4158a0d1426282c50b89c313ea34146af88b900960b8c2c8805d064e0f3c04480af0406123c974830f1d160f8c1f0843f0ade144403284e5120627b448a80810fa603ac7ab408181020b9413981d0815f000400e859104a24aa469a842d01f24a2457c408980060004106804105e61c7c00c882b141a270c02582e3003a164402e8327079e282c6af8a131a0a27d41ad86e1082606cc9548203091e105c1878e8b112215a4075849080bb000c000820d00820bcc38f882b1416007450689c3142e22e402582e30b22102c6af89d900320e1c37087f5108a0d3c2768ab91b1650dc363846908be0cdc19881fd0be2169c95f89e5067a01746d584d307c6073c21d405d879a1db41738e5d0fa1012e001800105e60064106887d014e4aa44228203069e05044378337025e22242f085ff0bae3ef451f86f88083000c0008019041a0e1c37084c70b06080c1cf90bb141a284c50b89c3199e27d445c804105c60eec193848f061e30cc2a2804b087205f41f082d51d82146c42283748097151420c84170a5a22444cb90cf14f50106136812e8053039400bc0170082007c014801d00ba02244168a0d19f6016c422804a8113364c00080892b620174014801d002e010400f885710b218bc31c863707ba02bc28c80b501fa064408680e7078e02cc1a980c5229a2dfc59793b51a49039e0738000821b000497a80a8816b211401440af8002022442c8029003a215c31b863900ba50ecad880170082007c2338287027a063c4158a13141628544fa8d5f1a4600844228e9f229a0fdc5978b111706130c85f932b0b2211c2044c0030002017400f8029003a005c0208779003238e4422935b032202249ca8415065220ac1f28e5715a228345058a1719f6253462388b91fee0f441e98e6b1e6e185413f8c9511f2126c49182ae80bb007c00b802900ba2224ad8405d800600043bc80191112096a014c02900d5016e09c88568053007c00b805d0c0e051400080170082016c00f872d242201743bc8e2f25ae0d144168a0d14162534623802927fa29e45ca8c0d177e2df439183e50f120ca46e583d3015e33ec83040af8a2202d2014c72d013213dc7c68e2f11ba19dc057862d00f211f401440fd8002119c71c8e411396103c29b805100f2098416887a081cf03b457892e080b701ac02d8017003e0174303405b80d6000400f801700821cb404c805d12f201e4077864f0b7e11fc4168a0d19f6016c10f8af11f1a0f746a4405b82d2030cb1c862d2a625a6c0e3954680970004001801d12a233ec6678779003202249ca935b1c720ca40c88a2b10b60aec1f7805b0efa2e8c5348b3f176e1a64269858b233a012c4c288df12ca39244d781fd08ba039a02dca6d00b604aa073c5a703de0cea02dcba5180e016c5dc40b3905e285469180211416357c6238a0d16222c5c5908b0f07da164419493bf0b26055c41940898f261e246034073972e1cac599406f968e1cac5d540698ef2022202ec72d0132295c152838a802f010400b8aa500d2224c4158a0d19f645340018017154a01a402088931056283467d943b00de02cc13189d9138601cc00e8e130c6e05e474f81851712017473786a510e2079c0f280e722c102ce0208411002e2a944158a0d19f645340008017154a0104208882b141a33ec42c8e9f07ba270c6358073003a384c31b863916fe2e24597805d07ee2ae40fe820109a6117c35d85a714fe02cc05b8dc11a4a)))) (q (q (ReplayFast.packedGroup 6 0x2fec5d58bbf0e3e01b2014c001068a05c400d87f5025200a401bca79005f01b45df402980021d442bf8603009a13e422d80bb073a05c408686332086333c50683bc804f162c013401f81a22eca00dc80d002f000400b83810082007400d934906aa00a400f822528ae527c23383fb032e0f7401b82b7059202f442288f3005a04b437d80d2805b049c000401f803e00a600d8017074e0cf200fc041108a2a9400b801b032623cc3528381003e050c38f810a803f000400b801b0082211447986a506aa4d241c08583006e1c1c085401b80060004020801d002e0e0400d801f183e00a4016805d0c6600bc07880430e060154042801900b60f945118c591cee03141a983a1108a410c22d84b68087005c00f802f01e200b4020801d005201743198cff13fe1df44228e9e805f005c00f80410092010c04588890fb600ba021c0410fea005c00f802d0702006c60f804324b60074014805d025224c40364049802e007c60f804107020124040888900fd02069e2836107a901fe00b801f01ee0202024c001003e005c1c0801b0e864e7ca71807f07ba00b4020801d005228c402e40439f720002016c0030002005c00f8029183e006c0208111027e4afca51813d133e006402982270b460f7415b91490c16074c14386d50cc9007e000801b0082007400b822513961524016801f012a0cdc19382f328ae0fec2c58725018a17ca00fc001005a006c2a489cb044a005c021801f12660124392838f16cd01260008041003a18cc00b838119fe20a41ee8a0d06b2333c96f4043800200b400d8549139604a4020801d293e119c1ee95bd229233fc095877d01a900b600d801707020412011c99d1445007e9ba801680370004020801d002e006c60f8029003e008c02e8633287a288c68f841a8047000400d801f1162005c60f8029257e528c2d181891c62040a00fc041108a005c00d802907020124506801f082220a200fc0170036007c02e8041108a030460f8029003a0e044ff870324b201d49e2842d07a9007e00080170036010442280c1183e00a41c080ed257e528c4448a7704362b641ee81310fc245240179258803704a400b801f012a008c021802d0002007c0118017012a010c499801b11b21e340b88017012a57d40438a228047005c00f80950082007402180eb126623643c68023016638c402d40238002005c04a8041003a17ec0114043803e01044448088803f00040948041003e05c40528091016a024c5068a131416270c4c089d31abe00b41068337064e0bcc17182e9015e0bea016c093141a33ec4498041003a04ac021802c816b007c444804081230004001801f02e2010400e80a509de131c2c188890bca02441c381a5041a0cdc0c1832705c60bec3518231141a284c50589c313ea274c6af840b19560b0cabf8c8b05ae119408383ff041d02460008041003e22242c185e502e204a400e88290256283467d943d00b618cc48f4043a3f6010a00fc041003a043c00f8091012628346678cfb020602d2048c001021e007c4498041257e07f44148a0d19f6211408184a4803f043c020801d108a007c0ff8b9f1052283466780910169007e0008041108a043c95f94a3003e07f41ee83a10b46182c245845302da2e7c74683052292376c106410f8002010408785391052283467d8103025d043e09780010082160c42283050bf600742028022821b2ed43838bb2804f3924013806c8047008c414410b8002452456e8dda82130f748a440f1874a2d02020c04100d503ae1c7855281bb1c3494e40cf8aea1cc4259848306b90216042929c8083005c02085668177000439c8f0301ba1e8c0a440b582260832020c017070201049e486c28083005c0208566816705c40004095871e0d0a044d5c7002d021e68f85028083005c02086c281030e9459e405d874a2cca02cc00101da528c95f82cd2519012e00082f913a9010600b854d0002012c0208263068a1fd400b838102520e740828b9f180a20a45058d5f1426274c4c08bd117f62eac7db8bbf093a191c3518d81195652b4144404b8002005c1a280a50a9901060008017068a05c42a64037874e2c7a014c3a50405007e0a68000802f005c0d2801f00520074020803705c6012c1798059064e1c944188a0b142e311c6af88b900ba0d0c24c83890c0236f4735822f067a042c0408203061e05f440b408180021ccc71c8225097a0c6cafb405d8006000417983270e4a20c450b88b91416357c5098d0513ea00742c883870dc20d6c23380190406123c1878c331cba04bc2b7805d025204f419b817b06da21141a786bd08e2158445588fd0501017617985911cba080c193830f0e4a0cf4150932b008a09cc0f1905b11d5016600b83bb0051012e0008029003a005c01b82e30b2201040d28387003e1b84263884500ce0d3c19b882d141a284c5058a17199e27d46238d5f11720eec193804b06860ca426593bf24ae164c2ea8059067a15241018601061e43b4393830b22a6142414940598652318c71180bb083e260a025c001000600744168a0b1abe16441938a171172284c4fa838708ce00641018727061e0db461986bd079e05ec6c78561132204ca01bc0410d6a00a400e8017034a0e1c00f803705e601741a1832900960c9c39288311426282c50b89f5188e22e402c820301020cdca4e83890c02) (q (ReplayFast.packedGroup 6 0x12c00e800117a220a45068cfb22d200dc8a48ccf22a2285c45c8a0b1abe270c2c4801707960f3c1b78395026e1a8c68b817724ae079c08c404b804e01742f240378002012c02c8037183e0a3c5068ccf12a2028407684ef012e044c3be87930f2a467c0328027009600dc60f805901da044c8cf8001051e283466780a1012e064c5098d0502522da45d68bb5037e036a076c00100b2012c01b828f141a333c050801d01620e545be8bbf03422f42058c027182500de02c804b006e005c0bc8515028a025c3be8795109200042778bbf0c661b0c53c81811051025e01381290255016602580370002046c00b813d027e307c02c877d109a025a02cc001004e2d045368bff16ee2f2c0df8ba4809700dc3bc8001004e005c0aa805502d203b436e80c508b620a45068a13109a333c4e989ab267216a201bc0271082005a004c05902350006013804b0012000438181110fca0642000c017023617b40258001101a02c401b802701e6307c709882b0c5e18cc31b8639141a284c50b8a5117722da45998cfb13ea22e418790bf186621642b5854507ee130c5df85ef0cf654dc21f40098096009c004805dab7a05a40464009802e009c08d804b00ba02c401b80f3183e384c0d5800881e702c402580dd821205b2058c0171092037408d85ed00961de43f28017006e009c0968001183e20b45068951199e04a40c8880d02561e543c9877d146a02c48cf40dd804e03cc0a8808d81ba02320a8c017109204a400b80270236012c02e8009006e04ac3c9877d01e6307c4158a0d12a2333c089919f057602c65df858b0162019206dc2bb14a22ee45b48b33176a0fe43c980db1bdd044e60f8027025218cc31b863910aa29445dc8b69166621d49cd8795061e285c28888b912060542079c017004e046c0258009006e04a40b6816907ba56f4095877d109a28c45db405d80ba03ca025c017022605140258197034a06ac02341a5832e06940138235112638dc0a28113002e06ae31980aa832f012c0a281130236009c28e8196834b012c0a28113004e17940d281b3183e011c4158633035628345098a5117722ecc1c88bb5061e270c67d89f51a0a274c61986c5269a3ed413a84cd20dd06ce0d280270bca012c0a2811304c606be71b81ab804e179431986370c7229445dc8b69176626341c88bb5071e28345098a0b1bb2270c67d89f513a6311c1058fb5098604642f785d0834b044c0a2804b004e17940cbc027125618cc2c583e90ebe04a4095878d0f261e545308b7127360e3c0c0ccff141a2544032404b8096046a0a2c0270011044e08d8027002e02b40599039035618bc04381451082011e0138c1f008d0226213811280cb04a46bd818100ca134c4c388df135e02220c9cb33165a2cf40d08b348237009c177400182360002071c0e30001063e2338000831b14e4000418799ce00020c1c97f000105fea4f800082fb0984000417b8f4200020bcc5650001006697a80008007000c00c41718b5a00020b7cdc1000105b6af6800082d70d3400041698a9200020b2cee1000105864f4800082bf0bc40004013802600020aec71d0001055e6118000827b04f40004155939600020a9caf10001028e0518000829f160c000414d842a00020a4d4dd0001051e8f9800080f701ec0004145a94600020a1ca2f000105064af80008277149c000408f811e000209cd36f000104ce95f800081bf037c000413193120002097cdaf000104b671c8000824f074c00041219342000208cc00310e10456a2b8000822756240004111aafa0002087cc6900010436a058000820f0ff40004103a50e000207bd3af000103c69e3800081df4ec400040eda2320002074d3ab0001035e8cc800081ab4e7400040d3a4ee0002068d29900010336945800081874aa400040c19e2a000205fcf79000102f687780008177000c19940b59c820002057c0ef000102b60768000814b000c109409580060eaa049c357000102461a980008113000c06b408788020002042c40300010206113800080ff086c000406d843e000202ac2250001010e10b800080830eb4000402f875e0002013c0270053212400b402781ca000400b8029005e1fd4094802714f201bc5a386c3175620ac1a2801b00da2efc09e803716fa2f444568c050002010439694e301da25e478a80128083000439683af0aca3b843d6804111b900de00085ed01da4bb4525848709d100be00083b90209009e00080290fea04a400b8549027e0d14301857f003600bc5a38bbf180a18cc38a8026805f000401787430a9202644a3939f1e2a01e40748af102ce07e4928803724064e84061403780023c547599202805f00049cf85648053039401487f50252005c0178411006e29e45df806d101900de0008029005e104401b8c1f1056283467d8345002e010c9e04037805e0d1400d805917f62eac5df858b0c660eda017c0290fea04a400d803714f223bc0174037800200a401b83450c0603b402a800101da00a401b8c1f068a062490d923d017e2a9408a4055983e005cadb8a0d19f616ec021c62f109a24da01bc01b068a00a43fa8129002e010c92c8055006d017600083af228a3d6c08c826f0199015600092bf29460b3420180ac80932ccc3908bb28087000439b80750083109cac4402981ca000400d87f502520d140b8802914f2) (ReplayFast.packedGroup 6 0x2ca45a38c1317560c3c51981a91cde011413a81e309a6242c052403780ce000400b872d005225e401b8099018201e40578153012607f45948b4717564a4411792050dfa1f7c75a81631d6500de00080170e5a00a44bc8099078e030403c80af0121002e0c7872d0faa066c80c861d0ded001e035882b142e22e450a8d23141a333c00280010016166c00382fd000600e46028b29181a2f447db8b7d006e0d0201cc00300160004003882b141a333c17e8a171172282c6af8a1313a633ec0028c05165230345e88865192600ec01c8fd1003500ee9888921168e0f740bf4007801620ac50b88b9142a348c50989d3141a276467d80050002000c53c8c05165230343558865000e2df43e691b1006e00e43e58cc51dae151c24f8a8b0ed500e62b0857b11da384c77e863b141d00de00081cd083a0e3401b843a800f002c4158a0d19f6000c0008b2910ca303460286ab14f2170c50989d312a2333c00b83cb06b62034319858b233a384c0879071019223b43f88041017625cc5a3800703ce4c7c0f69291081900de1ee80c502f500ae8d183dd25be05ea005cbbf002e0014014800b00061fd44158a1313a626046828001180a2ca45a38c0d17a2324c5f781b7175612740d3807080170014000801700162efc01483c700562fbc016c5e1025e1a52015c077010202fa014c0550e8a061c36f87b7004b02bc06a400b977e00140008017101a2fbc0db85e11f7a04bc00587b70d2a194404080d51f2e060a009c5e1025e050c01680810d290016014800501c900260e7915108810016014806b000600ac0018aa5000200249a4882b1c2628344e18cfb10b2061400d8637000a004c1fb8b4717f62ca45d58bd1181a31d42c8906708be29fc100809b113e0b82009cbef00062a9400080092692384c4158a0d138618bc2f080130b6d00165f78003000200249a4882b141a270c027800502ea004e22d8c748013000c55280050002098c39c801b17de00240288025105228345059149138633ec4ec8c471abe31ac49b807b0c7218dc1aa83f717f62ca45be8bd100264cac13240258e7217847d0812f02e2015c1258e59102a0a12004c001002e018c1aa93531c2628343178cfb007a2164021824b07ba024c98e80af006100160148003154a0024000801b000a4d2451a8938800b006c0018e8d154a002400080170796166c9a48bfb105e24e477e8ddb141a284c31b863907ba0fdc0fe8025138627644e984d301261b144b780c5168e30145948c0d04024c4435d807d0b9a001405b8d2508dd00260148003001200ae00b8829141a33ec49b8061177d009e319801a802718e431b86c7041604640f381e511f216443099596801300a4009800904c6000c74680271d1a166c000835526a6384c5068a0b138633ec6968859030a2fec290820b0d8e04640f388f9005616445e840278082042c5fd40138052002400080031d1a2fec0138355002617845f740278082042a009ce13105618bc506818b0b6d00260018aa48003000408f80168007213400b4001804e04a4000814500061c0c0048039002600dc088828f141a33ec07d88570e4e545201bc013007200240018145004e24b40758c548027000c38180370236009c00b802f0026011c0b281490112063c29986d503220d7494780cf1d6a0f5201cc00900061c0c0a280010236009c09480170ef2011c02c811100761b5c36c828f032200e422d848308f202040368a0d0182037c03c80fb03b2059c393819d0a5e2cca023c0030e0600dc08d8027002e004c0c781790dae120c0c84013805e22c418a88928013000c08d8027016622c409f81908007051400081290006002402384ef012e004c4ff893116d20e3c9cd8e13035228345098a0b142e18e467d89f51abe22e442c83dd07ee1444261890300962ecc0b6805d1665012e0a28003008e004c4ff800916d20e3c70986391262025c0d4939b141a33ec42c83f70a22240c26989131216130c24d8a171172282c6af8a1313ea000427781290096017685f830f186615142f7843f03a2068c33685c880974e6c5068cfb10b20fdc5058c47142627d44e1838f141245848a786eb25863ffa023c0090006046c0598c1f1c2618bc0c440138012000c0a2800116d62eb41c782548013000c0a28017109200240504003828a00dc000811b004e005c3bc80470efa1e4c3ca80030096164402c812d183e20ac5068cfb12a2004c4988065108a2edc515805c80cb307c0a28017004e000402585910f2a1e4c3be8bbf146a017603291a2802702b4009807701020352009c013243605aa02cc017004e4af2025c84d08a9000e01b8027002e000c0414047804e031c00b4037802e011c0558145009600dc4ff404780b2012c01b811b002e02b42fc8047027a307c709862f01ce170424380c0808f046c2fc80ad00b2012c01b80270012011c60f862f2b6e17045068a1308b633ec682885907ba05bc0fe842317ea2fc48d48b7122522cea02cc04b006e046c13180b300ba036c0d7805d023602cc0258001003a01640588bd1177e24c40d0839481b7017400b835b00b2212408d80b3009600dc050c9ff177d0176025803701b9016600e80b1023602cc131804b006e00045e88bbf126220a48a48a0d1426270c66789f51302274c8a8805906de0e541748fb507ee10dc16a880880b3))) (q (q (ReplayFast.packedGroup 6 0x1e0c3858773026a51041f2841525aa213c5118a25143a519473889d113ea252c6458fb507a207942f54009802e212400180270002005c00e800d0e9e0024385877300261d248fd8a23144a27444fa802b0f2e46aca9a874d01c61eaa009c01b0006009c0008773001a1d3c004870b005625f43cb87c1013e04f4009874d032a1c5c3d540138006009c00d8001001204f400b870b001a1d3c3878117005a18bc32880811d8a1eac439804101a63b24009402b908a005a007cf5d004d003601380030002005c004870b029a1eac47b830f001a211427f89f119f62124007400d8002006c00680028017212408381888013006c00180270002179438586ed0d461da400e80090052002c3d5878d10921dcc01591028053000400180270dda1d2444089528017006c001802700021da401480410016002437f874f003a1c2c37686a30f1a1794059805102824a6c11782490e9a164424e90fb1a7e03e44e7837919f610a4007d14d0ee5002600d8001000600140138769003a1c2c37686a30f1a179400787ab061e00c43a68591006e1cbc1d180350e9218cc42b85c7144628945148e711cee26a44e882d7117200247e88cab08e500d600d8001001e1eac01b804f001617dc38586ed0d4617943b485f50aae000c013878d288200d400340378036000c013800500021da400e80310e9a164400787ab0e161bb4351878d0bca21243b9944107ca001c4278a23144a2874a328331065e39c44fa892f19163fd461981fd0a3604cc12187488063006c0008003004e003c3d5800b0bee1da400e870b0dda1a8c3c685e5020217a402780310e9218cc42b89c5006b289422d89f52c1a13e2018c01b0006009c000800f0f56002c3b481010dda1e342f2870b109206643b9862f1d8a00ae3e088450f2d003e00d8003004e00043b4801d0e161bb4351878d0bca002c007874d0b2200ac39780310e9218cc2e28857138a288c51284651ce239dc4d489d105ae322c6ee8fd11956079c06488968063000c00080270ed2002c007802b03621cbc00e874d0b22010438586ed0d461e342fa812f007a00c402b862f01e203dc06b885723c20f743b9808f144628945148331065e51940da844313a227d47da88968057006c0018001004e00143b4801d0016003c3a685910052010413184c70e161bb4351878d0bca0d6c094884901660134301877300b61d240a583e5000e213c5128a1d14520044a32846508da0cc419789f5125e0ffc45c853d0486252402f809504a5003e014804113b610b4007402988560342013c01b00021d72011c6330046215a012c001106d00860008003112a1dcc09a910b0fe5007e00183e5083205641e9401b802e2224005401780021da2005c001013d001e00193bd229900160008cf28007198c000c0170002001438180070006002c193846b0e4e080c05e8055016a008429b815f01aa116c19b80c5105a28346678ca11019002e00183bb01ca000e00287030002007c001800b269220b45068ccf19f6006c319806910ad002e0058025003e00d4002400b804e00a4000801f00163cb4001882d141a333c67d802b003500a6012801f00e60012013c0050e06000c0038099273e01e400b80c10016007c00083c70242051a005c005003e005c424806f003e00040018007004a4d2400b800b105a283467d880d000a1c0c04c939f00ea4f140608079084e058c15f806d1ba605740fb8ebb01de136c26e877909c206e2012c017000e000c002801f00ce21240374003803e00140008003004a01249a4802712a9009600f8005082222c4000804f000e1c0c00b8029078e00942fa857f02ea3fc424080c1017e0244057808f00fe00c2014c01f00024d240018005082222c40278007004a17d42bb80290139009600f8025000900a63178954804b2ce43908be2803f005c424801e8043005c02a8007025a02d429b80d50002019c028817c803f01ac00b8849002e007c003812d0ef201543d680d5018a00a45df91b30035007e00b8849000e0014012801b004200dc031801f007218cc01d403780020d5451a8954804b009401b8003007200ee1d38954807300140008b1d0e3e2c4a01bc025000e0004031835500062552012c01b000a11643178007000a1c0c00b802117de17d42bf803d01fe3fc4021824b0fba144c98e880b0892009403c40218afa001e00b884901ca001c0028021006e023443a80550036162c31980390076288c9d6403b800239dc68f919d2aea031408a4039800a1c0c00080171e26057c36080d4806f00e401b8004807300840038001003600e401d858b0c6600fc1aa95751af628340628cfb2d3205ea01fc0050e0602e4003403b800a12fc5da40398036001c02a8001002e028c01c83550126031401d918d00422efa01dc01b004228d201cc0050e06005c043808501c100de2da8c048043001c0028021006e56f4092808c806f001c00280170052022c0db811c8043001c00287030002005c09d8085015e05ec05c808d2036022a003c0050bca001c44484050009001e01f8005802e2124072800700d600141c08001020a4d22003c82b141a33ec001801b0042001c6068bbf1dca304a003c021003620ac0028007141a333c5df86331c26410c3bc87f88043006c0018001105628546918005000e00845098d050d6a019c01b80fd01ea) (ReplayFast.packedGroup 6 0x940058007000a00347168a23144a39dc4fa8de30f5603f405a90450e910036012802b0006006c0048001000a002c3b980070c661d2407e87ab006a000c8818026800b00740018009004e00d40008025001a1dcc002874d0b22002c3a780070f7e1f0c3e2800f0e9218cc7168e731446289450e8a2908b6117473b891b13ea24bc05a919d0f560314009801506b60c3c74584cd00221cbc0da83a311cd00460138001002e002400380b50f56002c04f830f00a600bc074926f019a024408181fd056e09c4093810d045e004406c823f0e0100560128001006a000c09a83c08027009c00e8003000200943e287c30d661d9401885bd24f9003e0008773003a006c004802b006a009c0018001004a0034005800701fa1eac3e287c3000a027c3a6874f229a0c3c5118a29123622e48928783027a1cbc0da83a3008a239a002c035004e00740018025000a005c00480010032002c3a780071c5a288c5128e7713ea2774007809f00261d2400a8de32bd61eac45184bd03ea1cba00ac01d006a1acc14a876c802700ac004801b000200d400180270016003c00c800701fa0052007c01d000600d4013800100120064716800b000e1efc3e187c50026003c3c18eeb0f561ccc02a945d1905003e00480170006009c000800d145222e4511891b00161d3c003835b01c6029c3d5813107ca0c3c397800f008a0e8c20c88e6802700ac01a80090036000401380030032002c00380fd0f56004c0008009002e001c053809f0d161784664802d129e3ef41b98011256a0a6c09c40198006009400080170036002c003862f0c661d2404f80190bc219ec66481171fb216dc0b081230389002e000801b0196005c42480250012007401a80270006000400580230e9a001c03387490c6638b451189410ee6007c3c191031b7a1eac0b4872e803f00d40018009004a0004013800b000e019c3a48633029a005676287aa8017005c42480090002000c01a8005003a009c01280070f7e3ff403387490c6638b450e892f144a27743b9800b026a0f0435987650ece00c493e815b10d1002e012800d0012000400e8003006a009c00387310f7e480c3e287c300ce1d243198e2d144a27d42c584c7251e1ee40cf852d132e39cc8678c32800f00e40158001004a00cc3a685910042006c00b8027000600d4004801d000200940158773006e225444980290066027c3a7874d003e1bb4005910307ca5104003872f0f560b2c5128a1d1452117c0618291052a27744a581b50826005201bc01b0002032c00b8849006d00e64248016806f009401a80270006000400b8009005600cc3a68591003e1dcc88187ab029e0082019c001004a00ac00d88950046224c01b8028803f00ac013801d0036005c01a800300020094002800d112a1bb43df87c30f8a007c3a4858b0c6624dc5118a1d1ce239dc4d4892f1b121d3c01c818d0f0600ec3a683c106560cb401f84650fd600cc01e8896807f000c00080251cca1d2201dc009003622c426882ee807300740138035000600ac00b8001004a1bb400f8749112a18cc4e28937144639c48338db51b121d3c50e892f0f8a171401c874d109200ea01ec8c9089a00c201dc01700120014012800103ce1dcc09a8331029e090c10487aa80730094001801d00560004013801f0e9218cc49b8a231ce21bb46c4874f0047005c000800904da027a00fc01b0056009400b800100121efc00f88b11126053c694874d0b222124010401f800600d400e802b002e000401288950dda007c3a780370e9a16440118a231ce226a447d9067157207f40f3845f1092009c00e802b000200943a685910f8a1f0c3b98021066204cc1148896806f009c015801d004a001401a80030002005c004874f112a1bb404f88490bc219ec3b985d72882001c25d8a2308b611a422f81711ce216dc0f09067243607f415586f525aa1e0c7de8f0f04ae09aa00fc017109200ac00b80090002009400e8035004e000c00286ed003e008c5118e7120ce07f455c8a29117228944fa874d0b221f143e18773004204cc0a7872f0f560e8c0da831f061e30cc2bd90e70a36130a011c0270002000c00b86ed2882155a00fc01700120004189809e803b00ac000879680273bac3c1400d8dc2002600b801d1092009c0008003000a1c2c006874f0e1e00d400987490c66215c51289f51232145c50e894b0b1600243c18773026a008c44e92d5003e07c43568658806b006c0018001005625f2011c001000600243c18773026a0f9420a93a51a0d003600d80010006009c00280130e92003435a80090f061c2c263802312fa1e5c01b86ab0f5605a43978355002e00742c586330b8a215c196832b144628945148e7713ba22e416d8ccb0a0213ec2f8879b0bde16ac8fb889f0a61008e011801b0002000c00480348047000c000800d00261d243a5817302ae1de422d801700460072009c01b000200140138003001a00243c1870b00561e5c01b87ab024a05543a7872f002e007401c80130e9900e600080270036000c00b870b00561e5c00680370f5604943a7809f0e1e05542f0867b0bae124c70789cf19f6212405440378006006c00080270f2e25f400484a70f0500d6426883a8063000c319858b035a49f2009c84b10f2185a006c0010ed2212400d80010006009c0028769003a1bb43c685e50012)) (q (ReplayFast.packedGroup 1 0x44248004800300ac00d8025003a009c00180090002002c3a780070e521eac07e80b50e92116c2c592fe800b00740018035004e00ac00d80090002) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477895 : (runProg 6 (evenMask 217) (s2477895,get4 s2477895 0) p2477895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h63 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477895 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2881 u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3837,Z849,Z849⟩,⟨Z1512,Z4155,Z1512,Z1512⟩,Z2266⟩,⟨⟨(R u7 Z295 7),(R u128 Z3292 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3942,Z998,Z998⟩,Z1730,Z2420⟩,⟨⟨Z481,Z3471,Z481,Z481⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,Z1869,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3656,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z2059,Z2757⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3875,Z882,Z882⟩,Z1546,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3960,Z1041,Z1041⟩,Z1760,Z2483⟩,⟨⟨Z519,Z3515,Z519,Z519⟩,⟨(R u57 Z1220 57),Z4027,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2662⟩,⟨⟨(R u7 Z688 7),Z3713,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4107,Z1391,Z1391⟩,Z2126,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3907,Z919,Z919⟩,(R (R u32 Z1613 32) u64 64),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,Z2557⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,⟨(R Z1292 u58 58),Z4044,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨(R u71 Z726 71),Z3775,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1422 u96 96),Z4123,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R Z2169 u122 122),Z2807⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3184 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z3925,Z950,Z950⟩,Z1698,Z2378⟩,⟨⟨Z451,Z3417,Z451,Z451⟩,⟨(R u7 Z1126 7),Z3994,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1829,Z2594⟩,⟨⟨Z607,Z3617,Z607,Z607⟩,⟨Z1339,Z4061,Z1339,Z1339⟩,(R u71 Z2000 71),Z2706⟩,⟨⟨Z792,Z3817,Z792,Z792⟩,⟨(R u32 Z1483 32),(R Z4139 u63 63),(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2250,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2885 u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3854,Z858,Z858⟩,⟨Z1526,Z4159,Z1526,Z1526⟩,Z2271⟩,⟨⟨(R u71 Z301 71),(R u128 Z3298 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3946,Z1002,Z1002⟩,Z1741,Z2433⟩,⟨⟨Z490,Z3489,Z490,Z490⟩,⟨(R u32 Z1174 32),(R Z4014 u63 63),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1883,Z2650⟩,⟨⟨(R u70 Z661 70),Z3672,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,(R u57 Z2067 57),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3879,Z892,Z892⟩,Z1573,(R u125 Z2316 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),(R Z3964 u48 48),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,(R u57 Z2497 57)⟩,⟨⟨Z527,Z3531,Z527,Z527⟩,⟨(R u57 Z1229 57),(R Z4031 u63 63),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4111,Z1395,Z1395⟩,(R (R Z2141 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3144 121) 125),Z163,Z163⟩,⟨Z926,Z3911,Z926,Z926⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u70 Z1097 70),Z3980,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R Z2565 u58 58)⟩,⟨⟨Z577,Z3581,Z577,Z577⟩,⟨Z1306,Z4048,Z1306,Z1306⟩,(R u7 Z1973 7),Z2688⟩,⟨⟨(R u71 Z732 71),Z3782,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1427 u96 96),Z4127,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R Z2193 u44 44) u59 59),Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3193 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3929,Z957,Z957⟩,Z1705,Z2382⟩,⟨⟨Z459,Z3433,Z459,Z459⟩,⟨Z1132,Z3998,Z1132,Z1132⟩,Z1839,(R Z2615 u59 59)⟩,⟨⟨Z613,Z3629,Z613,Z613⟩,⟨(R Z1346 u59 59),Z4066,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2719⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1487,(R Z4143 u48 48),Z1487,Z1487⟩,Z2254,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2890 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3861,Z868,Z868⟩,⟨(R Z1533 u96 96),Z4163,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2278⟩,⟨⟨(R u71 Z309 71),(R u128 Z3307 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3950,Z1013,Z1013⟩,Z1745,(R u128 Z2467 128)⟩,⟨⟨Z503,Z3500,Z503,Z503⟩,⟨Z1186,Z4018,Z1186,Z1186⟩,(R Z1903 u69 69),Z2654⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨Z88,(R (R (R Z3078 u44 44) u58 58) u64 64),Z88,Z88⟩,⟨Z899,Z3898,Z899,Z899⟩,(R Z1583 u96 96),Z2334⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3968,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4036,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2676⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1405,(R Z4115 u48 48),Z1405,Z1405⟩,Z2156,Z2796⟩⟩,⟨⟨⟨Z189,(R u125 Z3155 125),Z189,Z189⟩,⟨Z933,Z3917,Z933,Z933⟩,Z1661,Z2366⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u70 Z1103 70),Z3984,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u44 44),Z2580⟩,⟨⟨Z583,Z3596,Z583,Z583⟩,⟨(R (R Z1317 u89 89) u122 122),Z4053,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2692⟩,⟨⟨(R Z761 u48 48),Z3787,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1450 u61 61),(R Z4131 u63 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2203,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 (R u125 Z3240 125) 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z974,Z3933,Z974,Z974⟩,Z1716,Z2409⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R Z2620 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1354,Z4070,Z1354,Z1354⟩,(R Z2033 u48 48),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3827,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u32 Z1492 32),Z4147,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2258,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2899 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3866,Z875,Z875⟩,⟨(R u32 Z1537 32),(R Z4167 u63 63),(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2289⟩,⟨⟨(R u71 Z313 71),(R u128 (R Z3314 u96 96) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3956,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,(R u128 Z2473 128)⟩,⟨⟨Z510,Z3509,Z510,Z510⟩,⟨(R Z1210 u96 96),Z4023,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1912 6),Z2658⟩,⟨⟨(R u70 Z677 70),Z3707,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1387 32),Z4103,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3903,Z905,Z905⟩,(R (R u32 Z1609 32) u64 64),Z2339⟩,⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z3972,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2547⟩,⟨⟨(R Z553 u44 44),Z3569,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1275,(R Z4040 u48 48),Z1275,Z1275⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4119,Z1415,Z1415⟩,(R Z2165 u105 105),Z2803⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3921,Z942,Z942⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1825 u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4057,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),Z2696⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,⟨(R Z1454 u61 61),Z4135,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2219 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3247 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,(R Z3937 u63 63),Z979,Z979⟩,Z1722,Z2413⟩,⟨⟨Z474,Z3462,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4074,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2045,Z2753⟩,⟨⟨(R u65 Z830 65),Z3831,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u32 Z1497 32),Z4151,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2262,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3839,Z850,Z850⟩,⟨Z1513,Z4156,Z1513,Z1513⟩,Z2267⟩,⟨⟨(R u7 Z296 7),(R u128 Z3293 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3943,Z999,Z999⟩,Z1731,Z2421⟩,⟨⟨Z484,Z3472,Z484,Z484⟩,⟨Z1167,Z4011,Z1167,Z1167⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨(R u6 Z651 6),Z3658,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1376 32),Z4080,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2060,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3876,Z884,Z884⟩,(R Z1560 u63 63),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3961,Z1043,Z1043⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3517,Z521,Z521⟩,⟨(R u57 Z1223 57),Z4028,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2663⟩,⟨⟨(R u7 Z691 7),Z3715,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1392 32),Z4108,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2135,Z2783⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3138 121) 125),Z141,Z141⟩,⟨Z921,Z3908,Z921,Z921⟩,Z1640,Z2356⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3372,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),(R Z3977 u63 63),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1796,Z2560⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2685⟩,⟨⟨(R u71 Z727 71),Z3776,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1423 u96 96),(R Z4124 u48 48),(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2170,Z2809⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R u125 Z3186 125) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3926,Z951,Z951⟩,Z1699,Z2379⟩,⟨⟨Z453,Z3424,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2598⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1343,(R Z4062 u63 63),Z1343,Z1343⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u1 Z795 1),Z3818,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u32 Z1484 32),(R Z4140 u48 48),(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2251,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z2887 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3858,Z860,Z860⟩,⟨(R Z1529 u96 96),Z4160,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2274⟩,⟨⟨(R u71 Z302 71),(R u128 Z3301 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3947,Z1003,Z1003⟩,Z1742,Z2434⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨(R u70 Z664 70),Z3675,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1380 32),Z4084,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3881,Z894,Z894⟩,Z1578,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,Z1773,(R u57 Z2499 57)⟩,⟨⟨Z528,Z3539,Z528,Z528⟩,⟨(R u57 Z1231 57),Z4032,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨(R u7 Z700 7),Z3721,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1399,(R Z4112 u63 63),Z1399,Z1399⟩,(R Z2142 u58 58),Z2790⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3148 121) 125),Z164,Z164⟩,⟨Z928,Z3912,Z928,Z928⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z428,Z3378,Z428,Z428⟩,⟨(R u70 Z1099 70),Z3981,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,(R Z2566 u58 58)⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,⟨Z1309,Z4049,Z1309,Z1309⟩,(R u7 Z1974 7),Z2689⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,(R (R Z2194 u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3199 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3930,Z963,Z963⟩,Z1707,Z2393⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z3999 u48 48),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1840,(R Z2616 u59 59)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨(R Z1347 u59 59),Z4067,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3824,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1488,(R Z4144 u48 48),Z1488,Z1488⟩,Z2255,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2893 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3862,Z870,Z870⟩,⟨Z1534,(R Z4164 u63 63),Z1534,Z1534⟩,Z2281⟩,⟨⟨(R u71 Z310 71),(R u128 Z3311 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3951,Z1019,Z1019⟩,Z1746,(R u128 Z2469 128)⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨Z1193,Z4020,Z1193,Z1193⟩,(R Z1904 u69 69),Z2655⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3095 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3900,Z900,Z900⟩,(R Z1584 u96 96),Z2335⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3969,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨(R Z550 u44 44),Z3564,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1237,Z4037,Z1237,Z1237⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,Z4116,Z1409,Z1409⟩,Z2158,Z2797⟩⟩,⟨⟨⟨Z190,Z3158,Z190,Z190⟩,⟨Z935,Z3918,Z935,Z935⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨Z437,Z3385,Z437,Z437⟩,⟨Z1105,Z3985,Z1105,Z1105⟩,(R Z1821 u44 44),Z2583⟩,⟨⟨Z584,Z3602,Z584,Z584⟩,⟨(R (R Z1318 u89 89) u122 122),Z4054,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1979,Z2693⟩,⟨⟨Z766,Z3789,Z766,Z766⟩,⟨(R Z1451 u61 61),(R Z4132 u48 48),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2205,(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u125 Z3241 125) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3934,Z975,Z975⟩,Z1718,Z2410⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2630⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨Z1356,Z4071,Z1356,Z1356⟩,(R Z2035 u48 48),(R u125 Z2728 125)⟩,⟨⟨Z814,Z3828,Z814,Z814⟩,⟨(R u32 Z1493 32),Z4148,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2259,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z2900 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3868,Z876,Z876⟩,(R u32 Z1539 32),Z2291⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R Z3315 u96 96) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z3957,Z1031,Z1031⟩,Z1752,(R u128 Z2475 128)⟩,⟨⟨Z512,Z3510,Z512,Z512⟩,⟨(R Z1213 u96 96),(R Z4024 u48 48),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1918 6),Z2659⟩,⟨⟨(R u70 Z679 70),Z3708,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1388 32),Z4104,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2117,Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3904,Z907,Z907⟩,(R (R u32 Z1610 32) u64 64),Z2346⟩,⟨⟨Z391,Z3341,Z391,Z391⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,Z2548⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨Z1277,Z4041,Z1277,Z1277⟩,Z1952,Z2681⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4120,Z1416,Z1416⟩,(R (R Z2166 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z3922,Z945,Z945⟩,Z1693,Z2372⟩,⟨⟨Z446,Z3403,Z446,Z446⟩,⟨(R u7 Z1120 7),Z3991,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨Z1322,Z4058,Z1322,Z1322⟩,(R u71 Z1994 71),Z2698⟩,⟨⟨(R Z786 u96 96),Z3805,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R Z1475 u89 89),Z4136,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2220 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 Z3251 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,(R Z3938 u63 63),Z980,Z980⟩,Z1724,Z2414⟩,⟨⟨Z477,Z3467,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3652,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4075,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2048,Z2754⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3832,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1499,(R Z4152 u63 63),Z1499,Z1499⟩,Z2263,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2883 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3840,Z854,Z854⟩,⟨Z1514,(R Z4157 u63 63),Z1514,Z1514⟩,Z2268⟩,⟨⟨(R u7 Z297 7),(R u128 Z3295 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3944,Z1000,Z1000⟩,Z1733,Z2425⟩,⟨⟨Z486,Z3483,Z486,Z486⟩,⟨(R u32 Z1168 32),Z4012,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1879,Z2648⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,Z2061,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3877,Z886,Z886⟩,Z1571,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3521,Z522,Z522⟩,⟨(R u57 Z1225 57),Z4029,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2664⟩,⟨⟨(R u7 Z694 7),Z3716,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1393 32),Z4109,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R (R Z2138 u44 44) u58 58),Z2784⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3142 121) 125),Z161,Z161⟩,⟨Z924,Z3909,Z924,Z924⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u70 Z1093 70),(R Z3978 u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,(R Z2562 u58 58)⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,⟨(R Z1294 u58 58),Z4046,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2686⟩,⟨⟨(R u71 Z729 71),Z3778,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1424 u96 96),Z4125,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2185,Z2810⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u125 Z3187 125) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3927,Z952,Z952⟩,Z1701,Z2380⟩,⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u7 Z1129 7),Z3996,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1834,Z2610⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2712⟩,⟨⟨(R u1 Z798 1),Z3820,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u32 Z1485 32),(R Z4141 u48 48),(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2252,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3859,Z863,Z863⟩,⟨(R Z1530 u96 96),(R Z4161 u63 63),(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2275⟩,⟨⟨(R u71 Z303 71),(R u128 Z3302 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,Z1743,(R u128 Z2464 128)⟩,⟨⟨Z495,Z3495,Z495,Z495⟩,⟨(R u32 Z1178 32),Z4016,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨(R u70 Z667 70),Z3682,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1381 32),Z4085,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3896,Z896,Z896⟩,Z1579,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3966,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨Z529,Z3546,Z529,Z529⟩,⟨(R u57 Z1232 57),Z4033,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2674⟩,⟨⟨(R u7 Z701 7),Z3722,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1403,Z4113,Z1403,Z1403⟩,(R (R Z2143 u44 44) u58 58),Z2791⟩⟩,⟨⟨⟨Z187,(R u125 (R u121 Z3149 121) 125),Z187,Z187⟩,⟨Z929,Z3915,Z929,Z929⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z431,Z3380,Z431,Z431⟩,⟨(R u70 Z1100 70),Z3982,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,(R Z2567 u58 58)⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨Z1312,Z4051,Z1312,Z1312⟩,(R u7 Z1976 7),Z2690⟩,⟨⟨(R u32 Z745 32),Z3784,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1439,Z4129,Z1439,Z1439⟩,(R (R Z2195 u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3200 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3931,Z972,Z972⟩,Z1710,Z2395⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4000 u48 48),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,(R Z2618 u59 59)⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨(R Z1348 u59 59),Z4068,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2017,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3825,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1490,(R Z4145 u48 48),Z1490,Z1490⟩,Z2256,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z2894 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3863,Z872,Z872⟩,⟨(R u32 Z1535 32),Z4165,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2283⟩,⟨⟨(R u71 Z311 71),(R u128 (R Z3312 u96 96) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,Z1748,(R u128 Z2471 128)⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,Z1905,Z2656⟩,⟨⟨(R u70 Z674 70),Z3691,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,(R Z4089 u63 63),Z1385,Z1385⟩,(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3096 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3901,Z902,Z902⟩,(R u32 Z1595 32),Z2336⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3970,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,Z2541⟩,⟨⟨(R Z551 u44 44),Z3566,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1269,Z4038,Z1269,Z1269⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨Z709,Z3737,Z709,Z709⟩,⟨Z1410,Z4117,Z1410,Z1410⟩,Z2161,Z2800⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3178,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3919,Z937,Z937⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3986,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1823 u44 44),Z2586⟩,⟨⟨Z590,Z3606,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4055 u48 48),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1988 71),Z2694⟩,⟨⟨Z769,Z3792,Z769,Z769⟩,⟨(R Z1452 u61 61),Z4133,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2214,Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3245 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3935,Z976,Z976⟩,Z1720,Z2411⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2639⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1365,Z4072,Z1365,Z1365⟩,Z2039,(R u125 Z2734 125)⟩,⟨⟨(R u65 Z821 65),Z3829,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1494 32),Z4149,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2260,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3873,Z878,Z878⟩,(R u32 Z1540 32),Z2294⟩,⟨⟨Z315,(R u128 (R Z3316 u96 96) 128),Z315,Z315⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,Z1754,(R u128 Z2477 128)⟩,⟨⟨Z513,Z3512,Z513,Z513⟩,⟨(R Z1214 u96 96),Z4025,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1920 6),Z2660⟩,⟨⟨Z682,Z3710,Z682,Z682⟩,⟨Z1389,(R Z4105 u48 48),Z1389,Z1389⟩,Z2122,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3905,Z913,Z913⟩,(R (R u32 Z1611 32) u64 64),Z2348⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3974,Z1079,Z1079⟩,Z1789,Z2551⟩,⟨⟨Z559,Z3572,Z559,Z559⟩,⟨Z1286,Z4042,Z1286,Z1286⟩,Z1958,Z2682⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4121,Z1417,Z1417⟩,(R (R Z2167 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3182 u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,(R Z3923 u48 48),Z947,Z947⟩,Z1695,Z2374⟩,⟨⟨Z448,Z3408,Z448,Z448⟩,⟨(R u7 Z1122 7),Z3992,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3615,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1333,Z4059,Z1333,Z1333⟩,(R u71 Z1997 71),Z2699⟩,⟨⟨(R Z789 u96 96),Z3806,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1481,Z4137,Z1481,Z1481⟩,(R Z2221 u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3253 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3940,Z986,Z986⟩,Z1725,Z2415⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1863,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3653,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),(R Z4076 u63 63),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2051,Z2755⟩,⟨⟨Z845,Z3833,Z845,Z845⟩,⟨Z1500,Z4153,Z1500,Z1500⟩,Z2264,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2884 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3841,Z856,Z856⟩,⟨Z1525,Z4158,Z1525,Z1525⟩,Z2269⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3296 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3945,Z1001,Z1001⟩,Z1736,Z2427⟩,⟨⟨Z487,Z3488,Z487,Z487⟩,⟨(R u32 Z1172 32),(R Z4013 u63 63),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1880,Z2649⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨Z1378,(R Z4082 u48 48),Z1378,Z1378⟩,Z2063,Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3878,Z889,Z889⟩,Z1572,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z3963 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,(R u57 Z2496 57)⟩,⟨⟨Z526,Z3524,Z526,Z526⟩,⟨(R u57 Z1226 57),Z4030,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,Z2665⟩,⟨⟨(R u7 Z695 7),Z3718,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1394 32),Z4110,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R (R Z2140 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3143 121) 125),Z162,Z162⟩,⟨Z925,Z3910,Z925,Z925⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3979,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R Z2563 u58 58)⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨(R Z1295 u58 58),(R Z4047 u63 63),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2687⟩,⟨⟨(R u71 Z730 71),Z3780,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1426 u96 96),Z4126,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R (R Z2191 u44 44) u59 59),Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R u125 Z3188 125) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3928,Z954,Z954⟩,Z1704,Z2381⟩,⟨⟨Z457,Z3432,Z457,Z457⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1837,Z2613⟩,⟨⟨Z612,Z3627,Z612,Z612⟩,⟨(R Z1345 u59 59),Z4065,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2713⟩,⟨⟨(R u1 Z800 1),Z3821,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1486,(R Z4142 u48 48),Z1486,Z1486⟩,Z2253,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3860,Z866,Z866⟩,⟨(R Z1531 u96 96),Z4162,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2276⟩,⟨⟨(R u71 Z308 71),(R u128 Z3304 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1008,Z3949,Z1008,Z1008⟩,Z1744,Z2465⟩,⟨⟨Z501,Z3498,Z501,Z501⟩,⟨(R u32 Z1181 32),Z4017,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z1902 u69 69),Z2653⟩,⟨⟨(R u70 Z668 70),Z3686,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u32 Z1382 32),Z4086,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3897,Z898,Z898⟩,(R Z1582 u96 96),Z2329⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3967,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨Z532,Z3557,Z532,Z532⟩,⟨(R u57 Z1234 57),Z4034,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u7 Z703 7),Z3724,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1404,Z4114,Z1404,Z1404⟩,Z2154,Z2792⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3150 121) 125),Z188,Z188⟩,⟨Z931,Z3916,Z931,Z931⟩,(R u1 Z1656 1),Z2362⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u70 Z1102 70),Z3983,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1818,Z2579⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨(R Z1316 u89 89),Z4052,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1977 7),Z2691⟩,⟨⟨(R u32 Z751 32),Z3786,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1442,Z4130,Z1442,Z1442⟩,(R Z2196 u59 59),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R u125 Z3239 125) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3932,Z973,Z973⟩,Z1715,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨Z466,Z3439,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R Z2619 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,(R Z4069 u48 48),Z1353,Z1353⟩,Z2023,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z808 1),Z3826,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1491,(R (R Z4146 u48 48) u63 63),Z1491,Z1491⟩,Z2257,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3864,Z873,Z873⟩,⟨(R u32 Z1536 32),(R Z4166 u63 63),(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2287⟩,⟨⟨(R u71 Z312 71),(R u128 (R Z3313 u96 96) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3955,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2472⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨Z1202,Z4022,Z1202,Z1202⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1386 32),Z4102,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3902,Z903,Z903⟩,(R u32 Z1598 32),Z2337⟩,⟨⟨(R u1 Z382 1),Z3337,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z3971,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,Z2545⟩,⟨⟨(R Z552 u44 44),Z3568,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1274,Z4039,Z1274,Z1274⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4118,Z1411,Z1411⟩,(R (R Z2164 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3920,Z939,Z939⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1824 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z593,Z3611,Z593,Z593⟩,⟨(R (R Z1320 u89 89) u122 122),Z4056,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2695⟩,⟨⟨Z772,Z3801,Z772,Z772⟩,⟨(R Z1453 u61 61),Z4134,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2217 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3246 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3936,Z977,Z977⟩,Z1721,Z2412⟩,⟨⟨Z473,Z3458,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3649,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4073,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2043,(R Z2749 u113 113)⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1496 32),Z4150,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2261,Z2862⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z880,Z3874,Z880,Z880⟩,Z1545,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3959,Z1037,Z1037⟩,Z1758,(R u128 Z2480 128)⟩,⟨⟨Z516,Z3514,Z516,Z516⟩,⟨(R Z1215 u96 96),Z4026,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1921 6),Z2661⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,⟨Z1390,Z4106,Z1390,Z1390⟩,Z2124,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3906,Z916,Z916⟩,(R (R u32 Z1612 32) u64 64),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3975,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1794,Z2554⟩,⟨⟨Z562,Z3574,Z562,Z562⟩,⟨(R Z1291 u58 58),Z4043,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),Z2683⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,(R Z4122 u63 63),Z1421,Z1421⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3183 u58 58) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,(R Z3924 u48 48),Z949,Z949⟩,Z1696,Z2376⟩,⟨⟨Z450,Z3415,Z450,Z450⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1336,Z4060,Z1336,Z1336⟩,(R u71 Z1999 71),Z2700⟩,⟨⟨(R Z790 u96 96),Z3816,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨(R u32 Z1482 32),Z4138,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2222 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3291 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3941,Z993,Z993⟩,Z1727,Z2419⟩,⟨⟨Z480,Z3470,Z480,Z480⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1866,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2054,Z2756⟩,⟨⟨Z847,Z3835,Z847,Z847⟩,⟨Z1506,Z4154,Z1506,Z1506⟩,Z2265,(R Z2880 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477895 ok2477895)
