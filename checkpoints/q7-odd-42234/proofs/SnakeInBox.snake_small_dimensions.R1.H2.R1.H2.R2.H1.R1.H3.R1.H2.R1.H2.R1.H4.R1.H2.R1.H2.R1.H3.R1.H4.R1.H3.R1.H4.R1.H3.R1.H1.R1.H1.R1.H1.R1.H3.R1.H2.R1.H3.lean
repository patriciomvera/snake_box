import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 61030076833839) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 15301640197) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103366643761306) (lf 62128917192777)) (node (node (lf 647215) (lf 1024107) (lf 647215) (lf 647215)) (node (lf 252227970163589128) (lf 13422362641) (lf 252227970163589128) (lf 252227970163589128)) (lf 140200686117047) (lf 14967070923)) (node (node (lf 84022336846697872777953286) (lf 3227907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 981871590655615122) (lf 3227973) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308727) (lf 131955623329876) (lf 12819308727) (lf 12819308727)) (lf 8560262138234951729288) (lf 7449960523))) (node (node (node (lf 172037) (lf 1144046262788374702) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 1187975) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 696388)) (node (node (lf 663569) (lf 16980484285) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 16107044881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 15101239453)) (node (node (lf 1253401) (lf 3211535) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 12214648886) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 1319069) (lf 3162463) (lf 1319069) (lf 1319069)) (node (lf 35737953542185) (lf 128657491050586) (lf 35737953542185) (lf 35737953542185)) (lf 981897982156300482) (lf 62129722712109))) (node (node (node (lf 1122313) (lf 132507192074417) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 14564384919)) (node (node (lf 46730922074131) (lf 140203773386943) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 3244315) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3195259) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184567) (lf 138553766936676) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 132507057873101))) (node (node (node (lf 9887797121271134814212) (lf 2040023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88858040197222780681601030) (lf 16912449543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956079) (lf 123709622493337)) (node (node (lf 117108525703317) (lf 141304224686273) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 119858042454056) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 123710025195679)) (node (node (lf 32437673631771) (lf 3195179) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 117661166649416) (lf 103915996881045) (lf 103915996881045)) (lf 43985364631560) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 12214255621) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433594008) (lf 139654889193596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040730831) (lf 8855504637150434525356)))) (node (node (node (node (lf 1204357) (lf 69826438291503) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 15704342533) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 132505178595533)) (node (node (lf 1695889) (lf 1040475) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 14362001425) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 2214830107) (lf 3211591) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 119861129461846) (lf 855785096552431766) (lf 855785096552431766)) (lf 12175256455500821782594) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 1974385) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 12080021511) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 14564368581)) (node (node (lf 1712273) (lf 8523735103) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 16980287645)) (node (node (lf 18143619751945) (lf 3326223) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 138550679928886) (lf 35737416605737) (lf 35737416605737)) (lf 47833655337027) (lf 17248821457)) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 139652607492186) (lf 66524279119913) (lf 66524279119913)) (lf 1679437) (lf 68727060930661))) (node (node (node (lf 79791760605864921497911300) (lf 141303419347153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 15033171975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 999917878962077846)) (node (node (lf 29139004497941) (lf 141304359002337) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 69825498701855)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855234388183685070992) (lf 116561118134336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 927851487757353094) (lf 129757943210180)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703145) (lf 16643981414) (lf 106115288703145) (lf 106115288703145)) (lf 1695823) (lf 130307900350637))) (node (node (node (lf 1286277) (lf 1761463) (lf 1286277) (lf 1286277)) (node (lf 100617059377319) (lf 10200743953) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 136904298930377)) (node (node (lf 7822122132367603810436) (lf 141303956119745) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 40686628405315) (lf 140202833862863)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101167217803412) (lf 13422608456) (lf 101167217803412) (lf 101167217803412)) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 106113677910173) (lf 12885426181) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 14966972615) (lf 1957999)))) (node (node (node (node (lf 1335431) (lf 140203907735787) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 123709085556937)) (node (node (lf 1433759) (lf 745531) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 15033171985) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833775) (lf 15101288605)) (node (node (lf 118209782161559) (lf 3260681) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 102266795671606) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 128657222615126) (lf 31339772813337) (lf 31339772813337)) (lf 129206509478091) (lf 130857723322538))) (node (node (node (lf 73735) (lf 62129722499121) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 12482723847) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 118761551593620)) (node (node (lf 1812127763) (lf 17249067247) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064398032928) (lf 1135030266031079580)) (node (node (lf 252219172996677640) (lf 3277077) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 91882494582086001678942224) (lf 116560715481146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687899719) (lf 141302345375905)) (node (node (lf 6375612447) (lf 3162479) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023577) (lf 131956428636256) (lf 66524816023577) (lf 66524816023577)) (lf 7315529805) (lf 68727060930605))) (node (node (node (lf 7379454313395251101828) (lf 141303419117745) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56627600613411) (lf 835591) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 119311441764505)) (node (node (lf 83417800140907063963435012) (lf 141304358969537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3227941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286629) (lf 125357211287616) (lf 33538930286629) (lf 33538930286629)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280873) (lf 136355146301546) (lf 136901614280873) (lf 136901614280873)) (lf 5302214727) (lf 132507057823949))) (node (node (node (lf 1679517) (lf 17249018041) (lf 1679517) (lf 1679517)) (node (lf 819750800901554310) (lf 12080021521) (lf 819750800901554310) (lf 819750800901554310)) (lf 96114251527134608856825886) (lf 9150593986187843240136)) (node (node (lf 47830433718291) (lf 9482770506747171569856) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 122610245099679)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930791) (lf 138551887888456) (lf 34638441930791) (lf 34638441930791)) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 123708011454623) (lf 14227767301) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205571098) (lf 1712209) (lf 62129856929839)))) (node (node (node (node (lf 1597603) (lf 140203907735727) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 8265082710607389065360)) (node (node (lf 1187857) (lf 8389492796) (lf 1187857) (lf 1187857)) (node (lf 101716705222793) (lf 835601) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751548574) (lf 16980336845)) (node (node (lf 7895918115861830975622) (lf 3260685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 15101321377)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (lf 120410416439491) (lf 1941613))) (node (node (node (lf 1122439) (lf 62129655382064) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 13422362631) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 6308945942)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 105563317338136) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 53332690034775)) (node (node (lf 88520954929289) (lf 3227927) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 7248584772)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 15301656676) (lf 101717107974297) (lf 101717107974297)) (lf 1679563) (lf 110016824881924623630434348))) (node (node (node (lf 368645) (lf 9445818464107209818288) (lf 368645) (lf 368645)) (node (lf 30239724199971) (lf 16107044871) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956091) (lf 119311441666201)) (node (node (lf 117108257235091) (lf 141304224751857) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 105564391079976) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 105785658223678075989245982)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32989107363860) (lf 136352327729216) (lf 32989107363860) (lf 32989107363860)) (lf 44535120437257) (lf 60480052314150)) (node (node (lf 53328528793625) (lf 11274616837) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 138554572243056) (lf 136902151184537) (lf 136902151184537)) (lf 7449862223) (lf 139104127590605))) (node (node (node (lf 385041) (lf 141303956054201) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 9150593986187843141784)) (node (node (lf 30238650327059) (lf 3162371) (lf 30238650327059) (lf 30238650327059)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 140202699579551)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088619008022) (lf 123159530176596) (lf 34088619008022) (lf 34088619008022)) (lf 119311039013001) (lf 1117024664621220008)) (node (node (lf 123708011454617) (lf 14630469637) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 62128917192783) (lf 69826572574799))))) (node (node (node (node (node (lf 548883) (lf 69826438324303) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 15301910628) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 104466155389082) (lf 101553310987325458780586000)) (node (node (lf 9961593105864873607174) (lf 1024091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 252227970163572744) (lf 13422960712) (lf 252227970163572744) (lf 252227970163572744)) (lf 140200686117039) (lf 14967070875)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 981886983952629915) (lf 3293509) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (lf 8560262142083443769480) (lf 7449960491))) (node (node (node (lf 303109) (lf 1080995317913600174) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 10201653272) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 696340)) (node (node (lf 1187977) (lf 140754468831420) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 16107315312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 16980385997)) (node (node (lf 18143619768341) (lf 3244303) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 128655075131446) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 15101272273)) (node (node (lf 12684861589) (lf 3277151) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 131956025983066) (lf 35737953542169) (lf 35737953542169)) (lf 1053955576194228418) (lf 68726792478821))) (node (node (node (lf 40134926082057) (lf 132507191877809) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 14967038151)) (node (node (lf 29139004465171) (lf 1153061708313116862) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 69825498701911)) (node (node (lf 119307817394325) (lf 3277083) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 139653278580836) (lf 101717107875993) (lf 101717107875993)) (lf 1679557) (lf 132507057873069))) (node (node (node (lf 1286289) (lf 2039991) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 16912539772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956063) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 141304224555201) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 123710025162959)) (node (node (lf 32437539397651) (lf 3244331) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 119860189937736) (lf 846777897163456660) (lf 846777897163456660)) (lf 43985364615176) (lf 132506789388457)) (node (node (lf 53330676293657) (lf 12214902838) (lf 53330676293657) (lf 53330676293657)) (lf 9150418326558640242840) (lf 13893198023) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335429) (lf 110620845065368920025317422) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 15704563818) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 123709085573321)) (node (node (lf 1302663) (lf 1040443) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 14362484822) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 15101288661)) (node (node (lf 118207768879251) (lf 3178761) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 6510329936)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 12175328513094859710530) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 62129856946257) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 12080701492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 14564368533)) (node (node (lf 1204243) (lf 8523604031) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064666533936) (lf 1135030266031145164)) (node (node (lf 252219172996694036) (lf 3178773) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62126769446957) (lf 139650191573046) (lf 62126769446957) (lf 62126769446957)) (lf 56629748359235) (lf 15101206689)) (node (node (lf 2214846491) (lf 3195245) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 125359358771296) (lf 66524279119897) (lf 66524279119897)) (lf 5167996997) (lf 62129722662989))) (node (node (node (lf 110512261243017) (lf 141303419314385) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 15033491552) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 123709622509781)) (node (node (lf 46731190542357) (lf 141304359002305) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 52232909938767)) (node (node (lf 101715631349897) (lf 3277089) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320592) (lf 117660629778496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 963880284776317062) (lf 129757943210148)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 16912449638) (lf 106115288703129) (lf 106115288703129)) (lf 5436465223) (lf 139104127639757))) (node (node (node (lf 1417349) (lf 139654621479094) (lf 1417349) (lf 1417349)) (node (lf 783718705347707014) (lf 10201735192) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216672815) (lf 123709622395033)) (node (node (lf 7822230220957683957892) (lf 141303419248833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 140202833862815)) (node (node (lf 10404369013426501156891) (lf 3260721) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103366241058964) (lf 128656283091016) (lf 103366241058964) (lf 103366241058964)) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 123705863954589) (lf 12885991488) (lf 123705863954589) (lf 123705863954589)) (lf 4228358203) (lf 16040714439) (lf 62129856929895)))) (node (node (node (node (lf 1597575) (lf 132507192090831) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 132505178579145)) (node (node (lf 1695903) (lf 13946306041454304903226) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 15033573472) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 14698586317)) (node (node (lf 100615985488019) (lf 3178765) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 6510215200)) (node (node (lf 270233571774644244) (lf 3162443) (lf 270233571774644244) (lf 270233571774644244)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (lf 120410282221763) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 62129789829200) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 12483354682) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 1761367)) (node (node (lf 14295127719955) (lf 17249067231) (lf 14295127719955) (lf 14295127719955)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292766964886405152) (lf 1135026967093543068)) (node (node (lf 88520954929301) (lf 3326229) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 117660227125306) (lf 97318524526761) (lf 97318524526761)) (lf 47834057990211) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 136354475212896) (lf 66524279021593) (lf 66524279021593)) (lf 7315497029) (lf 68726792429645))) (node (node (node (lf 237585) (lf 9445818464107210014928) (lf 237585) (lf 237585)) (node (lf 30239724216359) (lf 1106022) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 123709622509769)) (node (node (lf 83418980732527781374738436) (lf 141304358904033) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3309861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 12885737536) (lf 31339638464533) (lf 31339638464533)) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 138554169589866) (lf 136901614280857) (lf 136901614280857)) (lf 6375989323) (lf 132507057823917))) (node (node (node (lf 1679533) (lf 16712016057) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 12080783412) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 8265118743802991411352)) (node (node (lf 30238650343447) (lf 9482770506746634698944) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 140202699612367)) (node (node (lf 120407060603027) (lf 3309885) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 139651399532616) (lf 34638441930775) (lf 34638441930775)) (lf 128107668906181) (lf 1117024664621449416)) (node (node (lf 106113677893785) (lf 14228168788) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 53331750412365) (lf 69826572574823)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 8855446076609906966672)) (node (node (lf 139273) (lf 17249050861) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 1187942) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 16980336797)) (node (node (lf 7896026202252887867526) (lf 3293453) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 123710025179345)) (node (node (lf 1286299) (lf 3211601) (lf 1286299) (lf 1286299)) (node (lf 31339772715033) (lf 123159932829786) (lf 31339772715033) (lf 31339772715033)) (lf 129206509461699) (lf 62129722712165))) (node (node (node (lf 1237127) (lf 132507192107241) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 13422878792) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 5839044630)) (node (node (lf 84672462880915) (lf 17114718431) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 53332690034767)) (node (node (lf 119307817394327) (lf 3277079) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 12483084346) (lf 132503030849705) (lf 132503030849705)) (lf 98530627489893313900199942) (lf 7248584740)) (node (node (lf 3468267126628559306774) (lf 3252619) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 136901614297269) (lf 128658162139236) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 110016824868412175078228012))) (node (node (node (lf 368669) (lf 9445818464106941382832) (lf 368669) (lf 368669)) (node (lf 56628003266595) (lf 16107233392) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211759) (lf 136903762043033)) (node (node (lf 99516339626131) (lf 141304224751841) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 109962437656616) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 123710025195735)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 30789882642452) (lf 138551351017536) (lf 30789882642452) (lf 30789882642452)) (lf 43985364631620) (lf 6912786470)) (node (node (lf 53330676293663) (lf 11275378728) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 139654083887216) (lf 136901614182553) (lf 136901614182553)) (lf 14027448523) (lf 139104127590573))) (node (node (node (lf 647185) (lf 136904835801273) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117051) (lf 9150593986187708924056)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 9371954918371161194702)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 30790016876566) (lf 125358553464916) (lf 30790016876566) (lf 30790016876566)) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 7084274890716363292816) (lf 14630821978) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637226) (lf 53331750395977) (lf 69826572574767))))) (node (node (node (node (node (lf 548899) (lf 69826438324271) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 835589) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 101553901283135817486237712)) (node (node (lf 1302673) (lf 1024059) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 14698504347)) (node (node (lf 84023517546408279781031942) (lf 3260675) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 12080431156) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 9371950412022486253726)) (node (node (lf 981886983818403986) (lf 3342661) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292311) (lf 138552693194836) (lf 12819292311) (lf 12819292311)) (lf 8560262142083443753096) (lf 495455339819909162))) (node (node (node (lf 565253) (lf 1144046262788145326) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 11274616839) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 5704810516)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260897) (lf 16980385949)) (node (node (lf 13745439023113) (lf 3260687) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 131953610063926) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 17248821465)) (node (node (lf 1286293) (lf 3318163) (lf 1286293) (lf 1286293)) (node (lf 66524816023605) (lf 136354072559706) (lf 66524816023605) (lf 66524816023605)) (lf 1053962173398221003) (lf 59930565189709))) (node (node (node (lf 79790579942186610048679940) (lf 141303419347177) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 14630469639) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 122609976533143)) (node (node (lf 46731190509587) (lf 141304359002361) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 101715094446217) (lf 3326235) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 139650460008506) (lf 132504104607913) (lf 132504104607913)) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 10671579287) (lf 3277179) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297257) (lf 15704342630) (lf 136901614297257) (lf 136901614297257)) (lf 15906480325) (lf 139104127639781))) (node (node (node (lf 1417361) (lf 2089175) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 141303956250849) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 50029725442067) (lf 3309867) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366442524836) (lf 123158724870216) (lf 103366442524836) (lf 103366442524836)) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 87045020344130017658339344) (lf 12482723845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433495704) (lf 14966972619) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597573) (lf 110621361578709332567638062) (lf 1597573) (lf 1597573)) (node (lf 23092294615075) (lf 16107044869) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311931) (lf 132505178595529)) (node (node (lf 1433735) (lf 876635) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 14630469649) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866543) (lf 15101288653)) (node (node (lf 100615985504407) (lf 3211529) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 6510329888)) (node (node (lf 2214830101) (lf 3260743) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 125358687682646) (lf 35737953558581) (lf 35737953558581)) (lf 12175328519692063703115) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 62129856946225) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 12214255623) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 119311307415701)) (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 292768064666533920) (lf 1008926177527169180)) (node (node (lf 252215324504653832) (lf 3195157) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62126769446953) (lf 105565599039546) (lf 62126769446953) (lf 62126769446953)) (lf 47834058006599) (lf 123709622460577)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 15033221216) (lf 35737953443865) (lf 35737953443865)) (lf 7315497035) (lf 62129722662957))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841275035683) (lf 15301640199) (lf 25841275035683) (lf 25841275035683)) (lf 9298010295745849426076) (lf 119311441764553)) (node (node (lf 46732801155093) (lf 141304358969585) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 136349643374616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 69825364451415)) (node (node (lf 119309428072601) (lf 3178789) (lf 119309428072601) (lf 119309428072601)) (node (lf 8855301943827497287824) (lf 119859653066816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 963883583378350214) (lf 127558718357668)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 17046683750) (lf 136902151184565) (lf 136902151184565)) (lf 6376005711) (lf 139104127639725))) (node (node (node (lf 1679493) (lf 2039929) (lf 1679493) (lf 1679493)) (node (lf 819747502366670982) (lf 11274616849) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216672799) (lf 136904298930329)) (node (node (lf 1237015) (lf 9482770506747171700960) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 102815008792731) (lf 3309873) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 131954818023496) (lf 846777897163456660) (lf 846777897163456660)) (lf 119310502125705) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 13422362629) (lf 106113677910169) (lf 106113677910169)) (lf 4094124075) (lf 16040845519) (lf 69826572574827)))) (node (node (node (node (lf 1335443) (lf 132507192090799) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 16912449541) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977645) (lf 132506252353741)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 15301640209) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 16980336853)) (node (node (lf 118208171532435) (lf 3195149) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 15101321433)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (lf 129206375243971) (lf 129758144315562))) (node (node (node (lf 319495) (lf 62129789829168) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 12885426183) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 52232641372183)) (node (node (lf 10134659219) (lf 17249067199) (lf 10134659219) (lf 10134659219)) (node (lf 10994736881380318609451) (lf 100065759117336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421881) (lf 1135030265628426396)) (node (node (lf 84122774184073) (lf 3162391) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 56630151012419) (lf 1876069)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 68726792429613))) (node (node (node (lf 368657) (lf 9445818464107210014896) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 15704342535) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244527) (lf 123709622509721)) (node (node (lf 86321931657363) (lf 141304358904001) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 100066832859176) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3326245) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 128655746220096) (lf 33538661720085) (lf 33538661720085)) (lf 40136939708425) (lf 7382818886)) (node (node (lf 53328528793629) (lf 10200743941) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288604825) (lf 139653681234026) (lf 106115288604825) (lf 106115288604825)) (lf 6375989319) (lf 139104396091597))) (node (node (node (lf 918828892453732484) (lf 16711884985) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 12214255633) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 9150593986187843240088)) (node (node (lf 47830836387863) (lf 9482770504547611443392) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 140202699612319)) (node (node (lf 120409073885339) (lf 3211583) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (lf 128106595131529) (lf 1117024664621449384)) (node (node (lf 123705863938201) (lf 14362001413) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 53331750412361) (lf 62129856897103)))) (node (node (node (node (lf 1089541) (lf 140203773485231) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 1187847) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311901) (lf 8855446076609772716176)) (node (node (lf 270353) (lf 141304224653501) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 15704342545) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 15101239501)) (node (node (lf 7896026205551489900678) (lf 3326221) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3260753) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136297) (lf 125358956118106) (lf 66524279136297) (lf 66524279136297)) (lf 129207314800843) (lf 68727060930667))) (node (node (node (lf 1368199) (lf 132507192107185) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 14227767303) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 51682885550102)) (node (node (lf 1220629) (lf 17114718399) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 69825498701915)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 98531217785703672605851654) (lf 6778552356)) (node (node (lf 10805829787) (lf 3162491) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719529) (lf 131956697071716) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133) (lf 132507057873125))) (node (node (node (lf 630813) (lf 9445818463007429755056) (lf 630813) (lf 630813)) (node (lf 56628540137507) (lf 16643981319) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 123709622493385)) (node (node (lf 117110136283283) (lf 141304224751809) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (node (lf 270246767524872212) (lf 139650862661696) (lf 270246767524872212) (lf 270246767524872212)) (lf 360328107062231048) (lf 60480052314150)) (node (node (lf 35736342732825) (lf 12080021509) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084382990303170461848) (lf 138555109113976) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14027448519) (lf 9298240007368016167116))) (node (node (node (lf 385055) (lf 1153058409375531192) (lf 385055) (lf 385055)) (node (lf 252227970163589156) (lf 12885426193) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115691372719) (lf 1794139)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3178821) (lf 120409073868947) (lf 120409073868947)) (node (lf 279253966913847318) (lf 14227914836) (lf 279253966913847318) (lf 279253966913847318)) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 8264866511433774596240) (lf 15033171973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637210) (lf 62127843418185) (lf 69826438324327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438291535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 1089638) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 114912858317001)) (node (node (lf 1433745) (lf 1040491) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 14228267092) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 1843297)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 12282290327) (lf 139652204838996) (lf 12282290327) (lf 12282290327)) (lf 1663051) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 1144045712696787118) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 11275395112) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 5704810516)) (node (node (lf 1450129) (lf 8523735135) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356162593) (lf 16980287693)) (node (node (lf 18143619768329) (lf 3293455) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 136351656640566) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 15101272225)) (node (node (lf 1548445) (lf 3342687) (lf 1548445) (lf 1548445)) (node (lf 31339638497305) (lf 138553095848026) (lf 31339638497305) (lf 31339638497305)) (lf 1053962173263995074) (lf 59930565189677))) (node (node (node (lf 79791760533807327459983364) (lf 132507057856689) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 14630838362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 14430036119)) (node (node (lf 46732801122323) (lf 141304359002353) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 10201382936) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 69825498701903)) (node (node (lf 119307280490633) (lf 3178785) (lf 119307280490633) (lf 119307280490633)) (node (lf 7084346957107568115856) (lf 109964048269376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3309947) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 16107044966) (lf 136901614297241) (lf 136901614297241)) (lf 1941709) (lf 130307900350669))) (node (node (node (lf 1679505) (lf 2089143) (lf 1679505) (lf 1679505)) (node (lf 100616656707747) (lf 17046757502) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 141303956250817) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 11275124776) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 123710025162911)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524820) (lf 125357748158536) (lf 103366442524820) (lf 103366442524820)) (lf 110514274869385) (lf 136904835899561)) (node (node (lf 87046200935750735069642768) (lf 12483338298) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405299277976) (lf 16040714443) (lf 9298240007367613317292)))) (node (node (node (node (lf 1204359) (lf 110621361574202983892762670) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 16107217008) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 132506252353743)) (node (node (lf 1695879) (lf 876603) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 14630920282) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866527) (lf 16980386011)) (node (node (lf 118208171548823) (lf 3227913) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 53332622835744)) (node (node (lf 4093911069) (lf 3293511) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 14362132566) (lf 31339772813353) (lf 31339772813353)) (lf 113813212455107) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 62129856716849) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 12214919222) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 14295802005)) (node (node (lf 1812111379) (lf 69826371108926) (lf 1812111379) (lf 1812111379)) (node (lf 25841543503907) (lf 17046839422) (lf 25841543503907) (lf 25841543503907)) (lf 292768064666468384) (lf 1135030266031145116)) (node (node (lf 252219172996694024) (lf 3227925) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 91880723694654925561987088) (lf 109963645616186) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630151028807) (lf 141302345441441)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 128657893703776) (lf 66524816023593) (lf 66524816023593)) (lf 5436448837) (lf 68727060930637))) (node (node (node (lf 7379382255801213173892) (lf 132506789224625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239321546787) (lf 15301927012) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808193998979228) (lf 136903762043093)) (node (node (lf 46732801187861) (lf 141304358969569) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 52232909938719)) (node (node (lf 119309428007049) (lf 3195173) (lf 119309428007049) (lf 119309428007049)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (lf 963883583311200390) (lf 129757741613220)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (node (lf 101716973658265) (lf 131957099724906) (lf 101716973658265) (lf 101716973658265)) (lf 7449747535) (lf 139104396091621))) (node (node (node (lf 1417373) (lf 17249018089) (lf 1417373) (lf 1417373)) (node (lf 819750800968704134) (lf 11275477032) (lf 819750800968704134) (lf 819750800968704134)) (lf 96111964126363120197550110) (lf 136903761928345)) (node (node (lf 30238247673875) (lf 9482770506747171700928) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 120407194837147) (lf 3326257) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (lf 119311039013061) (lf 132506789159081)) (node (node (lf 123705863954585) (lf 13422862408) (lf 123705863954585) (lf 123705863954585)) (lf 4228341803) (lf 8781650092566125297862) (lf 62129856929871)))) (node (node (node (node (lf 1597587) (lf 140203907735759) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 132506252353737)) (node (node (lf 927837191354318982) (lf 8389500989) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548590) (lf 14698586269)) (node (node (lf 6715326495144419672198) (lf 3244301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 15101321425)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (lf 129207314784459) (lf 130857655943338))) (node (node (node (lf 581639) (lf 62129789599792) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 12886007872) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 6308945990)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421873) (lf 1826911)) (node (node (lf 119307280507029) (lf 3211543) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974313) (lf 139653010145376) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 110016382146554406048989228))) (node (node (node (lf 630801) (lf 8892402629997261095088) (lf 630801) (lf 630801)) (node (lf 56628540153895) (lf 15704580202) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 136903762043081)) (node (node (lf 99516071190675) (lf 141304358772929) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3162407) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 32989107363876) (lf 131954281152576) (lf 32989107363876) (lf 32989107363876)) (lf 44535120453641) (lf 7382818854)) (node (node (lf 35736342749209) (lf 10201636888) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 136355548954736) (lf 136902151184553) (lf 136902151184553)) (lf 7449731143) (lf 139104396091565))) (node (node (node (lf 253969) (lf 141303956185273) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 12215001142) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 9150562459341049888920)) (node (node (lf 47832447000599) (lf 9482761497348356702400) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088619008038) (lf 119860995244116) (lf 34088619008038) (lf 34088619008038)) (lf 128107668971721) (lf 1117020815994978472)) (node (node (lf 123708011454621) (lf 14362386518) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 62127843434569) (lf 62129856897071)))) (node (node (node (node (lf 73733) (lf 1144046262788374734) (lf 73733) (lf 73733)) (node (lf 55528357404707) (lf 1105937) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 1744981)) (node (node (lf 401425) (lf 17249050813) (lf 401425) (lf 401425)) (node (lf 128105521160329) (lf 15704662122) (lf 128105521160329) (lf 128105521160329)) (lf 9371806279240076607646) (lf 16980386005)) (node (node (lf 7896026205551422750854) (lf 3162383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 14630568026) (lf 66524279136281) (lf 66524279136281)) (lf 129207314768067) (lf 62129722712141))) (node (node (node (lf 1630343) (lf 141303419363561) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 14228185172) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 51682885550102)) (node (node (lf 29138736029715) (lf 17114587327) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 53332690034719)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 98531217821735768159698950) (lf 59380406452260)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719513) (lf 136354743648356) (lf 106115288719513) (lf 106115288719513)) (lf 1712333) (lf 139104396091627))) (node (node (node (lf 630829) (lf 2089209) (lf 630829) (lf 630829)) (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956087) (lf 136904298930389)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 117659019165736) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 17044376608787) (lf 3162411) (lf 17044376608787) (lf 17044376608787)) (node (lf 103916265447589) (lf 116561655005256) (lf 103916265447589) (lf 103916265447589)) (lf 40136872591368) (lf 136905372803301)) (node (node (lf 53328528777241) (lf 12080685108) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150449853405433594024) (lf 139654620758136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14966989007) (lf 9298240007368016167084))) (node (node (node (lf 647199) (lf 1040509) (lf 647199) (lf 647199)) (node (lf 252224121671548936) (lf 12886089792) (lf 252224121671548936) (lf 252224121671548936)) (lf 106115691372703) (lf 51683154018330)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 837756402579759250) (lf 3195205) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 128657088397396) (lf 105015777091735) (lf 105015777091735)) (lf 8560226109437932765320) (lf 61030211084363)) (node (node (lf 8265006124671624773776) (lf 15033475168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 62128917192781) (lf 61030076833871))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef43a54cd38c5e0daa668c3c9193d32461e48c90999f1f5403a49a1937e2682666c42906c924a64d38909810624244944ccb896220bc3884cc982fa1a22663cc871401331623a84d899871adc3884cc182fa100a65fc7d100e932f636388ae99771f5442e4cb98fa22172656c7d5195932de3f98754996b14c43ad4cb38fe61d5a658c48b07f932be18c8096995b1f5c03a493d937e24f2655c405095932a60e7849c927f270c49f4ca790ce2862652c42f07f9328e3d4873a9943163c2784c9f868a137264ec43507f9326e40b860f10b13266376859d0d11325e3ed8074992b00940108624992711ec6024c91868a137a647c59f0d1132361ad89dc9917110403a4c8191a223746404c89879208fc1514c87804a008c39e4c858a5e1d52641c8cf11b6320650c887f1429256e4dd895a98ff277463ec02300420d6a63dc51b0b0931e63e288a298ef14e431b8c758bb21d52639c923131726ec4c54c718d9614e431b4c6f8a4e1d52636c43f09bd31ae21f88a298d3104c1ab4c67871e0d6a632c5c300e9318e281873c98c31ebc3d8806098bf1d343a585c50fa601d262cc5eb18b13176164879698b7085c1b54c59863a025a62bc59f0592006a629c2570ead30b615c83fe980713cc3104a4994922ebc4408bb5111a2e6c34c8a9313fe1a6c03a84370d2a221c5db8a4b185a300c1fd83fd05d20af40be801b1146231c5d88b79175a1fac3aa8c2b8c42149c27984f0980730b45248baf11022ed44468b9b0d322a4c4ff869b00ea10dc4438bb71496123c2468097185622f445a8bad11461e643eb8bb10fd6300a628c0ff01fa2ffa626c3f90d1130b65248baf11022ed44468b9b0d322a4c4ff869b00ea10dc4438bb70d0a10041748c4c984f02f43114a49985a2edc5248c2716f1303610b874e949331445da8a49181a0b0454989ff0b721aa403a4c2d98a22ed45248c0d05822a4c4ff88891736165c6164c2798a22ed46068a49058e0b241608a93149627fc6298405184e0fdc2178439086a006c5a780751602164404b885f17660e941ac80bd019a02ec0838ac298ab116c0414c5398a22ed46068a490f160b0454989ff0b7201d40cd8c4c98a3292460682c705920b045498a4b13fe21fc4418bb71736167c2ce85970036025c03a817d091e313e0d383fc989b228c45a83fc989711e41fe4c4981ee0de2623c5030c41311612b837698872b0c61dc0f70c71292660682c1152627fc61d8a49176e21fc4448bb5173605d460e4a49987630341608a93149627fc5248bb511062e6c0bd8175184a01d461fc5c70f1d292661d8a49152627fc0cd8c07187e310645888a2987f2a4c4ff819b180e1e3a61dcc3f14962a4c6068c3b0d122e6c4448bb711062ed416382c913fe310460387c511361aa40d28bab11862de4228848f091611ec42f8097163a2d3c5d9839906f2188407684f30a0602ec5b2801b0a8213c2620c78f187f292c5498a4918761a245cd8889176e309424783fc9877292460682c7058230ec5cd8889176e30f645f83fc98772a4c52589ff18562edc43f8bb518731a64616c69b00e9292660682c71526292c1fb8c2d176e29245da888317361a24615c6f50de6025a524cc2d176e30341608a9313fe10e42178435185601d45a78b01175a217c5d983a5080a0d5c1ac8a490fd21e3a524ca9314962a4452489fd0eae1d54103886510ce1e3c5c58b1d184a14e429b825f0352020c353892116f223fc06388fd000d30de0638622986b1d3c3a48767048530460038229182130b660682c1152627fc43f8889176a2e6c21c8c1d8d3201d2606cc0d0802292c5498c1d176e30b461287970f2230344ff8c2b176a220c5cd859d012e30ce2468402985b30745db8c0d091e100a615c439180d309e54989ff0b3e16545cd8883176a10e421b8074983b303454989ff10fe2ed460e840110fe2ed421c8c26983b1e546038439080130365498a4b13fe30ac0cc8c0d02f616ec6128bb710fe309c5da8c070f2916ee3c8879705ea16ec03a4c0d9856066454989ff173630344418c1c98572a4c4ff8c2d02fa05c45cd83fb110630ac5da8c070f2130b64ff8a4b15260fec0e38c2b0f221e5c2dd8c2d003630bc0ba859d00ea025c1798c3186320852617c19b030130b65498a4b0b3e166c5cd8097111212345db4c2b838e2a4c52589ff063a025c40d85e7176e1e5443f8889176a2e6c0ba8c06981b2e6c4418bb511122edc3ca8a93149627fc2028199085e10dc21a8b4f00ea2c042ca8591185605dc00d87910fd22eb460683a50eae0d5c1258217042930ae5cd8889176e2a4c5258097185320743c84c27952627fc43f8889176a2e6c21b859700e9309640e881b012d308e4908c2180c2307e47f8914983b301c5da4c1b8fd62eb260cc7eb0ead305e47c8006982b167c3ca4c13800e304603088f9181f26fc4894c0b9816247a606c85f1765302e4df899898130ba41fd4c078f9a1f2c03a4c0588520ff2601c8330be217bc2938755175930062a0859909e12ffe12e825f17fb001c04188fd138624825fdc92101052fe64488b3697ef13b43c74bf5878605625f9c0e30c612fc611f874c97d32fa45f24bef874a2c4a5f4cbe717d208fc5f6cb1317d70ebc56a4be997ce0e741cc823f15b12f9e1c5836517cb2f8c58983a515e52f8e1c9839915ed) (ReplayFast.packedGroup 6 0x85c543864f10f3309c1b4464f953e195c53782250436089c5398a87042e2204555887914d635cc32786209a4f2a7c32b8a6f1a37089c53988811ad121e60a48d30820b2a2c08286511aee2a1c1ddc7370c41041654f8d27042e195c537822707762a2c6b78d7d150e309c1dd865714de085c1138a8b1ade35f45438879020a2a4a43cca9f0e6a194c5418d130f362a8c46f87771a35041654f83bb154e195c5378217044e08945458d6f1afa2a1c6b98a6b071629cc50e89cf01320dac202843f10f210d453f83e50182032c53d81e306de018425684b31226115c13d88fb025e24d40824d7d94d62a2c5378a730c9a192c5418a931afa0f9454f8d4d087e349a6bec043071629cc50e809906de0ed453f81e3026204bc05e80ad06d6101425684b3036a0c8c08289391206248c04185f50e2535ee12b875a9adf2a7c6b78d269aef19643288a831a262a1a6b7c65714de0eec553822714e6085c6b78a6b0cb219445418a870a0635dc6bcc0bd0c4935de05280a302a20db40768111087e10d453b8a7f14f60e746bac45306f135be32b8a6f07762a9c1138a73042e35bc3258a9306ca35b443cc405087e21e453f4d6f844e29cc10b8a8706ca101421f8a7f1ada35ba6b9c7a51ae3141439c4d6f90f22a4c3298a830a06189243cc3b303c612cc13d81308777195c537822714e6085c1dd88791ade2a1c31583689adf18946b6c0bd06d121e654f887910f61ce468dc0a9014e1e643cd8d1a9ad714c454d43bb8cae29bc10d822507762a0c331866f150e29ac282864f89fa193c3114d319a620daa327ca1d139e026406080cb18250eee32b8a6f0a062a1c3338a6b0086197c549864f1516089c5398217153e0eec44083651ad32aac698c4351a610eee1e683bb03c629fa1ddc38b077629dc6a0c0f7025d195e6a08a9a8c9f195c3278a830a062a1a6b3c79b0e7135960ee80c90255358e00389591ac3270c47e4d5f83c2308e6118082981f018460789569abb03dc31d4d5b85ba0b5c2594d5781ee0dea6a0ca9f1a822a8c3cd87eb042e1ce43ab8835040e0b5c6ab4d598c0220ca6abc273143a273c05380a301321d5c3aa8833106a092c27185af0aa6172c150838b1aae23fc47e891512fe001c0308507018a188a6abc2fd143a0264490895912d226240418261065e14ec6aac45d1aa303fc1bc4d41953e35044438d509aa7076c22e84b09aa32abc4638d269a832a7c6a087a30e6e35445554d1f814e02941d283931a3e29fa6a8cd450d2a22345474d4781920d626a2c621150d350e06686249a83085c39a80a701461ce42798d411506140c5438d43154e35141c582a104961d5c1c58a9f0152029c052806700ca1fa43fe8859155e1f944338a7707320e4c53f8c6d14e5351654f821709e6350454180a701463514150824b0eae1d6c3fe85311a9e2aba6a2ca9f042e13cc6a08a830a062a1c6a184f70e6a02a4053806700ca35143f487fd10b22abc3f28d470eb614c46a7c8651515352e20384ac9a8f1ff455787ff042e219c53b8d4f08a2352c1ea8a6b1a8e0de26a7c7530ffa2abc3ff87e9143a273c04c88c310ca1adc5458c510c79352e043808508a212546a58a73086a3536315836a9a9729dc50e89cf01320d3c1f083790ca231445454d458eaa1d5c29885550a5e2a2c3258651152629ac6a28d4990d229da6a2cd47025e35140f18a73079229fa6a3ca1d139e026407780f317fd351650e89cf01320de4097812d035e02fc5ff4d438152029c051864f0eda2a2c42d82a50a621fa43acc24b0eb1350605480a701461dbc42d82a50afe1fa412585270eb134fe3f48d3d84961d5a69dc3a51a73101c1ab4d3798a229da69ac887153d34ce3cd8d129a63223c53d4d2f92260182696c22718c534ae3778a8a9a53221c5574d2791022aaa692c47b09b5305e47d8c169a472a6c690c5310c6d347e68b8a769a3b03343114d1b90ba2a8a68cc881153d345e24084dc9a2b03341ac4d138a061ce24c9c9bf1325344627685b70a45343e4708d0d0d4e322a686c8a30d5232b265cc6151971322e2218c8a9a1717042de87489a131a8c64b88a30d4a322a683c5b90b4134162e380750d4a1f92681c5c30a3d34062e1852299ff019403380a90fca217267eccf719f71f6c61c4cf999ee1f5c61c4cf79146110461c4cf5902e183442d4cf387aa07e40ac4cf18cd61cca677c43f06cd33b60d08cac99d70d1426b4ce9872631f2673c85d19cb0c444294c8d84ca0a9a641cc9513e1320635c870c983b0bc403a49fd994e27544e7801d142227f460e886310be278450c888b10fe222444389e5142a27e45048c8313ba0e344f4842f11461a6c6034c1d93fa0e2c5088ca713aa273c00e8c8113d2218c42f89e114320e341ca888b10fe22244ee89d913ca28544fc843506ce0d9406f823b183927f65088ca713aa008c01089fd10be2864445887f110e279450a8a09191a320e4e7801d07a610d44518367034a301a4feca11190227a464189fd10c6218442f89e113ea281450c887f08be1b0c50a88d9141a338e3f988ae99b70c4c1384cd985e20da2653ccdb01ee2784653887f111228544fc8c9519b13386041846f19bf24944da8976999f111c2228cce99bb14c43aa4cdb93ea00940108865143221fc4448a1513f2189466cc69513e1335e11f876319ab)) (q (ReplayFast.packedGroup 6 0x19c03189d31bde231c4698aab0d623464408886707f60ff453b8a9b05921a140be801b04e21e3c3cc88450f7a2a5c39d8739042e13cc15284f114de149c6bd4def919e02a40518089010e28840328aa3116221941fd83fd15162a6c6f78df1153e0b343f580190422153c4408aab11361a545438cdd0c422a0c279874f0afa2a5c0828df38f361cea6f8c86510ce288404288cf07fa22c41fd8a9b1bde05f408f86851516274c62e878f0036226c03280670fce138453b8a1d139e02640318df111ae1ad428a8c7709e2149c3ad8c510c7537c644d8aab0f32226403280670fce02940518a7f11ee1064392868b14e62a1c31180bd02a60d9c1b5823f07c937be0448087010a019c0328063151e060400a8017059a16843c7889b1bdb220c5554ddf8a1a1dca6e6c0ed06f1233e44f806700ca018c4678a73089e235446888d709922a8c55386b50d62227c5558405014a028c0428a2113a6219c458886514ee0e4c1ac8357113202f410b88810f321ea454f8a970f221e3c3a783f718ae18a405d815b0239233e44f8aab080a02a405180891442377c39288cf11a62a8c45888651132220444187990f522a7c5478a970f1e1a2c2cf8a870a9e1884279874f0e9215f46e64de18f521ce26efc85f10ce29dc0318067113e1ad43588a93085229fc5558405154e23dc1cc8ddf017a038c53581e3025603dc6a74ddf873228744e780991442274c6f0886515162a6c44c88810f322a7c3c787910d0a315c63b80ab017603b41bc863b0c720dec0dc853717fd376e076863c9bb3085c39d4c3d8f321d2a38acc3d1bbe2aac38a868b11062a3a61ecdd9187a2a8c35b8a931b5e2a0c4338a771bb62a2c38a86b70152029405186390c6e30ec076852714d619946ebcdd702a537a61c98db4987b37644598c3c9bcb03b431c4c3d9bb2377c6f48a7f15563794202840d110629ec5478683187937a65558de908f637ae4428a7a9bd32aac05380a509b610146f24de784ae0dea6f2c0a9014e226444087991bc72a7c40888589bc3204468c4ddf9bb61c5404480850d2a1a7c37e4ddd9b622aaa6edc8651bb32abc6d587150112021434a869f0e01375e317857c9a2f029c05288cb1a2d37563f587549ba71e644514dd18a4e363a6cec0bd1b39373e06e836a9b9b08fc3bc4dc187be038c1f24d9d89e618c2694c2270e7523ee6cd888d153d1c5603380630e2a23ec37286ef0d5923ee47d87150d6e019c0318aaf1b3a1ab434086831b822a8c69487bf0152029c6e688590fd2373c68dca7f014e029445784511116346a6e7c0a701521efc42c87e9115e117c6a44dcd9b9a1efc41f878e9b9b1efc05480a71b921fa442e889f1b9722bc445845107fa29ea6e4c0a9014e216c44d88569b83367438a8a931a922abc54386b71b81371e4308aa69b8b20943c74dc38f321ce26e0cdaf0c66287404c86210e1617e454d87f3115e1d5c3aa830508da138c29d8c7398e6020a6dfc0cd06b536be300870a9b3b2abc38a86db11122a3a62ac22706ad30ae3df8826920704441df815891fb029c052838b073231b453f48fb8e2a019c03186b50db61aca38ac089010a36bc03380630e2a1ad436f86b28e2b2a1c54586b70112021451089d30e2a2a4c37e8d9d0cfa1a04341885f10ce22fc3388675153623f461586390c4603b405e88fb0176081400d48fb869e048450e89cf0c7218dc3108623015a138c00388f911f624ac06888ff831a1c3247ec121154e29dc35b8a1d139e029405180991442274c5398393185618e431b86210c4603b405680ff09c614e405e815117fe02ec1bb801b040a240c0038a7b11fa0ff447f842f1242315453f4c2b985618da6dec25d0ead240e53b8a73143a273c05480a3013218e431b86210c4602b407f852709c613cc06780070afe23e448088fb1206251c4a0896302d236f425081e50e1936f65538a7714e60e4c53f83df08a6101c3b7837709560fc45518a9b04be223c19582b29b77095c5374715950e2a2c35b80a901461c5431b86210a4e13cc2be8d6b9ad62a0a6d9c885155536765438a8b1b3a1adc04480850e0636cc6dcca6b1b6f30ec6dac86714ed36ce05280a3184e054a6d8c87f155d36be55787030e0a36b63478dab90fe2aaa6d4c2270e79369e19682809b4b149c2be4da383c61c326d0c85f154d367e35b86389b3b1adc07686391515366e05480a710221efc42c4d9990be34a26cbc32d1069365620283569b2718046c8c6b90e15363e3f487549b1b149c2bf4d8b8fd62a6a6c4c7e919ba2a6a694cd29153d361e2d186889b0b231c4514d8390c629da6bec7fd0ea935be30088389a4f11442348d1b89b610bc53d4657876a137a327c7e90ead041654f865714de346c32b8a6f0c9e089c5398217020a29ac3d2c0e306d5041632b8a6f044e29cc10b836b020a195c5378d270716193c1138a730436089454f8a1d139e026405e8d6f01ee03c453b83b514fe35f409881e303ba2a4c32e8a831afe001c47c88fb122601843d28d818a021ce26bfc4f70a52157a6bec65714de089c5398d27020a193c05e8d6f01ee29dc021812715061974549870d0d8635de4338aae9adf0e2c096812b008609dc541865d1526078c53f83b506f629da693c65714de089c53982171a4e0d926b4c277025934c607b8d748c9f195c537822714e6) (ReplayFast.packedGroup 6 0x13f4311875518ee1d6c31d8637060e314405686c5055f020c0808925136a24ea082c8fd0a4e1b2c34a8c2b0c661a3c5498d830ce219d454b8a870152029c0518d2714fe188427985050afe188c1578aaf095e231c6cd876f020a29bc39d879910b21fa43ab88f984ae36d2257c8fd18561b2c3478a930d2a18cc5438aa71b0619d433885271a4e29fc54b86210a0a028c05484f30afe188c1578aaf017a14dc29c8a1d014e02644e78aa30eea23e431c86c512421d5c1258d371a9e0a8410b873b0f5a018448989bf123e020c19388370e1212ba6a7ca1d0132273c1e183cf14ee29cc0638bfe895f092c50e80a7014602644e782a1042e1cec3d6883100c2244c4df891f01060c1425884af074a10141b38a729a6f287404c89cf018a2ffc6da4921817a287404c89cf0fee020c49089c3122a34dc389882b105e1cec10b8d4f00c2064406784b314e60e2c1b44d4f842e029c05280a31ab60e2c1cc815105420e1c53b4d378132273c38481e100c21eb4195883891f302f4365868f152623f429b85390e2a287405280a30132273c0768635015a0544386838b0786076c53b8bff0eae0ddc3f4845108a6353c46142af817a2a5c29b85390242287405280a30132273c36186390e161c3407680ad03b607840a882af15461dd43f983c31a6e1d5a157c551143a02644e788290ede18145378999133626fc4e188f9123e2454496800701060184068825104420abc1064d278d961a5461588fd0c661a3c5538a931b0619c433a8a87015202940518d99155e1b0c310863909e603b42bf8623017a05441df83d514ee349c3ba4d99952e2a9c05480a7014a028c4658d1f0c46366431080bd09e615fc3ba83d509ba054468b845101da37ea6ccc8cb1b36041439d87991b0a101421f835714e5347e465838b1a3e345c53b4d83952e2a1c6c18aaf143a02644e7862109e613f44678c770eb618ec6288db49b071b0c31084f3119e18da615c85f1855346e3d6873a985738746158d99010e022455788251a36227c44d8a9b18562a8c3f986cb1c3a1a3c54988fd0d86372c342878e9a372a6c6158aa3155e1fcc3658e1d0d1e2a4c47e86c31a3623f454d8e1d0d962abc615868f15261b0c55187f3115e117c6c14e238246188a615c85f0d96387446c88fd0d1e2a4c54d8aaf18561b0c3b58d2115053886125875a9c3f0cb441c48cf8152028c2938531119d38765558e1390fe37226e3c6631c2523f65458dc7151623f47044dbb88a23732636c7fd18a523f65458865155e36dc55186cb010e0214347869515262a1c4348a9b14ee31b46938a7f093a117c4438a9f0f7e23f444f83790d9636ec3f4878f0d0a0ff470dc88b14f536ee50e809913a628844e788af11161b24363862306ee29ec05683fd07f62ffc0be82c909c2006a47ecaaf1a4e29fc22f86cb0d1e2a4c34a8a871536287404c89cf11f9349e55786cb0d1e2a4c34a8a871536287404c89cf11c2349c47ece1711fa22bc36486c70eaa1d5c311862109c602b45ff4c6d814e02941c58399072629fc53988e118d923f61bc839311f936de3658db70d2a38226dbcdb710521b2c50e80a50146026404389cf01122a1c704868f152621a453b864110ca2a6c4128aaf0fe6221c54f8dbb115e1b2436387550eae188431184e3017a2ffc05680c106f229ac1c581509b771b2c228846908be29ec53f8d27085e226c6dd4e198f52344a70ac3d509a936de6db8e09955637de4328db09b771e3c34283fc9b6f1c544328aaf1b6e38543244db790d203b44328aaf0d961a5454380a7014a29dc54d8df706f21144234845f14f629fc21784d51b6e0f546dd837a9bef0294051838b073e29ac6ebcc2702b536de0428a21022e368605c83fc9a9f1ac453d48fb8fd62a7a365c715015202940318067151e1b2c47d86ad0d6638246fb48fb8d962a3c05480a50146353c34f8a9311f62a8c4448aaf1b422a2c35c8daf1b6e2a0c53586370c72149c0768dd69b4336845474e118152028c51080890b061614286854e91f7353c5478e11111223ec5574e119a9e38445474e178152029c3f487fd10b21efc54f4dc990be2aba615c0a9014e021c0448dc918562172693c0a7014a349a70ac527196e2a6a709c76518f538464638df698f702a40518c7a9c1f14c4706c6010ab5382e43788a29c1323243994e078d7234826f6c7cf0152029c46c875f10b91b2e54786cb151636864328df68d972a3c6fb86cb1b4135ae05380a5079a31b2691c40706b11b2e5478d230e4a1c5403180671ad61b345578ded150e1acc3658db49c0b101445146cb951e1b3455786cf0d96188c3108a9b1a3e381422888c30fd2381c31a83750eb9381e50e8099139e18ec2988537150619ac53580c117fe0dea702c379143a02644e7863501ee29ac3358a8309ea31443ad4e0386f231441bb4d1f8716347c47ec8fd14e5248e49180829bdb2a3c691869f1bd9380607b8dff8a6218ea6b5ca8f1ad637da6dcc0ed02a135ae69186371b7219ac6b54d4f9bda2a3a691ca8f00c6019c54986ad1a9e19443328a8b15061ae46914dfd8f9e36126a7c889155e29ac6a78a929bf70de453b4d4f9a9e36de35c8db69bf3219433c4df791122aba6fac6b90c7137c635c8da29bdf22d43584d19802e05f46c348cf8afa2a0a358c85f119e029c05180871442))) (q (q (ReplayFast.packedGroup 6 0x10bc4514cdb85223a4c5c1804b18ae2c5c74884a107d22a1451e84d7080a10a466d8afa9d271dc4738c66f10f9397e1ab837b1d12085c7384cdb87260d5c10b82ab05421dbc1258b7d17020dec659837701fe3aca148cc57162e3a4431983e913e6397c72a8b8319b6134c26683fd1d263a5457d83931d9a3afc55e80f706f20dec4358769068a2e04190863309422a1451e88a511ae19d45be8ec71d8a0a4461ecc3d10693b3605b819701d53a4e66d84cd068a2e04269832118ae2c5c7488e55170618cc72f83e916f63a4c1b38afb07263afc55e80f706f20dec766886a9da308441244ecd89422a1451e88a511962e145be87a91d8a20d275fc04b02a13a4e66d84cd07fa0d145c08c571d22395431989f3016e065c0758ccd042e21ac39d88cb1d7d336e62b8b171d2239545c18e5f150e27cc66d8b7b0ed23a5457d83931d9a2af407b837b04960aa47498e891d9f074c26a4ecd8ed2012c15582a9042e08cc11e835b06ae02f4202815107f607cc18982cd00ea1f1c7364cdb98ae3a4472a863319b621aa765c42f11d9336e66d8a8711aa232c46b8b81170a3a7c3d48ec9880a226266dcc571d223954319804b10d6315c51f8a8713e6235446588b117022e145be87a90e7639d410b87eb05422dfc73182c919b53b1e76288370eaa17c429385829d8b3ac43a981b90c793b0e10983fa9d7b3af45c34ec1809619bc0ac4ea79d320aaa74bc0f715793a26020804b157a03dc1cf812e9cbf3a443198c57147e397c74b8c570ed228fc54389f31d822e146d0842d085601d428c87490f8e3a2272fce910c66315c51f8e971cbe2e1c7538b7c9d8310bc6d0c4d51b4206fc08f4ebb85ca0fea72fcb7b1cbe03b462b8b1711a223544658b8317022e143d4873b042e0a8c666824b15f60e4c1bd4ea781da3a447538b8111d63aea753cb7b1cbe03b462b8e910c6628fc3f98ebb11c62e143d48ec10236047400a809104e23a9a760c04b1ce9397e62b8e910c6628fc72f8e97899a368474b811e9d7f1ea45c24e5f8ee22e0c5be876f170203b462b8b171d2218cc25083e904e628fc5428a3d1d7e2e1c46588d7170a2de43d4873b042e333457d839306f60de4125825f0542012c08e81a91d62397a75fc0ed1d223af67418ebb9cde2de275cc24b06f53ade3cc87509d6b221c5bf4eb38eae3ac63fa87f71d5f020c66f84709cf72e041a28e7a9d5b1fcc43f8b85085e135c1908dd310693aae73383fc9d531814605cc0b01053a9e5bd8a870546085c39d87a9170a10bc4718e9e9d4b0b041ff4ea3987239da750c2c907f53a7e1fe8e6709a93a761a28b809d37101474cc21706ad3a5e0e283fc9d2710142668e929d2b08fc6664e9386ae085c1514e919d0a2e1c7288b85085e0fec747ca8713e6221c4448b7f16ee3a361608c389d0b21945ba4e7f911a2dfa73ac73b106a1d5c10b83211ce3092c1504e6b91062dda734c5271cfd399e0de819503f934f669e838898af0ef462b8389049621a45ba8b7d1cce32d45af4e6796fa0ef462b83890496219c5c3886916ea2a1c4f98cb30eae2e043f487fd068a1dbc7388b7f16f2398c36182c11cd2074c38885f110b6215c26787c107fa065403a4c57870e0ef454389f31cce39ac62b8b81068a1d8c26e84d7055206fc0cf842b027201d465c81fc9cd7399c1c380ed077a219c5c3886916ea2df451f8a8713e6315c5c0834509ba135c0df819f085210ac03a8e6b16be393436186cd16f21a345bb4e6b8ede0aa4151804b0492005408c4c5796fa0ef44338b8710d22dd43f98c571cea33745af4c578fe62dd451f89f31cd61adc3668b771d0a071462b8ca51d172dfc743c88117093a1651f81191d0e02e46528b849ceb399c1de8867170e21a45ba8b7d13e604240258e6b0d862de40fc866b09b239d40ad4e6790ce2e1c7428e6717013a1e51f8a871d0e3a264408b7e9d0f046405c84030d120b1c2ce80969d0b219c5c38b7d0fe60ef44348b751cd61b0c5bc8e8391c63992740c4f31cff17c42be4e7d906a085c19082a09cf7135c73cc42f1cc939de4448b769ceb10a421680ea9ce7166c2784e7191d6185c42d4e6f8d8618e262bc17b0226100c62b86889cdb14643a44e6b8eae18e412580ed071139a626e8e6791c2399643f8b849cc7100c1fd81990b75398621484d4997f020c48f890a8fbf1f4c65f47dd8fba01cc3ef4e5f8f5220cc41a873b0bf20b5c72ec32f1cb7020c48f89669cb314ec72bc967130f26fc4c34e5591ba2344729cb851ca321fc5c34e4f8fe62df224cc07100de1f8224bc4990122125a726c5310c79392e18b82cc9c931aa435380749c8f1a8c35280749c8b1af46d14e438d821c44720c5cb0c6d38fe0388073089138f630087eb0f3a20ca71dc36906ca068c0744e398b82186271bc45306ed38d6591888d163538ce4488ba09c63154c3854e2f8e72140c5b14e2d91222ce2715c2330e9538a65838e27911e2bd2657c03d195d3896598889116ed3876014802d0c6137ee5988c47165d372e4468bba9b37223c5c84d9994be025a6c1c85f10ca2e526a7c88f166134de4478b3a9a4f22345d2491f937e247a667c88d16d526c627685a29243223c59c49139406333c58144af937e26c2082ca9b11fa1b2c34a8a870c6630ac3478a93152e287404c89cf1b0619d409081050c42) (ReplayFast.packedGroup 6 0x2df248fc91f010531867278c24987b0ba41664c2585222d7c5c38c2507aa2af462b8b170716134475e88651d8a2dd248acabd09422a144f88601106620dc3cc82db1cbe0cbc4b489c3122a3b1c76f8c60984b134462b8b17187a2e0c1488e7515f60e4c6618b7910ca2dd4748832106720cfc74e886516ea128454389f31da620d46128e47170930963cc8a3f150e27cc3d4879d16f62dfc76e81f1012e309437488c29dbb1364202842d06ae01d410b8ed58b861d3a769c3e91da93a4651f8a8713e6135c26e840503f20d5c55e804f042e03dc75c82a0998713441488b5f1d2210bc5c28cc30f323b4c5c0834509ba074c4328b751dba230c42c86b71daf17c43884ed385222d7c61e8b8318ae2c5c2688e91085e2e1466187991cea2bec1c9840506ae085c2158a8713e610b403a88650f521e745ba8b7b16fe3b743c785b70e9d3a4626b84d906420d140e98e911701330e1488b5f09a22a1c4f98cc317020d1426b842d085601d4440888316fe2ddc757c8110f82165c3c74cc38c0235bc41983210fd2137446181d3198539d661e84d118ae0a445af8a3f150e27cc2148e9509ae13645bd8321068a0ce40e98b811d222de40fc804f1da61dcc73a4e918c0220dc38887e90d6e230a741c75306ed13462688ed69b430c24183837689a33abc61e829116be368426484d11d063a4276fc0c908420d62748c8a510522a1c4f98b7911da1804727888910662ddc3cc8e9116f630e411e82f705823ad2757c29116be36841ea8abd18ae2c5c1c584a107d22a1451e8b8711ae2de4300886516ea03dc1bc837b060a3b7c36286c11d5d3b7e388863d03b214b47574e9f9d321d426d0cda1170e0a445af8edf1ca236866d08c5705222d7c51f8a8713e6232c46b8b8516f221943008b751dba2df42988e3d0ac2156c5bf804109e6398c16382c904e20aa41908d6f0f321ea43a48b7a9b430a445af8da1170e3a7c76fcb85085e238c5bc86011c9e20dc19084d503a61c4a48dc061134a246a74fce511b4330f45c1882918ae2c5c1488b5f147e2a1c4f988cb11ae2e145bc860110ca2dd43388edd16fa1dcc2988e3d1d2a156c2b08b7f15f613cc0208e6307260b1c16482711b420c841498d6f0f321d3a6d0c2a1042e0d5c1ad8405017a36840ab8e9e9dbb1fa4762ccdd16f93aae0c687129cab1cb442e45c190aa170442d4c3d93e62a1c1eb8e55187a3a3e5c2885f1ca139e607b839106f530f621788a309ae136417785c7034201d2148cb7d04e6128462b8b170aa20a441c583d5157a0f2457d8e8f1dba2e1c61e8b81068a1dbc54389f31cf23b847554c3d9dbe09cc2508c57162e1544148838b07aa2af41e48afb1d1e3b745c38a871cf23b145bd8769187a136c7718eaa987b0c841478c3c9dc72a1c4f981f71a123992762ccb719663b4c12f873909c63b12770c61710ba39942178cad03ee136a76fc2730942315c58b855105220e2c1ea8abd07922bec7478edd170e2df43f487fd0fe62dfc5c083450ede21543df8e649dbb0fa454289f1147a229475e8e8501ee0dec1bc830516fa36f43aa85390a6e3b740d78eae99bf337c0414edd825e04ac02480bf121a35866b080069d573aac26d4ec589422a144f88ed30e761ce4114883510660cbc2d7896d0a0e260e4d289829d7b1fa446188650d6e2dd45be80f706f61d4c31e4e8f98ae2c5c14883d5157a3a3c07b8ebd05220e2c62b8b1707922bec1ea8abd1d1e03dc1bc837b09920fa454289f1147a235c5bc8ec507fa2df40ae87550a6e14e407b86390d8a2ffc05f80b29d1f0a442648b7510ca0fec5c38e8f1cc93b162508a85147a229446a8b811d8a2df260fc32f00c2307c4b44ed7970223544708e529d4f01842838917130326ec4c04cdb9966097c66d8cb69d2322245bb8a8713e61e6c5bf8e8d07f53a260308915138625a41978e5f85fe0bf41bb4e59858e0fea66dc73b0e7220d4419822909c60cbc2fc8e588523315c58b8a8713e6336c3b48e9515f6397c55e83911d4e0cfc1488405085a0d5c03a82170a321d32148cc57162e3a4472f8abd01ee336c74a8afb07220a443b48ea7067e3b5c5c1837b04960ce454389f309b20ff41fd81d3032a3a2403a82a70a3208cc3a487c705993b5e543887d10be3b5a75bc2171d6d3a9e62b8b1719b63a5457d8e5f157a0e44748876905222a1c4f984d709ba1014216842b03a601d428c8ea71d122e0c43e86690e921d3473381fd0f8e08cc20180910599397e62b8b1719b63a5457d876905222a1c4f9804b1d262e0c1c98e5f06720cfc76e80750a321d243a687c7042e08cc1668357080a0fea76ec42d03e6136276cc405017a0d6272fc4d71d360aaa66dc29116f63a4462b8b1719b62af407b8ed917060e7c72f834517023b4c190863309420fa441a886b1dab3b545be4edb933625fe4e1897e9cbf315c58b84d709ba101421481d31cbe2bea76cccdb05222a1c42f877110fa3b5e5c3866910fe2e142178eab09b1336e5bd829118ae012c66d834506722e047698ed71ceb2df451f8a8713e639d43f487eb16fe398c39d82c9042e09c41534ed79d2218cc1488e9316f6336c1a28b811da60c845c18c57162e12841f4829316fa21ac6668afb072620d476ac8a5150a28f43f488c30d6e18e431b80ff0ea63ac41bb4ed38f321ea4763cb851d67)) (q (ReplayFast.packedGroup 6 0x2cd277dc2e30f213bde071815494cf00545334ef58f1e294c3f34ee38f223b463a78a4b8422292a684c22718d13296340869714a601d2533c0dd14c70da41b382f10489297e1d08c5494b7114c1ca84aa94af167c2784a538f1e0ba43cb4a4f83c60eb42594a4b85ca090a523c453072a311251dc2250e7528de4718d088037283c00d4a3393ee28ea517c9f3146d28ae4f58a32944f278c5174a17942e28aa511c9ff144d28865098a22943f286c51049fb9416287a4e4c9ef1391271e4ef89c6938b275c4e249c3940e270a4e0ca03138126fe4ed89be937b279c4de49bb93f626ea521c4751949025e4e98096936b274c4da49a593a2269201cc027007100be4e5802e92f700744bd4a3f80563b424e6c30b1dc501460138050809b009c026404f804e013a023c09b008d011604d80448093026c02440478062011a022c031008901260188048812f273404b40138026025a008c011012d003e00780968037296c00d4a3b9486006a51bca3f003528ce51b801a945f28bc00d4a2b94c6006a513ca4b0035288e52f801a9443299c00d4a1f94ae006a4e4ca3b0035271e515801a938b288c00d49c394a6006a4e0ca4f003526fe513801a937b28cc00d49bb948e006a4daca210035269650f801a811b023400d408b8116006a01fc03f003500f601e801a807300e400d402f805e006a4bdc9c90035023e047801a807700ec00d406192f60182003c97b000d25be4bd896e92ab25ec4aa493392f624ca4a2c97b1289020e4d28082931f26944c74919936a2462483c9b5120d24164da8904933b26d44ce498d936a26324b5c9b512d524464da8910920326ec48049519376254249cc9bb127124be4dd892e921f26ec48749279386249a4d5c9c3135526564e1899492c3270c4b0494f9386253a496c9c3125924964df892492bf26fc4af4957937e255a49ac9bf1269224e4e28892924f27044494925937a224a48ec9c71125020e4938082923324940414061923a018248bc91700c1241e48c8060800f241c0034905920a001a480c901000d3ac63f98eb098a300cc6284bff806a2ffa62bc0a518ad33e64708cf892271f3c4894d658746359267fc0a719fd3bce3f58cdc9d270f6c7494ec187b63b02081c03302050cc604f833083cb02740f241e7813a079a069c02101a50cbe04f832e8457008c115422d804608b2080c0330201098e01a826284c300d4130453b806e14ea29fc0370a7d14f601b853c8a1300942844507804a141a301c0a10c05011e00f8046808b007c022460581421812024c01f0091034601080d09da30b947684ef191ba3aca773c3cd19993b8e0538ee29d2b0f2474a4d6b91ba35aa71cc0a91c71340e0168d029a0300b4680454f807e153a2a5c03f0a95153601f854c8a9300fc2a440518072014230ec0a90c39186605486188c3702a430d40e78052039a074c02901d103ae01480ea8693029c1a44347814e0d1a1a6c0a7069907ee05281fa84030294100404d80720132101c0a50405013e01c804e83fb02940fe4c59807e316208bc03b022d046601d8118823b00ec08e411b8076046a137c03d04dd047e01d811e8a3f00b428f434b814e0d2a0ffc0a503fd09b601e826c84e300f4138426b807a09aa291c02d0a45148601685208a4b00b4292424980560922122c02b0489091e0158246848700ac1214e67814a399a766c0291d9926c62db89b09a2300b46884ee5846208ec1664ee385c60d2a769c7c70e953b160f183a30959336e0d386b500e6113a148c29108f62e1c54389f319b63b142608ef09d8b336c1a28a8713e63b145c28ea391c23bd2746c04b02b1336e1488475162e11ec5c38a3f150e11dc23c809708a2336c751838b07aa12d455e8ec5170a228c3cc8b810b922a144f88a3d16fa3a343f98b7b0e7232dc65988af06f2138c7794ea399b60a4423d8b871d8a2e1421788a30f322e045be87f31dc9336e66d8b7911c63bda66dc29108f63b9c38388ed170211d458b8b87147e2a1c23b8479012e172422884a104e62a1451e8b7d10d63b8c3f9863316f63b4c77d8afb19b6221c3cc88891d462dfc5bb82c11dfb16743ca4efb852211ec5c384c1199a08ec7514ef98c0e15f2751ca8713e63a8a773c29108f62e1c54389f307ae3b9c1a288e71cca3bd62178c5709bd3b9e148847b170e3bd45bc887f1dcd3bde7628b849deb2e04148847b170e11445be87f310c22dd436188ae9de706dc0778bfe9de33b145c2888919f22dda777c7bf11453bb62ce878e9dd707cc26f4ee990aa178442e4ee7970a22243478b769dcb2a1c4f98835110e0c845bf84df0342301a771c29108f62e1c51f8a8708ee11e404b8e8d950e27cc443887f11122dfc5c28b770f8a167474687949dc3012c2c14edd8b3a17ba769c7f30c0220dc4198cb3115e0b6c12f8ec78d923972762c29108f6394275ec39118913ab6025815a9d3b065426c4e9185720c7a676c50f09e1330e28c875098c31f1c3c785b70e9130960cd83fc89a307241fe429189a22a1c4f9829117020d146128b85085e136c62bcced1145309643f8c24922b1f043e1807485230a445af8cc307aa0f2457d8c57162e0e2c61284d104e62a1c4f98c6110fe2e14217891516f2221c5bf86a51ce939ee16b83569ceb301c4514e4f85820fea661cc2509a239ec61284d11d5a) (q (ReplayFast.packedGroup 6 0x23843e78b5d1a76085c4478f6117aa1a64842c74f0e9620fc3b08bf70a3d420e5db8af117be2e1c68e90391f5a0ea447a8bdb210612845688aad143236bc7ac870d0e162dcc0e985ff0cb2241c4a581e5035e0de459583bf0222309c0aa508391ea12845ed8bb715e22f7c5c38d1d20723eb45568a1917323d6431c50818d2a3d2a83fc5290c6d41f60f0870c9fcb3f94595507b911e2f5283cc6951ec141de6068356a0eb222c4488be120e71a545d45071815a040a837c0bd02ad41b64b6832f106d41ae3a5874f0eca147a834c7af1065419e4348a88a0cb027c41b4f4381423d0a831c86316413ea65028fa8a0c3055c0ac819d03fd417e1258cb2a0bb18043f98832a0b7180441b505991361e3a7bec4071ef9415e29384f0a0ab1ef43a4505385ce1e42828c74f209f292c3ca504d94961d2a825c0cf0c4541262ff870a9eb31c3438581ad03ca17fc7ac504788b23f9a822c5fd0f3e20ca821c0430abd41060f28919129540fe0cb80b701cd3da63008833106e0b6c1974031806e00c47b48a38a07b2c4c4708b249a8f1f143a744118822351a81dc0450ac140e61d48fc49f4b3d0c7d250378f6a28ea81ac5b1184540ce2da8618a0631034817c1e3095940b627f8562a05729cc00780130022271a814cfa30ead06ce0d0815a816306cc0588168a04f03b46f350258bea14b42b0502383721b045fd5021802226fa80fc011144133a667489e0a03b02b431c501b8bea1c4280cc94b03c9329e010801f194e04b280bc5970c31405628d8750a02704440ab50118ac62a02807c2191825403605886389f833f041f48f0ea01706bc38650098bae18da7e0cfc1200f222c58750058a0a308a801cb090fe62c1267dccfb1145400648f8bfb0c46188428284fd1a5e03146b04fff923e2fec3118ffd8196030469784f91ac13fee4ca8bfa9f833f044458bb69ff306dc1bc4fc19f823fde4458be09fdf247c491890109f234ba7f4c21305953f067e08f611116223c5788bd51fd22b441d380cd06b20d6c202822718f22f0a7f4c88b111e2f545788aaf14363fa45ef8fed16ba0e8450d8aaf1fda2d7420383e91fde3fc47a78bc29feb033c0638d2f122e305c48782511fe7011c13f4ff198f21f143b2874b05e230e27f7ca1b155e3fb430f8c55178631e43e28e3f18720b9c1788c150a3e1d3a7f6c69b180e33da7f4c88b111e2f545788fe916ba3d3c69d8bc3042e1f147f5cc030e9d3fa64458af107523e447e28121155e2ab45328a191436223c67e8bc3044e315439d8c630e7a0d6c20283ed0a0a13f40638d2f00c2245c60b89af121e08343dc8047049e0a0c595832110620efc38981d309bd3f9e2038ec49fcb0ddc7f1c25717993f865ae845316553f7e13b875a9fbb026c04f82829fb70c04183827c9fb3247c69785050c4d3f5e48f89231a5e13e461b890089f313e43104f5d86f236847ae81029fab13cc3a74fd3818e18927e8cb570fe62d4a7e7c86113ed3f3641a8833064a3d0a7e5c2bf0f213f262038fc783b612b27e2c4111f87033c1ac4fc19ec2222c5f08fbf8d2a2e1a7dec013001e00f27ddc7c90e9d3ee602185629f6f1ff45e54fb58f5617fc4194fb3844e1cfa7d8c0d3125e248a7d7c7c518f23a6c3a74fad87523e427d5c7b900c226ba7d4ca9914a2308a7d3c2271b3b1cf46ce835a9f4b07943894fa384aa09445fe4fa18be21c2a7cfc91f12f93e7610b8d3a9f3717ec3854f998e9a1d2417982429f2f1f3c4294f959a1618627c9c32d09553e462078f8f84460d5a7c6c98712f93e1e7c38e489f170cb441b4f89979e18045b54f878fb6228c17882e70e9e1e443ca85150bce341a7c2c50901a224cc4c24f838f8a228c3a485c3034e1ab27c0c7c50e96228c1788e489eff17d46114f7d865a0e842554f7b87b221f27bcc92b01a53dde3e287489eeb2dcc7b9c32d1add3dc628a84f09edf1e846104f6d97761ff45dc4f6b94362abc5ea8f6516b93da630085609ecf028404e87109ecb1aa43538c071916228a547ca8f0026003c00889ba800f14240038984831306b4058818902cd3d8e3d38a3a9ec3222c7afc89117513d7649c89229eb707947acc90712953d5e28286209eab2bfc35c8afc9ea73d4c1d783a515a53d4e56c83a915ed3d467a8839d07522bca7a8cad307262b527a7c40714bd3d36445888916693d2e7a58f4d17361b345c54f4d8d7a1b0c5c44f4b976e2e6435c8ba89e930aec3c94f478bbe17a42c14f458592398a7a1c5ff0bf2308a7a0c88113f53cfe072843d06cd3cf607b863c9e773cec56a83b315693cee1cf839d15613ce659187a3163d3cde0e481809e6b0ecc02182829e670c5c18d82149e630b2448a87909e5f24543c74f2d812a17943cb8a5305953cae442888116793ca62f485e509e13c9e0e6811c9e4b17a42a74f23910622045d04f2188b211a45894f1d9e3a3c7e5ea87a317853c7639c8bc29e371e8c39c4f079e0e2f3c3d18bbc9e332bc45e68d7b16553c5e04888249e2b024438146ff805600a41b446fb8dfe024c37d4f13811e022c3814f11907e21143c74f0f910a3c3643f8b449e17073408f4c1b98362eba028c0a300a13c267848ad5072e2ac2784c3ad072a2ad2783c79d0f522eea782cb1f1a122bca781cac101ee2c6a652c1a50c611c5638a869319493c064418eff910a) (ReplayFast.packedGroup 6 0x46061c583930dfe277a8bfc0971036282c40b806d00d61f848bf800d00160024440888f142e3acc4de517f801a002c00488cb1102285a8bec42907f545ee18883489f93115c7e4513381da044489951798756345265ec7f9197945de1ea89daa2eb1fe436888aea2e700a401381f90cd6054a8b8c4b1031e12aa8b7cd1d138d45b62d78620a2d7459c2569169831a188a8b3c1910c45459612f8a06a2c720dc2538712a2c30c9c6d08834a2bf1804389515d84d211f41c4515ba27e26fa8acc883142d441e016802b220d455e1149155882a0d5a8a9c25d140d45461638790a29f0024005800d142e453644189baa297117c1bb514986b61cdc313514783be1c4a8a2c1f909b9450e4438a0aa2830ddc89fc257140d44de013802b226d44f60e781c907fd44ee3758096a27303b40e98150a26f0d1415551358f7a1d3a899c63913ed44c68818a1aa25f21fc50b512d80d6009c01582a705560c341a5512b911e279a894c8671435449e196827ca24b095c13e454981261522809c029004e404a891c41918a944862988d7aa23f221450b511d82b6055c0df81fea2371efc3c751198d2a445e44489baa22b095c4df511383c61c4a888c7a90035443e61b822904424436067910b8a0a13f4609510990fe286a883c7990f521d3c5015105910a279a881c88b13cd4406006800b001234844e150ff838e125287ec7b50836226287dc2290e7543e63e487c700e943de1e990e581c60d9a870c07100de1f927f8c40506d53e0e3b585849f0314dc29c8bfc98cb111422380748607228c222844718c903265e68863165621845cc887310e22abc50d830309e603248728ad107b62bc412b8f8121c22f0c65a8b730a323e0c5ea8c1d0fb222345d48cfb111e10e45a24c1d91461d2c0d38c1c9f073fc43e28c791f061d2c1788e469f0313cc5578a1b0d2a2ea48708bc31f0243ca872c0c9060621c427990f7155e286c34a8ba91ec22d1487288a31c921f34879c88d17a9439621b8e488193218c5958bcd10c22e64439838b17c203245e190f30f321d2c87c8ad101ee43941eb8de715e1439610b90e4a1f303245e1887321e61e643a5821717c20e2c1ec8d9516b943ce5f090f521e62d7287bcd43170d43d620c8898a1e721845cc8bcd10c62cac1c583d907ae2b4457890f181ee379a875c88117a903265f0830309e6218c5958bcd10c22e641c590e107ae0f6c5ae8ad1083243ac0648358a1db185c2c1463f89d6153a064c2290442106406480bf01ee2ab45328a190c7e226279ec6c11e7918fe3d187b300c2245c4cb89010a6e18fc27485d311061632875cbe121cb2d7420c838b06ad43866d48af0860721cc1c5830317c243841ed83d915e22d748728d9588320d5a181c87310e20e2c1818af121ca43ac5a290f10f3236548768aaf143633ec7b050f195e2439487750eb90e60c0c57890e510e20e2c87590ef9b2a228a875c30315e22abc50d879921d610e469487d9178543ae181887321d50c0e4318b2b10c22e64438887507160f5c1ed830316b943ae3cc834f155e286c57890eb21db34a45e150eb8e9a1f6452590e783361002872c217044e4392181cad101ee35d45a28ad106060d3c5578a1b06b2101445190e721d334745c350e78c62392481f82e9080143963a68bc2a1c321d4568830321c22f82871c3fd08060b9c22750e190e60e2c1ad8359042e10643a68b5d17860f5c1138af0a1bf0ff41738402860702f40668631170d082e181820b056130f61fe8401062a30f286ec23f0e95436e20e81dd096543661bc90c308ba247a86bc48b07f52fe65248bf8a1ab08fc3e487c706ca0da40d18074a1a72214868ca49166d433e5498011001e288a608c2211821433601b8c21218d432e1e58ccca193071408b50c78baa43160dc8bfaa1870de4182837aa18314a431d50bf817e0d6285ec7690096160285dc011002600ea85cc1f902b542de2968636a16b0ea462a50118142026c80850b386862162858c69f0d162e9a16ac20905aa0aca857c0c7120142b63d48832a1570e8c68a50a9996e2f2a853c56509d6148236ac9290da942961138df2a1331a9484c506589e635e264bc0a120c91f663ec8c96a1473f741138a94a14313fc2ad509f8f8a4276015802d0e9d426e34f89f2920707e432a8902a13339d42208e46a12f00dc019863aa12b01844cf4fb38a0a1eac7d9509383e2136a848c3a907422d62847c4c70711423618083070501421e28d8748849b09348035085875a41d60f184b0a09b1eb441a503984a21d5a7e0d04d0f21296e27685b70a4109361f48f0f11163f045f08a5b04993f36298855a9f5b21847a54fa5921e245a52dcaf111ba2d7420388d917b60cb45788a5b1e9f218c595424d91162f845788aad14ca28645db8fc117be0ea483a8b871f5a40e47e68bc3044e31547a7835b07da2d7406680c718c61cec39e88e10b6613f45ed8917120e243c480894b008e0834141824d10623e94841c70b03621c4a7e6c88b17c22f7c83a8fc1210e3f3276aced521093f364458be120ea420c39a8bb715e22f7c5c390391f5a0ea45578aad14ca286450d8fc117b6226c4478f610c422f5461c84f31f76085c52583570f220fac3f49089123626b43dd8fcd0d8a06dc5cc8379211721a459550898bfe16cc419508391162f7c7e09083210f))))) (q (q (q (ReplayFast.packedGroup 6 0x24076811f038a0de40e58453232b0ff44de5109801a002c004861f2137426c8848a16a2b300a4013800902ae056c88ac1bf023d43068608d60a06b40d468e89f2a06b40d44ff800d0016002488a868b1375445681a89ff2203003400580090d3e456281ac00d0016002488089e3069e132409083e113d60e34013802b03c640d41bb84b104960c8488a50358012002c0069035142e278c26489eb08be286c6d18d1d145e1a544dd86b9231140d64f184c913d6078c1c684191dbe0d5c7628d5b08b611740f189d1139600746d188990e26173481a510193c613244f5910108be465a8a7c6c12035440626489eb0012002c0069101142e10648a789ff03c6278c1c684aca203003400580092202453c4ff89e3001a002c0049195145e1a544dd91998d7230ea8cbc85f143546564f180f7099227ac0f1838d019a04aa8b9c4152199453e8a78d1d2135453e004800b001a285c68e8a2f22131a2c8a64f0b8f522262264c00d001600242648a1b2212285c7858fcf8d1e445a785c009001600347858a130992286c4f18fcf229e27144ff800d001600248a1910190c228ca7e7c9ff1f9e450c4eb866f220227ba884c4c92211450e3618c3aa13b239c3b5887c9e17132450d800d0016002478589df230644ba785c9e30992286c785800d001600248b9909d225d200e401891ea13b00340058009137e4654501909d14061f148a1519587d221fc11383931a520d6c1ab81910942274400e82e1084a25cc48d85b30e7945ce2648a1b10fe45ca8c6c3d52171461e016802b0ec61d428b9c4c9143600340058009142e45cc4e28009001600348c0ca171a3a4464517517f884a25c64838970a2e70034005800907aa460400d84c9143645cc4ff8f0b085e278c1c9886d13a201ac0148027003a00ac8bf815102ae07b48c384c30672134c1fd82cd012e31e42e4918d054e270c3b987f319661d5432c89f70d8614dc8c8cc510c7146360058270a30f002c785842f13c6009c01582a104960ddc22883fb062609c28c0cf0b085e009c005802b068a33ac150847704e133ae4708ceaa2ff0f548b989ff1e1610bc4f18393005a009c006800b001200ac076837906f6114412583fd07f60a840e2830b068a047c04b801b22fe074c09d87130be218044e485450af945fe01480270c82056a8b9cf0b085e00a4013800911c607e485c84d902a2195423c811ea2031b0c880514f8052009c00483d910c2056c0ab81ed023d4456150915aa17300a401390b89e17132489844b586d212d41b548d189ca1622264c0090016003488a89e30992217c51088651e16453c37a86f3012e0be40058009001a21944fb89c3230246344e38f250d6e229461d89d722e6234288ac9e3222a460442f8a12a257262c29e51158016002400684c910ca27dc35b89e3222a30ec4e25115801600240069183138e278c26486b7114a234443289c31e4a27dc785912b222a025c17c9173894227444e5802d004e0034005801d00da002431c86371a4203fc07e83750a7227247c08919010645cc6de8977136e11c444783ef101a083441482190442186c4ed8a030ed215fa88ac00b0012003435b80690052009c03681ed0dd61bd40a98d21222a2722895c6b700d200b4013800d001601b400485df0de61ba469089c90afa445633286ac91a31adc4e889cb001a002c00e800910ca270c4fb837706f2097c12e80ff01fa3e0431b44c9a256278c0148027001a002c004802b0992230c2288483090a217c4328a2113ee047c8c089c304e20ddc1bc825701ee276c4eb83d50542130c0a844c98016002400684c9138e229425089d1139600a401388d71196234446a89ff142e288400d9181110a21944e189f7232238748c380ed01fe03dc4eb866513de1804389917f03a63ac40a8837707aa44528c3c9d113960de480591871d62464e29c8754a0171b14805519180d201b435a518f81fe18e2264c02900560da41b584c9096a230a895c9e32256277c006800b0012217c510886513ee4636014800d00160024015918106d2270c1e483cb137e43c44e24423920e25c421144c9805200ac1b484c906d544ae006800b001244ac8c4c865146545de4408a0aa257278c895917700160034004885f14420e4c24281a90fd227444e58069003a01b48c689f30d5a347461b86f513ae07b44e18dbd231e46240e8518f9b7a07b40d489d1139600a4013800d0016007400481c502f605444f383d5137e095c3ae837708ca3e028c6c85f03521fa470e8a0722ff36f48c689d70cca45fa8c6c00b001a0024510863313fe0e4c4e889cb003a048407b8c3b0cf2430c1bd863b0d82154412b8f81123e02fc485918b809204b28bbc9e322560034005800910be288424287e90dd6270c8bb8a2f1c3a198432e89c51c0227ba8bbc9e3072636f40f88633035227444e5800d00160074004918b22ee271408d80f7019a0744861863b02ba02cc7c051778052009c33589ef0a6218ec3ae80ed04ae45dc0a8518b872627444e58029004e007468e8c3713ae054c8c4c0ed21863e0431d518793a2272c8618379123225dc4428470a2ff1d5429889eea25744ac18b881d1416003400580091102223c50b9187137944ae035800b012e205c40d82cd22fe282c035806d213a1f8c895918788f6461621783faa30700a4015843f06d5) (ReplayFast.packedGroup 6 0x9cc1ef913f20462fec296914f227218f289fc34f099209cc1ef8009001a002c2ae89bd0a52114430f853f13ee1c9c4ff89eb206a275c03580690052009c496913f01da46540a881ff037a0ff483e844f0d721a544dd513f93c613244f5838d227e0dea8cac9e30a7e27dc39384c913d60e34004800d001615744de903513ae01a4014802701da03f40a880d303fe06f41ac9117880a0ff2294c9e30e4e27fc26489eb071a40d44eb834f00d200a4013837901da2444294827307be054479bc1d303fe07040de91949223105c32dc1e1095914a629f89f713c613244f5838d0e4e27fc1bc80fd06ee187c6aa89d113960034005801d0012196c20c8415142e1a544dd86b91f3618dc61089170a5a14a45fd82591201196e29f89f713c613244f5838d0e4e27fc1bc80fd1aaa40d44e889cb06b22444255455d93c614fc4fb872713fe40d44eb84c913d60e344e889cb001a002c0048453080e1574517865b0cca27bc25681e103b60d5c1ac837706f212ac05682751223397c069892b1262247c4888cab808a409232dc4c9069e01ac03483e9089227ac20389e308a614fc4fb903513ae0e340148027095a074c8cd81528abb13244f589e3071a101c1ab853f13ee114c1bb82071aaa3f0c39389ff13a2272c006800b003a002425582d71cbe3f5c36086370a72270a29fc4c913d6278c29f89e708a6101c6a581d3222d14fe4f184c913d6157479b81bd234e40d44eb8cab0cb61324393855d021e26344f989e313d60e344ff8c37069e00a4013815107be09cc7e1865913de06a431983790a7e0dda79bc4c913d6278c1c6903513ae1c9c2ae810f131a27cc655865b13fe3f0c32c89ef035218cc1a78029004e468c22881c106f20ddc0a883df04e630dc29fcf37082a14fa8d1c4c913d6278c1fe84052346469e22f88651435468e26489eb13c60e348ca837903a63cda8cac4c913d6278c1c6800d001600242568d4b080a4652655d03513ae157408784c9004e00a40a981bd0382074c4f589e3071a0034005800910ca286c22f888b137a32ac1fe519d8ca218c22aed03513ae003400580090aba2634517455d90c213244f589e310ca286c22f872713fe01a40ff8633206a275c1c6834f0052009c006800b0012288461b8623019e0de41bb8f3701da10540a981510aba19641ef84a913de09cc38686c90a7d465e1638402a3133e94022498d8ca238722aec86d0c661c9c4ff903513ae278c26489eb071a0d3c014802706f20ddc25880ed03b6054c0a8865907be27bc1398c370a7f27444e5801d020624dc49d8c21122226342fd8f9b09fe13e40228d610aba09742ea853ea2cb17543aa511793c613244f5838d06f23cde39389ff099227ac4f1838d095a076c2558633206a275c1a78029004e03b40a981510cb6196432883df13de27cc1398c37020624dc1ab8377129e0b5c1038c4704591c9e3938f3714351c9e004800b001a44bc004800d00161c9c5198f371436459436d9116a2cb13244f589e31e6e286c22f903513ae0024006800b0e4e28cc32a838d22ca237c00d837901da003400580090c92149c65b89c2a2cb13244f589e31e6e286c22f903513ae0024006800b0e4e28cc32a838d0052009c4e1888706f227ec07681530c92074c29384ad080a228c3df8cb7003545664ad8262a05b0c7424e4f378012003400591890e4f1c9c8169196812f01a4006800b00121ba437586df1e6e025c4dd888d112227ec4de8c33858e30ca8a0c6df1e6d40b639384c913d6278c22f800d0016002481a89d70c6619b48ac83db137e0e348a0472793c613244f5838d1aaa1c9c807c45b22ca0dda6aac38d1aa91c9e264903513ae467433589ef069e27444e58029004e40b44868bfb0a5a18dc31d85cd01da1584022827307be1c9c0a842238446403a816c4c913d6278c1c6910913e640d44eb919d0cd63f0c4f789d113960074816890b121e247c29686370c76173407e855b09fe13d448b8d61082a08741ab4fc3882e3f0a816c9d1003a40b420a91a2a05b0d641ab80c713a2272c00e91a51ac2086410e80452059469627a8620a183272c00e8375040e43028d1cc21234313fc31050b78da242da816cc2122da40b28cfc1d302a546761a784c9206a275c319915907be09cc88489f313c618cc81a89d7099227ac1c689d1139600a4013801d001246748cf815301da047c8cd90c306f618e431d81a9080a17541ac83571246031c103895b1f02098a8cfc4c913d6278c006800b0012074c6a5919f1379352e1c684531a95467e81a89d703de074c4f184c913d60e340358069001600248cf8405095a114422f8a1b11921a3c0c084032342230c18b809710360b328d0c02d004e003400580090d6e1c7c31b85270afa27bc29889c2a33f40d44eb81ef03a644244f989e3099227ac1c680690012468c256837906ee45ac258841501fa03fc72f91a5234213240348009093a0c548cf8400a34b27444e58069001a002c00e80090d1e06041fe848d012e17247f7825d1385468e034800908a246861fe919f8d1e06028cec4c913d6278c1c6910913e640d44eb834f13a2272c03580690052009c006800b003a002450b844f08320d641ab80cf2336054c0e984ad0966356c22d845d138631dc5fd891f1842259c19887af1131466e4f18633099227ac1c6800d0016)) (q (ReplayFast.packedGroup 6 0x44a285cc0970712092c4338cb31435427e006800b0012132450b842f13ce025c445912892070e2c014800d0016002401583b10756240c5154677940e0e2c014802b0cee40d64f583a513bf0da44ef467790da187c1c58029001a002c004802b0cee27141d5890393be460c1b18a170852441233bc097004e240c85c866b0ced40962f6878e9fe30c3c1a54db9890211d48984d6390c6025a509c8631425093e1278a16981f3884150467793de00a401389f70cee19c429881f9141736e431d49e390d2025a4e9c3b706d126364ac82608e4f0c143934913840e0d5a43acc0f04c11c9e17e84aa8c970034004800b0992285c84f8a0b012e221c89444c9812e093e43f9128812f274c014800d00160024015824f13be192c507809714060dac26489db230e244c3de9177142d132600680090016270c6b189e30e4e311204bc00d0012002c04b89c90e4e13244f58d6313c63fc425583210c96283c43a824b22b6009c015876f0549025e4c690251b02025a812cff1131a1c9c26489eb1ac612ac16b873a931b1c9c26489eb1ac6278c006800b00123fc425582db095a093c4ef8029005621d404b85010b62158c13c89db06d20f3c4e2812706f1025e006800b00123fc443a84c913d61c9c6b184ad0956311c04b8a2e90eb278c3938d6306ed025e4e8801d204a30844b480290056093c4ef83690c9621d404b84c913d60bf4198827307ca19844c681db13fd409604b84c913d607840ee89ff0cc2275a4c6c0290056093c4ef83690c9621d426489d1139600746978c21123e25244b4833104e609e41f28121131a079c81289f69fe3093c4ef802900563fc2807c7130b9a1812325c0970e4e00340058009099227ac80789ff13c6093c4ef8d6306f200a4015836906d61014255832d13b60f3c4e280f71466192c4f98e230959403e26489eb1ac6278c393824f13be00a4013802b201e101425584ad06420cb40e981e313b6275c1e78151054203b4125837ca01f093c4ef802900560daa6b1c24f13be00a40158ff10012002c006824f13be278c26489eb08a626f481a8a1708be286c2288069201e283c8bb8811220e234c6b188c3228230ca883c00d0012002c26489eb13c6117c50d89c3201e283c12789df08a626f481a8a1722ee441c501877b10ca27dc22e845b13a2272c00e89ff113243f43d98c77123e020c4cc8d2f136e078440687130eaa14c43024d6391a6358c4615107805a00ac89a500f801a002c00484c913d6278c12789df08a626f481a900f142d430641884b290eb025c12789df005200ac43a8368a06b00a4015853f886a0daa04bc24f13be13244f589e300d200a4006800b00da0024015853f08a626f404b836b086a387435a4097899227ac4f1853f08be286c004800d0016025c46488d3142e006c12789df005200ac1b58405201d025e006800b001214fc4f184c913d6114c4de845f1436114412789df005200ac1b58405086a285c04b88c3110227ec408801b201f441c44c453f8e4e14fa6b1c6e922751c9e12789df07161bfa2aec9d1139600743ad87570bae2fec7ab8c208a7f278c1bc80ed049e277c26489eb0052009c006800b001200ac1b58405095a074c0a989c50246387431189f2849f14fc4fb872713fe093c50d86c3099227ac4f1845f071a00340058009138622bc1bb87530c6d093e42f824e8a530cb482d424f849e0024006800b0a52387451745298aba13244f5872713fe278c29f89f7071a093c6b1852913a2272c00e8fc3201e0dec31c863b227e408c31180c70c42430427f917306ad403e29f89f70e4e27fc4f1824f1ac640d44eb8029004e03b41ba8153229e3cde0e9870c9ac7278c393903513ae13244f5838d00d200a4013837901da3cdc0a9452993c640d44eb84c913d60e34014802708b6397c86184b101da467a127c9e30a7e27dc39389ff099227ac1c6903513ae0d3c29489f31ac609cc1ef900f049e116c1298376849f13244f589e3071a14fc4fb872713fe3e3c7e18d5513a2272c00e8bfb1fae3084127916d06f6453c385500f8052009c3608e43227218e27c7c4151f1d358e4f184c913d60e3480789db099227ac4f1838d0a7e27dc39389ff0a5227cc7e18d5522b20de41bb80fd232a454c4e889cb003a3f5c36086371f0214ce2998d6304c5465620a835722bf0b5c25551598a7e1c9c29486710aa213244f589e3071a27dc006800b001227cc6aa855d114a27444e5802d003a00ac89f80fd06ea453c31b89c31f0214e45fd808312c226dc3ab915900361fac8af822114061da43a6515f86ae083420a82b4a2b300b401588290ede20343a6878314060884106514f8c6a1d6c503513f899227ac4f1838d0a7e27dc39389ff1f8635544e889cb003a0dec31c863b0d72408c360893f124605ac4c58cab0c42138c5ff853c9957031c059452993c613244f5853f13ee1c9c4ff838d1aaa40d44eb89d1139619944f7852908b644fc655800101fa0dec31c863b0d8214c48ac8922995727444e5914f121a32ac5fd514f8c3e27444e5892d232a453c72d915ea32b078425280d306b1457e496861f13a20034005801d0012457c06983590832105450b8c210d2a17ec4dd86b90e21457e02d84170966457c198513f899227ac4f1852908b614fc4fb872713fe355481a89d7069e27444e58029004e) (q (ReplayFast.packedGroup 6 0x1b1452784ad064616b666f847284f30034005800913fe27ac35c8d21139238743328da3138909de006800b001209e44dd8277220228ba13bc64b1406278c4fb800d001600244df84c913d619dc19489c50b5a086c63b855d04ee1d6c3ab862313a2272c00e80c11f020c8c1848281025212c213bc64b1406086c11289d11396007412a827717f6247c7fe8a0e8b5b192c501800d001600244df873d09fa0ca44e289e313ee13244f5867718ee1bfc2d686228dff278c4fb855d001a002c00489bf18ee27444e5801d0efe3e8a2aec0f50ab916b6065827f04fa049468a855d8d9e18e2194c64b140600340058009137e13244f580690cee0ca404b42798c96280c006800b001226fc26489eb00d219dc04b868b13e609e4194c3b9138e34a411389d684f3278c4fb864b140619f4006800b001226fc33b89c50b5a09e43ab83290aba1bfc10d827f024a188a2aed005012d0ca63258a030cee13244f5800d001600244df80970cfa271413c832913c627dc3ab85ad18ee18e450d8ff503ba1574802c80922510ca6194822504f93fd64f189f70c96280c006800b001226fc26489eb0cee27444e5801d025604bc06580c11a2a12c413e830904363e0268ac64b140627444e5801d06520c8c13d90050e79286e04b86d3225109e62d689e313ee00340058009137e13244f5867704aa094437f86391436075c0dc812f04f212c250dc25504a227444e5801d1f021dfe06086228dff27444e5801d0dfd16b64f189f70c96280c006800b001226fc63b89d11396007431d875b0eaa03d407882551f462fec27e84e9132a1ce42d6877f0b19283e3258a030c4a13f44e889cb003a04b409880f501e207747d1827f05020894191855c93cf14c4281904293af1cf44eb85b313cd282e113835a93b7278c51944c98992286c433809689930034005800900d2025c1da89c7077e13244e246ff81ea03c47c044c9801a002c004887f230101a604b806910ce286c81a800d0012002c04b8867143601a426486ff1fea283a37fc4c9001a00240058097138621a44fb8867143601a443f90b9142e03b480944c9801a0024005809713861bfc4e3886913ee219c50d80690cee132450b909f13b6282c00d90b901da345431c89bb0d86440a84fc64b1406089c6948c0f8f3243ba505c0270056282c1a28c0f13dd404e4718e6f13fd3fd6470912e94171dbc89b43638c9a387208cc4d909aa2134476406d89ee1cf2034c00d001600244f5811900d2006c89689bf012e00b4013800d001600244338869143627dc4e187f3196e14c47c58527139201ae2f8857e80d301ac034806d0dfe11241b1406d80da0d8e0058009001a00ac0148363138e046450589f3012e00b4013886913ee270c7fa89ff2026427c4e485850cd634744e2509f941627cc006800b0012025c4e1886913ee0464013802b13ae14c484f89daa20f092c15350138c96280c2f8861713de140c7e64ff5941627cc006800b0012025c43489f710ce286c015802906c6404c4e3406d823200340058009012e01ac034802d004e00ac202886710d21bfc50d89f71386271c2278ff50fd21ff44fd87bf0f221e3c1f982c700da237c4ff86c31cde18dc69080ed0a4e27241c4857f04d62144155406d8016002400686ff138e046450589f300da214c2ed90130b42440e34789fe9feb192c5018677001a002c0048119004e00ac3ab824b054e31544df4d158d9a18e24efc1e302550466015802913be19dc006800b0012192c5018a0b13e627ac4e5801d0232283c68a89db0ede27bc4e185030e72318c16f82210c4a031c06680cf1fea16c427c8563182e242c0224ff593a2272c00e8c211a5e24347f8cc17008a14ac2af4d158c96280c006800b0012089c4eb89c30e7a14144f3c4fd0c96280c11389d1139600741ad8f8f019a3fd24ebc64b1a5a280a08ccd630c9620a43ba88290cee003400580091ac6282c4f9864b012e01ac01680270056270c3b989d7217203b44f382a110ce21a4190834b143627dc04a80910fe639bc2a78119106e27fc2f8866b0af9279e1c3809693af0034004800b1052270c4f5809700d600a4013802b08a23fc4150824b070632cc50d848b13ce101c68a84ad13ae074c75f509b864e3d0a809c029004e1b0c68e8e6f0e1a44e44eb4a0b801a00240058a0b0992285a505c69f001a00240058a0b138a27ac4ff89e313ee132450b86951be226ea509c4191d89282e503800b0012003430f80690052009c505815b02ae06fc84d81fe941700a401386610cca19444f789f70a621d6c1258a0b012e01a409d81ff03820e2233bc00d001600241c58d6314421bfc4e38677074a27aa33bc00d001600244e1800d0016002433b8a2f1ac628841c586ff138e0eac4eb83a913b6009c0158a130cca194488189ef13ee0d14607c531181d284e004800d001619dc5178d6314420e2c37f89c70752276c1d589d7142627fc04b8029004e056c80981d313ee441438651038c96009c01586650ca227bc3b989f70a62427e71082a6942719848c64677812e19dc509503588ea440a6dcc5eb1185240e2ce88130f1d19de1c58029005640d433b89ff1206275c1c580970052003400580090056427c1b189c70752276c6dc8097001a002c004824f001a00240058097138633ac00d90b9022244cc4fb91058d86) (ReplayFast.packedGroup 6 0x2f40a88c770eb63e8c5ff8a6f078629da704c7490e9e0a543bc4d8f8a62363a6d5cc2b1b562abc365886714ee3824535867d0e0e2a9c1cf9136a3730e5c8dc46d79212269c36b50098bb2402289bca1d013203dc61d90c318920ca40dc8929925244da8d8c4f30e91382654591b11c1146f6074836a9b5746c46d551bb8b9a176441951b988be31228dbc32d096546d65418ef3153546ce0668a6aa3631a3c36551af83b21c328d6c2db095546ae34a86caa35305f420051a788420d5a8d1c41906b1467e0c69095a12a18128cdc99b0c0946364418a8e9c3710d470d518b84e20a926f1c0a9014e1e643d18de29a4b029c0528d24a30f137423d844ca307029405180851c2140a623587fb115d38460ad8159016a047a6d6ca9b143a02a40518099139e36b48c08d211506384454386390c6e149c29b8539119e160c27987690ec218945378aa3203a1fcc45781b5205146060828daa9c2318cc70887610a362a8c4678cb69b5b1b0c5498085010e02243668dad151d45de4448a8ea2e71b0c6d1515b8b0618fc2c251598a9e13bc3c74e61814e029473051538f8e144c3c785eb09e1453e23a914f032e30128a7c3b506cd45061a28854a27f110c603513b886a0fea89cc37b01fa03dc1bb81b50eae14c46d08f81123e086c4858ff2a26f22ac36b47b79102188461b80cf0f6e226289ac1a51a0644ce00b80e8a2630b243ca510f86d20d940d1910ea25b0d94894c431086601d288cc36906ca1d2c3a681a30b8a443e17a8074a21324244dc4c318f0e0bcc6188d1498530b1c614510587fa100c0d382e700e9440e1e883d30099440643f8b2aa1f3171c0d38074a1df1a946b18cad21ab10dc45150c58f66360285dca770022003c0098a26a17323841a2885ca13f2d6c5a18e3716511cfe01280230e7d42661d2841921ea30dc44083570c423f0c3dbc2df06c616cc03089af0f6d40d606e80e50301404e53580110026003c4e25005871a0dda7fec5ff07cd3fd63f58b069fdb3ef41bb837904ae03dc5634fbd988a2e3a7c3c5731a053d961958c22801708a4005430389c618da004c009060531960048c649e8b002485d47d980121f62798c00921f139d60048e749e5f00247b24f138012435260ec009183933ee0048cfa9daf00247f64cf7801233da751c0091f7939a60048f869cc700247984e4980123d12046c0090119391e0048f129c770024797471580121c52045c009011500ee004803a811f0024047403d801200f201fc009007d315e0048c569c3b00247514d65801239223efc0090fbd358e0048e469a2b0024731491580122452687c0091c7534360048d0c9a0b00246824cad801232b267ec0091a1d33e60048cfc946f002451b4c8b8012322a66fc00919f130e60048c3898bf002462f4c35801230d203ac00900e916ee00485ba980f00246034c13834e066c1ff4c11a21e188a50dcfb51a5d283e3328152940f16dc2d04a0385da0d2a4ffc3b1205d27de0d286ad0c5e18ac2be49e785ca0b2a4ebc9e713ae232c50f843f06ce02f444489bb0d2a27be3118a2e93cf275c4658a1f087e0f2c260888b137a002464e808b136a279c0cd818107f630e4172836a93cf069488c80e893af00244f7843f011a275c4f383c906920bbc45149e78012275c4f7843f011a26d445189d105de171c1a480750fc2069411f836c93af002421f89b513ce39d44fd89f71146275c50f847b111e26f24f3c43f0d36279c4dd49f7887e135c26d83cb034200244f7843f0116023404789b51cea07f43258a1f0e32208c46149f3833a136a4f7c009136a33e44dd88e1087e279e4f388a293d706840fe49e793a222344fd49e387260d5a4edc5cd2189275e32589d180121f144e089b5180e111c3e587cd0f7e00fc01c808f0d52391c0d28a2f0a46186c1b3836b048a0a54310857f0a0627224e5c1a50dfd1dfe44889bc8dff0d9c1b583d1048919de0d2836683bb00240ee464b910e27ea264c6d308c622ba1f3c6c30e150d8e28284fd182109e663b85370b1a13a204bc069012e09dc13c43298c76175431c42799f462fec13e82db184109de12a8fdb0ead03d607a8639036204aa0eec8e32131025e39d8069844a086c609402d84420d6a015c481004f0ef41c4401d81ee04aa006c76d10f900260048a068017107c1ab40098012003400589db0c96280c33b84c913d6002c004800d012e01a401383b7138e0f0c4e2802b13e60334016827313a2272c00e8c770c4a141428184fd06b6088413b841722d635940ee90bf096603d46b082ff17f509de4e889cb003a34bc6108c17121a03c48c5402d882a08a41ae402b801a002c004910913fe00ac4dd802d13de278c70389f6849f1ae431b402d801a002c004802d06c628ca016c009001a002c01589bb00d2025c01383c3138a13244f591091be227fa015c00d0016002404b8695049d00a676b857c804f278c4fb800d001600244df84c913d6192c501802d004e09dc4ff80290c3e358c19489c50cea078c4f389c9005618dc73487108057278c4fb827713fe441404b40299ac60024006800b145e09dc4ff89e313ee26fc26489eb00d219dc3258a03012e09e44dd8695142e00a41dc9123138d00a6006800b001226fc4f580690cee025c1b789d1139600a401589c507ce078c389836b1b4622142e684050d86)))) (q (q (ReplayFast.packedGroup 6 0x13cc4328fcd1515357e0ed8d5ea41720945fb520991c2228a903c6c31b5d481636584f3240d362e9028aa318d2362a903d1ab1a8948166d58a930f3247fc6ac8aa2a36b02fc1ad4d95874a3652365ca9b020a2a5c365874923fe2a8c6d58a930c0231a454f87991f5f1fac4194dc994960fea365c105152e47dc54586cb154e1d7c5518a9b1b9237a62988cb68d9747dc5458105152e2a6c9038aa30d963bcc54f874f18d3041454b87990f8a3eba365cdab1526481c43685510ef22a6c8fb8a8b020a2a5c11f86cb18d2480c5574c698112021c0428de920551b2e6d58a9323ee2a2c54d8531240e2a8c3008105152e21b42a88779047e158414a8743042e48145578db50112021c042902b10da029c05289e3080a0d6c3658aab18d2106453d8a7f08f61352365cdab15261b2c34a8713236a04a45355207a3ee2a2c54d8531020a2a5c3b1920714ee35ec5375207a3ee2a2c54d8d77240b36ac54992038d863482900c88b155d47fe0828a970f321f3c7d7cdf71555363600b817e919f02240438085205630dc4368df7155634743108a6b119e2a8c7d78d8d155d3ebe27986330c3e041454b8dab1526287403289cf07ce3ff43618601110e0c0c54f85090f8a25f43a791b5182e08141214d8d9bee2aac0448087010a40ac68e8a6b119e2a8c31084f31f5e29fc6c68df71556041454b8a6f065a20d48ff87c51b17362c54f51ff8fd2041454b874f14962a6c3c888fa919f36ac31084f30c66187c4368105152e1f3c3a48761153619c44674d8d8c4213cc0448087010a40ac68e8a6b0c66187c4368105152e46d43e287cf153e363455151b5820a2a5c6d587490e9e1da414a8671238136368da8a9b1b56188427986330c3e21b405480a3119e37546c68670a36b041454b876923693ebe31084f31196349453d8105152e223c7d78a9e9a4b232c2178d249bef37dc6d5806700c647f644a86b4a3f303b473751f5819a0e441ac4df78112021c0428df723ea40aa6fbcdf7020a2a5c11f91f923f7038c1e78368a3f3041454b8df7047e2a6c53591fb0e9a1da48fc51fb820a2a5c54d8a6b0a3647e6541887f155e219c4328a771c022a2a8fbc63311f947d643f90f5110a22645578a7f14f610146f7cdef1a4947ce11f91f187920d926fbca6f1c262a9c54d918114ee35ec8c08a77073a095c8f88df7151547c62938105152e02a405185311506146c2be866523df355c535518190ce36c2082d181155e217c082497198221cea358c2110489041608286b0884f25c4213518798de15f2730c5350ea937ae332857c9bc711ec7304d2b8a06085c31380bd06d91ac68c08aaf15561ac44428def14f529ce16487908d632a9c8c08aaf020a2aac8c38deb14fe460455786b114de0ebc50e8099010e02144e7808911062a3c6f18a771536095c3ab875b06ee1fa42eb8451118644e469546b18d620e646f18a768d631ac453583cf14e6029c05280a30e76085c150824b1bc629dc1bd80ed02a202f40718623150d461e5558a73010e0214044902b230e43d453f5187a3022abc0448087010a40ac55586b114d6461c1ea91ef14dd461e05380a500ca018c8c384dea3df29cc69451e9923624728f2c01501d5378e8c08d7699ff0f3c33280e31d5929ce8c08aaf0f52378c55148cd8f5234a2358d181155e36ac54986b1154604145558a7319fe233446a8aa714fe0ec48f48a7b23ca40c28f4d181155e041453986b1154637bc67fcaab23022abc6f1873a94e7041455586b1154646045578a1d0132021c04289cf011229cc53f88d51bc633fc39c91e92056089c114822114de1db43b78aa715060eac86284f71dbe22146978a7b182e349420290bea3d304145559181155e29cc53f86b1154623546f5cdeb08523492539c2170d622a6c0909181155e36ac5498a1d013212840f1886510ce217c5458a77072e03dc0958d5b017a47a4539836906d60f942028273095a12cc8f582ff08ba259c8f6c91f0a723cf28f4c105155643d43588aa323022abc0828aab1bc623345538dab15260ec43d987b503c602644e7822708323b7c8f451eb895a12cc17f8330a3d312b42598c2105fe25a41984cffa3022abc39a80a9014e216c4088cfea3cf032c31146b1820a36ac4149181155e479c358885f11ed1ac68f3810515564604557888514f611ec35851e7820a2aac8f38a7f0f5246048f48aaea3cf479c5538dab1526041455587a9194646045578a1d0132273c0f183b11ab6368c7858713237610744338a7722c23d0c2ff8d2f036e43628f4c885113229ec2028d24a3cf46046e451e588a636d28f1cd5b0e754786103873aa3bf442440751dd8f3620d28edc5b322fd470e1da91c2820b1cd40824983930625b28eccf830c7e160a8ebc2db05c212ca8eac5b10e25474e16c8330a0371b1c80d51d190d22a2a8e7c7ad1a5d385e3f98aa311b2385a8e6c3952397117c62251c9855209c405380a30556083c15451818e6a46028e3c7fb106d471613882a09b5736ac543868b0d95470e23a8e60a3830294051806302b6056405a80ea9ecb0c9c7b251bf8f620cac41a4dab8c4236ac54d513781a2079c0d8901c9b5736ac279913711fa233e05280a3119e188c31d80bd01da054a89bcdab143a02940518099139e19543358a8b150614c427a86370c76188c07681b7015a) (ReplayFast.packedGroup 6 0x41454b86cb150631ec05480a30b0a13cc50e8a7700ca02240438085136a40ac1c685830942029c05280630c7e34d41f0864702a602f4075835b002a085c8c54a1d80ca02240438085136a40ac54384a107be18948e091b2813329dc70b8aab00ca26d43658a83020a2a5c6e38ded1546026410b874b143a29ac33791c107b6484a50ec105152e29dc04c82170e9a13cc0448087010a26d481586cb1506371c6a18a86813301940828a971c2e2aac0448087010a26d481586cb1506371c543838d013236fc5354099820a2a5c3658a831b8e26d433791c107b629bc54d8105152e37b45518065065a02240438085136a40ac1c6912480cb01946158aa680cf218c55340658d962a0c0828a9700ca019c04c8a6f0ed228745438a7b23fe31a48d587e2943b041454b86cb15060264537876914fe029c0518a1d15562a4c5518d170716347c1548aaf049632cc54d4d1794fe02645378105152e1b2c5418769143a2aac5498aa3014e028c6928a77077a2a6c68b82a920be2aba692c105152e1b2c54187690112021c04289b52056029c0518d25042e0aac3a683d509e6350c5354d258112021c04289b520561b2c54180a7014a34941ad835714d602f420283d51d7e36ec26a4d4589e61d4269ac105152e1b2c5418769014e028c04391c8943b36ac03380630c3e47f204cc099143a4602692c089010e02144da8dbf205529ee3658a83020a421c54b4a1d813229fc5498aa3143a29ec6928c69111e2a7a47ec9b5119e23f2692c105152e35143a44a938152029c8ff88e110b9287653f8d2510522abc04c8273136a041454b8087011220944438a9f18d23f0204cc089010e09cc3658a83020a2a5c3b08099155e273e41288fd020a2a5c3658a83136a221c6d68a9f0ae631a477140999a6a1b2c5418089010e02144da902b07522a6c6d58a9304e621b453f8a1d014e02940518099139e219c53b83e304ae0dec1bb80ed08a206d46b58aab1196349426d8a7b080a3e4423289e306b2086405e80ad02a6283c32c8a871516033c7eb8f811b631b0431b4d6b820a2a5c3658a830ec22a8c0448087010a26d481583a91536219c53b825706f60ddc0da8a1d013222146b54d3594fe34d46da8a7f1a6a041454b86cb15061d845518089010e02144da902b07522a6c50e80a7014a0264032806304ae0dec1bb8451036a135426e88cb089a0fa46b5ceb118a534d60828a970d962a0c3b08aa3136a2a6c6d5827310da2abc12687f314f634d423a8e1a9a6b36ac05380a509aa3b2c26e49b5936a34d45538d6b14de36c41d78a7e9b6334d455389b51ad629bc1ce8a77238629ec43392009ad726d41c586cb1506041454b80a7014608fc3b482aa9a6b041454b86cb15061d947098a7f1ad646024dac105152e1b2c54189b51bee29fc6b58aab0eca385a4dac105152e1b2c5418aa7136a1d845518db71bee29fc4da8105152e1b2c5418761154634d454d808700ca47443f487eb153e31a43c88db10a361d3c11c82cb085237ba6d8ca8b23a21fa46fb8a7f136a041454b86cb15061d845518d3515361fac54f8c690f221da45378db314ee095c6d883cb23dd36c60828a970d962a0c04380651bc60b2c11c8db10e9e15cc8c151d19bee29fc4da8105152e1b2c5418d3515361da45378db31c37314c53b4db3a3860ed453d8d171b6534d60828a970d962a0c3b0876914de2abc69a887f1a9346ac5554d3595362a8c55787f31b562a4c05380a51a6a2a2c3618dad10fe22bc33a8aab08a20f2c21f84d49a6b2a6c5518aaf0fe6314c6a449b59bee29fc3658a83020a2a5c6d591f7151647445578dad1a6a146c2878a871c3619d44da83cb0472484269ac105152e34d43a451d1a3ee37dc53f8105152e1b2c5418dab0152029c05280a300ca019c6a285850e9247fc63487e3087e46ac46586750796137a8c0ce17155535160828a970d9635145414e1b951637dc53f8dab152602940518dad0cea0f2c06b91f902a137de70d8a77020a2a5c3658a8323a22aac6fb87991536385c3b4876114de2a8c1968257230209f28e8d1d123562a1c6018105152e1d243a691ff047e2a8c909ca6f065a23ec54d520583c600728e8ce1b14ee041454b86cb15061da43b08a6f15462a6c196825704fa23ec8c0c2170e9e3516279851b1a89385e6fb87990d962a0c0828a970e92481428d8a869c27386c53b8861151636ac549885f1c262abc5558a9b0d86117c70b88ae9c3747440828a970d962a0c28d8867155e46045558e1b1a6b31a469a4e1b820a2a5c3658a830e921d8470d51d1a3a2460455551d1820a2a5c3658a8323a21da43b08a6f15462a6c19688fb1c3712844338aaf1c36362a47dc79918d223ec41a51d1a3a2218c5438dab15261b2c54180a9014a028c3198867155e36b43618e6f0cea18dc07683b90a4e15fc8328150a423041454b874d20ca0da2902c105152e37dc8d8c7991bbb46c43104db1802a08e46874d89883223e61c683568d971b2c5458865240a3772365d205155636c454d85310eb6041454b86cb014e47fc0548d8910ae1d8c53788f91535483622f920b84ae4012365d20b23561b2a905d20d1bb91b2e3658a9f15362a8c77988fc9b1736ac4518c2b11e91b2e04380890d9648346c580670aa2482c28f520f8a5e2fea906ca9b154636ac54986010d96)) (q (ReplayFast.packedGroup 6 0x18c68a491580c62452686c0631a1934160318d04995b018c6564cfd80c633f267cc06319f128de0318a369917018c6454cdf80c6337a62fc06318bd0136031804c809f018c0274c5980c6316203ac06300e916ee03185ba980f018c6034c2f88020fec0e38c2ea4b3232c759525786ae0d6c39e81910b66245a92ac2290e760b841ab52538f7e1e4a928c0630d2e1a4c03a4161922e0584491524f85e20922926c06318ca228c925c2f306d5407e0318013203d366603186f30dea3662924c0631aca1f8a86ec063047e43743a685c5221d491e5ed845f16ad44a60319128a48b0bc40d3844aa487037c1e58366a483188c386901d031a048c0f280d1125a252284ac70b20fa425291fc063180e1e4261cc063187148f60318437187140860318013204148ee11f836889a3073c26852398a5e17d42b0523780c61a743508074a46b117c4575233942e21fc50f522da4322f8490ec8831751486643f8889174d39165ec887f17b52916031921b245a1e643e288a1180e1f340cd81a50d4a291490c840114920dac1648217048a0f241e7921d0e762d445ce8bc31c8a2b1290eca490f8a1e64432873b16a22e745628df117192746031800f00262742522c063245a301c0d288a10f8a1e64522921d167148b603188a3088a319421a85b9245a48be3ca878f062e0b2a916c063245a2914451843524363d345a28c650b7211146b181a7087e00540c287950f1e0c5c40d921f245e080c43288671176046c0e8522f80c629144518435088a31942dc878f0fd21e5418b86cb1aca2cc459d922f10f148c642f8b40a45f0ee41e79223162148b60318a45114610d490d8f4d168a31942dc922aa447314c56b504d8656413290fc0630022003c00989bc948b018c90d8891243e10fc2228c6511422d346b285b916ee488c5228ba4a45722f43c74a458f1e22447b08b9f148a27e454687e90c421d54271886510ce2e2458d922998ee489e22992258732380a911d21b10be3d82910c3150595487e0318891243639d445181a518f22e743cc921d9bb20daa90dc0630d321a6c6328e74a433018c21a86771ce9485603188dd1dad385e1eb885f161e2c144308afd242a2be43b88e1710f9485e031851b0e921d3465285c705e601d290ac85f161e00346f48b089c2f237470b400d87ae239c00652138bc613bc2d052118032166c166520180c6165c3488074a3ff30846b080c502c602ca799c2331e6535de0e28d76a3fb221c58751f78f3a2c1a8f7c889161d47660ba8400a3a30b043c851c9910e2c1a541c76f1505470e1cf8af2a383223458351b391222bd28d5c5f91065460e115826112ae25328c0c88f160d457612b825d0455454e4428b0ca193106c19584aaa18f107444c45fd8bfa14042ad50419a5e458448f503183f21cca7fac57b0afe3fa602586749f831dbc42e4fa3866e21627c8c485090640aa7c7c34309bd3e0608a808a9eb3072c05d4f45a3b20a66031829900993cb62ed90329e0b215417183469dc7018c38f81f7122a216276ac1db1e853b2e7518b0c8bd317a40424ea390fe2c3a618c0630b3e165c0ba817d00ea30c40464e1b91162bd270bc87f1619384e031876b0c2e19a484e83d907ae01347c185831c1b13ac6804df791022c1a6f7c5b90b4537b61c68d749bc72cfc59c88cd15ad371e59c822715ad36ee7828ad49b6f072c24a4db58d12066c0bf4db380de1ad26d6c8851b572cfc3d48b389b1722145964d77817205fa6b5caf715e62acc57a8d49872e114c8184d3591062e8a692c5031c19347e031800f1e8929ee5be8a7b1609345e5848ff5160932be6348689033631ee2df86b498d3176c2da861a98573444344819b0b861ad2557c0cd0746277a100c1ff04020674555c04b02ad2a9e4488ba6954722345d34a9f80c60044009800f142d2a6e2a78a978b02160c2de852295270c3c1544a8b842e328a543c04b05552a0e02582a894ff0c6c033c06300cd29ee68e8ac68f6f0d543db48218f4e43ea40fc063032e01d2357c81f012a2082355c6ab00e21aba3dbc0210f6d29de7b38f5880d3008c034436380460d8a537c0371f0129ae3de8ed4943b00d47d1458f8b1e454a4f3c09d2081276e1d08f8e939f17b479649b58142276a47ec037218d23ee1de915c8193217c06448cf86263fa2365c21113cd041605c90c8815316042ee8584814f018c008800f0026270a052c885166102260318011001e004c515408781b202ea042c063195d019e0088ea280cb2f847378b9680c7019425089b50d962a0c0828a9700c61d943b48761154e29bc7a98aa315360cb447d806714ee095c13e82170e9e13cc28d85731439019e6bb8105152e1b2c54180630ec21da40448087114a273a031c0650112021c04289b52056018c05283a500cd02960528aa710c6018a052c063014e2a1c0528a7a814f041454b80a7154647fc6ee40a78112021c04289b52056029c1ab88291c2e2aac032840500c612844338d8b0f3223f2053c105152e085c3a58063014b31a454f88871aed018e0538a871806018a04cc4a71071018e0448087010a26d48158a7700ca0e3404c8aa700c61b2c54180a7150e029432c8a8b020a2a5c3a48799119d029e70b8d48814b01944da8a6b0112021c042902b14ee0e340828a97019a36fc10b874d014713cc31240638132) (q (ReplayFast.packedGroup 6 0x16f430c4247848e0bda9e4c88726ef2dac9bb8bc4a78f003c00d53c59f863eaa5f7cbef164e0e345ac4bef97c62fba9e1c37916554f064708858a77f4ee49dec88b2777221c59e53b9a0f62d129dbc21705414ed64428be0a76715c42de8524a7632d4420c8b02a7570cb45a84f079e0e4eac5e053af858608529d6c48d091e00429d5cbd30f362f629d4cbc317aa359c5ed53a7910e2f3a9d2cb7f162e2e045be8add0fda314a9d1d33d26594e8658b8c4515b94e7e5588c4515694e7618e83150f213f965788bdf161e0ea47f28af0a73723ac42c5399a6d22f7a9cad395049a3c329cbcb2f16662cec59e8ef3167d4e561268b42a7271ce459c5391842a219c137538f9e562d0c4478bd2a71b366c599538b96824e264478bd0a70f055c0ac819d01d54e165d68b3b16a62c147f38ac6a7072f645e98aef16522f2c9c0c7eb18a54dfe947937d876a0d929bdcf0f26f3222c5a153779a422e429bacbbb171a2ee45b385311af94dce39e8f1b160e4dc61138ae8a65721fc99544bd898212f442c536f879643929b6c87f15dd41d65aa8baf20ea2b229b5cb711a422e5a9b4c88717a14d869b08b0ea6cf21fc5e5535fa6be2f829b2c73d17814d8e39e8bc2a6c32bc46d48bc2a6bf2bc45e18f1f26bb34a4587527d87a249f29adc3d106c94d665e08aef1b522c329abcbe1172e1b0c5da5335a66a2e329aacbad0d862e3a9a9caf117862334587535197b62e4c3618bb0a69f14c45c85343a6862e629a6c88717894d2e9a28636a6932dc45cb93479a422f2a9a2cbc70a622db29a1cb731a422f329a0c86304de085299fc88717754cf643f90eaa67718845c35339972a1b0c5d95337867e0bda78ecf1d26594cd63618baaa66721fc5e1533190fe2f7a997c36506d60f3c074532d97c24cae4438bd2a6533ad45c34f1d90fe3c72993d0a515b94c965c68b931ace2e42991c88117894c865ec8b9716e22f2c7798bd2a63f2c1457e8b09160e3bcc57c4e3d962a2c945918b211c7a2c7298ec3a518894c6e4408bd0a6332f645e98d6717814c5e5e8931591022f72989c43900e945368a68867261145368a680132623003c985c88513794536009800f217606940d3930b033606840c38071005e26944bd80391a3e4414228887f2566219423d80a7146602248a686970d2228bc867837906ee312462280fd01fe097412f89c5204229bc0a88637079e1b04815930fa32a3fba986cbff06ed4c2e1c5839306ce271a984c87f256530fe2cb8c3ea60f4acc982c87f153d4c0e2e184f0a60301d42cb8e3aa5ff1e443e0891525fb44a48ec52fb8396071420152f98632127297bc1c50172047a97ac8eb20614bce3b09086a5e311942338bfaa5df08fc1e4836c946f1a9451b412f83b21c340db812ea5db0954975c8010ead4ba637386e32567004495952e7867211f426e52e59872110434d868f148611d40bd84d709b60efc0fe5139888a1f5c4514c7384ae1d5c2eb913906f60ddc6d0853b036a31ca971c85910a60c2c1718763068d4b86285857f0b6a13c294ac075251e4a5296fc0910126208a96ec5c3251d33c630b8cf0a5b74b4407185c31aca319496cc23b06d946260f081e323114b5e4b3832ea5ab25e423952d3831a279a968c0e323393b5676a84b0a59f0ebc7c952cd9a2215fa965c8c70fa907260e4840309a20b9c16652c982f6029a963c111258b0efc1c452c392da47aa960c221182d039e3188ca501cd4afe19c82a0a57b167c3c752bb883212b295cc98b122d4ade23a83fca56b0c3c42c52b3801e004c50f52b18bda073c18e8010a55f030403452ad90b6214c1778346a557254448b52a98b3e48ba953c013001e0044519434b85520a9c175834aa54b2dc44408b6aa5470ecc021c04302594a861d9804304fd4a7e1758348a53b1514324472f80a2055c0a8872f0ce14a6e1ea81f902a94a662e388dd2532136c0d08c0900e94a662e382ef184a01d294bc3d709ae136419f81a100e9200e4028802a14345b4850529391424a4a94ac0df06cd4a4e1b380df19594a46426884505ed4a3e21e843b00e94a362cb8074878b0f1c1e2804c9c9f10dc727528ba5162ae41cc8ab4a5170ec41cf8b12a5132b241d88b549a1b223c4468b348fab34343ea928791464a163538c648fc310fc1b288a305e6171c3f0528384661d32940c8dd1e5d49fe1969084a4fb08c41b247d58faa319293dcb191f7b3ef456f5279902e004293bc04d0af90b161628010a4eb074c25652738802071c0c05271885a10ac03a526f887210dc03a526d971249ae4448b989e2f024c78b5269918e499e6869265886e3592931c883171149864468b909b830d946e0836aa4bf2e4c3f58b8ea1df237c877525d8a621b345b151ad85c246b28afc2dd22bd496e0c08075038e10dc15e83faa3fb47f4583513f90262054007406380c644fa87cc06321f1440e0319102a20b018c882510f80c6443a896c063225943be03190eea233018c88c41dd80c60772004c063001131960318c648fb3018c3ec4f3180c63cc273ac0631ce93cbe0318f2e9e27018c7894c1d80c6307267dc06319f53b5e0318ed699ef018c67b4e6980c639a2731c0631cc539260318e489c77018c71d401180c60042007c063001d004e03180129c3b018c70e4d6580c635923efc0630fbd358e0318d629a2b) (ReplayFast.packedGroup 6 0x4bdc5075487a856521a76ec6f310363b724e7c76f26b20f7c0ad8f09139e0b0440887930b3a003ca45c0a72042311485d5487891e11ec245848d08a2521ca4482c11dfa1e4440d800f0112433c68f902b153e2884a3fc41902a651faa44cf0726334c6444087391775521e3b7935907be056c4e794858582520e4088790939f3c249b98b1f1772311457244939f0e0dfc2e18d011a061d142b287690ec2124c4e7869100ea51eca40d39d05821e443ca859d104951ee34793a2a8f32e6473cc87f172d273e2e184f31cf2508c9ce942d139e51e42ce8c4d0f2951e69ce886b0c9251ce0e58d1e939f122423a834d070a273c35a8cdb02ea06943448401017616741648a21288b453454f54238c424ca2818cb230f3a2c9273cc5c328c244b435a8009098223d2460cc39086e33ea249cd011a061d843b485750e8a3e1c1bf85c309e6219446084930d22508c03a4493891a11ec1a689cf091651cc1ef8492939f30e491e82c105ed124e247847b0916114424948c18916511245fc621145d12d64408b5489271ad481881a11c210dfe2e1837f0e8a22fc9ce8493139e3e1c46087670eca41ac028868b0c5e218c24b849f0396070443084b502a609345888ad715ea2cec5998ab704ae39e24e7c0192876273c0e780129183124c45f939d28f21a2c46081cf0e2a127c2f688690e0551e6249947189e61884a2c542d8d021e3c2f688249f0f18a47c348c1892622fc1bf939d285a2302a2ec8851fed4fc644293f09f233c3c5a148c18e8a170c2798d031f0e15943b487611182127c0e5864910d52306a2e937f28c223d4a384493917e230442f849291831a04460878e892722fc1bf87450b8613cc432943b09261a2c3478d031f0e15d42b88769273a1144a3c88671f22072c0e0848507be0564784944f110a516a7c8d39d08a21254723922b0b3a3e4485d92a71d7a404aa3cc86728f2125494784bf06c951e60e088b50e65124e45f943b06fe4e74a3c851b0c5e18a434a92510926219ca408a13090a51ec9154a1388a212546db8a130382054c14f8154a90322fc9ce84510ef20144408878f0f22167417193cb10b2235450983df1b6e055aa3fc9ff2025124e45f943b28f24944317837f0a36170c433947f0ef2517c249547f86fe22fc3a288110f2251f6173836aa8f322fc1bf87450b86340c3b4876128e64e742e19479090a4e5435a819b0d1251ee2ce941ca8f31144279862116622b745c08b491efa2beaa3bc9c3144226fc5139475873a3112a39c8b528c251c690d86b4a877005c2cf943aa8df237467c546d970e51ae58794699a3a2b42a28c69100e922fe45f9450a8cf516c4429430a8a3514400b84ed287551964458b2ea8c70dac1b283b901d151860d281a706d5517e94792eea8a3510c1bf8d030ed21d84a2893bea8bb0934a2dc621166112fe25f84c10e655166598945791162e1aa28c867288b13cc310943796fe2e045be8add27022c5a9cac8cb19f140c63108b8116f22b7455e927f1691391e46b903089230ee41b4437fa86e12440e7868128160dfc5fb849b8bda004a1bfd43709221a04a0581cf28a2494477e86950c5e1a2c34194450b8614842ba94570e06127c24d8e470bda1e4c05d86cb05c60dfc1c1940305424e52a2bc695039e1bcca0e54519a0200644e7801289235144248942d8d2a505277ec2bf1dfa0042248d437285a514428686950c5e15c42e190a709221214241945289231a542489251092722f42494a1394262d0c5da8b5b17ba2c34567840713fd284e4428b37165a2adc5098af4a8ab104c2068af689273f2c915939d0d0a12546db80bb01151246249849128a7514c40d941ca8a73b74a0e54519a22340400b943aa73f23548594f099ea63c245ac5385a70a512c39e939f27a636ec624927aa89f2ca45e58c4515dd51364428b40a897221459c542d8b86149452d85210d2e1a2400b942ca88b2194a1b9445039e1a04a058869093d5116a1b85c3214e51142b988690c92072c9ce849ea88b170c2928a5b0d2e18a4a225449a51e0d9a95ac31d2569511e47390b2a88b19246bb8688a86f50dca21c695271d510654f943f8026004400789fb1e362702a1ec8d5102e42caa1dd42f0d1150e604981c713621a22a1bcd111a02005ca178689117f22fc9df543586864f02a19c62116f550c63108b84a85f066ca16c1c702fd50ae894836aa853378400d542790fe50969a98bdaa8470b0445e8790a23f003c88f921ea843221490f541f91164acaa0ed21f110a2a7aa0dc359161d50665ef941790fe2f72a0ad37b276b4ed45a254138e7a2efaa08c73d281f2ce4a06c8851781502e18e878ea813144c1c0912ca80f2d04a02c88517b9500e9478dcea0872dcc5788bcd1732410c568540196d62ba45e28b9120862b229ffc885167543ae8758be0a7fb18742f753fba566222c90f53f996824fde4458bdea7eb16dc276851ea7e74a3c1b553f19fee2d0a9f7c88b1665410e2989042994f329c4ea53ed97aa1e745ed53eb96fe4fa65ba8b5f16fa3bcc5c053e79e82285a9f2cb3318762ada9f1cb4b168e2d4c7798b56a7c3054c1bf815aa7bf09345a253dd910e2d529edc09509294f6647888590ee54f5e00993d59e822a7a9e9cdc715e94f465958393161d4f3e59c888b17853ede7db8bd2a79b0f3c1b353cb8ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa48179393178228545548b9717962ca4586873d0eae085c110824b04be1d5453780ab01160afc10a502f84760dac1b493f3080a0e2c1e78dad16862d6c5da8b29159e114c8174dad9b5a226279ec1a905a21e447e590b505ce0b941718271011602ec1b582a1015603b4083838b2822008c9c98b43178229845548bd9172e2f2c5da8b29161a2b3c39c90c3044210443d58a6f1a5e3cf448f54c5910a2cfaa61c81d05761e42a60c757177152fe3ab8bcaa72736b44429392a97b08ec1b254bb8bce26c2a5ccd090ee952de567863901ee2ca2684d4a11a1152d622494ab85ce48faa51cb2d08be2c42684cd09282951564458b40a73f0b143c85385857e1e5285ac16f02f252d403a4dbb98a642ea684d4a31022170c68092510a4215c49cf94a30b862044680907510ce523c38a94a30b86429c29085711dba091c43288111a0249447e59075292a18bc27988c31e221e4434282bb05ca0b9c1b58dbb011602ec07681071a123c249c28b41164e114c5ac4dbb801e408490f901f20562704a2a90b49a133d44a558dbb06f2114c5a88ad91a122bdaa5acfcb011552ce2298c44a9631adc3779349110a52be5978b331a422ceaa56c5370c6d44565f18bef15e5299e0ad8a67222a055a79ccb1f1e721ce2a55cb3927a61cf2a54cb3908b22d42a53cb4308b22d6aa52c2271619528e9c794a18d2a3402a4fc33d10b15276007817ea92b1a2c680548f96862f745778b2916b60e74229944ea81318845bf53e1918e4e3a78ecb711796382e65a8b969ad7114c5a847ed9ad62c021fac3f50fe61fb45e243f5978e1ff45e7437f8d6e1a2214ec3cd06cd091e1bf829d0936091c42f83f5139e4e8a6efc6dd0bdd273e21b8e0a87eb30e49d1429d848e0dfc2e1829d07ea273c3a2906b24a2217ca4049cf87ea170c123829d06fe13cc85385230a421a549288571290212342478edd1dfa003c54f884f803637844e043f58b86091c1fa874520d61a5442f93a287eb170c123829d06fe13cc29185210c5e1a543b88f0707ea4e8c23d93591bee220487a8b5487eb44a44398366853b1d7c3b58520848f0dfc2e1824709da13ac24d9173139e1d14287829d18721a3c21b8cfb07ea004c427861d1bbe23d423a84c505ee0fe434486ed10d5377ea0988b70bdd213e123837f093645cc4e78745053a30e421b83f500261a6c34785150a1e13ac276801709e61d8c66f8d85109e014424e81ff0dda502433880eb27c23c7499d429d848e273c28a850f0e8a0dfc24d917309d613b42e18ddf291e1a4403a829d27450fd618a830f05ed0a763488017091a122c23d941300261a241fc83f505ee0d3414e88bd10ca4cbc2f7811f263e03ac391872b02a64c844408b7f1a3a2b22a47c6b502ea5254344484f8d120fe41fa82f7109e523a6efc9cf0b860dfc12384ed09d6126c8b985152746123424980130bbe183c344819b0d69273e1bf82470936273c6ef949c893713b43ca939d17ee0fe434481cf093552764e784f3293718845bd8b811ace2dfaa4ccbd9292f22045e75495a746504e24686f30025273e12384ed06fe273c92894932825524658f83931605504e4e79251048e1434279837f09da13ac34a91732746123423d84930026213c2ef86890eee0fe41fa82f7042e08eca0993650e7a2d446ca8b02939f091c276837f139e30e4a48949385821e52a48c37f2766091c27584ed09e6124ca1149cf86fe091c27684eb2766124c4e7868907f230549d1548fa5220bdc95a884128ff17bc00949cf86fe091c27684eb2766124c0e793a3273a2fdc40980128927123424780130de6205c2f742478926273c2e1824720ea0dfc34a925129024e8a83ac7630ede148271ecb910d862eba123c247092638f483a5439893a45ce0e79438a0eb091c3ba4e3d8a361de2123c4930d2a273c928837f048e1d1471e842b06860bdc821c2c127453e1e5e28ae9188a2c8a71ec4930d2a0dfc31782470a361a2c4e792510d2e3e1c27988f11c7a15244358051091207fc9f090431e3a0b043ca859d254e45cc0444f1d910e50022a4c86920ea152424e4e3d812a4f2c95a424789261a544e792510c5e0dfc2e184f31e3a11dc23c842b068638f49ac947f05823bf4123547fa6be4dcc99f4f1d8b8614842b88575214e273c24992510d2a18bc34b868b1f0e0dfc27988f1256a41d4435848903fe4f8478e82c10f2a16749538089256645ce8679173202541d6434849d0396073c3244e3da856085c1728235080205f439e89c0939f124c92886950c5e1a5c3458f8706fe170c228848d091611ec24781ff139e1d1428d942b291e1d8c30e88650a9638f477e8edd001e02248678d1f20562a7c510803928fd38f683a804f053e4c8498f81551c7a2fbc6e65075a6424c7c71e8bef06f20ddc076824b02a60f841508321110241d2a47c493139e146c3bc849306fe4944a42837f09163e1c249848f139e146c028868b08f61a5c0ff862f0b861d14a1583df02b6219434a837f091611442799401110252365cb8b0d1652521e75e8ace939f124c345837f08f61a5c24781ff0916123492886950c5e3e1c2e1845109e6429c29085750ae22194a4382f105ca273ca468775052a52240ad8edd20260224867902b153e42ec1c881e32575523617282f1047652324e7c76f139e52361b3840107ca) (ReplayFast.packedGroup 6 0x4e8cad1d59929255686a4993a2ab3f0d0493894e707f6212c41f947f857251faacec03f00761922acdc6c31721410e34a925120864e8c27694932829410e34a824728be410c9d192510f2a566634290deab2f0d0c93882f6a0871a548219250ab2b1d7c3b58524ab270b9c3ca558da98a2f62ac2d27107fd560e46e8cf6aafb2cbc56d8b69162a291c5a34fa3ab0a3e8c37782470d06564c61c957d2b053e8eac68fa32b0a13cca4d8fa32b1a5614ac184f30a1e4fae31093eaaafb55f461693bea797076c5fd4c2d886e30b27d1cfa32b2630e4ac28683048e56527d1d5930d1e30e4ac186f30dea231c9e5801310323e8aacad0df277d564eac6958509e6554eaa99430ab23054c1f2558dab0a1a54ac6938eab1f368c567558d848e562e3419587a1be4942ac2d58300321a042e184f3182a4094a68957b00261bd4ac29587245e01bc17386b52a82562678888a2ab0f1bd41608c39267621fca185585ab061a04a68902500261bd434a8c1524a20b04a0a55838d06170c123910528bd560615e8402aaff03a4531557d8dda1bc4009557b8dba1b84009534fa69e29229f1d3e316a955e621483cd2ae955de43f953caaeb0fec18584d6aae72dac5748b071a5a2dfaa93d2712a4e01d2ab8cb6b15d24a845644d6b9ad62ce2ab7c33909aa0a2c18f556d95f6089c56e5559aab22e3458f8d57158955ae21595278572549aab4cb2708be2d62143c2b9050e0bda5f6cbed07320e7456c5375a6ea2f0aab3c1a321c536a64e389c11b5226faab2c34710b1558e132831eaac31adcaafcd211731557657387fd15d1527e40c88d5293d556e591845f16a9556639e87390f465292aabcbd117762c1c5748b23044e278aaaac2bd0429554e4409408850f0a1c18f54a5a94a2bba923d247164955465a9845f1641553e4408b6b178a33745c8554da9ea2c628dbcbcf16aa46dc574554b8592100aa9fd45f048e54fc2e1862f24a23aee8948ebb285555264409376aa8f10a49b7553fa8be091c2e18d011a0644a43b083fd02fa54fa0a4c36b02920d92aa2c08d011e022c427534f91024d3a9d7d3af002146f621490cb23794c064089300aa8744c404795418f1e5344412553f8e8a1da428c912928560fec1fe8175103e518c16082bd137e27ec4e1801b2702289aa2fc2cf2942517a78ac0951e2954f65e58bd915de2ca4a9dc7f318a50b3ea2f8695059d546e5928ad51efa2c4a167c2cf0eca340aa2fd45f2829540e5238af2a8e32d145e68af116ba291c595545f90be0b3a6f1cde315e94fce5a98453164134264428b8491770dac1b283d301d10b3e16788bb0d2a51c245dcd09059e1a5468187690e8a13cc9ca88bb16822f245768b591fbf291c4338b2691774e5461c86950abe516c45d8f5310ce18845be8add162e53646224fcd911e2dfa45dc44510ce0dac05e862716fa2b745238b16859f0b3ca0a455f8c422d22167d407048e3424a9d95390a362194928862f0b861d1427988bb0ec6157c70787e9059e54f4a8542cf8686235426d84d705ee4fcc43382cf03da0f8a707c8d52166230c2ef93ca859f2064408881700220b3a2afc55f10ce523a2afd53d06d622145978ad716762bd45968b330a6236547ef855e9177091c684953b2a72146c432862f0b8613cc3bc88bb28be5414a628fcd2a0e546c2098e0e9f9b540c44c882b110a2cbc59d8fcd166554f617395030fd21e4479548bb91ee4e3ca82953d11761c52a9ec8c30fd2540aa9dc68b2a7313cca335537910a54d656b8b3b18a62c42a99c88b166d47c694791f0aa6302f41b5552f97b62f545e68af127022caa05cc0b9007547de8fb8b089fc33f845a25339a6722f7aa96c88b166154ae445887f1685046608c829b09b554a615d9527866a0bda812c59d2049549659b86c31665548e58783a516b954861db8364aa3f2cfca8ec88f179d4d3e5e28b6b1f124d3c2ad4e0f965e2cdc7078b3aaa372be45808e0f1609546602783e10541545e5c78c3b158d54565c88c3b1591544e4478b32aa232cdc4478baeaa1f20dc16d8832aa1b2de45808d431585542e5e59509972e33745b85507910a2ccaa82cbd9176a2f2c5cb8e0f16e1540e4428b2f1676540666e8b32a9ff530c03a54fd962a2c945908b231de62c62a7dc81111853a760cc8e9ca9f30f7c0a854f796662c645a5845324f553d658a8d21164153ce5be8b751a422d7aa78c639172d27ce0d189f2a9df01bc0b9808d059553b67b38a90a6174c2c50b54eb948e2c9aa74c885166d539e26b84db07aa399aa72c9b129761bcc46154e3a8b60fc431094d8a9c31cf439c87ad25574aac11554df96ae114c59254d9a9b22c5a9d5d3ab15c93426a508d08a9bb2e64a6dcb2b18762b429f2d3e5162102d605a803aa9b3114c5a454d787ca298aa6ac8871645534e1e483689a13525468454d18f1e0c5c3ca54cf87260eac55a54cd91162ce2684cd092829532e9c987f3298f222c59f539391162cea79ec2bb298e0232684cd09271e1dcc79e85650ae23b7468086f509e6494434094c927262a7aa64c81d1e91531e1328214a9732c7c581839306b1213e007884ea8a74e7c046484f953e00444274f3d9e7a5052a08c22f042940be507815707aa07fa79ecd09271e52e43b98c2b0a2e15c42b2857509e62194317925110ce530ca2981a91e7a)) (q (ReplayFast.packedGroup 6 0x4e8c76882471c8a21fc5e587f30eae092ca9f947f2a86285c2cb859d0592085411b879100ea20949ce8c12a8ff05f4a71868929024e742cb859d00ea51fc007553f8b3e13c43c785eb2a8154e689882c9042a16743c8831b104954362a184f0a9f32f4c6ea8bd8a9c705f486f83fd0d124944a2881a7291316e435a4c019802023a950c42b1d865552768c2470ec61d849d1890328be3b449598bcd16e64a8435b86f12abd4a86481945f256605ec950874f048208e434485970b3e01d4882947f143d4a86481945f256605ec950954b050e1d3a950c45109123f92143ca4b050e090a768d2a12746517c3b182471da21d3c11c826b2912073c0e686f109a20d7c1c4886aa52b0f2c94a4ed1a8be240c76887950d0e4c140e78402a5434a84a0b547f839651faa2dc00f203d4a869d187610ec6091ca2d874f042e090411c92a1291205ec344886b0b2e12248825489a8be240c98252a1a8be240c434887f17962bbc5b88a9f165205ec12b86892542165c2cf8acf00ea022c087947f834a02eaa2dd3a30ec21d8c123945b0e9e292c3c887e910fe542aa2fc81522a139669ce8e58a8a31a34a28545ba6ce1d8c123890310d21d3c7a88217149621fc3c88aef161a2ca440a825713c62a7c1bb840502f611441ff52c588ea4b12a1fc3b3159d50f600a817d01ba41d43498241285550ce349942aa8030bc492853eb84320944106531d8b32004a6d9c0731b654b8ea3094629c97392c97150758d1216e48948fa387fa100418a82cc9e1342cc03a4d7795d22c8c12b95708ae32f2c5778bdd16b62ca498e8b0c8a430bc4227428785e20ffa136c01302f61a22123c24710be3c241238fa30a42170c13685232b2a3444344869b002e0a1c2b849cfa67e2f0a143c2471e12273c61c42478a4209b468885c30a463e8c784868902ba30e4168868f0d36005c29285750ae613cc12382871aee05fc0de90750eea526c5fb8c15055a0b9c17182e51146232c3f48273287a4fac1a79521286650f43f4945b0abe429c64387390eae1cf43d58207192e538420594e2a7d750cc075815328b6157ca868c971f6a429c64387550eae092c150838b0c422bec55e84071b463b1420887272199429e3108b7ca0eb149427988c70ede00249f54287886e524c6c2949a848f14841368d110b86148c7d18f090d121a6c00b84f3048e05fc04982872a82526a143c52104da34442e185231e12091c61c93bf182a0b9cac442478a4209b468885c30a463e8c784868918724ecc8538247086e524c0bd90750eea1abc2f7801306660a1a83ac52104da34442e185231f463c24344817b187210dc9d990a7048e41d445153eba8661884ab6873ca69f221cacd5075907e4d3a784c52109e641d4a33457182fe024c2b8456589b20bb426e42cf83361a22136d4010aca30e413682cf1e122fdc60a82e718813c26a00826d059e143c1238fa30a4215944328f0909e64faa784c50f09e61d8c463886711861fa462786211e122df2a00c26d059e005c2b2869b09da3e8c344817f012615c4290856504da0b3c3a28c39277e29ac60a82e711453c867908fe09d230144a7c4c4f95be2e3c6298b188ae355049df456584da1484a9c426d848e41d461c8e4f048e41d461c90df0d0a313c13690750a4215c42b28c39086e3e8c2e1824718820fec2f782b91d2109b683a8c39189e1a3c13685211f46170c12393f50a3e1874275868902f65002a1ec6211701500621b8c41269f51fc1fd50758a42170c12384f32aa641d435a929182ea441283ac6912b4601d2627c5211f46170c627876527ea1a240cd807529264e8c21b886f19f5410e89488ba989f09b43a285211f46170c1238c4f18721a6c347843719f623d4a9390430aca15c4ad186af20ea3a4628784f31a323a42821d3f50a3e1874a4984eb0d5e1a242f7817b0025313e2e18247208601d40ba8c4ea0eb56642f75043848e5692748c8bf02f6560404548bf802222fa6d4c72b09b509b62908fa30b86091c3b1876120864fd428f801909d6219c8828da904da066c0bd801300ea206419b8e90a0871d142908fa30b861d849fa851f09d61a240cd817b00ea410c21b8cfb109620fca3f9290a08714842e1876127ea3e8c344819b2b4201d278ecadd04ae2c5a784ccdd0c422d7a290c52110be410a707c2ed063d148634a85c3048e13cc70785210ee61434a2f94012911148682186950a423c249c7881117ed3c261238fa32086170c70790a70a4213b46d492510a1a1ddc1a0862910ca219c34492f70d161a5431784f3292605ecacf801310320ae4143831f0862092c145828d262e055c88a8f1d1e7222041bd8b9101ee2b226d4c8171186212c2f74521a086091c43386290b86383c43286950d164944317869709e6517ca9f852120ea44142ba857126b205f4342817b25ee524c9a781ff02a63c246d482bd07f610141789557042a092caac534fa93e50f4a1f4e0fa0861a2c34a85c3048e13cc28d851510ca517c7079401269e5412a00d25129261a148824e0f8d2a145428d868b048e410c314886528be1d14928862f0d2e170c279876310ce441402892f702fa1a140bd94931c1e07fc0a99597057a0854125940111023c72acbc9bf144e28cc4e491211385383e70795972a4e1fa440b82bd014e56a69538cdd1391569e1329410ab4b) (q (ReplayFast.packedGroup 6 0x370e2798dc3048d508e5748bc51776282452a8a9d069e2dfc9d188950d1e337c5d78b55075e222c83e8b3d2b7a22bc4038809284656e4adf54238a0a508aadfcc21084e3f1c5fd55bd886a1144aad913b193a05d40be94632b770b943585039910e2ba45e281191776282452a8a9d0eee15449d1868f19be2ebc5aa86c70d920ebc34a8b7f149e229c3ab903904aa4004adcd1ad1475293e1d786c90d8e22b423090392b6a248c51d822505b60b844878283149e011aadbc2570eb60df429380ed0c9156d63649000ab670014128853b0eb556c628287b30e7156be0f087128ba7174c46844e789ce1622ad6c8eb03f233c2ad1c11910524e8c44a8887153a28245dd8b0715d234a4113873d0d2a16cc5bf93c505a230e29e2c3a90f7226b448d80cf06b542be11383a90e7a13f4694903924aa42ba92bc22707521cf469485b304ee495c40395a308c646b49e255a38752247c4d492550f71495e11383a90e7a13f4694903913b642be92b90af06b50d76067841706b9568647586172166514267ccae518a62c7a143c3af07622ac208cd5a102321d04ad18cf911c656c43e282870e9e554c7c393deab4756845ef81190e822d74ad887c5050e1d3c5a282172aa634ec58755a18e820464ad887c50e9e3e1c3a081192b621f143a795a32b5a568425081dd2aa656bc61c869505a2531ca2c824d13ca2bd459b88691666188c68e86c31cde033c53b55af83ba1f1452587910fd20934a9a55a1ab4256baad8d5ad277d56be67d868f11e956b608c82870d361f62ad5c3f5110e2ba459195a598a62f12ad1c1190e821f3cad195530e9d568e08c87cf050e1d049df87cf0e9e55c467d95a185e230e2acfc6db0ca61922946c7990f621ebc3a78c21046608f40c3928d245d2fce3328bf29e2708fc789874eab37042401d5599a8ea2f1aacbc799181940ee487903aaacb2be41c98b14a7872bec1c98b16823304649e193b4a91722145a253c382324dea725c3a907662aca671cad7073a2c423a0c741048d046614387990e86392c9d187c71e621f240ba9461023221a47f28175034e51441fe8451291621fc9b38bd926ae338a7f2d271256d35de9b387f31c89046614393a31e621f243e38e4b02321da43cc81a728a223b49e195771fca11446bb8c1306160d229e1d48b10fe2ca42b8845f16b50466a0c87992aca49c408c501f8f16100208cc779030e068434b9451052223b408c845108f211dc80f8aad143229945e68be116e62c3c59593d117b62edc9598899186e4f0c1bb8daf0b92107c0db825f04ba3fbaab2c7992ac95656722887f17962ca45ad95698fe648d2ab2d451203e522e5f090d796ba417687a8b0ea03f21fc5e58b7117b241745da4ed188563022725c2870f7a4e8a6bbc4d709b607cc1f14c59aad22f7a53dc48f0916123400784928e5f4ddc53d90d7110249e2249c451091a123c85d80a7203e51d4810435f8ec21d8c14382470e9e085c2498c59048208e49288e4b06c20d7c76888b50806219c43292f70e5e35dc5e48b6f164e360c7008acc9aef35dc44090d7179649e65b88531172d35de6bb8bc4a1af22045e58aef20eb35ec5944ed187ee22cc83a4e4b9f4605f43428865116a0fec1668095011a15342784c5991aa234c3b18a4b18b2494466d88b507f531663b182f1116a3722249c493262d182640b88588927091c3a78763050e182412082391da244a421485bf0b72392c86b848d0916123c1a388590fd2316440b84932176029c0078c53137d435e3b1840302fa1a0c0bd88c310ce1fa440c88172176408462980a69da33e8c0ba868300ea16fc768848d08f622f4ab24ed187f6230c40c82cc8c131d8c1438a4b1da2435c12192510c12069c66d807508f616fc201949f0d0605ec93c88c28c1310041fd8175091a11ec9d68075068e205c3048858a1af1d8c525828705d60bc411b8db32352435c6e48451091a123ca3b8013102e166442c85dd1ee13b463b18a4b28a20bac17891a921ae3d441fd8451091a123c64d948a850f091c76882870e9e554c46095712b1330e4a4095a2aae31d8c41f8a1d94961e42143ced1048e1d3c7c38a1d1da2091c3a79553050e292ca97868f18720bc467d83fb08ea23d29e4c489090e004250eced1048e1d3c50e8f87847a30e271ec8871721287676882470e9e0a1c3bc8e3d0e9e554c525824305e233ec8d4868f11ea192c525824305e246a4600947f08f211dc00942879da2091c3a782871c7a3b448778763048e1d3caa98b0f0ec22dcc5db8af1179a292c12182f119f646a434a884b107e287c5c38c371f0e3ca450e4f87a8fe11447f28489090e4aca50ec4e114322ab42e485990bde149c2a3875b173228743628d20850f4da41238ed10e9e0a1c71ec237187135f69e488871c790a1e3b18ed1048e1d3caa98cdf1ea6292c12182f1235235f4325913d0d063ca40098287090e11447c35553848230e26bec2471da21d3c8778cdf0ec21d8c12182f119f6212c41f864b04860bc45258d7d28fe554caacc6850801554e2288f5304da121c7c3c8871f0d51fe12182f11b9135f62cc85ef0a4e151c9e493551afa38f2768c2471da24e8cab895532a7e287caac947eab0344a41fe5571a2620b24a9c85970b3a1e4411b8075104a05d49ce954aaaa74e8c76895532ab340943409540aaa7) (ReplayFast.packedGroup 6 0x7e426f56038b3e294ab00c885165d34fe08c82db0ede34fc3cc87c324a221fcaffcbc116e2344c5c24d3f823234fcae154558b2e44c289fc597225f069403a4d3f85b61dbca2a868b26ce49441608d3f0d6e494462c8341058201ccafe912f02fa538c8d4868908560bc42ce88f10c32216495a913f1eb2122406c82712a313d66a718f59001d57e6afc92fcabfb167c481945f04d957ee0ba8688abf3165c3ca52fda5fa01d2a2ac2db0ede515269fc22f1f9634fc10a55f7a8be0042a2ac87f282f2dc46238b84a6d30bdc8d48217045e318c4e44c5988620d04160823b05ed0b6e16d8c59282e1efc9b44c5985b631649b4525798720d0c972520ba0fa40e63858c210b96266caf84c59a82e337c16d945505b6505c34c90391616482c62c9257039e121c481945aa4170b6ca0b869920722c2c62c95f724ad31665768b5917922c9c62c920aa07331944518c39107e0b047e58c152071505e16d9416a57b392495e8a20abef1224243945b0b3a204c6268792abeb05f4a718c9908061bc4163800eabe744c4750859724e1464e4039192abe32fec30295eb83b61c3a81cd1a914410b6e16d8695023240e4ae150af8b3e543281cc2db0d2a40e416d90af2bb71f0c928543f95ea34a456b50afa6ce40e416d868b048e576c08c87770d2620a4af584a126f6222c43f8a1515522bbc8578b0d294a0ea4694873d24aa0d6c1ab85b3032245fa857cbf3287e42baaf7c047050557ae3bd887f21a228545548aef16b657bc58694a52bd557be5ad8bf32b1d57a689495c8abb74d9c16d868b10fe229c5778c532bbd4b26168807493b3027404f84b0903f12c489484512b910b6e81c877b023220a416d8a99140a2b9c5dc8b7d26ce225434c888b1eae2cecaf48b05044e0ea496442db85b6046481c87770aa220a440f89d914022a545bd868f1756575e310870b0b5e575cad049d98d321a3caed8add15c6222c7ab8ad72bd22b4c4ec8cdf15b12896007902093b329b451289d9112a1dec414907d074a495448d89ad0f7257b639c95e78e7630dc1b155db8d1e1a6444a877b0aa220a444595db150a27c459895e915f655b4af395eb9a520ebc1ab89db0e7a105c2d98faaabd331945228c39107e0b04aac9252abb743444148c871eae53b4ad0870b2baf201cae8c5cb0ea9568661c86230e1a1c2c168919ea627172c3855257ab92393c989481f8232570c9b682db103e53b47329257023240e43bb937b10fe2d6c7ab95a107160e741d48b29161a453c23a842900e63a841228cccab43298450a877b0aa220a4ad08429215e01cc3e08597226209143118621017a13f41b683b51652572e6398d7aab43285458694a5259334a492a93c4a15f42bc8a78451188a2ca2425c84b0af9495e40f82db023240e43bb94ed1cca529cae68c87075e1dec2a8882910fe434492b907d1eae4b2423188a90eaa1c2c2e58ea8a593222c45795b9100e56fa40fc11920721ddc40f83af075221fc3468b5b2bae2c32784c9151e1142be94792c918093b8e40a833d08ee3b8c26d4a4f90fe2aa240fc11920721ddc16d8a4f103e3994ae68c870d1a21fc5ad95d72b422c343f490aeab930ff4964c3fb02ea574a527c68d2ba2572a40fce6509425734643868d0ef620a440f9037149e56e240fc88b0942529cae68c870d1a1dec414887f24ae2c3440f88af188a201c5948869172e575431c916b084e308425681ad17f5293e40f925716190b6e08c90390eee572416d8a4f27261efc61c82c1086e240c72c92c90801293e52795db2bc7222c56b55db8f7e30e416084372352240c72c840102f64082527c68f149e0ebc1ce8cdf2bb5293e3478a4f2bc6579e66f8b48abc72de43618b752bc63114af2c869162d578e22884592b6e2cc28eac1e323aa1c4caf0c5af0e71293e3478a4f2bb3028404e95a38e262a42527d4a72b9a1a3c2a895a3044a1cf427e8a4f2bc21b0c36386c91246262c29d95d8abc3337c5a74a4f9476573464391ad149e5782ad1c68f0aa2568c868c88b21a157862288459166e56de7278c3885b74d9c9b695b72b9204643bb82db073a21fcaefd5c526ad57763028712abb72d3c58986c32b9f21a45a542db8aa221fc5549357170a2ed4ad18a3b044a0b6c13e82572b8b21a459455a3a94e573464386c30d8e1b24ada95a3124556de08c87772b921adc81c95cf0d1a571443f94a72bae2d6c40f83af2b6d575e475928f2b421fa44208813102a314c54f8b2903e2195aa53c25510121d5a40fc451294e44a41fd8ea107fa0b04122881f06d556deae68c870d6e56e4aeb865310d256dc59455d7972e1b44aeb55d9914e1d52aebcb85172e5754369916b184557565c285052861571630b95d1075e0ecc53e95c514d1574604f809b1fba0a0410b825714ea57449bf8a7caba3027c04e95d10961453e9478475229e0fecae9c2c100e9574604f809d08a211642598a79080a0fec1609450ab9f5734643877b1052572c43f8b0d170a42bc92b87e92b422d6aae6c037006a1d6aae5ca710752428aae4c11920722ee457295c30d1e4cd4ae38b3919be2d445238869163d571e3df8c39058210dc60a91a913823a84481945f0802071c00855c58cd64bd2ae1c87f178157060b58caaab47262cad955a1ab42508e3e19450a0730464ad188872072508cadec6952745)))) (q (q (ReplayFast.packedGroup 6 0x1bc4959833b102a0b1caed885920661e4a753cb870a064cea3dac68705b633243b78b73179a1c7636d95608d0f0b6c5f08f0f02321ddc2a882db15e22f8466486b717862f345ef8a19155a1a1c38e8bb71e3e187c8758b0f26be089c1d48d290d261e643d987b524e2091c39e962122462e6418191a71d4d448e37686f12c6543ae5e1842924793c7e66486b702320b6c5e18bcd17be2e1c6e188810e1a2f5478f8b0f075256ca78fc42909a23c7c0ba817d122a582cb068a1e9e3f10a4268834f09421adc95b83fd1656114423b839d04ae4acc1be86ed035a49045cc471d8d0e0b6c08c877717c2332436e86e111d6185c959833d1e3e2bc45e1871d26b93c7e19e87991e3e20549cd471d8dba1b849598477178610a4aba871d076a149c78c468782321ddc2a882db15e22f8466486b717862f345ef882916ba0ebc6e190370d0e2edc8758da315a22fcc8918b0ea1d71adc50c8aad170e56c483e870b1842266c30285cf2ba11a1e5ae8be10d161b7437092b310522e1c99e868d21d644a434350eb97be299450c8aad21322c3a343c68d058e100497e868702ea587a664d0eb19be3322875c2db17c243ac78754558f825152875c2db17c233248758b8724a24cf421587c32c5d43ae16d90eb161e2f8408c8bc317be56cc1d4963115e156ce5e18b0f188e2dcc3b78af11a52089c44b8356a1d70b6c5f08cc902322f0c21490eb247b2f3434b92511b8622045ea9621122a0b04b1b8400a1d70b6c5c38cc908522f8408c8bc317be43ac6d9888117aa56cc595923d07160e74578876f16e634ae6958c62a47b0b6c08c8bc3247a58c63b7962ca47b332408c82db0eee154491e55b3885211d48a792b71d42171c0be95fd143d48f65e68bc315e240dc4408bd52b6210a41a784a114ca2864556923d113218843cc84fd0c4602f4a44836d076a2cac6398f18a913091410895f8a47b0fa450c8aad22ce108a875cbe12c624cf2664c2db02322f0c66490eb247a4b8e5ef86950d323194a44523d999248f4875ccc90d1e43ac905c2db168a2edc5ae811917862f345ef869518722e1c168948925c635ccb168a6514322ab441485510ede2bc41d792ed241658e40f0840b0e2656cc25656399a5e308448f899b03b65772a44cb87168a2d74587840729114b8e5ef8b8705a22d1444a8b5d17862f34971962d988e2dca971cbb7170e2f0c5328a19155a20a42a8876f15e20ebc5238b2b25c614148ea93630c4e2b4410b80bd09214b8e971907d03c2102c38984ad0b9a1154ad9c4571d514b8e48d89ad0f72188439d84fd042e01a405592e2a1d7332416d90eb03250d765ea8bc31ae62c3c4108a6514322ab4414835c83270b6c5ea8b5d02322f0c5e68bdf14ca286455688290d2a1a6461c869b0d1e2e1c1688bb71ae6064c587952306bb30dc6238b730ede2bc49b0822725da13f4905835d1a5e308404b8987182e266caf886c52b65064e16d8b87112a064c20082e5184e50aa0c9c2db179a04645e183e9170e0b445ef8d73069e58b40ae817d032658443bb4193869e0b441f48a6514322ab441485510ede2bc41d792ed241658e40f08193095a02f42288ebaac7334bc61095bf123e266c0dc95f0a4171ffc3aa85d5241558b650c8aad22ce109a875c7bf187258b441f88a299930b6c08c8bc3179a2f848758f0f080a2f7c664925105e20bb42188b0f2a462f844408bd524a21f0cafe80730d1623c41ac8357017a089c578876f2c6e1a242ce861910b21fa440a875725663d641259555011558de342817d270a287a664cbdf170e2f84202888117aa069c48a95fd291244a42dc91311992287aa44cb0f2a46311c1ab8b73044e1dbc57850eb82320b6c5f08b5d17862f7c8758885168a2f845328a19155a20a4a4487990f86245492881a5170e426439d8c5b161d5226b1895fd29125834b198a1f0b3a3322a44c17b29124944b1ac2c1080152260bd83fd0802072c1648a1f01761a240d29488ac6758349598a1f058e46a2b18c69128a22454b17d62d0582204c40a92b302f61002b16c2c12bfa3f2c8d48a1eac570c541fe562985720fea38ec4db0e3a07e40268dc30af9433e00990ceac3f245440a8f48a6d349c423b84da89770f2411d82a085b712ec08c82db0ede4da434a933f2c3e221c6238b7eac3f221c5b555c789fa18829b4c4bb05b604649b495c7299a1efc61c86812925571e3b787bf18721a5434094932c3d4da625d82db0232571c3b78695111637ec3b7869526d1589e69089c8ab8f571ca665625880e0e94255562396c21b0c5b2561f911637eab0bc0a1013a1c4a9b4c7bf2bfa30e421b8341058258249b491a9145d12ee25d93a2a7b311441c444bb823212ecae14d3faa0e2e5a25dd37b2c2e34fc16d876f10fe2f2c6e19621269212ecafa8a171c92552c41d817b2c1912eeb0f887f1a7e0b6cb0b8bcb1b86588422888af0fd22ed43b7811924a21c2c3e1834105823f2c2f88a1710b24f6425d91a8ac431a5cb05561f8d16585ab0ec0a101362a242988560ac3711d4b0cd2712b91585e08c82db0ede21fcb0ad417178131663e18c589a7f34fc9d15613886252f2b08c23b265d34fe69f937aac1b240cb068010ac1f0694a30829506cd4aa600c92a8ac1b20549cf560b8b3e13c46e88e3aac1308bc15f82f6ac0f01142b1560587aa) (ReplayFast.packedGroup 6 0x39d29cdcc97111628c459d8b37165a2cc4588875708be36f491a825f27354f663e689cd066648fc3ca85e710494f160c982db0d1e23d461c869b05e239d29cdccbd2b694ade16d92b702324de60c9877526c30f2421f94bd18714d7e34782daa6bb19ac1e780df03ea3ab295bc2db0d1e1a5416d819311ea486c4438b7f0d3230e431180bd2499268630d857c8d0f08ec03a42db8232064c3ba94190d0e2f345e18bdb17c21ea416d89a1161e40cc5c3873b110a085c5a28dc32746435c95b8a1f26ba1a4c938535da3520b0492852e3a15e287c0be95f5193211e423b92b2a5bb18ec29b8bff06f54ade2cf84f10a4e1d543f4923d94a6494286bc2c9042a092c133875716564f443f4837708a23452819c7a91946188c1aa889893432f6c5e18be10792328c10b903285b71a1c0c98bdb02322f0c5f087a916ba417434382db176e064c5ed811917862f845e694190ee615443ba827321ae2b440f183b11946085c6e18885168a26845cc923d170e31dc95b80bd28654ade5328aad04e604c400e80f500922cac4859521123e101419384b2a47b078c3d483b123c6328c10b8a6514322ab48f395b10c4631dc7858da3017a1014362836d20820edc59549a183c61ea41d891e314322ab42a8867d0c6626845c3864d0c6202f40988f0b23aa012420e8fa493430ec43d491e72b62368c69789172376268448786d92247012409750d78d0e04645e18be103262f6c3b98775079e328c10b8dc317e62e1c785840520db309c1b642db83261a1c5ed811917862f843d487750ee60b6c58790d722460f540fc866b0096056c613906ca2472b4468e906d8d162e1a819cccd1e1d0b6e08c81930d0e2f843ba88850d160b6c5a2468782321a1cae14fff81063d0c8364687a2461a1c0c981190eea3ffc722887f17964d5c5cb87f3196618e491e88ae9fff064c8918687023250643b98775256e3ffc7229033110e21fc5e58acf161a2f4c3f98cb30756370c457824b26f642bc22895f5142e3a8416484051d320852819d36710fe2b3c58683ab196e149c8198d1d1cc94ade08c81930eea1dcca0c868722463ffc72292b710fe2f2c3f9804b0cb2370c65b88af0a4e4cac9bd84510afa42bcafa85f118d248cc419879922614ade434887f142a29845548bcb176a2c3459487f30d8e0e4c3ab825f04ba495465b95b50a4e40cc5c24fff9ffe39149b387f310fe370c457932b26f6114485784292bea3a8450b4fffa5ba4adc9b383c9069e18cc2a882730fe621fc50a8a6115522ed456786c70d923ed465b8cb310d22ca44458fff16862e14b0992509fff36f412f8fff1246016c4c594e109fa14ea96ec04b257e4d9c32c86b7256e370c65b8caf1b494afe96892dd26dd4ade43f8bd8a47b114412580ed06ea009c59451238d16448a905c265257d448e0c98e6510fe1a1c08c87730eea448c586920b1a3a2b3a905c3d503f219ac0258dd6a2470f244458b4306ba3332875ca3f05413fc61c983789e3f0b2410a468783260464a0c87730eea1a1c78f95c326ce21fc5ec8a1514c22aa45ad8bb50fe63fc458683a51f6a32dc293925520665654457846308c221a473c9193123e41f469750338d6e4d5caef88ab0c9a37366e686489fe321fc5ec8bb516b6370c65b937917e6149c567932b1fe21adc6d14ff1a4a201ccb098431058257a41db84012352071c08b959526ae19343244f1f8232570c08c81930eea1dcca0c86871e3e4d9c732887f17b232dc5da87f31f6a2d6c58683a50eae2aa45308a151f8649546978ff126ae39e445791930992118448f4ff18aa218cc7f888692b293fc63f98fb50d8e3fc278fd3672b86399443f8bd916b62ed43f98cb71966092c78f806526ae03b4aca88af076e4f6278fcbd90fe63ed45548a61142a15443198f1f115e32f47f8c6c90c46188427e853b131226444c38909064e096c41a8d610f5a03146974f1f88be5712343c68b26ce0464ae18687032604643b98e6528a20b4478f8e790c42009428284fd0c4657348c98e4510fe1fcc64b8cb316b62c342648c37019e34bc60b825b123d3c7ea0c8e4510fe32dc5ad8b0d0a4e0e94434959f2b2a2ca407688ab06f11a1e343937a9d4f06740cf83669993222c55b47b5956e221456746878232064c3ba86871cc91c760ba932e8d0f1a34a288623225208eca9842db85b64e8a1aec23b28a10b6e348868d28a244a411d82c123524cba0c9c68719be1a1c34a82db16ba0d743b78b7304e6332435b811917862f345328a19155a2e1c281871d176e318c689907d1f360b7c6978917121e064c58782210c4a031c0668ff08327046416d8bc3179a0d743b78b73170e3324343871d176e344c41488950d6e3e6c63182df14322ab45ae907d123626b43dc877b03264efa1aec68719be1a1c34a86870d1e0d74343811905b62f0c971920a86bb0b6c5ae811917be1a1c3478bb715e20ebc5c38bc3179a225450c8aad1052064c5879361044e34a42d9835d0ef656dc9e284512b710d765ef8af1075e0d720c9c687199210d461c868103261f5ca4946879992046416d8bc317c21a1c3b78dc30f6a3c3c5e18bcd16e6311c5c386b72abe2f8437686f1256611dc99e9621102a57d47248a1e8f6b0b6c5f08f0f05b604645e18cc90d6e1a1c3b78b730f6a2f845e68ea711e2557c4408bd50dda)) (q (ReplayFast.packedGroup 6 0x443c1b580df07c9571624286f51185570e4338b1682bf009cad9815eab7311ec4618683180956ce463921a87f3123c9d68013001e28ba0afc15f004e0fe4ad98776ab6b58045b855b385b655860d3960eaabf042c01d55318cea15f21fcc76f02be0fe401353efa7fe221456b8a23988a2c421fccdb310220b6c0d281a70f221ac41b542db9b664c020afc02728462044347879128a2057c16081bb814a2e120c9d0b507f212520afd45105ce0b9408ccc2706d5009e0c9802702322f3416d877504e6057c25081bb1f7e2f6c5ea87eb17861e6c5328a191be60eec9d48835183213f416b832f040e259c4b48c17129e30dc11541bb85b6288c0dd536380960f5432c938687771fdc3ab82fd106906ee16d8695004e06ec1dd946ca1d343a4568535f882234ba1ddc1bb02be4d7c08c802717be0b6c0c9877307761dd2847c279182d0eee5ed8bcd0d3230e464582d1067e58249bc8b451dae2edc5c38b0f186e04842508bc314ca286455683bb27a2188431184fd019e21a45cc8c7714ee3d5c4e28c211a5e1b141f68c1717f6420e12d875694ef29dc31c43ed8fee20ac8418bfa87772c3c5c38c371786299450c8aad1f8a27143d591491a5e02f41dd8b0f07aa012c5c38bc314ca28649b1835709fa0fb460b820d049609741508b2b147e305450f8109211e3afa9bcc2c10f96084e60a8a1e8377057c08c937905b5057e013935f176e04645e18bcd03262f6c5ef82db0ee615443ba827316ba23d41098bd50f361fac0af8b0f1ace1cec3ab883309e6085c1108229049617c42fc88351baa0c84193852703763efa9e2c957123e355413041bb94ca286455690011a3a2b4402582a10afa0f0c32c8b2b1aaa2e620afcbdb17aa1fac5e1879b14ca2864556834f0d2a2e1c6f993a91ae620d44198dd5183213f4193832b0bf2081c115894d12a6255c4c38c17123e246c130853b02be075422e86c501fe06ea109cb5d2436548c5118212a56f031c1b142139f7e2f0c90d8b0f14ca2ab41098c37168a3f1469d916f86c61882857c1ad03cd009e08c8027267e009c08c81930eea0b6c34790af22de2b145818695230f34745bd516fa4364d8447a50af8232064c3ba877305b6009c5de868f175645bc250812114021a5434c8c3916f6322c16887cd067e58241239531171a42bc4e087cb299945be47a888b167233265118212938b1cec1b18738804f0b6c95b8027138a1a5461c87cd199127164e28027256e0b6c34a8cc9a392332468e8eb49993221c56449c5804e4adc16d811903261dd434a869918723324645955f138a222c82fcaf5208f347455b49c5858230544e24cc98d1e1a5447a82131992386c68e8b791692411c5984ec798d2186c2f0878e938b0cfcb0482910f9645bc4e24e7d95ea0eac55b47cb858246a2109c69924de228a014c313042609c2013c11903261dd43b982db20be009c9a6868f175a2f1c25081210052196473e8b8e80531a3c5d683d500961f2c9aa8b8f1b8618e4076863702b2149c0e980289cfb281434a8c3916fa0b44a9847cb8f96288e34d8c068f97012c12390af07aa1a5434c8c3916fa322c19f96091386042c6138156804f288c3e587f30232064c3ba877305b6417c34783d500963b1c6438c97196632dc1258e7d0f362ebc5c886c31cde464c29b88af01da3144228802716453b1e347804b0cb23aa43f984a104e61a6461c82d1192e573465991870be2186c41b870b0b920bf47634ea9910e2eba511c7cb0232064c3ba877305b6417c347804b256e4f1433286591d5232cc1258c87144539f63f98e7d0e75288e1ea84a1024230e416887cd067e58241508a3f182a4fbc511955f852254b2511d53114454fbe51991a927dd54c63618e6f0c461c340c68a769447288c8d49532a78b1f2c08c81930eea1dcc16d905f0d1e0f5402592b70d3230e43e6833f1966461c1258c690c360a842f08a3f0f254e6e0be808e8f9704640c987750ee60b6c82f92b70f964e9a754c69919151f2e5068aa10d1e3aa43e5865926a22e4c31c87550a6e14e444580ed167e1d5c1258c51258a2c923e5cea90d1e2ec41ea804b27361f2c60381f302b605640cb80ed1b861d547378527172615f464c861aa737091c34c8c39067e1d5c3aa824b0a4e0a842be8a3f18d2186c2f087929d531a3c5d88a0d1542154475486650cb22e049a895d69d53202440387e90d1e2ec41ea804b14b22a842a8869518722e043e68fcb048e3aa40768e6f172642bc085801a9d53055c0ac80bd03a6189c38687130a0a1b24754505fa0be4d340c993c52a6204643ba8773256e417c16d804b07ea4e9c4458699273649bc3cd8b3ca78b417c9a6811903261dcc33595310eea417c9d3804b05b64f143cd9187111618449378b3caa63417c9a6811903261dd43b992b720be4e9c16d935f11ea228c3cc83f500964e6e34a8c3905a24724aaf939b0eae1cec32c8035004654c2aafca3514fa27a45a48b551be630443105531910e532e5d78b910d860f9c264907d115e11847a154338d8648d29e2c11903261dcc335877500964e6e3f988330be2461e3f98dc3230d417e95b82db0232064c3b987750d2a30e434782d1278a50cc21b82ed298e417c1c583c318fe532c9cd505f8096417c15054e196a60e94582505fa98e417c9c9543383260b6c34788f50d36) (q (ReplayFast.packedGroup 6 0x2aa45e58b5b172e2ca4577839904ae1d6c29b8c72ab672eec5e28a9d14aa28245aa8b7f15d22c8ca04910f8732443aa09c76f10ce211412388d3118e2fcc1f28f3b10ca504cad4ca6306d208d4928549f804e057c463911f0ede51daa42c8810ae151de4339477290745344408bcb161a2ca45778c530efa34a2a3bcbd3160e519e5aa84192aad447e01388c702be447c6fd9417229950fea1f9417288b2f4c5838a9d14aa28245aa909916fd50fe5008a95149a2f045bd8b5121322c0aa0bc881282d447e3bb802711a6231c423815f24a21a4c16890b3223e08ec8949613285654841c583cf282702f498593ef91024f865ad8bb516522e5c9028acea617064c5c8511f91a6231c4339115223e4534915c881142a2aa45e58b7116522e5c900c5310eb633743ff877d1bfe1ce427b8c50a23f2f145c88b6b1646447c298875b06ea37fa8a6c8811781447e5e28b9118ee414a859c865004d414e5dd8bc517a62c1c54e8a5514122d545d78b6b16464aec862900504be357a6dbc2271a75211e6db876f004e211c64d815f18721f5c89c88671b0a1014aab888f167615dc56b8b110efa314a80bd01726ed407e5dc8d211719405e44794ae9e131fa440c80a71d5f004400780132b5136de64d869502be36da6c3d49d0026361a6dbcdb7111e37ee5dd8b7f188e2daa6dbcdfb1671326e0af938e908f057c9f080268f832d545d78da315910b6e5728b51148e2c7a0c9cb55175e2b249028b2282bf009c4088193108a211c3df89150f82057c16d89c788f6586216dc0272b8a271c37982da94270f5426e42db8342069c16d84da938f5714461848303361a242ce8a9f033b00448a6415f83261f0ca2880270326067448a817510221efc0af88291426326c37a86f319b61a041fe8c5d091a504c4e34c9b8d12336c80f4a13abb6064a426c48d1c9202322bbd43f167106760138193122a1efc3cc815f0d2e219c0ce85510ede447a0ced5ff2b6a5114a2588991426311c1aa8afa832715dc82985770326009c46a8eaf10225714b068cfd0d161a5c9288f0919361dbc306819d0d025324a0e419dab8a219c4618451090650ec0ce45778aee21324f9c8110e292136013884d1d5e20440c9815f0d2a219c3c8868b24a20b8c42c8c9b0ede519a426c57713e6057c0138777118e21340c9824710221a5c92886931f9636dc859901717962d6c5a18b0d080e0e9469d960b06b2085c98590b52401405e013815f048e064c463857713e61ddc349881124a23f2c6db90b30d2e21349ff8885202e2bd4596960b042e10641d2930b216a0d64900c0bd10ce02ec13881072a3142ce4818feca02f22149f74db78326494401382bb2905284ea25873b110a225c57a89e3162127ce0af876f0aee009c463886728cd1ac68e892508aef064c2bb92508327009c40886b10ede27cc0c988d5068a21647578c9b0d1e284a64dcc9b0de6186264dc811118648ac48190169427204446a95c50dbe326c46182db890650720c9c0271456009c859886513e61ac43b7815f032634fcada82db0d6e51da16dc81110ca1dbc33888c310ce4e7416d81a51425064e358876f004e204485989f30dbe1a34461886724561e449ce859f032636dc9008fcb261602ec05e9615288b188c05250b393e61ac43b78027118e234cada90b3288a1adc3778d3f28ef4d1c69093fea88b2044432878f1a7e167c2cb86850d6a06940d0944501da02ec0e8960d261551169548dff17954aa66ff93fea16722d40135021910a2c424f9c6b10ede009c40889f311aa0d1423d885911861bcc36f90170f1d27ce01389f31457408461c49f382be009c408882913e642cc72488c30de61bd4a2f8a2aa1671234247960d290a240ca22930093e7234c45a88111c9220a466d83fb058e27cc37986f51457004c4e3c00f138d27ce4088e49105257f4a7189c7942e26944e38a2f145600bc4bd90988d63009c3bb86b120a6337c85988d526024aa440895c52c1a21943c89221059653bc461949f067a023435b86df0be227cc05d80ed29e21c2ca7450b390222354ae290b30c1a530ca0e5053804e204423d85770f1e4c042cb842d2b911ac63588c3920a5519ea47888527a64fbe57a8d951659414e0af90530eee1544013911f9ea6219ca4795cb28ce512c39b8897110a0d5c57a50538d6230e40af86b1004e514466d881112061e3c53d85b92b911ac601386b1204301bc408923f05ce3612358c0270eee1ac46d94fed8026447a358c81111a6185c77d88588aef5214013419d801e51da0afc15f2bb6057c0ce857700de49422bbc0270aee01cc980457780ea316440895b30aee195e17385ba8aef08ec7e5878f06d6167c06e930a833b091c0af802710221ddc349868b17e64944037819d11aa57149478343216621940fe860d0aee137c26d86570c620e2c2288483217603747f69020833b009c0af881120a6219c3c882e51b81057e013815f108a211c48a87c10d6210f49f783c9192206741b3544f801e004caeb53efabbe56cc21e81a109be136c32b838b08a24fbca2755df88f657a2358c15f0d62558448a55d7a54e589c05346b1804e057c48a87990eee154435895b3034a069c43383670716572ea4793ff2896321c39c88852b9a29e45988ad71622443e27e95ca8d631f043e18915086605d497e8cb10d62) (ReplayFast.packedGroup 6 0x219c4f992510d26294c2cf82d1035212841398dad19361e6417991f1110a434ca6289e5146229e45998af508420eec7a18c771cba20e264dcdad080a0cfc16881a901221284b04879101161b2c055940329d253144428b3913ca28c453c8b33162236ac57a84210e7608841dd8a6f1e8631dc31d871301ee279a4f9d25114a6167c2a789f3110a370c59c49f38d26186c928833f1b5a10144f982e9283a55bc18f828d93d60a346f549f394a6167c9cf94c3262126fe47b8483090a13142608013001e019c00889c10072006c9db8ca286bf0d7c9c74845809636923a1cbd9178237cc5e9435f8016009c40d859d06be171c77a4493a7fe2f2a1afc59d004e206c3c74193970a3474586400b804e002c1af8f09282e2f7424981931b31124e013800b1e12505c1af876310ce1d0c4228493282e20443de89be908b002c1af80271e12505c64d8bdc8e87009ca0b8845107e1d0ca4e89bf985257f43c8945b059250fa3a1c845004e505c481949c8e5f53ac5e446719032120c461435f80161d8c3b08051004e3c24a0b87430d6e1bcc37a86ef0dbe26fc33889f306be1f443ef817510ce393424683fd225249c40cf81a30e5e0f7c0ad4e4d8022513a4f9c7610f7a3934afb944e937f009ca0b89f325520d7a3a1c00b1e12009c43387610ec626fc3a1949d09270d7c3e8883b1a32124c4614743804e002c3b187611e12219c8cf89bf1052205ca4e88c308a211ec1af87430fbe5184a429444a93b21141af49bf90221ef461495fd0f22240c1648865287e4a9c00780a72176272489089bea87f123ca71808aa33f009c8cf9417918e23028cfc0272552467c1af52a98fa649428cfc8110f7a1ac2784c00b0ec2009c8cf86f30dea1bbc36f92a90f9e231c6c28c390d320bb430c8f0910b14aa6013919f00161d84a58519f80161d04013919f0f9e361461c82f10e9d467e013919f2552230c408938ea1270bc48495373837a0654a4e52a9a5524e3a98dc24124a14c06a818ad2a553002c3a08027108a1d3c41f88d510ca219c3b087630f221e3cab886cb05ca08442cf9301011a53bc06d80bb291e03b4ada92a91a7d467e0058741004e467c9c752bd836e1b5a91ec5b90d11469e93d8adf073a2c628cfc8110f7a1dde9ce87910d961d3a005c0270eee48ac005514d891a30e434190dea21f30e43eb90d48327393498d400b8016009c3bb81931b324c5c726d45f122a05d46194dfb891a562a0c9c00b004e1ddc5ee8dfb29c6064c422883f257a4c6a6fdc00b004e1ddc5ee848d091e516c64dd31b059f167416781609457167491e484790824e223bbc00b0eee009c9c588418f7e28aa3bbc00b280d064e46188112635058648a890282bf25440b0400b82be002c0c98bbb19be45320c9c193004e002c432815f0eee1b7c66f8c9b08f62104a0b876f1c99210646a88c30fd22f145c8884119ba2ba43b78b6a8eef002c66f800b004e211c23d819310ca057c6fd94772b661ddc2a88e4d0d6e53b44408a1514c22f2c577863710ce14dc5949037873a31ca726c8d511022f2c88f8aee9bf723544148bc5153a28245bf8b9117a62ebca048dfb2b62188c281876f18ee2ba481b88410d6e1c348cf870a9083219c461910f1645064e0058027108211ec726819311aa1a544408bcb15de562c88fc86711862ca4887c7e918a539360c980270016235434a88650ede56a4420847b110228545e58b71172e337429887e90ffe1d6c46188670d6e2ca4726907f18a1382e7058b709083057ca2141938d16057c013800b11aa1a545e9886517222eec30f8829114a064c3bb8551288611ec88784292a8e301473384db108256e2887cbc515d240dc5048a9d160e4dcc1d482271a52469c13b87b3184201844d989850a0e138c63b880d0ea9064e013800b11aa1a540af886517222f143b78b6b19ba1fa49c7847b11861adc9bb400ba23e002c9f0943f229a50fc0138867223e002c9f081932b961ddc2a88881142a29845548bcb16b62e145778b29221e50c2ae5d43f223e002c9f081932b671dbca0b55a995325874540548381fe308aa3bc881172d50fea1f876f0aa2064c013815f10ce56caa1fc193223e002c0af8dfb287e4f848a6543f82be447c0c98dfb0016505c9f0d1391871064e3458192a1b731443e0c867163d064e0c980270d2a211c005886521b61dbc433914d1b862fcc1f28f3b2b5222043e050db8eee49443498881047610c4b09942b2a420e2c1e787c1817a4f820c9c0270d2a002c432884702be20a45dd8a9d14aa28245aa8baf17222f4c6e181930aa21dbc5f98ae90f824a2456486c50d82078c81b91d50e2618144cc899b123e308419190da83272e443bb92510d2608ec2189613285654841c583cf017a064a829c01100262702005c00b004e211c0af882920a61dbca1f944510ce520aa1fd22b004d414e013884720a648ae61c87d7086e3612829c00b02be20a4a1f400b80161dbc013869502be51da005c68b004e219434a815f00161adcae5400b804e447c34a886502be002c4408bc110ce48aa005cbbb178a2f4c5838b55175e2dac5c88cdd074a1fa400588c310ce11449bb86c120a5575e80f8b66ab974ddca4fc8812691504e628875aa23f009c463815f10ce447c2a8876f293e504c43295b3229a009c3b7855110ce231c4408a1514c2))))) (q (q (q (ReplayFast.packedGroup 6 0x79a0b1c02707de058c005911f23fe1d04907881d1ff62a7c920874f253e219c45888bd28a2424ca474ffb804e483c3f4911f1ff5483e1f781630e82483c920c6911e61483e3a7879105ca51428ffc81b04f25142776c81b1dd9447e1f781630e823824a2843ef87de4e3a4dfc67524ed0fbe0b189bf0ed20fbc01391ff17962bbc45888bd223d47fe0b189bf0ed20fbc01387e91ff7219ca9b4e5d95ae449458849bf82c60fbc3f490b32a161d04013881b103a002c3bc87e9110a26fc0d4921e9cb74944704c23d1f7526fe44290d313ca28c459d8b3f14f22cbc300883710661d543ab82fd251a483a1f7d38f02c61d0414689bf004e219c5948e0915de0e745e58b43176a2aa450a8b852166523c6228b970942095c1ce837b01fa11942338d7b07de29bc31a93eb248138264df80270016219c59481630e821da4859828d16e22f2c5cb8531176a2aa450a8b850c7603fc07e9505268e13d43608bff0eb5288ea9a8b3b167e1fac59e49bf804e058c0058867137e1da48598e09094254dc44290d3144628c459d8b3f14f22ccc8058eb09c13002c4df81630ed2009c43388f711861144511c88516762b5c6718a22937f4e3c0b18741004e002c72d90b30a9a295c4df8e5d1c1212142418ffa9c13009c0b18741001642cc4df8e5d1c1236cc61f80750342066c0e880ed110a2cec5978dff166538263a0800b004e396c859854d14ae3fec3bc83390e8230fc35a81a10336069cab784d50d121e2c7044ffb80224c42789c3c91e253976ad4886711ee56d469f88c308a21ddc3cc8899080a2fa405294e9190618849ff8d21212e13d444286c11c062c4272dc0950b3a09e43cb878f05961f1c00c861d1dba21942a549bf82c61d04146938e882329e4211428d8d2e49447988fbb05ca1e42145ceb119b909e62ce8a5282c7002c01388a50cfa0a2c0b187070d16104450a8a6115522f2c13c87e910ca2e5c63b87570eaa26fc29b88671652097c628938f0c72207454f81a90dad09e65e08b8516862aa45308a150cfa21944618b9708a2219c5948c77271e223caea828d13e62d6c1cc922706ee0de427e827904be03fc7fd4411804e002c3b9828b02c61dd420889bf10ca1a2c2a888671cb639749c7881d284207c4a28833f09b610146d64e5d863a504272dc707276e4ffa208c02700161dcc14581630d161c1c2a888c310ce10449ff8865276e571424194208823002c0b1938f051b1a34a18416380161dd4013828d17b228545308aa917962f045a18bb502c62e1420887e91f6a1d5c3aa8867165236f412f8865172e14e429b8c510c721b146e1d1ff17f510465a1886510ce2ca472e938e82c70a345a1800b17b21dd41398773004e10443f488671652187c5e58bc1176a2aa45308a150aa2370c7da87570eaa21945cb85390a6e489c628825f02c6119c7018ff1073e2c345f98ace82c72f045548a6102c6247c3d6897d0a0e1ce2208c28d17822d0c145800b0ee6009c43288c3172e11444338b291b861a4c20889f316b60e646248acf0cca2fcc3188b0d017a348a208d431271d0a36005802710ce219472d828d0fd21044a27428d8016396c9c7828d0ee9396e9c780270016219c432944528922074a1081a90fd21dd4a4284a104e636b49ff8885167228c459f8a79166e36ac1dd8ca3106a20cc16e832f0bf2396aa42c7e90016513ea258dad27fe221444b95cd190e1ce43aa8b3f14f22cb45998b110a72138c41a84a324495126013800b10ce2194a22828b0ee6230ca24848328215126228944b1b5a221444b8dc3165a2ccc58890f50732312457a8bf3156d5116349938f103650c62ce8ef4a8231214a1054038a6e31424dfc81b271d0a2ea018bcb1782009c4df88d716b60a2c5c28b431552298450a8865172e31dc4338b292b8e489aa01d3ff004e26fc46b87070516002c3b9855110ce21949db444b8b760b9c22553b7910a573459c89e5167e29e45988b2d1b562ccc58883bb2b621ce463b84fd244a1174484899f0c0620e42518daca6cb07040e58158937f4e3c01388b1137d47fe8ff87ad0e760b5c41a519f819a4522888c00f002244444e04fff85ba108a4dfc00b05161dd401389bf17962f045a1886510ce39745944f09879251226d2c4fd1b4939765c28b9718ee2aa45308a151b6630fca18807509fa55845868da598220e4c1ab83eb1c0526fe00588f70516104625088851672279459f8a791662328c81995b10c4636b41afc2dd0322108a146cdad080a30fc35a960f298a221459c8b3120662bd2145d38f0d160d7c00587730eea009c47b89bf178221946e18bd90d26186c458828a82c72e5c5da8bc10eaa14dc29c8fb50eae2aa45308a151b7a097c6288bff1ffe247c0b1894d12fa02cc28380c304564d92145d251067e0b4434989f3172e2ed45a18bcb14c228544338a531652167c2a7828d035239743cc82f505d20bcc1dd91f1161a0e4c14584d503a607b43898acf08223d0a145caa9142a0f541458acf282236940558a169cbb06a4048925114a61a142cf8693155228547e58791142e1b2c0559403161a0e4c6d28acf1bd7041c0434da581ee0dec861825d14de18ea146d251067e27cc54f94c305760c7c17a828d2add27ce2418485153d26fe013800b0eea1dcc1af88f7137e27cc9ff4c9b867e13524f9c8651162) (ReplayFast.packedGroup 6 0x58543b894c1276a4dd6b0e9374ac2b58549da563b91162f329bad63b26e95876b0e921b11b658f69e7963bac762e645b98b87176e34962988d24ac771fcc44596379666337459756318fe62d1c66e8b4aac5f582c46e83cd0fc1589e1798364ac2b58549df5621972239bc5d7561f81a64decb0ed60b2bbd5856069937b2c164854aef88632c1f58345a28ad72a762c42b06c88b28e1582e46c93e0abff401c57a55f790be5052afac00f1381577ea638bdaabab2dc45cb95b919b9572e18c8270ab732f643f98be0ab672ef43f98bc2aae328fc15d89cd2389064e0c98aceaadf171c3f35561844e033463355379782529439d49a1807e023c4d0553587ea1fac5ea553190c6034a9e3c011278d540e08e80baa9df222c5ed54eb8a062dcaa60c86101a552c642f8f0ea9572dc42819504a0a7003c8294d6d842e35b2a4ec87f17994ed69c98bcca6f7034c42f937b2769299e07183d30cce299a52fcadf1696297c57e548583f219b40ac8e1103961362a41c20f00794dee069885f26f551260f181309edb3db45e15445978a22045e5538ba5be5712159c38f1615034e06982b3271542ce07b839b06f53f7e11e82f685f72f243f58cdd17290ace17d874101a62d045e48027288a4e545ac82b31fbe2bb217dc0d327160bec0138da528890bee069938b288a0bec0138209288a034c01390b3172a2d045ac8b0b080e2efc5528a5d0d2a2e0c4338b2717de114c510944885f7034c5a082fb2711513e3119311819e4ada4aac95504550bee01394451b4a0bea510c0fd06f10beea228c390f9a3f2c0698b59004e1a545c18bbf1682002c5528a5d262241642cf8a2110ce02ac59382fb1616101ca24c623019e18841b188f885f7009c34a868f0ee60bec3ba544581a6501a4b8cc39113625c29edc88f16a94ede5838d3b16a94d1e4478ae8a6032cdc5988af5165a2abc55b520f8bce168a88acbc716ae2c945238aea945b2f145aa8b23148e2ba2511cb9118922b222cccbaf03c62b220b1c23f13a5034e0b1868f0b321d0461c87db01a625c6120874e81a7009c005816301a61a3c2cc874112e2219c61c87db272a288c3a78217145a2d5c5a98ad916264e045aa497198721f6c3a0823d0e9d1666005877501a6058c013911511961a5461c949b08824d842cc8dd312e106560ca81fea22b483c00580d302c6009c34a8c3905a24452946c445223d49de59c8df3167d48a65aa83991645481659b8b2d16222ccc9028ab6a22b219488a949aa3bb188c5985115a22a223c0128bbb178a2a7452a8b7f16aa2e4459184fd245144560128b3914622cec59f8a79166e2cc459e8b1116661e6c27e87eb1b7a0eec60c8c7720023144362863892e3460444789709c072df451e8a8516ea380c58b4971804a2eec54e8a5512e22dfa849c09327b5304661b8fc3138916660128b3914622cfc53c8b31167a2bd46088df282ff024c00b859902fe1a2272ecb031a2e477458440d382c6002c0698775004e1f143a0874f2aa6292c3c88c3905e23102516cd3b26022c1245fcb3b167e2b5c596832d1cb9034e0b180d30e820ace7048c3881a7058c3478163004e369401382b302c6034c104c8b12435057e2fc85d50e15034e0b18c390f9a1a6c34a80270566207440d87e9001609cc3bd8895114a19f493b88651cea10141738c1510ce424c88a8c7f05a21dec33e88bf0352034c5818b0514e228a457d8afd15e61d5c63b8dbd02bd034e63f928d1a764d1c06994d929be114c3108c97163e28b460840d386b212b40698208917f3bf445f40d3831a034a9a3c9130442530293bc2b31162009a8accb17214f2bcc68e8ab48567058c01382b31b4b232c76b415f84be4002069cc7f24ee2764255915f01a62c0c5828b0914522bec57e822b064e3d5c63b815e81a7457c4ec8359015e05a44a08943125e2544483822d01a629445be92b7214d157e044845321750ace01381630d2a002c3b9920f05660bee432921b004e30e434c869b1136227c11d82471f960bec049861b22b2295c045836b06ca035c14f953085f708eca618279001e4cba159c02702c61a54005877b112a229433e909310ca4c4482c859d0b3e0aca104c4072c4a082417d83f08567445463f867d1872226c44f94c31f9622fc0d4808b0156157c57b8af308a60aca2afcc7f0abe0acc69d94d908a63f0c3108b1f145a29d41b1455f96a22d4c51a8a7d1626157c5a448bf801e029c81592a7217627044d2802f145e369445f531198721a6ca558e7485670b4463f89d924ee085c1598b03160a2c245148afb15fa2bcc3108f5718ee45ac39b9040856727641689625080e0c84256835905ee063415683f102d225044a1892f120e034c5dc8f5716f9034eae680d30c4213e42828905163e09741bb40d396f62de48ea80d2841331fc4ec927722be08245818b0514522bec57e8af31eae31dc8b5948306f108268af89d92c4a101c256835907e2063410482b312ca258c4af891b12a2259c11683310f561ce428284fb16fa28f45ba9229162d4a365a88b53146a29f45898b4915ee157e5a5855f1b4b31dc6d2527793b234ec5818b0514522bec57e8af30e7a31dc27e9224a41f219c013511f84765482849cb3913ca29e45988af5165a224c1d28f5724aa3f0c483416382c64e3a7fdc5eb0bce13c404743ef9292)) (q (ReplayFast.packedGroup 6 0xef497352498b8e4922790c3e91e4119c646a86708ba716ac2e94bef869e2fba974c3b519dd1b9637292e8a423025490848d18b56234289ac62f2269281e2768a06a1f30bd487c5697911e2f444458da517bd5a566108d2f17f65a4e8418c16ad230f54543568f9a3a1c2c38986c503c95a368448508a0031eb4000901d0d8a0fb48008455064e5a2e41b87090961356e16b82df1ab61c2441c56859fb2248c10f89009f8f115c7e34d9b9a76085c1d28fc9080e0d6406780c714822a244fa92b71cc22e346848d9a9cc349544e282210f563f5c69787f51cc2305a9c4c09d013e12ca684c7c50e95335666a8d090426034c5c18bb316162d649fb93892d16412cb42568b9616219c5f756898d8a5a1e0ed870ca1071fdc84156858ef6101c33e91530f8a3a643a5515397ae101c5c18b9517922a9452e8a11177e454c0638358a56f1fdc3938756a2a7101c1ac83570452088495b91530f5627128a9cd2f1326305c29b858ca11f1fd45fd458d89d218dc360858c9d6f2f5c5528a5d177e1e6c4e24d098426034c6848b4116622d0c5968af5083218842798dad11323adc6ca4d0984265014b1f966d271e3424a9591530ef6034c33e8407074a22145e58a1514c22aa45cb8bd917c234ec1ac8fc51f92085c63b8cfb17821d2c3cc88671652427c229916104ba35168ca8fd699f7031c7ab925504424adc0308d2f132e423a66ac21301a620a466a8cfb10821efc6a28b3b16822cc459b8b33165a2bd45a286c3074a39bc31b907d0a725a0c5188a7913ca1dec44a95f71bba2ce2afbd5f724aa000407d8fd6ad07118440488ae9a8b084c66a8cfb10821efc41480d327ee515c6a2918191162d726a2d0070ef6225420383a51a7631f41ac8fc5042e031c3a5888b14ca2ab4afb8bc299f7335410980d32302279453c8b3b16822cc45188b33165a2cf457a83a5110e2d14463886716223f0c6aa968116721f3c67d8c390c420bc46a256819eae495463b8d2f123e59fe400967b84be1d5a8c0ccd51f9a4f6c8c09389080e0e9469d83591f86031c10b80d31b3631f444a8829212e223c54e95f717761f3c6018750a713084c9c44cd59052084cb3d8cd5271d59ee53c8b4116622d0c5188b2d15ea188cb38c7b71b2933561098d0919aa59b64428b5aaca71ef44814cd5a2a61dec41480d3080e50141d28885142a29845548d3b06b23f0c10b80c72bee33545e055f79eae49547d589c4842757dc3478861042555c63e287492ca61d2a109d5f72cda084c90a9671298e218c4458b3b166e2ccc5968b110fe650ca9ecc40711f1084eafb966d27b2486c42f957107a630e444f889b06ce0d9406b82e5046a084ab2ac7c52aa61d2aab8c85f15a257dcb368b99242a218ca60cb5d168a34c459553d990be57dcb3692152ce2034c9ef967b1f0e4f643e29654a7b3217cb3880d32bee59b490a93df2cf63e1ca608bcc9f0f4f643e28f870e954f661ed866f10c6012c74992150d321a6c61c889f11364f64b048ec72ae21614688879499872f345ea8bdb1de62dca035c52700d5227644e8cc318c9545ea8b8b20acfb2dd45a48abd1a622c5ab3dcb872cf22d12b3bcb872cee2f6ab3ccad1161e42ac5ae567797862e645e68bb72ceb34945b953a5a74a2e1ab39c79b1ab159c642f95f701a659ae46c966d2cd2218ca50c7bf11b2228c61c82e7182a1a3cb38886105da3ba42a78855102a0bc4a50966b1d2619bc137887d0b0204f40a28795042a1a1405d8038acd7582c34788612cd6401c44590e8ace31a6434d8c39195a228c176966f90ba3ba430c566d90be4efab35cb3716662d1455b9143162159a634c87cf18393a5e74b8b74accf446411f82ab054e0ce41385665963a291c5715663847e548288cc2392231131626282a88adf239c00683450ade2172b2fc66d2cbd598633683d310f9413e3de87490e964fd4827565f87b621f2b2ec68928a24fd43e98748acb72394334861710fa1ccc7a281f528a2317c3ef82eb10b959663cc8832a157101c855565791162e62b2ac7490e964fd411e8233245d594e9fa9651a9a21b2c3ca4c6796522bbca528c6699e32394334887d19e23d127bdc8e90cda3deab26c7292c9a1612698c3971a61593e29385f10af533c6472861719e2052c7c1964d8b0613aca4a4f4591ca185c39981a128a207ec04980911e8a592e42e885b0f86209a72ac34505520aac107924f0492137c1798e548e5b0d1415482ab041e09c418d831910b61cb426e5107842e441ab24cbb510fe2edab23c0b7032e03a2b22ca6f0c6d590e7548bb6ac835904b2186b4ac83171cb205643834e068426f56418b7e217233bc43d0ced5276a4e8bcaac7f434c5da537ba6ae4d22069d37b0d2a034ab1ecb3b2c6f223c5e2561d96a22c4c56c8257044e09fa88ad115167d5856581879b160d480e00b920f0d11034e069885f2405583e34c8c3918ca0bcc4515203a6f61a3c9bd80d324062184aefc75f0ece1d94b0795df2c3a4f7c3f9824d2c6d583e437953199f61a646325203a6f61a3c069886101a6480c3b8876d276a5306b1e95dea40754c4a60937b01a6480c3b596152c3a4efc90a960eac2b58545e35203a4064ed2b0fc8dd1dae4efab0ec24d1675585606992030ed6577a901d37b0d1e53049ef824d16662cbc9018b36a9834dec069868f2c3e) (q (ReplayFast.packedGroup 6 0x1b0436283a10fee59e29e5d5af18410e8619683a11a5220dc3cc8709096612c420284511d424de461c4fb3a12e41f4b3a87f70fea34a47d990fb105630849e58710aceb41f46948fb50f5a47a24ead6b92696425c42f89d52cea1b0c3f9907d1a4253b44f6904c93fb218c58a49d5ad724d2c84b8e4110be5324436872f07d219f42c48f872d821b0c3f9907d29da41344fe8aaf13a95b065688aaf01ee3d3a2c4d0972a6a325c2c486c3110e41f4504904c8b1354d464b8fb5212e28645ea879b0b114d2e42f94c91c824d2c57583a117624d4483e8aa1141a2f6c44a8887248e34a48d68fab0b620f9a9a5ce4110be4d445ed8887179e4d2c720885f26a22ec4a648f871b462b2a7c3c7711f0d491e4319246ad73390442f8b7516fa2de45c38b810fe61b0c5a496b5a46a218c58b5657864e20d2a64d4c9161a21fcb1dc85f161d5326720885f2c9253245cb8bcb16b628545308aa92b722f045ec8be126ae58de83e904cac5f218c6cc4589906a20cc19583270bf258bc362907d0c6e246c030853712ca265c2c4878504161d5ab17d04b1e8557d6247960c986757d4b069053109b21340be8c32ac1b05ecaa595faabeb12349d6848f002657d2afdc0910dea55a4a1f55df891a123c04455698b3e09b2426c81d058e21342cf8796a78b1d543ab94ef0a724f144be43f9891a0fe2a77ccdd0eaa3ed429b8506a09b18dc29c8ffd2d06132448f904d1a5d532643f8b5d17862f6ca60c4191e15443e6d9956e9c8321b43978e4111b2443a720c85f1d96217c7208b9717c22ed45e58b8516b64d5ca608863165153065548a611052117c690870b2d125a0c4578807123e26648b686049c83217c43f8829179a2d745e18f4f170e2edc20c8aad14ca28645cc862320965a2444c90fd1c821ecc69786c1123e097c22d90049c83348438585b11c824252a58d31106ad4fde2ce95fb02c1336e048817b0d1216e466d8db30d6a10040d28f5927ee168c00c82cca7ef167c164808aa7e319a43b2887c9b3321fc59442139b32084c36f96b89e2b2394334861710fa440c8ad4d998d1e5ad4109472f9e2a2d049fb872f1e2a36645a0472f9e2a2d0439793f6a7c308fc88c830c9f231f14aa99655108f1d043a7430d85560a9c18682708e5f3c544238b0b16823e445ee8b95111e2f44522886716b22d049f0872f15d94f865ac8b41164e4f841e78d3115994f8661c889f29794dd63408c39113653227fbc8c727c13e46a268f15908e3c547fb885f200e3e4442f93f1200f51bc90a962e9fef2bd442f90069e2b211c78a8b3b2c762cec58288851796231490d96369e2b211c78a8af510c62cb410986b716223fdc59f885f2ad22d127fbd60b29622d0a78ac86310be595c78a885f2c193c564238ff710be401cb60937507a2084c78a95df047e446413882a314060d929bac84704263fdc42f90072d8253bc9ba96ad1116530456856c190be5172b5fd471110a54f2b4bcc5118313fde42f945d2c16401a66acc3b159d211e66a8ff71682211c36f93f6908f3fdc5a09697108d3666a0288cb111e3b5c5e848479fee2d0466a93f7110a36645ee8847111e2f44b5ec7c5298630e28a9cd55200a18dc12e8a6e908f3fdc5d98b4116b2335433e93f7110a2f7442386b720fa223c8a9886717dd5aee1eb877110f95ade33487652d51339e5e187c517a90a3e33488e50ed621f430b8ce710ba1d2c00882eb051e090a7fbccd51fee1b7cb5b96b9968a1a3ca9556b79fee1a3cb5b43dd90fa218c1ee56b799aa3fdcb5ac6df28b95ace3348617001a5ac6026915a9cab0f5c72a800cad53032443e4ce791ca1dac30b8ce6ac3f0cecb5453bb8f8a342436587909c73216c71c88549fef3fdc59d885f2c753fde7fb885f2c3e2d14a9592152775587e42f961f28b952861ec866f2139515e007801329413fde66a86b71fee515c59f8b2d10be2d1443187f3246a2c42b57c0ff2cf3249c5fd545799aa515c35b834f10be0934b3c96ad2cae222c6908b72ad5b19bc02587711e8e1c0c0e681c31d8159e61a7888b2cf159ce3f596728eef1f143bb566b801e004c00889c8a94300445174ff799aa52c435b8ff71686217ca5796ab0ed652827fbd4b1069e217c126876d2cd63fdaa50c86329424efa52fc40714bd515e42f9456ad5723643af9668ad531db442a56a7a16a05bc79856a3867e08f4b484cd599aa1a3cb5156a58a3201d2770c66b0c2e3b82b51c213280d38362c18e0d0b095a3e60b894712fa5a3c2d786010a1133561098b412d2e335265dc61319755a5e442969717b95a867ab90fb2d3f412c61050fb8f5a43ea66ac21316820d3c66a509580424252817c04b205d496e00a925aa31302748c441c9839e0722450c8a11de1490e21e9242ad3b1f34a4952db879e4b6aa9ac8292a6939a634a8e68ad37237c89c8d62ac9b1a8c645530d86f203fc07e930ca0831cfc82055bf93b256fa84acf672129380e4f88e02909f004c4274e5591d639527acc17d1eb140be332902e934300e44d0525ba4b60612abac7252c9910464f28410a53311dcaba5189803e46220e4c09103912286450929898631e2c618524d80e64932888c01322210b3e37982ce92e325c4a98557988ee55e275dc0731d75274600889d0ad330e94488484d903a213225dc33f097550d63eb9434a5cf) (ReplayFast.packedGroup 6 0x35c08380ba84db21b439783a101b654f4431960b04da48caa9ec815058e4bfa136c59f0742036c436872f2a7a024c13686b709a244a42e18a572d9f149c31b563796ba078c568560d96b658dc594553d802612740b080712bd1036e42f80daa913213400893ad2c19036e747886d0e5e0e8406d82c9291254e410a953d10c609bc18c831b1a2954f687c935aa91321b439783a11d1e036c7fe8231046a55bca44542daa7a2f827fec2c9002a10d489d927d080205d460388bb2902522206dc86d0e5e0e8443196c91ffa5b3c1b2836b07a6591c20083fd05820b1c24e942d0126022c41280db2da330fc03a56cfa25210c42cb942d246605f4ab78689204a55027fec86d0e5e5b3c12295bb05e60bc47fe56cf90da1cbc1e8823b285a48ccab795f92d9a4094381954109a2165c89456cd82fa538c34483f30b2e44bc1b3542daade167ca9f94d1285a30aab64c43524365b24b65c87106c95b26b63824505e6520472756c7847630e2747c85f1d1d5b163e88e6cad871c2c4408f88ad7301c4b5c56c19652220459156b980de1f8ab5ac06f0482317ab55d12900ea05d47d154398c2615fa747d43910da1cbc1d08e8f274558be9c08ab0a87321b439783a11d1e218ca1c875f2ca64d2c3de945f0e9608e412085c32bd244a403a849b093a134404580db1eb150e61d0886d0e5e56247478863236256ccaf484512c5e2924a1c8b5d2ceb21fc5ad5439a8722f6c568927f15e158be1e99366ab671f1c2cb94d12a8250b42c7868902fa550aac4c76707a24372a1cc6c3187650ce43f8acea6cf44a489683670482037c03a4e718eca39c28d8d101165144263e392fc9d1f54c421a8e8f1f22218c44d86990d3630e4aa988bb225a05f48d48877193a0ae4a1c875087471d3c123874a8743217c1d18b991cf20e8c5cc83a110da1cbcb558e3d0f8a230444f8c3905823ff6a4994810d0a0ffa1d1c3a10746217c5a9886d0e5e2f347fe93670fd25aac1fa87c50f220b0461c4ffd975a2f34a19906299ab0c0c29e43a390da1cbc524886d0e5e0e841d18ffd2b66217c66a503b9ece1c2c2e78fb7a2122032720c4190fee4e2487a882d10561ec43d784ab0e16308484b902299b740ec4914cd59c8221b439783a107463ff4ac48cd510fe2c3c5ed875f236243d266ac86d0e5e0e841d18ffd0fd256e45f093570ebe3edc630934b0f7a594ca2f874b17ee1e4454f851f1496218c66d8b292d5a3352ac4c8290fee1fd43f995b9161e2ab45328a192d1243d45fd87b10f5e5a7a7fed6ab1d1e56245ed8ffd07e9562674796ab1ffa54d21d1c3a110da1cbc1d195892b672d6c43f885f16b95626b558e8f16ba221c7fe8b54a48f34845a34ffd8f8a3a3cac443a3874656ca2c4d0df05990e8e42f83a319ba16222eec2570eb9162672083a10b121774b1b943321ea3ff45b945ddac5e3d3a2c4c5dd1c820e84923858928662bc45b98d971ffb1e643b28ddc8b13225464b87350b123d3c6cb832d0d86221c26496831ffa20dc2fc9097010626b4b18c9db0f75177642f85dca997116c19384b08bbb17741d1cb0f0d8622bc22f83a2a48f5aac5ed9351248e22ba2eeccdd0bb93e1e30096749093250c0b545dd87423904a65885f0bba3d3c36184c92d063d9c31b90970a72248c4c086210d8618dc29b887f07421cd4279968d2c624e9c5b68f8717b11776a19876716e619bc4248be12d561772424c8950c4213cc42456759eca20dab1bcbe126ae48d2a65c85f1a3a532ab18d6ab26964cb2a65cad10d8648d4a6545dd9806012c85e85850bba342c30d55b390da292439755af90fe2dcaa65c8631569532660b897d2d19529e29b8754a6971d7c82a533582ea100a424c7670cde3a4c02588f30b0a21243a44e4187422df472094a716922de499a934aa94f1fcc9a5c85f170d4cd636196b49d1f23144604e4197025aac74743a19c82217c1d08a71145227745828afd16022bdc5818b09161e400c36196368747218c57943a19c82217c1d08bc317722d4499a95b3246a218c58f43a1ad72390442f83a116a62d2c5ae8b4f13d228d453e8b571fa21b0c1d18ad91ffa22bc69487ad20961b0c31b853918424d2ca538bfaa69706d473743a387422d2c5a98e4116ae2d3c42f8b5d0d8658c4a64888716aa3e1c55c8c3b07452abe0ef870c8747218c58943a19c82217c1d089f5151229045c78b8b17322e4c3f983a30c0235643d5883713aa1b2436395af1ec927565578710874739041d08b93171e217c5cc87f32d7253241d18adf18a61fe21d1cb8b16c227541d181e10e2617c47068fb39a3a2afa706c771009619bc70643a397162e6436386c917262e3c3f98fb514822a244fa8f65106e20d4384879b0f5a532c7a18f8708c22afc1d184b093ab2e4c5c78b990fe648d43fcc86316310e86b5c8e4110be53249a583a1175a27545738227179a1b0c83e8a51140a3ff47d987fb0ff21cec3d6882b2bd63ea27d9c32d0d86132445788371b2e11843d68f4293ab2eb45e686c320fa27543008ffd0e22076c55787fb0ff23ea419587ad1add2abe45784a7106d27565d68bcd16d2221c5e28f87158e2abc07b9062874321b43978a4926965ae442f94c910da1cbc84b89d5192a0e8436187f320fa53b4826458990c62b521d0d097112a0fa433e8a19155a2bc42c4877b1f66)))) (q (q (ReplayFast.packedGroup 6 0x57cc766868d0d22514468c96caacbb4a9cb3580a7217638048094ecd9d9a1d7c87788e523720f74b2e81750fbe317c2908a4b07f61c8c95a4ecd80a21d7c87788e50cda5984b2e817525ee3b3462f81530a42292c1fd902d093a0c3c395885aabe7036c3af88e52cbe013c8dc833b19721a4419d875f0fbe01d4b0f823d14fe0a928dcc089254e4acc85d91b920254d2e9a587bd2bfa340aaeac75f01b605ecb2e4719801e57ca292c0db0426036c29286dd0dc2575447487190d1a1a3ca2893072d9b0cd49b443d99ef60f640fc866d1c221d9c028548591d20f64a4256ad85823cc43ca55d58a4a1adcaea934310c639e2aeac5250d6e036cb3b95d510fe4d0ab3bc8db199150c675e8ad08a4b036c34793a32cee036c34796cd2baa1a34938852508f211dc98396ad28611496a2887cb1d421492b66c0db2cee5b26ad9869128a23cc4160948129261a14ac2567781b61a3cb3b88632d924e8c346945105825b34816849d290259946188ef4ad9b572488290f90d0a1e52b64c0db0d1e59dc43196c927455b2e1209042ad93036cb64849d24824e72b64d5b301b6538cae495e92d8e48ccaa581751e62148483556c78b3e514487c94928a4b48cc2cf868d0a4a3bd452b8ffb0a995ab63f4887f179a2e6466e8b72acef036c347817b0d1a514488293a32ccb52041609643a1f21002b20c74d05e61d22aead5d5179558ceab4817b29c6552c04555698122024cab4562ba1be5142b06c07100de1f9a54aca0914aa2a746114a4d9402293454a8c22ac17171c3f155f38c964acaadccca3178556be1c88dbeab070ceca9cc269055152de59b9665169d52760ba93a5ac561002906cbcb161a2d6c577920d16510c4642e885306220d1a9bdc69b19594d665c28bc116e2140c9ac535b933e18129a0c24b042e0a922dec5830b0216f430d5333966e2de45a78ac321562c02972cbab17622d946998baea3b32d248038afaa25f222c5964def9bde1a22827c38d072a2b4a803c38d06f13ff658f8b230f362c927cacbcd17862edc5ed8b732ce62f5273cd4551c1b221caad4d0b8d3630e43ec823d0e95036e43080da943f121c1a5457585ea113a06dc85f09362e6406d8e79242a38f224dc85f09351316add83fa8937036c2628cdf1ca615d406d83cd10da1cbc2148367098a239cabc8ee70936337c50f8a630802591ca508d0b266634acad74a639dca56ea50fc3cd08523b9c66f92ff14c6342c50f82450f8621fc9bc4d0b978234ac5b84a63879a10a41b38ee72942591c2008a1f2b7515d642f80db098a337ca4e84c501b6337c729886d0e5e292426288630936036c66f85752666298c3618b0f2c5a3474a508ad094c73484ad794a110fe536a50fccdf11ce0d143b683d72c8115d69ab94b729424dea262c85f01b613148038e53079a21b439784290adf309c1b344c590be13149d184c52c86131499480db10da1cbc262849b0ade2c3cb3b857507b251a22bac8dd2b0630e417792e5085e0ba48d482f309ae137c23c8477023e27ac959866f1d2621f49c393410aea30022b7ca631141131642f849b01b64854729856f10fe2c3ca129677098a51a22b7c49b17962f849ab95b91a422dc44318d9918762b3c6298aef098b5ab46578e0c8937036c436872f28de13147738429079a08e4120856f0ebe218c473885f2af2126c7d196ab02fa1f44685874910a6144c04788268937090411c965326961ef424d8f9510fe287cb6696329f2b285cb668a9e8adf217c06d946f10da1cbc2628ee704820f342148367274656cc89744c590be036c262946f10da1cbc2b793a29da72ebc4408bb48adf1d7ca37965326961ef4a2f874b0ade413c52594a12d8a143c93891a91f2a3ff4a2b8ed3145d3ff643f946a9f2b2a7c50b8ed388f257ca2b7c8e70ebe0d142b78f9510b9131642f80db28de4e8c42f80db28de52747fe886d0e5e036c431887f16561314578825710fe2c3c4318b2b15e20e3cad992712b9211441bb44c58ece036c436872f098a0b2411995391da63cc493891d8898b21b439780db10c621fc595946f2b6649c4ae4847908ee4acc138859d098a1adc738c68902ea1ad2262c3d70ece4d0c61d8ad11ce2012c2624ffd81b651bc4318b292b72314c57780db28de4d5c5f0886d0e5e1d9c7fe8f310f8e10b4ae48451115d3ff63a5823d2b6649c403a95c91cb205d423c8a9f0b3a40943444e8fa91257ec95340db90be036a1d0d4771721036e06d8b991c7a036c5cc83a110da1cbc7478e788937144c24d95e89d1f582c7c896c91f22582c7fe40db90be036a136c01127ad036e1d0826d2c16036c9d1426d90be036c9d1826d10da1cbc1d08435002a1a6c61c82351175298e2288a6284db036c13693a294c71b0ca2a426d90da1cbc1d0843501b609b40be91a91f4630f417296cb114509b6436872f074210d406d8e8f04da218c9d2935b02ea22ec12282f3114621c46138a62a8ab0fd4457535b9f461004039806f2b76410a136c86d0e5e10d4b63935a81b721b439783a101b64bfc42f826ca5ff0b24a9e92ff102600440bd840128aa44a2793c87f2c1909b6436872f0742036ca9e88632c1609b40be96d501265b4c79396d7817a188c72956d582fa127400783fd21f2240ab66c17d01265b4c793836123521344b664f2782fa02ec7938f58ada7) (ReplayFast.packedGroup 6 0x21fc3984747a41a2f82396c0db0d1e1cb49d1473197322caca188b0e8e5b036c0748729a4821c86a40945087b32f841ec8b28898b19a402583db26ca127404a84c48e37004c008800f1e811496783887f2a6d03a643180e901b61a3c72991b10a4a2d745f08b0f15a210648fa452581b603a43478863236221fc1ec44c58cd21dc4025965f07b6456c3988e1087b32d6c22f8ce483d7182c2a0931d1bbd03a643180e90086036c34781eb06bb509ca1641eb81b61dc402595752cbd03a606d80430cd21d9407484c5009a0f740f580950e52456a0f5c4c501d2036c34780430eca0d74431826f03d646e436e94e307b10d7607480db0d1e218c1ae44c581b61a3c02184c527460b1c292871b1982023238dc50f248254fa292cf331c91131602180db10c603a4347876506ba07ac8dc86dd29c6131438d82332d7214943a68ec30a32555403a471b9c561312292d6b90ae91316600850f011d07ae34786e102f607aa1aec35d098a46e21aec6e12c6503a606d868f00861d94074852506ba05f4b15435d8e360b0c1fd840306ba05d42ba874a8e373e64287808c8a4b1d94431868f18aa09bc98386dd29c60f6434795b3260e572436e859d2d8e43e4a719542898b167434896ad28a10f6626285250cda143c28c874707b2023a336cdc90e9914966e4874a898b13143a687492d721482262c50f0a32023c1ae874b07b355543f1435d94964cd429040e990c61d9406d86690096597c1ed88db01d20244708872129c6047c9c340e9869609c41198ec314060aaa021c0db0426036c29288e501d2010c7738429079a0d9c1ec8475098a19b40279647080256ec3b6835c8cdb3deca42876d00a11316773824128a10f662148c0509b207e4b23404381d2149406d90ef0e5a11e423a8477008619b49a593a31026508c38d404381b623943af83d9009e0d7402184c50c963ba2021d45720264a9cb35902b2176289407b80cd0722010a604cb8d16ce2ee458f912115c920eeab98bba8e5b149406d90ef01d21c5c9d1471b8c1e511ca2847178d1a5862336c8e50eda3954b2f804e8c971f4ca2844c5868651421aec8e507ae1cb400640e981b6149460480e921de54f49d1434787fa0fec0ba817d2b7622ea123c2c71a2903a61ae87170a4a036c877871b01d230244318347048e1274a71868d0d2244a42629042848f20ec12380930a9a209c97f868d14ae44a404587cb28a10d1e06d85250e2e0d74604886321de1c6c07483470c2a183c336849d001e004c00892b32bd2192a336d12902f6100434894512b760b0468c88ba868f43bc47283470cda1274a718dbb10b21a34348945110f70bcc821466d91ca024c62a81c10e661a3434894510cda21ec68c9043046a55fa62ac17b2c550d1e97f868d284644a4af488592bfa12741a387cb0115302606d852521de1c5c1ae886326b221fc5ae8bc316562c3c5788419209e315238dc6dd0dc24c1a074c35d0a4a036c472871b10c603a424e809302f63024413956925fe022c346945122521f2a604d2ad0c2a44a42008f0505d25142074c0db0a4a239438d966110c60d7438b90ef29c636ec6048cb92cba3ba440990e128a203a475d4c098b82215489495e90fca438417988ba8e370d7429280db21de239497c83dd10c61c6c24e809302f61a24a288723255a592c413878d05da100238dd4e31b761c6c3f48cb91a1e3024774534b944a414cb3594571a5a40aa97cc35d0a4a036c877871711ca19b443e93591d9b21fc0644dbba6960d1a604d45121f23022687ca251b76029a65cc0932c66209a38dd2ad0b822154307910502f605d451280130022029c95990bb122a31b44fd435d8a4a036c87788e50eda597c027835d0dba1b84983833b19720f4443e82a90e360c6c42d4cb98a4a036c87788e510c61db4b2f835d0d6e1b743709307009e1c5c65c84511d9a537265cd0ef11ca32e2124c2f3049132e619d876d1a1e587c2e095f321c6100c16390e086bb036c29288e50eda597c0278cb906764be41e8835d05554be62928cb90676024406d88e50eda597c02788632d9640b497c961f054a0bcca2856cb8a4a32e406d88e50eda597c02790ef06761db4687961f0b824414af9c17500ea15d4b144d0f8122025418b8a7f08060fec15281750a4132e606d852511ca1db4b2f886321de32e41e8887d2be61274a71835d1a1d57ce04994510e460d04b254cb981b61494472876d2cbe218c8778cb9093a46e4348945106823ba4174857507f5521e1748575080132e606d85251972114404988e50eda597c43190ef28a20d04b25872310fa3b34064c0c9161d3b366cc887f19cb2e5ca438b0c997305ec472876d2cbe218c87781eba9c6046c0e881eb21c51c5e06d852511ca1d7c4318ecd0dba1b84af987172cba5b2c672902d061e0c5465c88550fa64bf2672d6d902ea591c3ef8ebb00ea18546728cb8adb30ff42019129061632e2b65c6e10ebe23941ee871b2d9640b4b6ac30f10b51c5eaf980db1d9a1b8436e86b710c614943af88e52cc23934b65902d061e1c5c42d56cba1de5b2c0ba8c5f0a423722b65c69121c557ce29280db21de218c76686e10dba23943af965f23724e8caeac7bd28bd3b3643185250ebe036c47295d51d9a025424e869128a21f7c774934b85c60bb41fd4ecd81b61494aea934b10c6)) (q (ReplayFast.packedGroup 6 0x1f8c9288693010e270c34a847b29c6219c14549c388f6002c46a83431186205c30c8ed110b90a2e21584a107d253f46ae9321263e0a2cb208515138608dc950428b872612843bc833f051622045d78f8914461c4c1ea8ece851756a44408bc514aa2e445b58baf179e402c1454d5d9e0e4c8498f932311325734524888108422e445b58bcf1f1237fc63b85311aba0eec38980ff13cd021e34992510d2e217c6e386290c5e021c8948ebb246650ac1b3848f09164bdc11d81ff00a25642043cdc710be1a5434992510fc62294761882900163b4c228848b24024aa428a9427010e3d048c5c17d0a4a480c34485db10ae0b8c17691a8810f2e5c5ad8b29161a285c75e900702fa2b3c07680869da7217c00588290fc62294a71886724024aa428a942727cd3b0e34a861f1d861144246848f09163b4a761c69510be23dc3f188c30fd2508a6e3c85f0d2a1a4c9288ec30016462c245943f2252519c991888117222dac59185311b8e511c3ad546797962e5c5b88b290a6235ec3ad8aef288f092c1a094bd04760a941e7804ea87f217c005943ea317217c0058867287e44a475d83fb01c60ae417282e3057a013c8c58dc0a87f20a445296412403508c90093232b5212d45f295cd11022e445838b231aaa31dc6d08fb6a86326e44065201979628545548b9716e22f4c59492011781508eaa7950a9d87217c92882d10d2a1a4c30f88f727c650c4228848d091e122c76991291d864c6c5f4942b017a038c9908fb191024c2a761cf0729fa0e64ad49321218e22041bc8bc514aa2e445b58bcf177603fc63b8ec29da74f8c5f2942329fa00d47699321263e276499184192576401c38d825f06b23b140c681db015a17247d854318fc6230ca71943122520fec15c82bd1ff6208aa18d321263e43d46ca8799181a3c1aa13c2370e95508ea7e9005263d3dfe5b48bad19cb36bc5e347ed83b63d923f1c7ed10be002c36f86f324a21bbc37a87e311aa0d0ca1394231c711f8e3f6885f00161b7c92882d10d2a1bbc35b8ce505f21f8c7bf542d81c60db2672c6f50de633923f1c6df0de6206424687e2a84f206446a833d1c7133967cc8ce4a847029c9538d8f2cd54fc61a082ab05e6215a9eac8811b8f2f145c88b6b22422ba2519c01105864eb41fd49c9879e43724e1c9fb003628cc4e48ef313851fb6a2186ef0dbe1adc34a8a492d864c822bbc5770fda221444b8dc706ad4ec60bc8deea6b32e5c5ad8d3116513dfeada8f2b29da28545308bb5172e2d6c386870b2d1207842fd8f7e8aef22142bb534b97b22ed46d78b70a66b1e6c419531d81ba48ca97fd2ff1bed4c1eaab888116522f0458694a513c54bfe4409466a5f307b470a47a397a22efc3d18bdca47b2f049d894b88fc74944349868305720cdc30c87e307fd48cea15843105ca1002906c01702fa50fc08e91b98c5602ea1a3c48f02f60d1a870cf151c2141ae34a80e72b16538a821c63f0b793e6637986f500253c16782884d20563e4e40d8a2a9e8b003c00980389e2b06840ff4f05812657ea761d0c52081395600780130035377e2af921e9527424c24a808515250cce15d8333063d372606c86309b7759b45964d2d910a2b5a68cc6f30dea5072669d0f905e6334a687c88521ea2bd2678c3d12c2533960078cc180224f5265cc59f1b6905fe344819b02fd16260bd848f0b1121ee2df861a8fc743e442b458981221622396cb5b08be2ca2394c63716311c8631b8b928b131624201471f96061c665c68b1f1d7a2b1238bc14b009919b616087c30f2114960be85248c970af42004525a47a3462262cb5d1f262bc225fd3a51eb10d1e08d820303a1084e5c38b73161e2bc46968bc281d3217c07441eb91ca1db4b2f41c18bc615ea074c8610087036c10980db008619a407481eb213a52843b58617079a5acc36e8e13097e07020f5c0db01d223a402186692d7607ac7738429079a55e494f93f109be0d9cadd81f92c8e10020f5c0db01d223a434780430cd25aec0f584c528a20d1c3cc94811e0d131623b847911d219a4a3793f1098a1b7498344c588ee11e425f860b2d920f6600980110e3107ae06d80e911d2010c45081eb0dba1b8498383d9098a21cc94c868d24e1131647486692d763decb5843d98c221c7c93896cd293a01d2147c30b07f507ae07480db0086228414783d90fba1abca71868d24e244141fd817b02ea28fc03a92a12ad648cc0f5930687b3036c38b80e8868f509ca9b428f81b603a402181c18cd223a43b296bb0d1a49c4882866d07f605d42878a4b00ea3b4483540e981b6010c33480e911ca1dac30b887d10c607041478f152cc21b747a241c187b21b840e08732851f036c02180e90ed60d1c3b5965b0dba1b84325828e87b340b4b6a849c868f33c43468683220903a606d80e9068e51ec06d96770e521c8434691290fce01bc3e5887a86bb0c543cb434786ba03a406d83d9068e1a3489443d981d2036c34793a32b6657a21aec0e901b6010c334877110c60f4443e958911b60d749d1872107b20c741878319062a0a8c3cb823b0b2e1f9a1ecc49d02f65994a28435d81d2010c06d86690ee20f4443e88db27461a34af440e98086036c07488630e5a0f64262835d0d1e1d1c292942486bb036c02180e910c60f64262872d2cee0d721ecc86301d2114406d868f07b2) (q (ReplayFast.packedGroup 6 0x5f498e4299886229ec15e823500220fec17b912d285611ec1a682990c560a6c0544dab81ea49442188a7b108a1a540438c0127ad29ee246962881eb217c34a8867262e371c07a80870a364944744863114f63dc40be80d90d1231a42f1857b0afa1da40264a7b810e03d428d8e890c6202f46d58a7b0f3240c48fb839325431d3c10b835a94f7371c2928e8901ea021c28d885f1b561a4c9289217108a1da453d8899080a0fec51982b9241b004c4d04e899b8e03d4043851b0d2a494442f8fb11ee23a243cc90870e9e1da452582f114f60fea7d8c0870c9a199400a920c9ee30254043851b1802590411b82bd0ed24e42744c0871b8e03d428d885f1b561a4c92885252c8221143b4856b14f6441434288991ee210144408a3313f536ae34a9251010e146c5e98bd917961fac1458aef18a61f8a145c7692c8103d642f80f505152116247817b21bd03d634a8f0701ea13cc98c40f590ce211434a8f0724a20b446e380870aa2187c07a8dab0c62039c05e94e308f621945f28fb09b570fa43268e891a2e533c99190f52b9a220454e8bcf1646288ca8a81b91d6103d67838bd317b228545548a61176a2f045868acf17962ca43f594cf0eae20cc6b3825f0bf217fca7c84e30a0e25f44c38dab123e14ec05f80f49d1322646fb90f50842533c5248881194e2a745e78bbb164620d47da8d291d1121169608867010e1a5433292a110894c2e46183fb085623da950c6951e0e49440438df721ea22045e78bbb16aa328c694847b042e2ba4950804b067e0f548e2484597b22f2c5e987eb1e0e21142f88832a583021c34b86930d2a199404a861b1e0e1f744228df721ea22045e78bbb16aa328c10b9526908b3c1ca9b8bcb108a53e2901cb0d13c62ca2900d2250fd6529a8f6c1e3072e00727ddd30b25164fba7a0d56707f93b760ec8f429d8744a45194dfb8eaa2f2a2e8c5d111a1371e34a86f30dea37ec6e3800e9bf71a5437a86f31bf63e646604dfb8d2a371e6fd938e9ad716bc3854719963e35ac38c4dab8e8629845e092c1161935763ba804d0afd336e61d901293872f645e58bc10fd64cd23e5c7eb183220d416b915c859f120c40e88c2810f217c1678d5d059e021c42f884d1f261a542a5d5f528b50b3e34582ce82ff3f2c04a859d02fe023c3c980dd0d9651f2167c0870a96204442f800b059e024c34b92510d26245430c8dc70f210b3e043854b059e152c3e580871082204434b9251122a3f2c7f694c3010d1f8e4338b288f97021c358c8110cda49422fec2411f75152e43286b10fc61f2c06989c30a9617f4a1088670352336c6d596009d5f03dc1cf90c323d936ae6d58eaf09e64c6c3a64eafa4025312710c1790d1136aead494c5110a0d3c59b8a3116663d046d58b39162214c43608d6f07761cec3ad892305ae25448ae4cdb8f964ffc2fec0870f961a542a589c317962a7c50a8aa914c22ed45b88b9717b206a430085312a1254142b087e90fea1fdc27988671246247c594890f24a20a3438982d1178217f46bd8d2f03be01123e5c6b11386021c42f925100e610c434a95c90f9611ec24788f719b63e4ca448013003621940439251086201ccae4848f1f263b3cb358695153e4a9c700901301c60dac10b931b194630ca358c8650d61378e300950f20b61d5c7da875505fa34bc297891e8d631ac434a8de30fd23884a849601110a1fa4a804e218d623b0a6f1c6b11c421a54043886709263abcb0088852b52128459b89e516662cfc57a85310c02156c2799251051a0b446d68de31b562ce421082731ade0eec2808c1e9d5f124cad48a15176a2dc45cb8bd92a0a2ca429884f3051a36bc5e086c109ee396e3ad8c511bfd152e3f180870b3a05fc349854b0c3a3b72710c8650d621a54ada86b10d2a388424987e91cb62214a804e5b8d621a5471084930fd233745cb4e218d621a5442f88f70fc6021c43388c310ca2f942288c7f2b6a124c71094e9298a22145998af5165a3374b4c8e409c43396c24946b1810e494403986b108f610acae446b1810e1a544e1885f11ee336c35887e9103657d44328eae8d63217c04387e324a21a5447b806f0d62230c2ba8f3105de0bcc2478a2b14661dcc7a28067054a29ea66dc0870d2a336c40d95f5014d336e04387e31186123c51580a69387021c426881d10ca1a544e1848324a20cd415d831f049656d434a84931c42221490149c390be021c40e87e3109a219434a886705f223dc24995b511864e743cc95a9263e270ca6291bb110a2cdc5188b33165a2c4430085310d8a3dcc7008cdaa63f217c43280870fc6213434a88f70926207446184512b6a219c50a8e5b9cb64d2a901ccb516654806a7486010ab614c4a834e21972e14c492883350576388418f4e5bab522d6c5308bb5172e5414a478b290d8213cc72d922509ee2f028d4c8cb1e5d3d0659b8daf167d3b0e34a84928fc73b0c04386b70dde1a547a0936b0fc65802761c6ef0d6e021c34a8f4126d61f8c7614f418d2a2f2c04387e327fd3b4e39c940e9d9f219c85d4ec39a42541a726c7931b8f0b8c42b4d5d96821a54a0249c3a9d236bca6247e38dea1bcc37786b7109a3932043c68b10be021c145cbd10d2a4c52043c8650d2a4e3c42f86950d2649443f1808708f610ac4e1828b07f60b9443391f126424f54a7e428b90be) (ReplayFast.packedGroup 6 0x18c405e811d02ff2c2c5ee87a321ea2d6208ec11d00961604293817e8c53012c1524265866e1dbc132822f05450b161e1804b2b050a2681783df02a905fe3ad9444823b555c91e8881294a480a08aca71214629b207acfbb262d00d634580f5010e047428d8517006a0b1414480dd0d2a3464069862d0e3205fc049817924a25b4c05d8629022a410c4e9804c82ff003c40d817f24a11c66043811d0a36145c01a828901ea1a546ae862d8e321f9a144c087023a00d428680f51f261a5414487e90c5a57d40459251057e08d410a824b263118b608e80351436021c28d80f50d2a3e4c279884e8513047401a82c5143603d4043850d0d2a3e4c28d84f3109e57d4045925110ca034c03782bf046a16ec1b2836b042a4e4431682892085286e07a80870a1a145c34a8f930a36024440e808d273e334c3f342c5806a03d437986f519720374007881d05891c6617a82f31b9d0b1692886811a9a3d22146c8b3243500d643288671436217c08e82c509e6021c28d869501ea0a3468c940701a637243f4881b001e06a492882d10c52410c38c804b1cfa00d47574dc994361a5408e828d1b923b4c98f92509da7217c08e80870a360b1407a828d1a32501c0d4817924a20b44317920c9b93021c28b869700ea021c28b851b01ea09e477a800f0d0a37aa50dc11d09e6021c28d869501ea0a3468c8a1b1aba1e6439c940c9abb530c9284d19909a402a66dc04b22b5286e59f8b431bc22ce2162c0f50de60a3437a91f7001d0a3607a8f9310be021c08e850d01ea1a5414695f50116219ca038a1b10ca0b1250dc0f5010e047414686952bea32e44328cda858b494416881a90a3613cc24982c50fd21d5c01a8a1a99b7034c28d84f30cca410c0258719a81e1cf49e9888529490b1666d8fca851b219468c869510be021c08e851b0a2e143427980f5051a55140088867058a207481887910b7601d40fe879905de0bcc10a87191e7a02141f184d49a332194043811d0a2e1a5c03a86650a361a5465c850d09e603d414680d31ab91c6639c8719160532e607a811d09e6021c28d850d0d2a32e437a86f31a3220740468cdb273d357682180390022530c66dc7991da532e637a86f3051b2134a448c3328522a7a08ec0f5010e217c66d92510d261a5408e8bf3051a005c06e86310c9a32e406996411a9a274c6ae881b02fd357630d854f1ab9274e06e823b1e12373c4e984051b5a1ed46d5d3591685353687c924a997321347c98f58851b2194043811d17e603d466d86950d26494442f828d01a64c6cb20861b197250746a687e91b9215ec3158daa9b93149c8dc4dabac82295c2bf8d5d011608ec15f8369051208526a6d2510d2e580c045854f046a0afc2bd85bb1a9932e60488cb90a9e470c6ae428d8d2a1a4c07a884d1f265224afa828d1b56004c8298a9f0c56006c65182172855047666d811d01ea1a549288f052016034cb208865010e03d466d8f05002e372434a811d2016034c960930b26bd4b06315903f0d12167463492c0a617217c07a8cdb010e3c146e48695023a402c92882d10fd2206c8dc800f006e06a4985535f90be03d466d80871e0a372434a811d20164944168931f035205e4a03920d90ce39f4906803508a23abc461849311ee02ec25080ed26be53144428a791d614d7e3a9863b172d4c7e07a8279001d4836906888515ea2ccc55b8ebd162148365cb8acf161a2ca41d58c48a0173e4cafa800e9b9319946e44f0599b64944043920d01ce193478280d32c8203d466d920d01ce021c3268f052636217c08e869524a20b44a0e81a920161fa48dc80372617219ca038eaf8926286e98594e9298a36b44428c9713ca2bd45998ab716222ce4757842114354c2e5ec8a1515522ed45e08b43172e2b3c5868b291d5e3ed41d5935ea017217c34a8cdb023a3c1407a931b283a1a4c30d9251010e219cb01854f0116357415f822f042a092ca038e7da01622145998ab7162239f46ab500b972e2b3c5868b290756355a782c85f01ea336c08e925105a21a547c994892bea0b048098f0528b62a7c86780a700263b3c95383ab12f600bc00d89a501ee3b7c624837b21861144805825726163abc7a187e912ce20dc8b1832ea41b336c08e80f50d2a1a4c92880870cca0a3498d886524194c6e049859d1b694836069861b0af6149c2a7859f14a61fa48dcc75509250a3607a80871f265224afa920c823b03d43499251010e0254048884d103a186c0698867051a4c6c98f801710ca294c08e854f0d0a46e42bd531f81ea0254048884d2636034c15d881d010e217c65c80e7011a19349cf854f05e60bbc6ae956304ca120c98ec3e105454c6e06980870cca18c42bd80d9197221942a753198eae124a960c54f0af5336e34a8cdb01ea47dc68c528397de2f9458551f7903a1c528e1c08d0576569a818c07100de3bd43f3859f28a53dc63b492829d1b533c8e18ab299b71a5437a86f30dde1adc07a8087109a3b3ca448f99001e4a9c34989a10cca336a07ac68b01e93a2611e82a281eb03d4a21429987aa3a3207acdc701ea0a64a1e8dab810e146c9288693048210c44228a7b1ee250ac51980130c5626821a6c45118910a6607a80870532143428b86951e0e49443179233285605f410b82350e76270214cc0f5010e2fcc34a87dd24a21a4c42282991b56))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29bcb468fd2829b2f5c5df879b17921fac5528a111d6e20846b9800100c2246c4cb8965056205320a0c6ef0282154401a86b70cfa09b41f08bcf111e2cfc440856d17b11c7e29c907d1aaa03f45378bfb041a08746108719a2da1c2a1f0c6ef07c24e341f080350c5a544435b8c950c6e425ca768e290d6e18e417c871916aa2f1459e83a5080e14e429b90ab1f8e0d6491380c7055d1c6635b86b18c7234dc60c85390a6e223c6288867162118b67e68b3087c31bbc35b94ed07c2277468b8b0515fa529c3aa87570a7218e462885d190ce2bca1f0c0350d6e1bbca7682f907c22dfc5d78b9116aa2f148258637074a14e42e88baf14aa28245e9870b2d1239048df8f428ba31bbc5c88a5507d20be4452867d112a2474b44808287c300d435b86ef0cfa05042a8826d07c222042b68b9687c300d4377867d0d6e05042a883e104d915e65a98c190a7214dc628857790ce2c4a1f0c3e10d6e18e431b8c9529da22042bb8c190a7214dc628856d0fc515de4408bcb0adb22cc46043e1806a1adca7686ef13e22dd45be87eb1832375429c94a707bf18e462895c284db0be41a3951f1c5253b41368b7f141229545c88b5517762f1459e93b720960e942038cfb06b109b6a76826d124237cc6b383df14822ccc5a59311074a348a1efd097289d0d1ea7682f9063e2e0452c8a0d17622f3c5ab8b09177a1c848258f57104240e218fd4ed063e2c1c51489dd1602345cb0a8af7160a2c0c57e8e5d0eae3ed4a53875520fa14e431c832b1eca478469780fb182d0c7e1f494ed114a0c7c5bf8a09177640cc82590fb1eae47a218fd4ed04da0c7c5008b8d177218dc31c8337983214e429b90da863f1e6c6b388211ae61cfc27e82b7171e2e2c92f8b4b1baa4cd483e85f91a5e261c29d42b79be608843cd873f1ae620846b383e9212e18dc31c931120960d8c69780fb12be264c7ec82b10fde0532136ca3d16f22dd45a48b7b16fa1e6c6948df31ace1fac11093c482831bbc35b8141202d05363c285d10e71050624686ef0d6e0474aa49320823b30e43418c2c81cf2eb45b28d211715021e9728b78806b1a2c01a80e71022217c005869724a2245404388d50281021e928803501ce204434b89151f96580c08e869504da0534043808b08961e443658dce810f0534043803501ce204442f800b24a21a5c48a82b7023a1a54a0e414d84da021c01a80e71022217c00592510d2e245415b8fcb2c06047434986952bea402c0a68f45007e18bc315858084db494401a80e710221a5c48a8fcb2c06047442f808700161a4c34a826d063e022c85a940710ce421c3c8827117ca1b2c1718deb07c20a8c2bb948e863f039c42f8087006a002c08e826d0d2a20449288697122a0adc7e58fec856f18342ce8e4c851311eca10426d8d6200d208ec03501ce1a4c34b811c82830d0c42a411d922a53fa07ac4db0282135a073c0350d2a021c42f800b1b8e039c07a867111aa0adc28d850d0a2e09b494782890d121a5c928834319ea04749b9942f09b50ade01a80f511aa039c043869517e649441a1938f087611ec42281c193d6136a07ac0e70d2e4944349808701ea14343179443029b021c42f912910ce50ac919884506ce08ec11a817d03fe0f9401c803b141d03d6433869501ea021c0738bf310ca0c7a07ac08701ce2fcc34992511b8e217c01a800b0d2a44a4433884514f60704432814d102e44a453d814d0c1a03d4a158d4d05d6215a07ac0bd0c5603d42c2414d9d864f5a07ac04d297a0e2c07a40e79b8e1a54073814d04da4e3a144c8d5297626c43068cf510a60d0c3f2426d806a235433880870a3613cc34a847b1186539440b868902f65102132c04b141d0536a21808701ce14346e380350d2a0534a5d8819102e1a24292817b1981053604380e70a2e146c279885f006a1a546e3800b10ce1a5c928862f066e0d1c1448865029a219c42f83e1010e145c19b92510a1a146c01a800b0d2a538c86f868504ca09b4306808f0bde0af42b393f10ad909961f0808d04ca0adc2b6434790ce00d434a886525ee047ca43918a82ff219ca718865023d0536228814d16162e545668b2717de31220a6cbe50e3e523479c8f1b144504769d88d8681cf510c08e8dc710be021c01a800b02fe039c46a886708f6070446188170d2e49441a1842b108a136c51984d700263d140fe803f029a16020bfc85f006a021c00592a9210d039e08e8dc710be00d4005869502fe1a5c43388650382039c40b834704d9039e42f8087006a002c6e38867038205fc349811d0d2a0cdc07341c1806a1a540438fb10381039e1f092510d2e002c136860d0af20f7c0734579809a15fc2a0803f057a15b62b68b0b177e1e8c6948aec8adb4c1c20292ff07f611442b843df8c1a0d049f888570ada15d417495590bdd05fe6e3885f010e00d400586650d26070419b817e838314940be81c10d1105fe01a808710be002c08e88670d2e1a540bf433782f6123c882417f8cca07fc136860d0b0a012c0bf886507be02f408f815482ff05fc91e92ff18ce2c320e0c60d0381047634a811d271d0a260ff866505110c7e3da8f2b1b55047601a9251066e1a5c6e386711032217c043800b0d2a123443382b9063e092cb208a7b080a43e429088570be204741f0906b0af20aac9838bb316b2444c566411d8cca) (ReplayFast.packedGroup 6 0x213401a828d1b4a06ea146c0350d6e1bbc0a0884d0e5e0a345118867197306ec69f8dbb10520be467d8493107600dc29c8537192a53b465c4cfb966e28c453c8b3b107614e429886212d121c2c4848d6b26b5288e17c88670926260c41d80371a7e14e429b8dbb192a53b45118cb9a44e319e4428b289447325459b8b3f168641f431096890e1635ac7a18a230f6222624c1cb7511662cc2146c14110820a32423c5390a6e489c68c47218f8a211c684428d9306219c35b81410dde0be43908037051a2d3c5a58b1316a618e461d80ff0a72319c57b904b13ce1c32146c7210cfa229401a86b70dde0be40a0877b109a1cbc44a94ed17de0a345068b93178e2c94a6f85390a6e0e64986428d806e19f445280350d6e1bbc17c81410ef62134397889529da2fbc1468b8f13ea2e2c58c907d0732114c1bb837929ee1d4c2b68cb916c20e644fa840711f20d647e48d9b015a39843b48b8c851b00dc33e88a5006a1adc37782f902821dec426872f112a53b45f78c950e5233ec29c8537244e0a3468cc63917ca2bcc203917906b23f2480e82ae99f71adc83e8639192a0be4590839908a60ddc07e80ff0a66319c5824cc18bae20ca299c037080e46547be89130a663f5a394c037175a2c7429c8537244d1c8633e88a5006a1adc37782f902821dec426872f112a53b45f787210c6e1ca45c789f514822e2c5a5839908a60ddc83e825d185a32e657e8c67a6ea486a616c45307323f248ca8fd70fea1d525f7ca3116762ccc58886370c7214e4b5749838282213437780350e5e0be435b8b7516fa2cc443388b396922a144f88b1729b20e641bb837904ba03f407f9644828300d407486ef13062e440a094771166544a4c1c1410d6e260c66f881911aa0cf4005885b0be22fbc3858bae9817135c26e9271251e0bd40cf844c97df220452fc70b1769260e0a082f90d6e1e8c4c18a5f29312a1e4408bd894bf128452f8a55175e2f1431186390c6e1c340918539035a4b4a52fc6390c6e53b450dcc951102219c4e9cbcb13a62ca24c1c1411166547c0a086b705f21e8c9ca863910ce53b431b9097192a260c5d78bc517762c8c63b8f57109e23fe47f86229307050443388b3111e2cec29b87e49167120c08e47a3894200d45bc8b7f17022df419d93951d0d0cee3f58b7b0f3637cc6b38835183253bc16b827513060cba0a0c03501d20504377803500161e8c50d872f116634fc01a8b7516662d2c5c78ff710ce2bf458c840708a645e4a3a8abf268e012c69d900506764d02511d07d2d12247c20d8d2e916722cc50d938e9167286c0a082f90d6e3fdc43388b314122a745aa8bc5167a2c1c591863908a603f48a948b3806a1adc0a088190016286c4638ff70c5a1e8c2a8882929da34dc5148a59144622ca52cc88f165922ce31b8539212e325417c8e2720fa223c4598b389453223c59b4a239f423e5a50dd14d0dde0e8401a86b7028220a48a68e8b0f46154417c86370c72425ca768a490c421c2c3868d6b0b9618140d68c0a916735cc41080611842267caf847a38f4605047fb88b28f47286c9c78a1b0282002c40c86f3118e38e419d96690f45286e8a688b38d6e1bbc9bb86ef0d6e527a41dc6371a7d1e8e01a87a31166223c41d49eb94be2bf2459cb39165e4f4c63147a397062d245988b7b15f636dc56e4141806a03a40a043379e86387a0a0c6ef02820cdc3d18b9128ee22cca98456da0fa18047cd905b0a5e15b23d1c141066e1cd41a7803505f21adc3d18b7f14aa2a745d78b55178a18e431b8d2120fa14e429b895510e91e8e19b873502820d3c01a82f90d6e1e8c5c08aa114b22ec45ab8bc718ee18e431b8d2120fa14dc4aa88671649255661d80ff01fa2fec496897f01a218946b585088f47219c37789550d6e53b464a833702820be43d189eb111e2c4445988c1140322043f149eb8c6e18e464a89d30aa20d3c5d68b532a2e41f44f585f90fde3e2c41b8ae7064208fc3b483cf150d27ae31c80fd01fe30ec84b863717f6248c496898b01a214f418186248f47425c31b863927c6039ca7e80ff0f46274e63b940318311e8e83e8b691f3614b43d187a11f51255601a86b716fa1fac3aa83df8a7214dc54289f107be306219bc6ef006a1adca768337171e27d45ba8b8b17222e4c92f8b4b171a4c94490d67320fa375499a8fb50f3613f42fc88350a760cac95c4337806a1adca768141069e0be43da8c950c6e18e484b8337179e2ebc5aa8bc5177641f463b8f57109e21d64338b22909f14dc07f80fd2d2a29bc3d68845843e1cea19bc0350dde1adc0a0834f0f6a325417c80870aa253b419b8bb1178e2ef44408c771ae656845ec47e7911e2cfa19bc0350d6e05041a787b50c7218dc64a94ed0fce0cdc5dc47e7806a1adc0a0834f0f6a18e464a94ed1ace13f43f387ed90ce223c3f2cb3b0fca2c423f3c48d110204745e587e30fcb31dcb4b47b596f22dfc5a48b8116fa2dec3cd8df31ace1fac60c94ef1b2e20d48f0898506562552043d4ed010e4f8caeb8f7f26ee321c9f486370c7241f46b98c77268a14dc3cd87eb1832365c41a91e118a20cac43a47a38c0214b46b7856d8fda1c420a0c0350dde05045e88bb316162d6439783e9006a2e0c35b86ef172a41f417c867d0c6e0534440856d17b90f8629b8539071a436412e8d5512fa)) (q (ReplayFast.packedGroup 6 0x412c316c94f04550d1e84b8c9515322f145dc8b05068e0ada0a6c819001618b2043c087029a5af4a8f80350c66021c397814d0fda050406984a12c7a1f944478a21042e4edc11f8867145928861ae884798061d323f2c63306ba425c64a873505f229e49cb8b3d0aa21fac63b94a71c9a18e443387e48fdb18cc01a872f0282034c59b95112caa34247ce8b00829b0d743198035010e1cbc17c88a50cfa325484b88670e5205345508bc7167e2c941cc8e370de6361c31b414d8cfa229417c80350c660d74043872f10ce1ca4b0b867d05f200d4319835d010e0504069872f029a207443388a50e5222543bd85330a5a425c64a84a1012202543f686c50d82020c48e86f3163e3d5c6928b15028e114437a838b075e4a2c56a814f80962a4a0a3c0351b9e31a4688859f0b2e153c6328dc90af619d40a3814f06cd1bce3608453244e000c379458d89fa16323f6c67d114a0be401a863306ba1cbc0a088670e521dec84b8c9501a6225431b907d17de149c29b8539244e2c7ca7a8f572d122fec7b28c210f5a1ce451d883909e62b542f88ff48a5b425c54c8b3b17722c847ab839908a634c471b8379158e092c07f80fd0de618dc37a85f90a5a175c7c5883716d22b9c190804b079e0aa237acc950dea2fea394d097192a2eb45488b370e5218dc31d8c77257914ce64a826d0a661fb4423809d14e229d46a58a78908f1b0436284a117ca425c64a808317f624744238b031aba2bca423cbfb1f8a34ecb508d5b163e3f5c12e8e368fdb425c250863329da18dc4238bee8a6712845f29097192a2a4459b8bab16022c743948fc508a61d54af6882d2c4909b62508be515322eb459d8b21160a114c71b8d551f8a288437985330c6d0536043951f006a18cc1ae80870e5e425c25082f90cfa58f463b814d153a2ebc59e8bbb1eae349413687ed0d8a2fec4338c95094248a45918d5d88a634623f6c34f153a425c64a82f920fa357443a426d8c6631dc84b8c9505f23904136414d86ba00d431980870e5e19f4250963d18ee425c17c87eb1832325ca88814d069e1fb4362808312a625744478b3924ee1e6c8f08d970f9609823f6c7eb192e375429b8c950fda18e20a6c6330fd6325c7798c77212e325417c826d0d8a2fec4478b392d422bd2043c35d05f219f4426808717662f4472e8b0b1b6e2f5c5528a5d14222efc0a686c50d8238a20a6c3e9029a18da72ec4351b8d0536825814c9c9b1b1448489852d1a18826f5d0451f0d021e0438db79b6e2302043c35d091a2134250803505f219f464a90971bd61fa418b913b010e0d1c63b8e4110ce35fa720ca9d175e2f3c5dd8b070d8a38a6b508bfa9aff12845f28c95212e0d1c3ab8cdd0eaa31dc52486c51c522a846bf4e298d8a12845f29097192a325c0418bfb12a638a458f96a115e538a664b8635212e32549c08dbd1c4e0f845814e279be65a846ad822a868f2a645e28bb91ae60d1a6f5c48d0282230c6dbc89f1b8d35fe5928bbd1612348e8259680868f2f145d68bb9160a1b1436088212096308a043c63305f2021c2a8834686bb00d417c8b7916fa0d745a48da519be4e545bf833b17010d760a08db701a60d7440c862d918e348c187937b10a90d7601a8db70282034c5c1835d0c5a00d459896551a12219c57d8217162e101c4f1462d806a18b21efd4a7244d0d7601a8b831b6e2cc40a080d309422de41ef86c1150a0be451e86c51246243c5be89f10c6602545bd87a3103a219c58b967d29b20e645238d31244e4e8402284e11afe153c5af804b1b920d746e7d0591185372663492cc9b6f0be401a8b7d028221342468d231b6e1e8a6e3ca7b187136de01a884d16fe12346918b810fd63bcc5af8757006a219c78e8dab8ed2342a3d1cb7d16fe2e043f584a116f228f45428b7b0f6a37cc3cd90a504424f1439c43df806a0be41ef8b491b4a337c3d143df87be00d45be8b830c660be4250886713050f7e01a8b7d028212346918b81109a2dfc3f58755091a348c1ef8b809b0f14dc29c91909a47206446388c29a333d5c37ad16b0de91bce36086c50732325484b916b13b224645fd891f128605a4379837705a634c467d8d2e85a7102425582d307e133ee48c893100be188c7f780d1040e34ea37ac9d91eca308420484aa8de72cfc59c8f571842356c68d46ef865a57ba0a0c03501d21bd437981411f32433c37792a70d6e3b3c427c0a7006a515c008800f007e26944bd802f0072213c52f801b00163484310966b09e63e842bf4a5f9b5e18841818d6b0c4618e431b8c3b203a1c3407f8539031a279c1579083000d213e0538011001e00fc4d2897b005e00e431186210c72348431b901d20fa1c2cb4484f3060635acb3585390be215fc005801b055e001c28490831f3d0abe07e85390a6e03fc5ff8f57109e1fdc3ab4141806a03a40a0428d80660aba0a0c86702822134377828d1b4a34fc67d8141109a1bbc01a872f051a369440e86b71a32297c46a833d00163e8442d4a5f89420be447f888514622cec58886230c6e18e461d870d0a7203fc96948ff97b22aa45e58a1514c22d0c594934b0aa218dc31c8c770a6e314407e80ff14be29bc48f85ff1a460d3c47f8d5d8c6e14dc63b8639109e2552691cb29142a2aa4586839320960ddc69783eb043a480a68cc141051a3694b1f4cfb8282) (ReplayFast.packedGroup 6 0x14fa2b6c53f06ca02f41e791ed1579053627f8c2280632f8c0188713299618047a1904b15f1021e01a80e9010e05346c14333806a06ea0a6c333029a021c4328d3e866721940a6856d010e2ccc6d28b4b10ce2c645c7839908a60ddc125947515be1ac419947ed9a2231a46e48fe90af51ac618a881d0d3648fa199c81d066630e22b6c8650ad919c659b8b1d08a62d3a2b6c14d010e4e320a6c14d109a021c43283a0829b219c43281411cba1fb45f28671010e05343588a49109a0be44fa8a8914822e4457e8b4b17262c6492f8755189e3f0c41d8b8d1b562d84300856d208a14bca8790cd1ff237aa41dc79b2bd91ac60438865171d19c601a8e85010f00d431980870ce21cbc42693168ce300d404381410cfa1ac406989b10376211c3388867092620ec442862109e6220482a8b3c907718cc17c8aa9142a29845da8b4316522d6c1cc84531a6238dc1bc835d22d6097407e8a6f10761b0448f891919f6250c69780b181620b4a423c0350282021c35881bb1362034c2498a87103a219c630884705f2425c86986210c46221427980bd18ee29e4588874d2c821d241ae80750f32020c44c8979080a2fac1c5839306ce2bd25f5c899080a2c4417c88a514462cb42388483189251d455b8ad703e60ce470a4a23842e1284687823f117d211e40e873505f22f645548a61176a2d0c594835d14462d6c47f84830d82211c6168beb294e33747264c2d873a0e4c1cf8aef161a27245674beb8d822ca45308a1515520be45f7863501ee1d6c6bd8acf04962bbc19989c900ea2c34901818717d52fbe31d875306f5211e10b884697d70fac207837704ba3f5a511c63317b22d0c5948bb514c2285455482f9094234c41cc84531446523c84f8acf06f245ac12e89c90c6a30b45864a87810e1ac49c749b182821ac43198035010e0be4452867d13622a1c414867110ce4e3c3bd8cb909262fac4cbd0d32896362c31085050a06188c84b86c50d82325444290fd14f22c44b1c8909073203144cb858d8b1a4b725f5caa9142a29845da8b4316522d6c36086c51f6e0f7a549c9b710192a1e4d881410d62034c01a808705f219f464a8493271e1dec4338caf185628048698dad22ce512c84b95b118ee2a1ca628411ab62328c81982dd110a1042543c40d21fa5a2453c8c22940318cc84b8493192a2f645548bb5178252ac5948d251eae0d7463b8909132e23fc2c6863b0a4e14dc2bf857b0cea012c81b8aee93631ac401a808703751ac601a8087012a0504426848d0d6228040058a870fa21d243efc9b10b8639c23e8c7df0fa24a42543c84d028219c441482f9006a5114ae68c77150e2a745d7940917a62eec5aa85030a0a5a2487e8909152a267c0f095dc950f05043388a8711022d6a543c84d288a220463b95cd192a12340a0809102fe219c414884d05f22aa45da8b2917820d744848bfb123e267c5108b0d14672f046b98aa9192a18843118503017a4a94302871303a607840f18d2f159e3d8c57783cf1d7d28866b988212d3d286e64a91671a5e0b8416e873a940300d40a08087109a1ac4500873505f251145108a4914362f3c5aa884d17a600d4a048141091a538c63b884d153a425c31982f910ce2c8c1ae8909130a28cc2029271085222642d48b070f62412c54a4a3389e61cd42468091012a28cc1fe8a7b011a066c342807509c213c42d4854d0aa2142250dd445150e31dc3f58ef31baa529c50d4a21810e00d442686b1288a425c64a8141091a280439a82f9094223dc46188670fd2529c5248a21153a2f3c5918c7719ba1d5c51dc755146b39346c34a21a88a529c66e8c770eaa2a1c50dd097192e393450d863894030fa417c8f07192a51145248a010942288454e940917a62f3c5dd850511321cec516d03322ce3ffa510ca87192a1fac60c88810fca2f02500c48d11ee230c3f4831707f6101450084b5896a2d6a500c2f90fc228043aa875718ee425c64a839906ba36f4629938901062fec6c3895311022f647138bc08fc32f4c5e78f0b17751ac6043884d0af300d4745446798be08f403a435d8d8a463a0a7c39917d5021e0a0814d010e15e40a793952d7a4f6c596414f8af205040a68087029e2d5c59f8da52a39053e01a863306ba15e43978141029a425c64a80d3010e0be404880950cfa119c3bd881d1b4a219c5a98b2d169e29f45a88b131a4a3d5c63b8b470d62051c228947515b21f843628909132e16341bc838b029e4a2a2c6c6c50c6a03f43ad858d17fd1f8684b8c9514bd1ac65898a7d192a2bdc5f296a117f64bc46a844678282119c3588b55178a120c465886711862c8c3f087e918a60f2457446b1a12e325417c8a291a6e31dc3f58ef31baa306464b94a70fca393435844678c6600d43979097192a0be40a08a21153a2cf45dd8bc5160e5a844338c7717f62c8c07f84671fe1288684b8a590906232c46187e919ee325c447879915ea2ce493b944f0e7115e60a0814d010e0d7417c867d109a39743f68b53169e29f451a89e916b22d5c5aa82af0fd63bcc39a8c771baa529c2bc8e4d0c711fb62178dc6855f325484b834718ee29243f68a9d17762c1c7208867209618e431b82af16451fb684b8c950fd63bcc60c94a7192e1f94726863910ce524458f837526191f9664b8df30f3635cc103883504ea0b5c1978c1f12d2))) (q (q (ReplayFast.packedGroup 6 0x2d54591922928121df4b4484f30e3a11448b590c90f021fdc54a84f924491e06a5392248e3b2f4c01a80870282538c46188231ff636ccb05874f042e08e46ca8b068adb0d2c524433b90523c1c524833b288a00cc63b834b17a62d543f08bbb2d12107420d95b107762a521a5c88107c22ca219dc7a316fd00c6018856d0676337ca8f433b806215b49c68035010e05040188867272a232c414938b0ada1cbc1a585c9094258f4ae6833b16fe282454e8baf16460d7438e845128ea2ba467b879918720eec52f862305e6390405e94d28e3b172446187e90bce36d4a53875701562ffa19dd5cd10521fac60c8a29067632541f08ffd163e0eec3f2433b962e59fc19d456d919611ec21788a31da230e21a5d2a72176029ca2b90cf0022003c00995cd07c227ea018c86700610d1e8b88ed485f7012c1a542af85ca0b32018c03500621cbc157922b17ad0abe0188b2717a200d439782af05f50c7e11f83cf06c90bee585803517060c7c5df8035068e2e0a157cb95006a2e0c5d9904b17921cbc1f4867d06ba0abc9c08aed05f636ac5b742af90522a945088bbf1d6e43ec6b980fd018e241c42480b28063225401a8031055e2dfc5048a55153a2ebc5c88b5516462f3c9148bc51fee002c583904b0efa48ac59e87831c6e37b45dd825f2bed0abe01882af172648aca8942af80621c742b6814101a60abc5148d370f023254019835d0fce3fdc4478a7915ea1e0c52c8fc32d022ce23c1c8c72cd11c76018871d24562c9238ec0310e3a1e065f283991fee2d5a38ec08700621e841578a4900661df41ae8c952cfe1c745ab8a7d1fee505c5fd8af714422d4238ec77d06ba325401a87810eae529c629922b07d219f45508aeb17f631445ff893f06f202ac2288783161210d489d8c9d1dca1c723c1d04b2b811e069158aa10e3e2c2421a8aa10e3e2c243be835d192a2fbc3c1878101ee2b2c3da82570ea6314457584e9079e13f41b2823f17791ed607e80f7123e24ac64a875b0a6e14c431a8a6f20fa0834068968512a91c7e3be835d192a412c5f787830e3e09741ba8d448e3f32543ad86350e3d1e869158bc6855f00d45c0922b1a9d00c601a803116fe282452a8a9d175e2e445aa8b2324522f141ae877d055e2cf422983df1a620ddc9138da122d62a1c0018cfa8efb14e46d842af87d22f145aa8baf112a229433e82af0b5b097c22d8376855f0d7454e8a552cf100c601a80312a260abc0198a291a6e0f842b6c88f16210f863f58c9718ee529c60c8ef3192a0d7412f8c5117f618e44a78e4d0f3637ccb5087ca855f27c45428a3d16f22df45988b49162e1fac1ef80810d8222ca018c829006a021c0188b751632497c5c78c5315be306412f83e10b920abc57e856d047e0ada2b6cdd510522e34992879b1be634cc27e87cb0a76263c4a942af969620a492f8b8f171600d45ba80371b7a0e645208a8913ea3f0c1578fd687c3354495342af83b611747f881b70e1900de19587a1106900c60188037006a0abc1a3cc0312e10abe21a8b7916fa2d2458b8c191e3a08fc2b6403780620d3c41480350f6a00cc64a803716a62c4c5a887eb1832097c3f24037806a0d3c41487b5086a0abc2e4803707322f9c7fe8dd9163d00de64a882914920d3c1a38ef30fd6306401b8ffd163e1cec1dd8d97106a47841959182806f1fac64b8c19294e37541ae93811b7a097c6c38bfb006e39321a3cbb9063f37cc10b82b7984e14fa157cc950cfa292444a8087063e35443f58dd5183231dc85d9053192e361c1cc8c531b7a097c15b9023006f253c7134031806e1cd41578c95006629240188b5314fa2c4c77987eb294e306463b825f14750c7e6a880a680632f9401b82af149200cc64a873507d2021c452831f0b9200c464b834707c22c145798ef31baa529c60c825f14690f868b58c970b9232541f08b21294e5a2419b879f0f4230dcb4a43e1a2d6325c64a835d1bd60cdc8ca879f1eca018441b84b1130a1c2431083032d190d1e64b8c9507c20d741a3904b0c462c1406294a717fe30621f0cc9716423bcca538c19060a393431c81b50b590d1e64b8c9506ba116c5fd83370f3e3dba19bcc97192a20d4419916d1ec900c604380370e6a0abc0198a49063e172464a88290fd61fc468b8a9916423554825877d066e2b9c0188dab16d100c68258d55192a35bc0188f651fe23e6c31a90a0866f276c19b40318aa235bc19584a700610c7e64a8d51217600440078013014e40ac4d28ef30fd63754a538c1918ee097c1f042af905200d45be8b1727024fa46d58adc806f00d4414867d0f4600dc5a982af1a1e2c4a01bc03517ca00cc33e8a491906225404380370b9226c41a38c97063e2ee458f8b031de63754a538c1908b60f8662883e0863f20a43cd8d33106a0c9c6bf831e868f0c243f583469363276415b8bb924022c7a15bc9d922d60fa46f98d731362457c03e86c5056e56fa01bc0371aa305ec2478699220900de85d9053014e40ac1ae88210fd6412c01b47a390522df45a48b170f46343e3f5967a99733d0c41b4beb842e09f255dc91f182e03f41944a8788a6368480486f4936337cc8af879b0e7e35cc4ec916b006e30843f8900917f500de3cd9335213620d2019c037006618ec520497983c62aea423c48f275a395241dc50318c6189410b86b1817a) (ReplayFast.packedGroup 6 0x50ec0bc80d30a9e4eec001814101a600c46d28087092a43fc34481a908a2210401a80330a662c4c58e8a7516422c945888b1f0efa34947ab8b150fda37240a78ad500821bd41968255050114ce01a80310282210400180d31b4a021c87f868908a2229433e84b50a662d5c5a98b511a4a2d1ca3a87ed15b114ce33e88a5006a000c01881411b4a210425a8087092a43fc64a803301a61a240d48451112a1dec1cc916b13b214cc1bb867110822f1c64a8087092a06a433e88b507f2486c12c826c896b12d45d64533966e2cec59f8b390efa34947ab8f65165e1fb46e48ad70082095c14043298e1220da0bcc1410062051c6d280870006125487f86890b0e06a4a1d8451108200d44f88a8516f22d245988b170732034c2a78b7d1c6e0de49d0825f04ba03f44c18a6f0d82314427484f30eee0ca20a3c03102823694420889500061dec01a8087114a19f44618dcf01a6167c2a7819d035205e4102835f277600cc1fc859316262c745928b11163e349458a81470fda14cc57984552a35164e33e8035000600c40a088411b4a373c043859f033a06a44618179040a034c2a7835f277600cc1fc8d1118d2229425a859316ae2d446928b470afe051c3f6804117ca587457b45938cfa229401a8003006205046d288411b9e034c2cf854f010e06740d488c302f208141af93bb00660fe425a88950ef60e642c9867108a62762338c3990efa32542b6837707be097c3a986f30c6d164e4208dcf0b3e153c0698da5006a2cfc59c8d25165e051c3f693d3117d15b6229845b2cf112d65a786710e520e6438f43f9992a2a645a98b3b16424fcc5dc839922d63d5cae382d386f203f44828589128605a4169435f8b0e27c45428b7916922df45988b170732114c1bb93a106f2097c07e898314de1b0470184e909e63ddc194cb7b0fda13dc5af41798352034c138808b015605e434d889f247e1b2c4e68be719060d7c3118621017a02ec1b580ed020e18ec194930122b24ccc1bc84e306f6585c5ff93f286bf2d245be8b31162e114cb3e93a1020e0a8c152814b03a106766ef90bb243e515c0078011219e029c044801b12f600bc4d2839922d634c471b83790efa0d7412f80fd07be33ec54340038062021c0a08035000612d40ce854a800700c40438141006a164c43380031d1e067640d859d0d1236cc0ba96d0800700c40a0819d117a000c2ce8c4d0f2d000e0ce848f08f6114401a8593010e00c41fc90bb001e004c00890cf014e577c427897b005e26941af86c1108e188c3c087f700050d7e2478a9f006a0fe423d95df0c4213cc1cc845122d6188c007801100262694017897b1052002cb38856d20aa30ca0cec031033a206c77690f9187e57220cec5930282538c0189633006a021ca2b90bb0026004486780a70a9e25ec01789a5109e1b14360819d0fd22044657801b0c4213cc31194a71b7a02f41af87350f4202242bc961920561f1c789842906ce1d243bc83cb137d1e866de94a70c4618843d080c519ba53223d0d4a721121b043628f870f02116c726435f806a515c31090890c462a7c619911106be3c2c20e8336833b58cc54f819d187e1ad21afc03528ae2a7c1f48c332222328c819835f1131164e01884b5999230e419dc8b51c9d00c625a886700620cea1a5d69102ff083c138403180620e8401a8141006205fc745847b29c6021c1a587a10b26525c00588d51186205c3e587b50fa21d223dac47b11aa230c3f480350f6a10a460283fb02ea298c8de47cb806a1f7a3dacc950c424c8c3be961711022c8c5dd8b0706ba1d5c27e8c3717fd164e23d808702822ec446a88c3102e164c86747a1806a00c40bf81411d160d2c23d94e30942021c52487a10f6a10a460283fb02ea46f411c824105991ed64408c950c4651146fb80330efa585c59180cf018e297c1c9835d25ba18d43aa875b0fee09747f787a38f62107c44c47a190523c1ca4d862311024c8c44c877d16462eec0c8835d0776328c28282dd15290d2e23d8087028229845da8bd317960d2c5ec88d51186205c54f859382f644146f785930d111e0e58c839315f91c7659283931611162648b8d2f12022aec07e90c28af3412c61b968f0c4105fe0bf84b580624c5a19dc031271d05fe4338031271e00c41d080312d8200c419d9499001615e425a817f293222940198589149218841ae961711022f143be83990c4602f464a9099160e16b438e471f84be0dda38ec3990e6a2fec491890912fe26e440694a71b7a240407e8cdd06f6142412b85a915d208fca15458997a616245e54003873245ac1ae877d192a2fec49692251892000c002930f01a116265da8aa9006616242288623073245ac3be835d2cfe2fec4968c95244a312400194a70e3e03422c4c7d11bb905fe25a96c1288a19f4019817f0732325463b8a490c42188c4408a9d177642647ab90fd0a0642542c4858da2d615b22c4c39921fa3d5c54e862306ba116c8118a95132a03142c6417f873200cc64a944507d205045548bb517a62f043be835d1ae659fc5fd891f1442286c586858902fe11448b584ab2b7e0b5c3d3873a82ff024c4cc8bd302fe28ca2c4c08702822a7c2c4817b003237ba2b6cf5721fa241c4988379189203f4068433b80624e3c01883a1006a00c441488f706763a2ca228033192a15b454e8baf17a6)) (q (ReplayFast.packedGroup 6 0xc5c2928bc51722219c591827907320ccc5e7835f0f620e821afcbc5179e00d45bf8b91073212842e4853307f21ebc44b835f0c464adc22e849315290d7e8b5837704be0d7a299cbc5179e0e6444a8f07074114b6a2880028667000c00583328517219413c889505164e3a292c013001e00444fd44b595b20ecc55c428b8006235c13c828b06262f1425a8867245112d601a8b7f1722000c4698bcf11ae2d542e4889507f23c1c3d887af112e188c95b849306be21d224ad4a70a11124e05e8b5523ce3f0c0c68ac9160e46dc208c3cf24750fe65c88875074300d45bf85c922c22a745048899083a106c1af916d09f220e4251930c86bf2a7452a8a091a5e2a5407f90d88627220413c428b800609e410483130e3509e643282cb271e082414582cb000609e40058317153e0cce307881710b6214c1779450862f000c189c48f18a909e601a8b8500061b7c13c847b2716230ca718a9f0d1a5144310927109e60fec15e8ffa8517000c46988d71192219413ccbd917a62f2c3f58b5b172e1d545308a151552000c383867d0fc61d5c29b85392cfe361c912845d125108261048f2b04f2082400186df091a230c18b83fb080a206444a88990f323c1c19983a284130824165938e841309e400186df091a230c432886710320b2c9c18bdd04e62f4c0018bcb16522e5c40c8bd914c200d45c287e905f21c1c9908ef30eaa14e41458f0704122f043a189c3106a12846b982d70c060cbc4b7899e8517000c36f80950a4a3ccc04694510a1e0a2a165c68f000509e643288670006232498b800311924e3c4588278841332545548bd317962d6c5ec8bc1138637ec6998c77073235cc4e9820884f3000c46483a104f21234165831307f60d7c1efd0f907450d7e0018333a8a20bc453d427984f2000c46988c91e0e123416583131d920fea165c48d0006514453d82b91c1d09e601a80030e0e234c46b88c91d162aa450a8bd316522f2c5ad8bd927064c8477987eb0eaa14e44e9827928a21884279828a84f32f4c1cc8a6115522f044e18d730413180c86c899883d30e4c92a904b1eae1df41ae8c22837707b45094003806a03a40014179a8c222ea0b7c17b1bdd05063e988568163476458b400390ca000a018d4b71759000e01a800300621cba043d4b10c4100c60018031010e0504058881b028f167413c87972636005416540b190ce051c0018d3f010e00c40018147016205e41049411006a00c4001814702f202c41048141010e06ec24990d3110a09b406984a1006a28c453c8b11243e2cfc0d4862109e6477405e83330fd23ac43a48c611e6251d40b781e915ae074478480ed1fe22bd2199c62109e628c44f287351b7a529c2bc8af50e9a08fc91142098282021c06980350376124c39a8b29153e27cc1368c2d04121fa4630833284132ed43be8b29142a2aa4a53820926190cce2498bb517b21df45948a1515521fdc5f788ff01da03dc31a8acf0eb607b462881d109c25a9a104cbd9294e2ed43be8b2916862984554846519ba393447f40b1806205e401a81470006050433e8d3f0376034c2498209176a2d6c5a18b29073202c2104c885165a2c441cc862109e61d2482a874d0f32288a0bcc867006a051c00180310ef6021c452867d02f20824242942113e5082600181471a7e00d40a38141006219f445280870ef6000c0bc826d066612841048885006a000c0a384930282034c018877b0cfa2f6459482fb185632bc50042fb8fee59ea104cb430412188a136c8d529f5082659c8dad167e064420841799a7e124c0dd82091b7606ec0bc80b10732319a058cc9518ce00cc3be835d08a638dc4ec916b06f2097c12e8bfb01fa24fc0588fee841312d458e4179966e27945188a7916862c4490f8b390352188c310850521fa1df4104817908b62fec48f8c21143641f47858996841340ccb38417993ca29e45a18b1116720e642c68622828f00c400181470282206c6d2859d1b9e219c849414790ce051c0018b330062050458c8179272a2d2c0698f911a122bf40cec21727b105e60018147010e4a9c01a8b75006205044208b8d01a605e4228848521fe50ec8d3854f188e2d843f6868882f3051c5c681410062000c5c58b19006a21045c98b8f01a62ccc5ba8da516960e64229927b02f2153c6238b611b361fb457e82091b9d05e62cf8dcf0fd231bc1ef414790ce00c40a08841000600d404381470fd2034c0bc93950f8a3424ab887490d9613cc31f850f0f2a06740d48621162e2df46de835e82f300c46d28031028221040a38087000605e401980d30fd21dec452867d04da2c4c58e8a7516422c9458890bb163e1df466e875703522c5412587550a4e0fe422a83bb04aa2b5424a838b05f64a2a24ac7ad1eae529c3be8c951a3245acb4a90010c450fe60a0803107be2c7458f8f5703522c9453a8c9500662fec491891f12b6286c24a83af07f1125601a8ad504c21fb41028e2101150fe61968d9709661eb40f08c2087bf300c52b426d992a225425a835d07be09b453e8b5716a62d443be8dbd294e1d5c12f8c511eae370a136c895192a12d41ef835d0732114c71b89d90ce209b412c83f884db2f1c296826c87bf0d7453c8b3b165a1df4a53856d244905e601a87e913e22a1451e8b31162e2df43aa853907be36945a44147800600c40438141028e) (q (ReplayFast.packedGroup 6 0xe1c1548339096e13342658e9302a23ab432c81071a3e10f4435810900761504970443d80960f541b383870552132c0a8833919de3c242148369046212dc2668e931d5a041c68f865910ce047c00b86411e4a36e2083c659021a041c0e6886b0076000c46192e10fd2149c7808dfa870f0e1c1ea836904621bca1c3c3d506d20a141188367087a10ec2148f0919de437402581f903da12e42678e93070e055c81786590c8e0254134831b10d61b7e00186fd1185191e467827100ce219c30386470afe17ac36f46479a22171491793a2870f012c09d838704e2025418d85c10b7a191c2a78017023d1bce1ea8367087610a4467843d19de012c0a8838704e20c6c36fc5bb271d19061ea86df06ce10ec2148cef21ba012c1a28339099a132c0078e9319fe054475686070c8219ac2bf87ed0b8a48bc9c746df820e07b475f46db875646d2035c621049e1c2c279806a8ce3085c39e45e18bc217b439945938a3632922c6c7650cc6485a2bcc7070adb2e647a58d208acb236c24dc8a307c31a8c632433387a2032200ecbdb16ba078c3838bcd16560e5c532849b11ea00741998b87019a0f84587921b17a90cce664833289371c1c31986950935152e4308b98892b2cac5a2863308a61cc2169cf310e9e090411c922f059f16e403a42cb8d2a1a7c59a86bd166d082609a8648823b0b2c08e8003059d047616982090006047451b932c823b000c996833305a60474104427980961da49f0411d80060474a6a8b2a823b047413c93bd110e3a5457483f52b4909e608e800314ca2f545db8b8704f2009c5e68c530eae0f84578824b1732322437886ed06724aca13cc0030925047624a86b7277a221ca768a0907ea51545e2845104f22e4437886ed023a149224ac6b70942000c5328bd5176e2e1c9e88b0f179a59fc385870d0bf2347424a453386ba2e6224ac3f913ce033c0c78358892754d45e643f9835e06b41bc4333800656f2169c003265a0824001868f059e000c4e786950006009c25086b705a60fd44438b7f1412295454e8baf1646051c5e2842f18a609e45748b910de21bb417d875728aa1494125845108da0ce41998b070792327426a82a919de04fc73343339f6a43ec8258c1f19710b4e0018bcd14ca2cac5ea8bb71f2a2e1ca9a8c530f3615443aa83e11be64cd42fc83bb275220d427e82d7065e395c29d42cb80064e62104c003059e082400193a305a61adc16542d3800623d446093be8413000c167820927450b3e9d38bda84131adc10482cb8db639e435b8003179a28645568b2b173254d413cc7551b0e1d5a104c6b700061a541048e791655082635b8003041218cc73c86b700062f345c38a19155a2f545ae8bc3176e4ea4a9a8920841339e45e68b8714ca2f545db83e11731051e9de8bd4806b2e1ca758bc2800700d407480030412051c13c83f90d1e501a13cc14705962f7413c944c85130e5c5664279828e0824426854a828f082400186df04f2025440d83f9028d09e6104833305a6000c36f82cb04f20b3c2498495102209b4ae28288892b000c36f82cb09260b3c1d095f52989124e5ec89f304d909e6104833305a6124c00186df04f2034ca62881128a21f0c77d88548927000c36f820906660b2c13c80d305a6219438388a50cfa2f645548a6110ce2f2c5a18b9716b62ca4a4788110732230ca1d854f1a6235d484f8acf01fe097c63b8ee10dae4d2213cc2cb0006219c13c88110cda5142169c20906660b4a1afc2410e950b4e24a888500061b7c33e80351052124c06982cb10ca219c16982cf092a2cc44f28a3114f22ccc59d8b11243e06a424281f12b8a51443f482d1294e36f4299835f0716338c19f84dc86bf0d7c2c44533a2ce18846d684f324821d2224ac0030dbe219424a8493059600d45c2886717962d0c5cb8b5b165227cc46187e9103a1a3454f81a903e25144299838b0ac914ce1688dbd294e298450a8aa906be16247e28b0d251e136c19f852d98a62bba24ac2cb0926128400180350cfa219c169449390520b2c001886704f21a344e3433384120ccc8ff800287f3167440d80030dbe3174a2886892c064e6a1d0c013278d0cce433833286bf45b418988328667000c46488d711a6082413c958d006a000c46988d7119209e433e886505a71c1c45282d32042362c44283990e0e22944f28a3114f22ccc59d8c7706660ddc1bc930d04be03fc29b86d70c6d0cce59d80a507322ccc53c8a3118ee1c1c452845d08b6247c36b890b0c72348431b94af27ca30ec02383750a4e19ac199944b1b4e2b5c60190bc866756c450d8f0a85a72ca45e58b9716b62e145548a1514c22d0c229839922d6427c1bc825f04ba03fc07e8a6f0c6e1b5c80491bb294e0b4c189c5b30c4109e601a884d291257d454f94570026003c0538089217626944bd802f00360e6443292a718ee0c4c3d487af0c42225c95b831708a2117413c8bfb0fd225fc66e8494862f4c34255882d294d0c4e63b839900061c1c8b0831308a2117413c891f0fd226644198cdd22da180a189d0c706ee43241bc825d01fe03f47f74279800651441608d14841308245e882cb2629082613c889504124e3a145c23d18bd0826432828b062e09e444a820900061b7c01a83130a4a0ccc5aa847b1186538c296842b07f6502415e84f31ff50cce189828b0412) (ReplayFast.packedGroup 6 0x518431786ac83f7456c0498f470e6606840fd4823817a038c3f6c623170d1f9687c81a70fc91f9e87c81a70e9e1f962e184ed2b2601d23f0c0030fbf219c58d47d1951a000c55647cb8d861ae43dacb2b00062c6a3d0c889165516662cc8b548eef1ddc5674781969e2c745618d31166d1dde594914317c11d3673b8b868e8710041fd81c720591cbe7f08f2129451ca67818b888e3f2c6c22f8b4c8e372afc5c58da316951c0e79083768dfb2d7458791a317c11bce4458b3f196e2cea320c88711122e822dacf4d0ae73d7c5a2456ba97a01d2295ca571ba2580a267c7ab239d132e3e68d6289772cac6f38bcc8973381c5e644b7848201d224fc7cf25e50e1e295852f17f90e16271853a86971cec41a91e105ae09d4955430d97f22e6a142c88917450526371929c828f228c21b8d62828743e494341379ada189208fc1cd01e9041eb5196a480cb01d43ec8e6c807b0d2c01e866507aa012c052843f020e01943b485730ad6047c25c807501ae050c11d84bb061a133ca9095ca823f0f54677843f07aa050c08f833909aa0c6418e831508ee120c1508217247e051a08fc0d7061a275c0a1843f07aa047c09b8365070a024c41282170526135423c8147180e16543c74147828e12dc9e74137828610fc1ea81490526135405e843f07aa0a4c26f88cb093e188c148411fa8c60a4c26a847f1942004a032c0a5087e0d2c01e86590cca19bc03283d50096047c19f833900ea190406b8143061a275c09b8149050a0e14435847f07110e16465848509b1047e05283d519de0d2cb48823b00ea08c41ea804b0552029421f803d01ae050ca4184cb023e04da083c34b007a1994335876f19be32b485c85bf0d5902961ea80a5017a00f4337866b00ca19641a58ebf03a607b408380d32c7e0e1c1c281830b4b10a41b34387972e32045d343858e1a3d2c4418c931dfd04de28580130a8204da052c03d0cca02941c1c6231709029631182910149047e142811f04e10d2e03283d501be07cc75f411f88fe4be205ac3d500960d2c154403d80ca012c1ea815701ae0e0c14c81ed007a047c1c380b503a6038c05e85a519e60e1406d80d318f6456a1c3c6490a86567201ec38300ca4a7405a804b07aa01940ab80e3017a169467983870006036c069803d067e01d4303858509e61ca201ec065009633cc1ea815701c6036c06980d70b4a0aa4b48820f007a08ec2a092e100e90e1e05a80650532074c02583d502ae038c05e8cf3070b0e1cb1f870d0c462dd45bb8635049d0e0e05a80650532074c0258cf30d6e1c34b1f411f8462482c00840f58dfa000c38140b5816a019402583d502ae035c07185a5061a275c14c81ed0a82004c21f80f50906131c23b810b9cea4efa07ac0650532012c1ea815701ae038c2d2830d13ae07b42a0801311f60ce42a1843f01ea232c46e886a816b012c1ea806502ae035c07185a5061a275c21f86f32c2201d2032c3d50096019408f87690ee2034c05a92bf021616941c1843f061a00ec2a18cef06ca04cc11d829300ea135428585b5070a15f2323c5c70d5916d605a810f0216047c3b880d300ca16940c0811107aa012c43285b506720c6415084bb046201d401d850b0b2a54322dacd1f093e1514214840105820b2403a803b0a163be22d2c3d501be10f60f98eac870b4ecc27885b50bb616921c1c0b5023e1dc4069810990ca48b205ac11f07aa02d408681090c8e1c6c05e80df02660e141c1871f087a13cc43387298c4a394a38fc60b0c22347c23e84ce887b012c1ea8065023e02d408486470e36037c099838501da15f4293886708790e1621f946305260e1426a4383816a047c3b880d301da219c1c1471b816a191c08f877101a6019407683d500963ab497481d303f20e1a37ace6b1709191e0328646816b019405a864781c618c42e18f08816b047c3b880d300ca03b41ea804b016a38440e981f9026633bc1c3d63f0c8e58fc1c39263172d0e1e31d85270c423a043894383a8f23d2c31c40d38006009a05ac11f00ca03b41ea804b039607b40e68ead017a037c2678073016a149c2b480d31ac6391c21e40d38c462dd41488b7901a60e1a05ac1cb099e0e0c05a86f38a161bca1c1c1cb099e1da41c186f38b7e15f2323cb75070f37d45bb438380323402186c231087e4cba08fc06507aa012c08f8093021e04340f6966719fe0c3400c8a9a861b01941ea811f03da3ab406f810f021a012c049915b061a08ec2df8074823f041c03283d50096038c06b80df02660e1c05a83830b0215042a18d1f023e0ce4a9c4387803208c488c8c8d00220e1c2a28a96870702d4285928f00ea0cfc1c144cfa51e326c03a41378c0e15fa032c13707aa01941b3413b8d72297a035c6b900d50196032800300960f5409b86470276196433580ed080a10fc21486f3099e0d1446a8cf51506334424280848de7000c3b784cf9b5a2e5c5da8df5174d01961ea81370cb219ac07684cf06da10fc21480648c8f058c3b4966680cb592478780648c830f5467744cf847e085c32c81370cd603b41ea8cef099e1dbc08344cfa8f2592431c80651cde56e49a8438389960aa426a838304e1132e04a809106720aa404284d489734a3c96c8074896f37cca8f443d8c7651e21c3c03b023e08c413382a6820f0f54025836719de0da478484290462))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0088013132e4aca013c92d28b6009c512802f01120ebc00d91cb256500be00d92b3004e2894496945b00260044007802f142e275c81583a9007242ec62988a9188900e600780110026006c9598889137606240178a17007226f434c961a8313006c1ec40398036507a017d3090037000c54788bd00260044007802f138224b4a2d8027144a006c81583a9044e34a41ab8799080a228c4658ecf0112095c80284a304f9006e0018a8f00362744490401b8036219c01c403f9192126a01cc92d004e289400780130022275c04490bb148e26f421a853f1b82130a00dc0130022003c01789c1004e289449689d70112000c01f8039042e56ec122873d0e7601cc22284f30b423614451801b0eea23243cd90cf0c3614942bf87932cd61fa4294402f804e2894496945b00260044007802f145e241450b81891d9e0e7412b8623017a090c4eb84350a7e022410b827d065a37f41d042438022004c007802f145e000c54780270c4213cc4828a17111a14943e282950e9e16840398242852b1f1482841898022004c0078003125104ee3fb8188805f00bc4828a9e805f009c51280130022003c01780891d9e291c4de813b1cd214949c09267074104ee009800f0022127cb358003151e23244d8402f8026003c0088027144a33f48d4801b0a4a1fac62988fa804f009c45f8a9e804f0044009800f02764acc0018a8f0efe04ec95980130022003c0018027145e1a9c2d08d65151e5a74490402782764acc7678013001e004401389bd02764acc0018891151d009e009802f2056009c044864f02764acc0018a8f0022003c31180bd0c420a544e085032cd6220c50b8435279a404c61d8da30dc90a56815813b2566000c547823f0a7e22f2017c027011224b4a2d83990c9e04ec9598003151e187c2af80110026003c4d2803912f600bc68f834f1106223450b85251176029c00d8623186e188468e80cf09e6404c802919504be09748a992a72216414c3e287490e9e1da414a966b270e36bc32a90ce9177204400187bf1175193e09d92b30026004400788fb0c9e24b4a2d802701120e642af84ab095a06c4311818d03a602f40088013001e269401c897b005e347c1bb83791cbe02b40919013014e054412e83cf205646544b7464f925a516c01380890732188c05e80110026003c45f8a170abe26944bd802f0322193c1bb8379036e02b4053825f04ba25be7f785d518e91b9695386e5219d193e202855f004e0224168841505b240ac25893cd2026078c6b190ce8abf04ec95989a102764acc0088013001e22fc50b8003151e11440138089134a25ec017855f137a3b3c22d845d111a14940538c710c9e2324867824f1bea1ae46c3853703121d5a327c13b2566029c76784cb0c6604ec9598003151e004c008800f134a25ec86780f5049e1ae44618d870c9d132e26581468abf04ec959802710ce157a45fc13b120a4aca09dd3050022003c009813b1f9e433a09dc8870a4a003c0088013111226ec09d88a527f64c14269c7e910ea30e209dd305004e04ec015c8a50026004400793fb115e22244438451005626ea09dc8a50026004400786c30d7a4a9c4dd8869093a21fc50b888b110e26f4015d5b70a49009e009800f002204ec4dd892d00564acc0098011001e009c43f8a1718720cfc34a8971145d04ee45f802b814e04ec4df966b1a3e019c01590bb00062a3c4b790cf138e347c0098011001e00e414c83d502a21994261c0bd13dd04ee4df966b1a3e019c01590bb00062a3c4b790cf125a516c0098011001e269401c897b1386404c01e83d520560e4c09d80bd06b6219410b92a701ea0a841278df518e2130c269853718a2193c461413b8026004400789bf2cd600f481581f31a3e019c01590bb12de433c496945b134a25ec01789cf138240bc09d9363145e1dbc95381e905f6006a4e1d0bb00062a3c4e190ce939f347c033802b2176000c547896f219e1da409d89c7a026270e8cc89a08277347c033802b2176000c547896f219e12840098011001e26944bd802f007a02d40f9902f26c60d1451792a70276006a4dfc003151e25bc4d8d0cf1c0e268643292a692df25bc0098011001e265e43f8889142e1a3c4dd46e58022004c007803f1a3e194cacf86e50c91263e30b876f0b0525be9598003151e004c008800f110622344b7498398e214c472d497180260044007803900ce0aa4152838b07920f5410b902b1b7e404a4b7ca1703ba14924aac69501d124b642f92b312aa004c008800f12de24b450b496f90be4c224aac95510be4aca4aac0e922ed24b634a917691ff19a447f49298efe2a3a490c88d0a492416001918c91ff1dac87646e5951e2224372449f8d3e127a45fc8892565127e24f88be91f7219c51348bf811e022c046851b117e4a9c00d90cf134a25ec01786951aca1a9c54782d12c821f6c4d086b90eca1d3c053866528b6085c120901320561c34557870b03b217fc36d824f1e8634bc29b9692917f193435389a0917b220c54f48bb9a0e1e3a0c4c70b0e1a40ec5fd85ff127e26540c488b38b1619fa43ac06f058248fa42dc8e11ddd21463e491d0909f117c1bc88af01da1adc3aa85270c912136333804b1d260f6c87080930122456c4288a8302ff05fc15547778eee2e5a424ca3f139a0a82423c43f0f9e4822420c5c306d6) (ReplayFast.packedGroup 6 0x2c3c2bc8201170e218443186632d52236446e858b003a012c87080930ce500761008b870cc61dc40858b0f2d5223745ae88d910c62cac4308b990af22edc5688333003a12522c5c10b01910cce5db8b9923322ea2100c3330c3e03a430f88610ee2042c58785791e9608045ae88dd1d2643a2085c77107a205e45a2810b10fa198c2c5410b90c2236c46c85bd170e218c331889f021516f60bc8b450c3e162e0748f608403187c250886117321dc4587857928d63a4c46c8de50cde012c3b893871d82005c10080930a9e16f22bcc8db0cd25aa21a5d0fb0f5a0d2a24dc3e10a4906560bc922c81cf218407486ab01ce23140bc819528da15e473b419581d21aac07388c502f206548f78afe832b218c2c580e90d56039c44f88c511b2265c18681950ef6126c2d5c5ab16c50f6e20083fb038e12720cac3db0ee2012c33786730126025424e8e11032a0ff2339c87b22b5162e431858a8b5722245b9458b81d21aac07388c50e9a03a435580e7118a1e84074899701ce1aac46c88c51e96162c5a68ba908be130c5cf458b81d21aac07388c524d603a44cb80e70d5623143fc83e901d2039c35588d9118a0c3431084f3209630dc64a8f4b113e226c0bc8889155a2f6c5ea8673082a162c33f815d138e14cc0b38943120e16a47ab86ad178601bc61a458b8b56139469789930b1617e46c84673955a29941c68623010e23e45e182170ece3422073c9ef10c621840738b1d171628947498b651a422eb2073c9fd01d21aac0bc89ef01ce21843b688631436429c07486ab02f219cc7d98afc8ce703a435581790ce62acc8a1963a8ce703a43558c3b1582222487496a90ce628043df88111146214c309926e943703a44f788611d26217c50d47a18f422c6a50dd34311122d8c5c48d21173d27f60748b7710be22245c347f991122d722bcc8891445039e43080e7143603a435581790af23a4c43190a68af3039c83180e713de27f469087f881cf286c4f780e90d56289c749886101ce15e45b1888910be2dca2bcc579188e407a2bcc76710be1dfc24dc49b0af2221c5d08a2f91122f52513c861143627bc07486ab02f2289c5598ac11112217c8744a29abda188c3cc8e05010d289e61d8d1d15f9126624c88a2944b310c5c54a2395fe34745604a21891e123400746f98df2003a50dc0e913de286c5c0886116be2ddc5bc8d9316e9286e749886310c22af458b8c3b16e927be42f89ee942f22345aa4a13911a2f3a500c88d159127ee5db8b5d17b627ce300911293df03a47d649d7910e2e824cbc0e90d560f5c2178ef111ba171c94b86ad08a211ec0d084df068a126c4cb8ba91f5a130a4cbc0e90d56237477885c7085e4a5c23d8fad132e048407486ab02f2237477885c7085e4a5c228847b07ae1ab40d084df068a126c261946c932f03a435588dd1de2171c217929708f6265c4448ad0932f0a4407486ab11ba3bc42e3842f252e11ec74980e91de22224446899719cd274e4448bcc93a31a5c07449cf87fa3b440cd8074939703a491641fd9d4e07f24e3c2c9080100be2428483005d270e179824493832d9435e8b72937f11e41fd4315a4420c544dec479001d26ee14984de936301d4356833f2c0902365ce8ba11be62e8a045c08b0119023e1e48f3f251e15aa046c08f011a003a4d2d27108f2136a4d0c1f90cd60a620bfc76d0cce218c027817f0551265e5b98d130f323bc4916498f91c6322c26c497b911622445cc8003171125c6314931c92df0b8c1a4492d8cd6012c4c7492991162244490cb5d00062d3213cc3cf04f124161ea8c9e91f71da484348bf828e22f635287d891770f3443bc8e910f91dfe3e286ff8e92170c60e46e5965e22445b145258d4a39d2121cf4d0191042e42f810b1aca01cc87b861b04860d94a5e82f3009a228c437915a84873594039861b220621cc8ad410b8a4a359406e810b048649f411a8365079a1a547a586e510e2228a372c7cd1cf254ba085c52501ca43dc28685411aca042c1b294bd05e60134451886f0b01042e28681792206160443b810a8a4b43dc0bc836706d61a5431891031aca1aa4286924d046a21dc12190430126060ca8142cd812a12720bcc17912aa231446d82cd10c6149232ac4351f4601bc03986ac8c9f22245c4452590c249b47a5830d29b614942afc889163514968a184d391122b02261c8af11121fcc5d1449f8c8243cc5d4449b979a0f664448b9e82f30f644aa817887b310d445185c7007200541d08e7500ea30f405b924c874301bc4e54179886a228c2e38039185e0ba46b2807502f2069410886fe859b10d41e990e506ca0d9c07480df01ae06241728075059a0b862e388a2859b10d41e9836701be439407480d703120d9410882e511ba231443182e101220b34603824300ea024c46c85951b890b860c093a5093a0ff2121c08f011a022c4964189886a49cc89d40a79e8e16f2044c889169900e621a88a318f21f643ed819b28c208e47d1402b9582224455b402796ce1e6c5b5400f801e029a00dc35b06ae0644170917e80230d5c39d873d06b6064417091da801f006c959800f1156004400d92b300564c12008c00f003622a4959400f8026003c0088027144e00e443492a680730044009800f00364acc44589bd111226ec43f8a17110e149401c90cf0d86134c45740398036)) (q (ReplayFast.packedGroup 6 0x18846d780ed09e62dc405d8c008f172aa4530800317c228540c383930f1645e4814870d0e160fe42fc89e698ab05d4100800f034e13423c5c3a508be23e48149005197a12b48ca820703b63f5a33bd54b138e0b2495881cf24e21e5c5ad85e5279202149d78b29042e23e225fcf3102ea12fc0d389c6897f3cc40ba8c8f0f921f1462a808b21f2069425f43819e6205d43e48c610f161a2479881750f8e44a49d2800309a2003c64c8381229e19dc1e6886a98c34424afc4381800640943e38f31225257a40d2836707020b3262ac59d0d12066c0be80750b1e022a0a4c653029106260d28d650d2a03741728188989b10fc45181a52c1e1f641798c070b8e341492486ac986718cc38386b918664d42235c46b1b4222ba621c6370c421c34385830303ca172c4a38c35930e14f2187c30f253d308e5b68bc70e0e18cc7038ba300064d446904be59846217c5f28b649867000c5d14b6597b22d947224c2f91222cfa616c38f1f4d30ae2148ccd2af24a7c26f4c2381d22e8c444885f17b530769328c058d5239d25f2cbdb11121a545d1407f80fa01fc4054bd388f613625b2c0031a69239e071911c87a31db41eb800d11ce0d14331817f012a38e21b4c3d101c64f34a008368958721fc66147778eee2ed255ecaf708be2c3a3e5cb1d0f962c62551cb5d176e3dd45784a399472000c4aa93a2952f2d544438b5c947b3c8c5518bd29473217c24f48d99aca1f6c86a4319863209ba3eac88916c50c964418b28829b0c940a68fb88dff00ac91646cda8662b422d5c87f17510e9e40d881d001d0c460b6840285b722345e24113910e2ea2015c863074e044c188876d0dfe1dac028802b10c2299c16d8ac312aa28e442f85730d9a2cf2089c1130b560c443b5876d16be2b7458b912110c22dd21d3c1130b560c443b5876d10c233f45af8add162e44845ba41138b562df467e8861147a16ac1888b7d005625543b5876d00a21bfc5338a9705b500ae01588d90faa00ac0bc85ab12aa3892015c5ab06221db40158ac315ba2df458b8abd15f63c741d3837b10c23a5a015c955005621840898a97147b217c5e64a2991222cc2015c955005628f2372c891162100ae188876b12aa1b944308955005638044bdc97b166516ae42f83110ed625542d58c4712aa1bfc5144b3d95c22c6c5cf8ba9239a2d3256dc7bf0f2128e65a58b1915be2e3c5238b3282270b6c67e83110ed6255442f82db02263d349a1411392aa0c443b5876d0dfe3bc43df811294532e744448bc293d7222457042db90c22554188876b14522b0c3728a2915860c443b686ff05b628a456183110eda28e44f58b32947328a4561895514722cf459d4a3994522b0c4aa8a39147b2c444488b1a94730c443b6895514522b0c2988d7b147a2b82514c3110ed653cc46c83110ed61db437f8b6514722d9c57c8adb15022d1c58a838f1f8628a25b2c3110ed61bfc62395d693d727ac5a54b3d91222e7a16dcb3905b62ee2561c8d924cd2aee0498091104d2a1e54393be953f2d3422c8b34953702ec0454a8780061c8a188c85f06221efc3eb8c39093d1d7e24284da842716f457041138c82084a01dc11300751c8e6868e3316790c4642f88d911461c8c03986a30d321a9c2df831102f215cc0bc86991e990c4646c886110be3d2c43186ff06223bc47a68bc3170e5374a50962c8623069c18880e708911c8e42f88d91146069c03a8c6524de0bb442e875f0d1e1c8c5434a97971e1b345cf475f91b2217cb37875f0d5a198c543c24310f91d7e34a80da8dff1f3c3af88d90dfd065e21a853f080202dc0cb818894c707e447584de94b31d84b624a55867a120c26e4a3d91222b5a51dcf51147a2b844338a3a9483034c3a44a3d947a000c5788f511ea6093456b8a4114aa4db24e7c5c721f2273a52ac8e124ad290651e8f531ea20e2c52a8a590006093456b8a4115de56dc0018af1110e2ba2520ca3d07163d447a98a4114b321a45718ae115be29544418aef10ce093456b842f15c21ae479b828e947b2b4c1d58f531ea20e2c52c88e311ae28f4577428f89aa0a3c17183fa851f0a3c1a44a59956207e452a84d914b2219c5784a5991162b5c217936c94ab120423a95e315e129060018a3c946b28d46b14a3d90fe2bc251dc88915e128d62208f8e8e43351c390884094671c3476e870a8c8f524c43a85e7140d126632388a2888f111c24c499791ba10fc4cb8e74944f149487c8564944b2bf47aa86c300062c3a0d9c0df036525e64bc8b469447291c5cf4a1d91b6159437584470fb10f861f088c90dd5286e06f83b906cd22f600188c90d590b4e01c87c518f200240d382d28dd722f4451435f8fb60d7a374c6e90dd52806b23836693fb17b407a44b7896e0d924f7c4d909be0c3c1a44997879a19da462c8c501d216842f380e7143923163ca965101ce292a43dc5b90b860a52375c6eb001d197e32f88e52d511fe63a4874b2ca2292c3d0ca070bce1e423a6c813102a003a355c7f52ba220ca166c093059919be5e68b2b15e216f61c78c448b17358427d8c208af31dbc4b844958f7e20543c488131022003c0e390f9092a15e45f0858b0802125a2c5c4792a5515e64088f0f102a1e24409800f038e590a24ac48928290cce3c885e70f2908062439196831f063c4f3410b8a522d7200ec7710216) (q (ReplayFast.packedGroup 6 0x36e26ddcad315e62c1412b8ab315ee413c42f8861157a2bf407b837c9b732af45799475160936de43f93529b6b217c4e54db1ad7e036a6d6c7f7211d36ae18e94729b4b140c2988cdd0ab620ac39c4d9b958203345bb48e7879e239a6c5c75b060e1d526c1c3b921c91be606c81568def1bdc37c49a591d60d144d24d7f81a6214a4d2c6171f81210e001933c83e307c447588430c2a2692304c8d50c1135b60478f09034a1ad26afc6f10dda003a6aec8551dd2209a6a8d3a3000628f223ec47d08fe003a6a7c6e911851d7e0f8875e9a8b1c2c38685b11abd34fe3fa882b27960fb269bc1ab02cd347e4038c849a230efc531490583f223ac48248778c46188461b910c87830f0443b4b438d9257aa0a1c1431809036e42f8f0d168633dc59a869501b5343e5978e071665036e32b80db10be32367a68b44982307e41df84dc8caf28c432b8a8694632d0c64694148caf34445a292311a222d1446480031822358c3518a31167231e432b82e705e2206c3ca87e70b4128c634f8b311a222d1446481dd1a662cfc5968a4515ea219c588838d13ca29e45188fc30a4a195c20287e9103a206c4f183591676487c11080c70eaa271495b81a9099e247c29a8c169823077460888671a222d12608c7071a1e23246084d0f9a3e2d12608c7990f8a2ce469b8b411622343c3df8b3f165a1ce439d8c07030e29e45188a4515ea08a46088b4510ca2cec59986ab1aaa41042d788330fd2195a608ca79146234946088b309a6f217c5a28f4d1a6b1a2c074465780063c0432b8b429a67204432bc6a51ac6195c292484f8fe6213a692cf4d0d2a54aa68fcb371a3354ac688c68f1e99343e1cc81dd165933ee2ec8cfa99ff18046ac8839237633ee180891e99ef22245a24cd19e022d0a661c3450c2e1dbc42e8cb98f7e1f3c3eb8d04994b08f46b14ca19842430c5fd4c9f817a2a6a646c0031e01322636491ae98f706443134c75818e0d6a637c73b0e7208842c54bef860614222a9c5530c410c5e9c4831694c35734b4a434b80be0d2a2a4c0030a912136a50884c94bf22947934a0f80064b8a4d0c00326f11c0e001953e82fb0dbc38140438006010a06ed2151471022e06e808a82e305c4045417782ee022a06ac0d50115036606c808a81af035c04540eb82fa022a05bc0b7011502ae055808a802f005c0754185802e06120c0c0170301046e00b811a802b00540c04117802a045a1d6c3ad224d260e2a286590c910d3656b8b2d259e2cfa0fac891168104ee3e2813b097e04220c9c8d7245904ee0fa87c5172e1e2c5ee813b159e12fc5d387bd17b22f2c798879911122f84638898316520e7c61d80f70d6e1b3c31d89a116b6235c1a686a103250d363f4834d1185064e6298aef21f20694977819293432b3c07b8a61030e1a841bd8b850ea60cda4c1c7c5097e26845d341f58f8a12fc6308b9702762b3c9168c3b0fc504ee3e28b970f7a2f645e584bf174e3cc40fa8bb518c2260c09d84a103e6297c5cb8bcb155228541278c711bea4d2429b80ed18a2283a52fcbb51552298450a8a5f1709283e070866504ca283c0aa8aef00820e2c6298281105e1c2a09dc9830f8a1e2c5ee81f5097e31845da87bd174e2e5c5ec8bcb1552298450a8f31030e1e643bd8b5b1112093c6388df526920d7429b9227027619942c9413b976a2e9c127853718e22aa45308b8502760cda4c1c7c516521f1425f87c990ce48b20fac7c5172e12fc5d38bcb0f162f743de87c91e622fbc63781f50cc219ac4c18b29134322244338be093072e145cb8bcb16e22aa450a91a5130507d607684a103ea2f645548a6118ea268457781a502aa0e2c1df8b2901fe095c629837711223ac263ac1f518ea069494d4c7596e214c4577805102b20efc83a4c6f8f8a2e5c63a866b18dd31d679881f50f8a2e5c25f8ba718ea31ec444863917c21adc46b8e470c1643e401784d898f70e2c1df83d51652379c5774c75972e31be6ff8b7097df07d40c38799246e2d6c5ec888917c22fbc3f14bf580962fd25f7cb97179631c45c2870702422aa45308a150732319c19b87f71246247c487894703ce31bc5f78c7101fa18d4a0980050eb60dd425684b105b23fba637c39917962e140908b971552285431c8d21269218dc07680470cd6149c6c38da715de012c85e906502a5319e367918e98c32e9c5da86b9172d31564458b349887217c916472d8e5a2f8255ecabd15e5177629885dc8f8f24a4596478b90be1e2a142c28517b51e2e3e284bf24590496092837a861f137c18784d88cef000ca0a44bf8f8a000c019941482e705cc04540338f9200cc1c0d25101d100ce3e49451006502ee0458de5017500ce001867726621e2c33b87bd070212fc79887c70f32315444c80030066310c43f93d0988705d40018fe510fe548a019c1750006061c0198fe510fe2c3c20c8b5c8067445c0e784050d6e000c9d2800f193221fc63f803329da2f6c5878bb716562e642998daf0832297c61d8c4298ab000c7284c01aa964ac462e478b8f92494233bc3810f8a1ef425f8f310f921f1c5ec8bb517ba19dc9288b848cef29840018be1161a285435b81870cee1e2c594839320521c3438583f90bf23d0c20a82dd2b5e279a3c5c1750cee10144e386b7180119de35b81750cee1e2c5948c0198aa32645cb81a50c72) (ReplayFast.packedGroup 6 0x1e6484380d32459042e2628b5d17be2f6c3b28bc30d961e643c58b0f0ed62f843d8879d0f5e2edc3008b5d155a28645328217047e2bc41d7832d021609f41838daf0e2634fc0d885d923bd1e2e5ef8be1074a106474c876b874648b2365c76517862f7c2628be116ba220c5d486cb161e548c20c888106ae2f5410b84bf07451b2e3b28bc3098a2f6c2a88aa317c2220c5d480d3139215443654765898a2f6c2a88be116ba1cd43d48aa31bc200d465194c1042e154458791fb0d9727ec56844c5898a2d143658f608e8f14f47c685068e2f1afcb4346cb8d96131447a921b150d1c162fc87ef26691b2e2628b4511ea2f7c58793df2a461b2c83c8b868d972d145ae840717be187c69d8359042e031c3658bc320f61bbe63c877f1a8e1f9c3b48d028d972d745a28bdf1f8a34ec5568a6522dd13165ef86cb178613145ea88f5155a29946648c1d170e18843778623148a2c3c0439311080a374c39d46ef96ba0e2ca9183b1086a0d9c56880df09311b2e2628bd511ea2f7c63c82d3080a49bc58795230cdf170c74c8d46898b23d45ef877b098a2f0c460849e898b1dec5ae8bdb0e6a1b2c5878435088e228c2e3807505e63534174912d032e44ec200838b0d2a11446b396470cde0f3c26246cb8f361dec5568a65074a359c39d849f0cde0d6434a9311170d19be6e88fbe884b089c1d48d1b1236245c4b9890f0dde1092334c01907b9197e17881a300e918fe22384988a9f2b2c5ab8b251a622e4a1e2cf310e950e3e3d0879484871884279870b2c9e18da0fdcd090f8a59443a48a070a32143c04a86cb07b903262a7838f0eca090c3a581fb019205e4aa983c48193153c1c787651472090c3a587490a1e1464064858d118a03a43fc41fb8a9e07ec1c7424384860e3a2b2c2010912003a1cdcbc315e2089c6c48b2a871f153c1c7866317862bc41cd8b0f185a3d3a1c7c0c9179a2bc41cd8b0f0aca2f840158bdb071e4f7c31f8b5d10c62bc41968bc3161e089c8928b2a8c7f0e6c587886311421144337438f871e3d3a1cdc861073506560ca80da87370e6c1e9922d02f20f121e9c3d301d249440718cd921c90e6e5cc839b16ba2bc44318b2b179a2b4407b83951bcd0e6e430839b1472265c5f08f0f2a8e272a1cdcb99179a2bc4568886316560e6c87845e3a92649422f0c4f31a8d15960748dde819303242a7cb73179a21845cc853110c63c62243c02b13950f0672c88248193032446d8d352459032624380c90ed628e41e08b0f144e153ca0a83cd1dce10a461595bb053a10044df81f92c8e1a2c81a454f81921dac5ed848717860f045878a39144e2f8443194711946085c439912d0d3a272a291c5bb138d0f167b080da8783121c064876b078228e46f289550ae50f065788bdb178623345f040c98cd2032445d8f7b07820f1458744878cd21d9424396b71c020322243c8db03f50f165688b2b15e2121c1e285230ed6239432f96b7170e55845e1452397c20d3c51c94250f161d9484389ca890f036c2438be112aa3d82243d47101b62bc41a784872d6e2f0c4668bdb0ed6197c709448791d209321eec7910f2a179c2d041459472217c7b0922d0cae236c60e40c98cd2217c43e8145078e051c2b280db111603221e3cd35188505160a2866910fa0f1cb30885f01920f7443f874687bb0e841e2cde514710e8644580da84871e2c51c41fb8b1a272a0a5c3fb0912121c0074145a1f201340a5860b0c2219a40a283dd10c621840fd85810a9e13bc12196410f161bacb054243803243e442f83a1138601d41b582e922661a7c3ee8a530e8636c20fdd0f90c22217c12181fb0d5e1e2c292852319a655ba121d0f90032143c28683a1138644cc1b541fb83f61a7c50e8d0083f7182c30881fb0b1a1e2c07496b90d6507ee3ee956f292a1684529414b8cd207ec0a28be50cd221f41e396610296217c121874714721e2c6db4243829643e43528e751471052e334887d0c7e090c39981a100ea1c5c2c1814b0bc617ac5298a38848719a443e85e122060f14334887d10be1c140a3868f04851c1642f86690e8e3b3443e45e18cd2178231fc85f0d461a3491645e19e8e052e334886122b505160a2802b1b69051670786690ed6239443e8617029618c40a28f82829723943b588611c1e19a443e861710be143428b863f11fe052c34592370e66178404a80910e09178695685e10b42592c413883d05c61e5231fc63f012a17ac9564e0f8c2e23943b5866903f7013443081fa9c0b4e045e64e0397b635645db4e0191762c3a6fbc0d7153537be5cc90b3165537b63f58b9e826f04dc39e449389262f6a379c6f31e31379646d84ca9bbf225491649fb93f62dca6e8c0031bbe37445874ddf800620a4250886d0d1e30e447a8c2724993746001879b155a299420b95e69847308c5d84dcf887e0c3c1b24dc787963bda16bc83310720b5c1808c1e92431ae436189209b8b14c45a34dbb9aca11146b282411b760daa6e1c5150e9d36ee6b282410d521f64317874e9b7323646b2869511360904420874e8be71aec2f9870a9a2f2b4c6dd8b0b1b72370c57f8dc5161a2b4c5828ab315e62bdc8278dc71a2e2c048cc8dc990ca2bf268bcb0515ee232468b94b315e9345e87784cb1a2d371e6298af29b8736ec5858dc315a537165698dbb1616220c57f8dc38006)))) (q (q (ReplayFast.packedGroup 6 0x2cac0908b870f561eb42508bb7155a28645328b990a66412c2678f5b1c86247c17d8bcc81e32abc0788a6082232dcc0268119029a2f7c44a810b176e03b408881d501da1a545d48df505af21a45cc41d5821612845ed814d0f3604647b5804d161e2f543cc8bdf176e4f4434a8ba91bea2e643268d9d042e089c5788d65113e0cfc17b82c10ae504465c3862109422f6c3d6811101da2c3c3cd8bd50f561e6439b81d509e62e1c5568a1914ca30dc16b82052096442a16bc7032b3643a20eacb0f155a286459593d113c63fc41f5801a82232e1c0768b0f155a28645d48d1d1bea18845688b990e6e04449e88f610021013608c8bdb029a042c0268b8703aa09ee61392e883ab2e1c3d68bdf176e28645328b2b03aa1c2c386882b04f62abc1cf8a331c46430a13dcad1007a089657881d998a62f320eac43f03aa2b441e5882306cd075659587ab0f5a2f7c1cf81d517524d8457881d9036e06e47f1837c83b32cac5c387ab0f5a2f7c5db8aad143229940ec8bcd1e320bec2ea8909134e1b620ecc39f0c461b0407b80cb194107565c38bb7155a286435d86bf0c42188c27e80cb0182063e5308bcc809b04640a6810b17be2edc34a86a7009a193495f8ad1031e1adc5e6808f15e20ecc0ea86490a4e21a478c41d581da379c845418fa57e2b445ed87ad143229945578a33179a0bec845404d97521a9c5db8b991e96093c6fa870d0e16149c07681d30be2063ca6d92e9011e01344fb418f8cca371a0a6cbdb0e6a04640858bb70e761ce410b84f3029a07642f886010bf22dcc0ea8b0f087e063c56881df0e1a09ec840864d044909ee0858119087e063c56891e7170d08961b283c9009a1dd42c241d5842e2f7c5568a65044e513c5788b7309e62edc5568a65170e41cc33e81d50c9a18c46b286a7017a0cfc1128ad103be2abc1d586bf02622f3402483bb197d0896112804b0a4e27da0eac67d00ba2edc5568a6517323d2c12783030e1a1d1c28381d507763e7a0eccbdb106620e4180805b0e76085c2508aad14ca1c4c38581df03aa46ec568808312da0cbc6948b0f087e063e1e5882306d905365ed8bdf0e76085c39c810b09422edc5568a1914ca053402f85a909f616bc7da8d6b0e2620e48dd81b10602279c491808312da0cbc694821b076609d4587890126fe2cac077837a829b2f7c5ed87390e76085c08c810b09422edc5568a1914ca0534113822915e20b5c48b8601121e01240c7944f170d063e3008b7314322ab448b898109e6187c28384e303b202f40c78ad1044a0cfc6b2422587aa012c150824b0eb62f320c7c3ab031d076634a8ba9049e2e643268630831f2864532813103b21b2a0a6cbdb17be1cec10b87390232042c5db8b0f087e05349be818f09c60d941e48f18831f085c21f937d1656187c5568a1914ca063c1c583c907962bc4568822500d2245c077898106f6141c13a8d6e831f085c21f937d1656187c2508aad143229941b680bd01c6063c56889171302141c30082d700d203bc951418f85a235920a6c11902161ce45c384fd161e1cec21f8b870c46085c5568a65017a0db41e483cb15e24abc5684119821612845ed8aad14322f8408c87a9029a2e1c44c873b110a3d5c516414d97b6042c08c8be10f5212845db8aad143205345b98601031e2c3c3ce8ca31a52431416b418f97c22f6c08c87a902162f7c0a68b73176e35bc0c78bdb17c21ea44418ba919461ce486284f309ee4b445688677042e2ab45328429199a0dac1c583c9076a02f45788b2b04f64a8c09880ef03be01a20c7cbe117b604643d4810b029a2dcc7018bb71ade0c0430084a114ca2e646518daf11321c4c3b591bb0d8a063a0a6cbe117b6046408588831752053418c87a919461ce42798bf315a21dae10b8b991e1e10a4666836b07160f241da80bd15e22cac6f780f71ad10c665f087a919461ce410b84f30d2649449bf8f0f267a0b0450795e9042a47c418c414d821604645db8be117b61ea4587879d0e76089c578814d0ed62e623cec42111311dae55687a90e7608a413984a114ca1ce43b585af1f6a35ac41c86c519f60c0496b476b84e6154430f84a1155a2864532891705ae260428383030d8a1b2e7a183bb179905365f08bdb0f522f7c9d1873b17c21ea44428b4511062ea410b873909e6283c86b8bcc82332f0c08c814d0d9604645e187990ed51e2e23b94d10b2e58623b2c907036240620a6cbe102324fb45ed810b17c21ec43d78799176e2f7c5b98601178636bc3898be11e1e48b40a68b8724a20e8c1788237134105360d884a1155a28645328623017a0634483894b03ca03340948b0f0ac210a4977836b0baa2bc410b814d1e6904665f0921d1786131408c8a40898b12fc9d1411989e64cec5f0810b267a220c5d484bf11321014787851d0a3657245b98e5908f2380c00787e91455042e262810b16e604645e1878b0eca146c99d476597861d945f0478b97862f84279876591062ea499e80d3097e1d2208ccbdb098a042c5b9876517c22d745db888511062d145d487390e7643d444c933d042e2c3c202841d0f1604645c3478b89e62ab450c8a6517e60d94568836b0716078c6d180bd0e2646ec09585af24a206dc0398f65103d1d9608584c517b62f843d48bc30f322dcc3b2876b970e48b40698ddc8ecb2f843d48bc30d97) (ReplayFast.packedGroup 6 0x1b864458a7886bf0d7c36fc87f15591b2e140825714e90d7e452835e8d6b10649c4469791122ab22f1c405087e15ce9c48a7c86bf220c3e841fb9a12554c1af87c50e9259440fd8d6527e912f61738d62862b403c38642258796298a0a2c47902f6100a026c8951e1e4cf491681450bc6013425e91310ae65142026c8951e1e4cf40a285e3245a0c54112891521f23a8423a847716564acc2ce8c5d179a01343f486b4844b43e444a922d267a12fc78781450bc6245434b945100e6580cb0d87e91656013411246b598a62bc234bc0eb08020ba4ab745e38d2248b22b9c42b13410c5637084792c6508be2cf949328a105160a28b87112a5174916933d1e1e128400e8119045e0c5431084f30c4602f400e8119245a12f48988bcd0d6a30fc3f4874d0eaa11e40bd9633039a15b62938a57153512f62cb927100ea1e2c0c78efd13410c56250933d112a48b4a2e8145170e007408c822f0c4213cc5208145112a2e1c00e8bdf0c4602f4310933d1e1e48b4038961b165610b40ba89c700de1284a2e8119045e20a45328aad178600d42b68b0f25fa57a40c783150e9a183425e83668adb1edc39d889713c508be50c8a65155a1e6425f89151786061c39d86211132141416e8423044221da0a2c895245a4cf4787801d028a08bcaed8118845f22541174487879233320a2c78b0bc6165c2ce9271031e003a064c33f00e9007600e80c9028a1a5a117c68b245900761178145139603243b3801d11b61dfc51c422f828a121c5b98145170e03a45e1801d17b628e470c8be11bca15ca0a2c01d028a1a2c00ec861179a0324365801d16e608bc2b646cb845e48b234bc01d139519ce373800e85770aec0074667868a23ac60845659036003a2a5ca5d14222ff226dc76322810d2626d834922f6025404886de871f0ab41c744c587520e4c1d58a6d14ea29a41a2848118210f7e4718f2e867b0cf447581f914c6137487c92b486d301cc03786b2863314247c6853c840b149c31d404d800607c45e1822f009a000c5e6827317b65144347868b17c2000c0f88bc30f522e1c1688a1914ca19f43e88ca31e1e4cf431082c12b62188c44c84f30a564c44202819108024aac10280ea809b046434a804c845f000c0f88bc3045e2f6c06480e906320da458786670d2a2f843d4868b24a20b44431867d0fa243d45ae833f0a962d745e68bb717b603241398a650c660fac5b9860107bd0fae3b8804b016a02543394319800608bc0f880e90d2a2f8434592510d26032451c8863063221846b6948b2c32114439843df8e1620cc41c86c50fee33ec96b431997862f6c5688bb717c22cac5ae87a9019235245a28cf120b908be07486970632218c928868b000600ac0648663001a2d745db8be10eda2cac4308b99109a2b4407b83971a922d14678837908a2438c81f86310a1a03ac1178eb92aa90c660018bcd24a200ac5f08b7310c22e64440948b17aa363c33641f183e2218c18c800317c207c41ef81191e1e4cf4aea9653256612240bd96332a961adc340958b1abe047c5c38b992676188c31b84f3017a149c2788a9a87bf000c18c94150632000c0f893a30d225144b5682c10d0a16742b2840286330f7c18c41f180060f7c0f8831917c10f7e00180d307d60322145c7ff18a507c60f8828b07be03a451c9251097e08f41d143df8006225408c9451047a13141d1428b80062254064811928a222042628bd50746509c17889a1291507c644a800303e22c3cb5a9251170e13146ee41f187be0d3c00181f10dfa2e1c14586cb27bd1bf600183df03e22edc2508b2b112a2f3439a8a1914ca19f43e8861f110a30dc5a2904b098a210caea9653001e06a423c96330d6e1a046af870b0e1a53743ca8b99267645b409082ad0efa348418180071eb62ffc10e820c83e3000ca28868d11d60d0c3e9885510ba3ba4395948b03e24da400743df80060d3c414889507be19f43e88b5d08321d1c5c380e90dfa2f7a3a3c00316561a5c1458c5f0192085c4f18bde8dfb2c3c5f08b5d14ca59c437e431998720c64b20428ba4a21a5c14544c580061312365d2510d2e59043e9842b18be1454a1382e50a6703ac20043eb8ece034a1efc00307d612fc36583eb00060f7c587853310da034c25f8d0b27450fae00183df161e14cc1d1823d187249440748bdf01a60fac3a446cb94722f7a299c0c915e20ea45ef43df8716000c3a383df048208fc61c80c901a614cc36590f90b861d221efc3df06d91d1e001874717be56240644747834a21b43a3824100ea171c2e18a408e8f0e2c1ef83648d9714cc89490f9251e49141d1453387160d9a1f5c74110da000c1d48af118062e1c92886970d1608f462f8118863313cc0018695267507566328d7906d5063e0bd8c4a822317e435d870a809b063c5c3814d17be2f6c08c88950216013458793d12292033456883190aa204440ea4319970e1cd418c404d970e1cd40268318831f2e1c08c87350216063c02692e9006a35e20c7cb87029a2f7c587818f15a20eac8cf4319806a18820c7c10b02422c3c5c38bdb029a1eac3d684a110d22edc5cc904b155a286453b8765176e2e64721904b155a286461b86210e1a13f4362818e83ab2e1c58787ab09422ab450c93d103aa19641f5801b044e0c6457843eb961e093418cc3d5009641bc8a441d5961e)) (q (ReplayFast.packedGroup 6 0x10fc30482ef91961d1c24c88a303e60bba370c36d0876000c01e83cb0dc21d9c345831a84a7094c12f8ae68d17235400183cb0852324c23d868b1d3a07b40c080150f17035c1b3476780061d9c3c58cd1085211ec1fd830b09aa074c386830c86170c2c4b7478b8006318493180030f16169631180bd0b4a28c23c5cb770d722de23b3c3e906370c6c66846e180060f2c0fc88d7098a1a2e2148bd288771994071936f0d164a3a1b6c6e106da494421d936e86db0f2c3b3836d0f1610a4a95478b8ade39921b6c36d0dc21d9c09084a1087e337c3c58ed7113630e416887d1111643444f28b3316621b0c311870d031a29dc59f47d1a1960b0411a8c150a651e2e1e5878b16fe1e866138cee8f17221c3b3c7670796208c677476b9c0a2bc23b3c04d17c11d1e470924309311cc652286408dc31b8421d936f0e611b863708731879648b467780bd10461b9e3118e768dc722445a246e18cca038c94a868b8a2e18c21b6c609245a1a3ca0a81f90cd600f4345868d251e1a3c1e593672dae0db40aa95bb25ee100234bc6970dbe2ca234bc43f079633bc9b780bd0c462c5a2f1c5e3073a00f434b86e116361b8c66f839d000646c2371c00316562c946cc83cb19de0d9406f82172aa62c7cadd8df31646301c60a8c39046a035a370d36f0bc60e7458b83cb1106188c59480bd19dd1b7e4418b1b0006440234bc5e3073a10fc594803d08522214671467387960d941b382410472035c94a850b0a8616e427842ef89be0bbc4f7436986d227ba19ec61725ea0cf437186728c1307e401e83cb11c628d46e745e3807a18242f18add079615ba304c03d087e2bbc2148d2c8bc700f41e580e32a8e33bc56b888515dd164eae68a50889716ec164844a801308fc00487508ae7405411e8d6482e705cc54d44c58cae0c6e7808aa6844b220c3aa8b9e840b123c1fd83fd02da03a46038c410f1d04565128b0081d30b24160817702da165403a40b58122024c0a583da814b1efc47088a3005610bc5a0882919be224404f40a18ede450204fcba300562e9200fc053003e3e94024405380a61f445278053151a1a5404f405380a61a5c552409f80a62a940748730813b000c35289b0813710bc42d407b863602d203cc64d0b2501de74188ae80ab0d1402a405380a601dc3a387d080ef1b84029c05308a21dac53e847b155a178c02984510ed629f423d8aad10fe2aa48778cdf15222a3435e8f6680ab0f545414053898a014c5448865155a221c54e887f1552393c4448c391519014e029820514ea0894436811514da027c04e863310d6229425887d114fa1b9c248857314d2012c052866b19e629c40768ff080a7089402989d914f9014e0298a9100aa2aa402b88e1119618245504057885e273c45140559ece1d9c36f40539502081453a8225022a29b404d807b00f201dc02b8053014201543b58a7d09222aa43c58a69120a2a8464b856106ee1d4c7d4478b8ae61b7e54488650dbd1dae11289d88ccf05c403a44c5898a2ab43e888651512199c373876b11062aa23b5c8c9028d1b9e54886b929d91ad62dc926e8ccf1e6404f80a1107222345508883153a1efc5544573840a29d4112809b013a3502262d5d9040a29d422f8a7d149e124647189cf028d08161028aa10dce1242102c4c514fa081453882252712101c53c86b5155243bc3b544c590ce2ab42628a910ae611d43704573949e081453882250bc60454536809b013a199c5348131019a33f45424205822a29b41db8573040a1daa2b9c5730ed7131454847678d721b0c3e8457394d2045453683b7044a026c04e8131017a0d9c11284050ece15ca304c6e7155913167b38867155a1b0c8334225abb20e2c08a8a6d098a29d41c9839f073229c45348a7d03f21dac1a28905044a4a3c21f8aa90dbe18544758a55090a003c2e386088ed70454536803d0bc62ab443295a8898b131453483ab076229c453e8767822a29b44338aad149e1d9437ec23b1ac513161c5811514da081453883a514fa07e42628aa1192e1fa437e8aad11ae12049738d4e8dfb1fcc54c44c58716081453883a514fa045453688eb120a131423a86e115591b2e3b490dc840b0454536835f040a02f43118a848923219c5564205822a29b44348a8900f601e403b805700a601540b18a4d0d96081424846cb950a2a042819010840b08ec118866b00964d740ab807501da566c308850b040a15f21afd1fb047648da08ac6fd15121b2c04e80a1022a2a443618710822b0d7c5528115075e29f41d98a6903f20e7453a83a914e20e2c3b38aa111d61dac2148cc48ed71b8436547678d961b9e03b807900aa01ec02980570dce3ea237ec35f154a04541ce886914e9045636586fd022a293a37ec6cb0bc701dc03c805500f6014c02b86fd1f51045608a8a710bc601dc03c805500f6014c02b8fa9013e026c140825714ea3f7410b809d06ca0dac1dc80bd026229a23b2c43f26f90456139809d01420d3c08a876511be568a3b2c6cb0eca2a444458a7911822a3435e94ec8ecb1b2c87786e08d972ab41af8aa50d960e743b246cb80ee01e402a807b00a6015c7d4809f0136219c365476590ce29d23a3c89114f11cc6546869790be1a5a395c5b90f1d0d7e1af885f15590d7e03b807900aa01ec02980571f520d7c554802b0dfb2a84373c7f3192d) (q (ReplayFast.packedGroup 6 0x7ae430800d10be0074327885f003a00343ea85dd07b207ac5f2885f1bd200721ecc00d10be0f6400e45dd801a063c42f801d10c21bfc2ee481f86d208da2eecbe507b21fcc40f8b4b15b217745a3481f8c9e27ac3f982570eba497491a46ff90be003437f4815a2ba1cf22a5c00d1885014e029854a81e3014c078480380a63d6a212c0530849164e02985931a7d1fe62c980531a891fbe029859310ed1f762c980531b591f4e2c9805319fd1f46029859318dd1f0e2c9805319c10d2e029834a899f014c26747b78b26014caf6458b80a6164c2c547778b2628ca111c0530b26088a1c3c59300a60e1a008c05300211dc6029859323bd1db602994128ecf164c029910a8037014c00d474780a6164c6f1474580a64aaa381c0531b0d16262c980530b111b5e2c980530dad021e0298593010d0d1e2c9834683d3164c02981e8866f164c19b46f38b26014c6f546e180a64c32146c05305191b5602996a08d9b014c53040078b26001a34bc053183d1a360298faa8d03164c029904c8cef164c0298d228ce7164c0298f648cdb014c2c9931087db164c02983ec8cc7014c2c989c48847014c211464380a6164c913463f8b26014c912461980a6164c36a46098b26014c63945e38b26014c40145df80a6164c820442780a6109a2dec59300a61eda034c59300a601a21b1c59300a60d8a2c6c0530b26513a04bc0530b26025a2bdc5931369157e029859321b1153602988fc8a67014c53744958b26014c7eb443b8b26279a1f5c59300a63fba1ebc5931e850f4e2c980531eb90f462c9805320450f362c98d608747164c48043a18b26305a1c0c59300a62fea1b6c59300a6248a1b4c0530b26247a19ec59300a6242219ac59300a62462041c59300a6020a188c053120d0b0e029891a80c3014c030429d80a6245a137c053184108de0298d2e82ff164c0298eb0828b014c62840dd80a62ffa006cd350019010e3a68e3a801b2184021800d10be1a5400e886307a60372006c95502fe00344308145031e217c00e82372c9223cca3c8e93058508de431886110be010c0a2817f0ee2007442680dc82ff2184021885f003a218c34a957710c2010c9288a3910be1a5412680db05822744006801d10c62454336817f28be30543a687430d0a09bc97d85212aaa2a6c06c80dd90fe1dda006ca3910c2010c349823701ba217c006824d01b649c4ae48451031e0074765887f179616f4577400d846e03744308043028a198c3498a39031e217c00e8863001a385ca3c9251067e0fac366888b01b649c4ae484511d7908de43080430d26023c42f80dd028a28e4a0a88610086198c1e6909d0b1a10a4773829d2b764944317840105e608d438180ea83272d3c4908b4a828b28e4430804324a2051425f83a310be08f412082e5046e0bc460a8533049a036a0a2c8610086217c431819314720c44409854d070201cc3e18619028a524c3ca938501b6594401482e705c60cd4028824d14ce0dac89a8a5701150cd63b6885d10e20a8a0a2c19314720c443a687e912aa217c00e886110c61e3419a814514bd0cd642f83a100390c4651c819310c2010c92887c314a61e4479682e310b221bc42b419392aa217c430947903262b0c990419392aa217cb248861032651e2161d1430d99064e42f801d0d86218402188630d26222c06d95952c3211446bb88ae831f218c0c78b2910be0074430855f0d2a010a0c7c85f10fe00720bfc7950f2e245424a83110e9900361e8800d07ae0d1440a866302fd053689885b90cd104fe21a90e7093104e60a68bc2826b2f5c5e48bdf164e1fcc23488ae823b000c21f88cb0c7d002e1e5836d0016063c30481f9007a21b409c80d30d1a4a3c339811d2b3e0d9c1b281352aea0c3a09cc3cb06da002c0c78609027210a409f418f8cb20cf209fc1930c1207e495f803d07960da209cc00b0c121312053c1ed021e0552005c00b014e04241b6400b86da029c00592bf1b664a5208ec00306da50540c7833480170474053886d000600f41e58073001623b44f784292829002e1b6865910da002c30986770852063c19a85c30af50476053811d06da21b4005867703da0cd409f8d5f001e183409c413f88520f2c23b93a507f60ae416382c32d560d9c075813f25c10cd621485430a8a003c23b93a507f60b0c075411d83da0db400180a7257e0f2c43688ed066a32bc09c85450876047400741398cb2192406981390b0510ee0538676866b0db46af8003014e21b447683cb0cee04762149298814f0db432c803d079621b421f843b0006337c08e8cef027e04cc06980a70c920d942938c4d2aa6131cadd83fb0de5029e32c8643014d04761e58cef06da1a5c2f1886d01be047421f83cb0cb20d9461c82eb046a135406b84510a86373208eccdf087e22541e5811d1abe301c61c8681066a502c26a443b887e0db495f8747087610fc1b68659007a0f2c4368cef06ca04fc09986e10a8a260c7a385df0afa1d143ba46e188760f2c6778133087e0d940f681f3007a0db495f82ef0cb21c0432484990a4e150c26380d7042244ec379443b887600f41e5889b1b9d10ee01e836d257e0bbc21f83cb10da33bc1b280df0d5a16fc2e185b90876550424f443b8cb215142bd857d026a260c3ba82391e52035a177c43f07960bba1b6c03d07960db4001843b0dc2) (ReplayFast.packedGroup 6 0x46b442fd15f0e751bfe37f8792909b02b41bc474783de04340ac4709802e557a0c5c0af0316059a380c17707f9099e1338f1e8dff167400746f9867a267a36dc60300c2267a334c20f04d515262458e488a8f13b43a4451d8e1212ca1e3c3c716c113be4268bb0832b031c0678194898f12140dd43df8e720eec6b585070dfe25f2165c06d026646a4142c6950b69077e1e5942c826b04d45a041339e5e1a546b282c11c9e065c260818919dd01b603683df21a233f494083df23523cbc099806d059610bc34a8d65050a0b0444d888916c62e7c56089f903be18043f98c89106e1d1c1908b9d10aa147411e87788783191c70442cb9a4a01b20efc69517362d8c5608601228d01b609991a907be4a0467e8b0f15a21a545d4810f00da1e643e2813880db4a048d48bcd16e633f45ed83df176e180450c8d650d4e36bc088871305a20b0435f81df00da1de4578851d1f722f0c09c85010e8e082613783ec80db0b445ef8bcd17b628644318217047a1b6c5e1813900da1eac3664133a3520f7c67e80a7041204cc5db8b73179a2e6470390728413308c5c9413399fa029c1ef8133175a2da49aa8dae838b06b431c413387be12843f981332c462d844f68639111631dc65994a7115e05140c1c305036a1f0a099cde911121a545c4410fa35216d2053cf2f23520f7c328889b021e35943538695113e04cc05393df298e09345978b37059636ba099c2c1292621d41ee859b0781043e7978651113646a41ef810f085e35943538695057e0b0409980d92abe0fec26384c102a904ce328850d0a86060c8ce8ec710be08242be410f8ca207148d486951919029e1ea869523520f7c79792810d52359435382bf113e0cfc053862f01b2060c087800f0e024e74a688c9b242604cc324410f821e4be40e784ef0c91060e2a38e72814f0cfc1ea919d014e060c334851509da21a43ca96510ee61522334d55f1535071634a83df0cd20f5402581c5180e1a9c15f8ec70df246740ab850d2abd1be606c854313ed19a68d483df0499071607081c48a3b1f1468487490a3a145434a83dd05ca3592325c6a91959181e3538d650d2a49bc92d864a857f1a9c6b28695057e19a221ec3a914150c36001830c838b0f5421e41b380960f3c0d988e6837b06f40e281588a2f012c1e1851700ea02a428682a704ce566c37c42a7854e0bac15445178a2e181c2c241c39e8e047c07a81c302b123761e18eac91b7095c5cf45a5974e2ddc44285a4919b114c3ef48c5a45a28f420888c1848e353a45dc7dd1f1522869c08b9e89df13bc45d486d90da228245dc5472a8122860158ba48f7b362457f4411912a48b451e8f01091e1234007881b0b92220c2458b1b08f62d3422889f9110248640158865116a2e945cf8b89073251d457088a1173a1ef45b284110dea0de41bb90c922d603f407f825d04be0faa3dec7bd0ec61e3c2ed88528823220c44a9219110227e4228922d1e0211ec5a6848b1636123c246800f0b9200ac5d28b9f10ca2e244508b9d28ea2b841cc837906ee432439480ff04ba097c208838115fe253c20c822d06ad22861cc837906ee18fc07e80ff04be529c1c0833d129e26e440687a90e76432486387d122b921f67808ec907f921de04a809101e907d60fa8bd10006349a0fac8cb1cea066c0fa847b07f907d600181f5174921ce4658a4490e30db44ad826090df3c4c28e808e90c7322c99b45e9839e17a21a3d1ad068d218616189ad0f75217e89e87008de707840ed86f28ae71da4354857280f31da403c85738fb215ca42ec3cf25b1215617b8d64909b30cc5c9484397661af434a8ba48823038c208483d810625b41984827aca21d3a411c76120291f5645186a719151e2e258878185b2109a3a0c1db0ce51bfe1b480fb0741193e57f913b166917761db86ca8ae3286450287fd1411003634a800327460034ab4859f24a20b04a4982f52279152601482a287372f445838393164505be43f82ec801b05ec34a92510006437c23c816f058202d417890f90f221fa4006821504960bb443f94be85db1d5c5e6400d82de05ec92882c10006437c23c80b521f21e44244800d0d2a177421882ed05e2072c2288091153618ac06c864f0a9209c478b85791a2e15c443f839b16b9193e001886a82df024c0b781cf2b1517760bd800d2b0e494432785dd02f649440e5874122e6145401994271535193e928862f0bbb034cb20454b8fee595a159c24b01ba3c7c055421385e208d41dc878a83d72ecc5ca93390d72000c5d2418f9ea22bb41598b2682f308e486540e7919611ec02b40899b7a14cc3aa402b90be0034916802b10be218400680891e96063c00e8a3911122e7c5d180e72502152a073c02b001a217c00e888917463d340bc8aff10c22e7c0448f4b031e152c0f580e70425152e3f992351699134e5cf8d2116c50f663c08b8a878f27cc55f41eb91ba063c42f801d08a211a402b80da813f1a9c6b28c8b0fb6228a044c0890a96077451c408987b20224006818f10be0074430886310da07ac5c4871f078e236c04f84d315fe54ec5708e931d7a2b02269c85f003a00341e388db0e6107ae42f8889003906561d08236811307ac006885f003a1774044885f003a0034269818f10be007422f8ebd001a217c00e888915fe222c0ca45dd90c2003442f864f0039)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2e21785b485ab11dc4de409d890211ec242848316362cd400789a103ba2e845cf82d517464e0457088d710ca2e242408b1b08a207f457f869f1ac61a8c75e8441013a2b0216ac60f11cd07f616a8ba310f207f216ac1fd112a48b441481fd05aa2e74780830b1e450b560fe84a1173e328c10b8f010852432c16a41fd974e077421f88e3174207f43b2847d18d6358c58d962707922284570447d974e5a6c5d141fd974e28dc47181dd18d60bcc68241bf876a11f426a81fd037e02443348388895f0c444a544a390da2e941d783b108472b041af8ae08827028c3a743b390ce16aa096c413071621b45d28895025a2b841d983af169a16945a68ac1112a108a096c86d08262e940968b9d09462c6c1cc8b4d1d2a3c02251c413025a2e742518b77184e058a096c86d174a225409683990f922c6a096c4a316ee104c1a78b4d095e226439d862105ba04b2257c413071622543d48ba3068a3c04916842908f6235426b44a390da104c5d288950ebe2c6c1cc839f169a2b04211d547063506ce5458b9c807b00f433281b28827104c57f441d8cca1dbc28b441390da2e941c9840d8ebe2c6a1f8c7cf1b0a170c937421f81fa14ca05cc86d174a0e644fc87a9173e02e412e87390e7636f410f837708ba1f74785838f883a128c13785af107102e64368ba50f522e7c39d86ab0e720eec1cc836f071e387c41c832b1e1643d400f84a315fe08ac05c8379129a2b040798368871f21b45d287a9173e1cec355873907760e644fc85af1e1643f487a841d0e8a09bc622845d07010d468f083768173085c43684a1080a12bc5bb835f1b81007e39d8217003e106457f840d166a106c20e887f17522e6c4368ba5080a27e41dd86ab01722ddc70c8505095e13f4311826f158203044868381076201a489140b993f20d941b5838b017a038c56081e3025602e40d480f3206a32c458d40b987ae1c4a00fc87f175210145a6801f15fe328c10b80b91dfe0b56560886d174a2d349be8b1b073e121c5708de710ca1ca2096c9f916ee141444286230322108a05cc217080a12bc0ef8b76803f1cec43f8ba9169a104c59a847b173640cc5bb8d2915c2107c210840513f20d44110835507761aac16a87eb17423a841c788391ade16bc1eb8b63003e08dc14e81a912ae260443e850709c2138c05c8171016e1d6c8178261158203cc096438f9a520cbc417896712d20da43e8887d02ba02cc0d681b70e1d0b5641a90890d2d09d647f88370eaa172c1c041ab8ed2485a0b4c32d064e085c4fc8169015a030c05f8dff15822d8c1968ae100960c844fc87570eaa092c29c862905421da41e18b9d1636241c2af8673099e57844194169a94e1d5c3aa82070a660f346aa898c815f0fa425080af153e23345d440af90da2e9469d8217110a2e9c1d2840706b209d41f49195095a12ac7be8ae1064e223c54382d5173a34243e28d470ed22e7c5b180af071e0fc2057c18d035602bc0b48943127e0cd43ee8c8485ab074c0c6840713f208842bc82d507e206ac05781691282250c49e83a30622133c27d87388af321b45d280bd074a27e44b2896312be0b0c26787390a0a13ec2808b7707462d8c05680bf1aea2b0458d866511b909d61f485b51746101c1f4886d174a0e944c188671636114c2bc89071a760d6471b8d75232a12ac3938275015a048c4b549a1910a2e9a4c1cd4b0fbd23fe41b883505be16c4137483d8002030c11683d7099e20ca2bccb35080e21b45d283a5105215e42da886711fe2c6c5cf8b9b08a6241c2d694750d82465441e84aa91ff2cd44428ba711be34cc47f4579966a22145d3857911162e6c5d488df1a662a1a2bccb35130615e4445899790ce2ea24c1c63310da2e9459a8407074a20a469d835911163f245d488671636114c71b8d75232a12ac7f382750e4e02b44b5c103066225ac49d457990da2e94203834f1636114c1cc84a1171234ec71b84ab042e092c13a832115c215e426948ff911e2e8243cc8ff1e01203e31085b321e912be090834f05ba21b45d289f90f5238645b195b113062c6c0058879169a107411b826f095e243402389971b2e387c6d3888110fe173c8468257101d265ead882dd062224c43a2800101a2188a4c1c405042e0ee4836497392e62bfc1aa862292e72d3416e886d174a38645b1836f13f20d3c0058ac123ce56c4442842290f30dbc4368ba507260e7c1cc8aff15822d340058e2e8ebf22543e44565847e21e2185c47b11ae3a54214917d058e0c2c6a7875f0ac925be51b8ba692b72f340018b9e92ab2e740018bc2929f03fc1bc8923837218e2459c8b311252486238833512ed247e04192d48cc3198448dc0031c6924664468b228cc3246c33086650ca2246248dc02b123637e448d864d00062c6458e8ab516360c948d48df11625246e0018b1b0dbe2ca446484cb0dc924663e5954c8cab303c39d413f886a126409f94610336084432a44b5800600e421a8d8509324a4c09f9461079e56ea143c2870969245e137888313f124263ee83811066172c112490788ba0fe42564901905a1f740d7c4ab035e12ca47fc895245a3c8c4698811118923f668e8b7687df09bc1f745f380be17cc7da87ab0bfe20e4385871306021afc0f1832f11e7020c4b645178a2e0b1400748ed994a3422474c3d51dd5239ea1a8d6291cb) (ReplayFast.packedGroup 6 0x1da44428b3517e213cc28c8d792855051e11f8169028e1e647f54147973e051c0b481f7174e20cc2a98224828f01a40fb87f3025321945d4408183ae03cc095406983fa2bfc0a38ba700d210945ce406980d205a421181f680d3128c0b48b89013a2d340fb8481173a07f40a38ba701021c1c4fc916b1ac6188431182d109fa09bc14e8949125e1214570832d096244dc060812900d20a0a242c1691712188c05e8147174e07f457f8d63088a1a8c04e8b4d090a08eca90942b16363c0c6ba8b34894721b45d28169013a2d340a38ba703fa2bfc1d783b115c22b04242cd630c46111405e885c890307f457f8147174e10961f08ba902d2221c5d08d630c4213cc2fe43c190ea358a0fec147174e07f45ce86a3078107f624081fd163602745a6886d174a0e940b4808103ee2e248b580af028e187c4fc90fb046e18843118d1d0b1a140c05e8d9b06ae37cc5b18425124a19ac570917507862374025815703a603b425886390da619ca240c16903ee16a41e08b9d08471eac6b843c1813a2d340578b35028e2e9c93781fd16361bac4648ba9110e2e843e286a51ac611dc16096ad0b36052a0fec09d169a21b45d283a502d202040fb8b8922d6051c5d380af166a1c1c8038d551d7a03f48ca84230b5245b493781fd215e251c4a484810dd623245d4917506d20c9c8e341fd90da2e9404e8b4d03ee02bc59a8147174e108c0b48b89074a02048ca900701fa35548b584b129960cb457081fd175245d44438381174212043e283c11ac512064fc8b9d0f561f420fec16910da2e9404e8b4d03ee2e241d284230102401c07e916b028e2e9c46481fd173a1eac331442382d221b45d2809d169a07dc5c483a50102465480380fd1d7a35548b5870713f209bc4a481e70962532c339900901122e7a0a3c08102d202745a681f70c3e1c1c4fc812d22d643243af8b1b028e2bfc803880f11fa4aec25790ae828f21b45d2816903ee04b404e8b4d0ebe2c6c040814715c20cb49678623080a02f41b5841b842e236c13e414782d207dc096809d169a2e243af8b1b028e2e740408565079e0fbe6248ac0810307dc04e8b4d07de2e9c040838f973a051e3af80b91635020639a8169171202745a681f706161c1c0a38081064e0c24182883722da18845cf94a70eba154c2848edb0c050c2e0da8922828f07dc04e83ef174e05a45a689f90c422e7c0a387991132242420d838e828f0fbc5d381f7028e20a4436809d11de2e945a6816906161884279842315fe2e7c3a78217047e2b84196827d04ae1f7a211d0f52b2e36521f7c09d028e11444648ba9153e108c6b1430b813a04b45d388c917520c2c54f4147813a2d341f78ba70902358c21b8445028d021e043862289030fbc5d384511ac6228c29282e917420fec68644239c9e127a1f7c895013a2d345c4870713f222045d08f01245a21fc46288670fd20e9c58d8b9f0eaa06a422d875718ee1b5c38143b39f863d5c31086230b1a021c39d84150d1907de5d181f709462bfa0fbc09d169a2e8c0578b35084643bc5d34169898a2e9c2118579175221945c48b9f10da2e940fb8b63013a2d342408aff098a2e9c20c8b7707de0ecc58d89072346278c2bc870713f212142d686d70bee1fd40b48836898b1a7c5bb448196ee12045ce869f174e108c2bc8ba9013a2d345d380b90fbd12065bb857917520f842628a3d09021a84798448196ee1a7491b86a10bfa145423b43ef813a2d344368ba5074a1202091d007080a49bc2568359120e16a4091818d07dd15e643f90b116ed108e43c8ba283ef2ddc5cf83b3084607dc5d14423813a2d3458d865d0a2e2ea42bc8865171216ac59a80af1a62291c2118afe8b571fa43f58ba1013a2d3434f9237174e214405c8b9c8b4b345416092368af3314c570809d169a197434f8ba7017206ac5ce455f90ca2e2228bc86d174a2d3458d83990e3e1fcc91a875506f2213c31a8b8887672ddc1d990b083ef1a7c0fb44a3ad3607da242d07f0a621d5431e87f50ed912062518afe88fb2b84a3a8b9e861702745a6886d174a0e2c09683af074a2e9c5708aff086a1bf41b241fd813a2d341f088bf028f2bfc0578b34813b07f457f886d174a051c5d4809d07261f7a04ec1471752027423e8b9d03fa2bfc1858ba3173e235c3f4886716360bec6298481174e12141d3849181ce2a1a242c1dd25bd120657090fb0fd212844fc87a9215a3c8c41a87390b5e206c40e83210d2e003c2638edf158111f65cf8147175202743f484a113f228dc5d3888510ca219c5c48b1b294e11f440d881d001e06a411287570a72097c49086e088fb28dc51e4147828e486223bd5d307b9051e4718477028e315223bc87f174e1a9460389d686170c2c65c81f686870c740e785ed001d0c2e0fb830b16c62694570869f1ac62ddc2208343173e07f457f809d0fd234746298ac11a222c6a185c1fd15fe11dc5ce8879174e0c2c57082270d3e318c5bb430b88ee21e45d38b9d03fa2bfc34f830b16ee2b042818d4288ef21e44b7424791d6230c7718d4e83ef21e45d3409d813a07dc5d38491150e07dc0ee8ba683ef22549168f23013a235c6a782471dfd03a616382c101d2003c2c892110ccd03264718c8b131e135c0fb80c88617238c34f86a51ac61a8c22089b0813b027491688e3013a2ea418585250c81)) (q (ReplayFast.packedGroup 6 0x2745ce8c47013f02745ce886d174a044c57f8069173627e404f8b77021e2e247a68ba9023a1f7c094c2fb03d104760028ba710da2e940898aff166a02745ce80691736027c5bb810f1e9a2ea44658b891a1a2e845b189f917461f843df8811072607a4050846504a60dda087c8650b69027e6868ba1000a043c5d3409d800a2e9c2da88cb1a1a2e843e28c79191616e42e18826808b1b6419a89a2803f232c04f40059dfe22549168069025a00145d18865171211ec00f8b77112a044c57f8b9b13f228f404e826d10221f8435b887710ce30ec1ae84d30e1618dc31c8d1504e22b0402a85cb0a6e03f41568ae10dc24fac62983090a65007e0028ba300d204b444a811315fe12845cd89f92096007c9168a3d1a3a188c3f0886508f609b42de8b890d6e0d5c1ae870d083e200a00fc069173600145d18895245a28f4310847b04da1adc6b5400580d2044c57f84a11736007c5bb904b000a17fc0ef870b0e261fd43fb81b11a3a10ea002c11315fe007c5bb87a3025a220482583e913f200141618ae112ca0114311862106aa09dc15a93eb032a138c1128d7b025101164fc806917361e8c096904b04de30dc310889906ae012411184e3044900160898aff025a01a45cd801f16ee22045d09033173a2254916847b0c42188c68e8273209612844fc829d121e25440228005032a08b427084e306ae089420283fd07f61fa475080e902e23cc43c74005853a260413780052106142434b923920b60fb46b740498fea0fb200fc11315fe01a408e827302d206cc3fb87f509422e6c0fb841f112e007c5ce80490bfe20e4389870b065e06c4479404984e601a40968b9b13f20a741378697121e24246b7804916c604bc0d586651581007e034801e83ef044c57f8169036622643fa8069173627e43d787b1041106ce034812d17361e74210882b03f905a608e827302262bfc096806909422e6c0b481df03ee06cc3ce8421106207f6755835883ef107c73d41df8bfe41a20d9c9f90d2e0bf43ab416980d22e6c41a905b0f321ea45b188fb173904761f48ae1023a1032094cb1b0fe6265a08ec12d0942095c1bb837b036a05fc6294113823a2e9c0968129173e07dc0b4954702262b840848b1b04ae2b046ab8b88822705a40fe8ba303ee04745d38113174221bc0d9848682d307f45d181f707d22e7c08e8ba7025a04a458d84a100d22e6c5bb8169173a3a545708257245a21945c481df18a63c0c1ae817f06f907f60fb81291636044c5d081fd10ca11ec5c4826d0d161adc61d8ac083fb047491641f7823a0c6a00fc01f0e7105a63d48ca312e62262094c7c9023b04a44348129076a04745d481131742051c5d1806917123d2c5cf814d8fe6130c31c845101da34f2094cb1b023a2ea40898ba1028e2e8c5cf87f30252314c5704129825202f40898ba1023a2ea47a681330dcd04a61e48cee823b044c4398ba082271dec51e843f022601a43bd8129011a221c10b8ba9119604744518d6505d2065c543412980d21dec0b441138226053458d4113825207dc5d38113166a222c21f806917122ea446582e1108e228c6dd86ad0fb606940d092ef1b9e0d24177838b08a20fba089c1f7174e00e4465811283ef1dec79141df88520f2caa3819986ce309c5bb4169950e238467e813e8253221c094414d90ce044a0a3c43f10b5045e3548606813b045c0a391a9169a02740a68aff015e2cd445a8c1c829b22d45224147822e02745cf8ba7025a21b45d284510636122c23d8b1b169a51d41bb8ae104963c7c10b82310f79045e916886d00d202742da82c9183a045c23a848911ea1d3456d411790da2e7c2da8c1d17520274228806910d605a45d184c311ea32dc35b8479059604cc05385270c9a045c324409d813a48b40a68b9d173e02745d3801913f221944338b891636051c72487e9074e20443ab8755294e06a45d1853915160aca0a3c31b013b02740a38ba302d31efc15f4147975220a47a68e491d42552c78b8439002902765cf91a9169a066457f88651712077c59a809d02d208444338b1b148e34c40a3409d813a1f7a0b4c19915fe077c59a814d173a2e7c4328b8902d246a45a6886d174a31dc4638ba300d22e6c4fc88b110ce1e4491f8b1b0f32061c229835d0c861ce447284fb0bbd077e164913a83332e7c0b488c7174646a45a688a5112a21b45d2877b015e0e9459a8e491d4221943f483a7080a1d545c481a9256e14e419a889282d330740a18b3502d22bfa0a6c14d06361f1415f4169815e2d348d489a0829b0b24750954b03323cc40a64147958247ec570409d90da2e941cc839f073a0e4c5a68ac115c22bfc21f823103bd01a60fe806902d22c6a034cba910da2e9404e8b4d03ee051c57f83a500d218cc414870706de117c1bc8b9f0a2e16b42618653036e2d8c68f8618828f21b45d2809d169a051c57083af02d22c6c5cf81fd17521c7c62241fd90ca01a20b4c86900d1051e034886903ee2e7c0a3816907c22ea404e85170e4a1cc20b4cb9d02d22cd40a3888b17522324522872282d32e7c0a38273069e21b45d2809d169a07dc0b4861f086a1bf429f81972a420d9405e8b1b17ce0f3c17d8ac12c8e020464e845111ca07f439d86ab06a218b41c041fd83ee1e6c5d081d78582358a0a3c09d169a07dc5d3838f02d22e9c11f814716c6) (q (ReplayFast.packedGroup 6 0xdac9e682171582346c0f180ef095a2e7c205825d0ecd065e4368ba501722ddc0028b4d00d22e6c1cc812d008e2e9c1a789f907d214fc9e6823f15822e740f18f57095a12c416c9167084d057e096886d00d22e6c05c8b77008e2e9c0028b4d13f22ea42da8731086a14fc47a836710520e2c311815f0e3e065c9e6823f15822e740f180cb1b46311c7ab8713095a12c436382d906a1065e0028b3c82bf01a45cd80b916ee011c5d385b5000a2ea45a6812d086a0d9c1c586210c463d841a789f9076e0ee45708ac103c6032c6d18713115616bc8428781095904b605e812c82bb18047d7412d8172188c5bb40b990da2e940028b4d0172038c56083b102ba04b443288670e5104b605c8047174e35942da849f03120b040cb40b9808e2e9c6b286a70d5202e42da849f1d7648cc1608c07038e06041ee40b9808e2e9c6dd8b9d25962e8c05c8ba1150e1e6c6ec853e8173011c5d38d6510da2e9405c8b350a7e3aec433823b08a211f458d40b98ef6011c5d392cb17461a9c6328d65000a2d344328b8901722b041048d3115c2447c58d40b990da2e940348b9b000a2d340238ba725965a246dd8ba3114a359416886a718ca2e744fc885d15c20ebc05c84f30c6219945b185011b5e14a47b986c10b261cdc7ed87708173011c5d386a718ca36ec5ce8c5b0e79011e0238829112a48b44338b1b10ca2e240348b9b025a00145a6835d173e16b40af8aff11023c8c43f8c7706d2020c4a6897d136e20346298dbd0eae529c66e8ae119ae2e7487e832f0456205439d81b30a0d011e0ef8895245a219c58d8865171201a45cd886d025a00145a6835d173e16b4208815f15fe27e45d188f70172230c63b8b9d0d6e0da46d18daf09a618dc381890b1582011c13c8da715c1077e44a922d10ce2c6c4328b8900d22e6c0968005169a0d745cf815f15fe3c8c4fc87e91022314c5d18ae1017246fc0ef8dbd294e33745ce858916c608fc3b4818707890d46137919a865f0da44cc8381000a2d340348b9b188e43f47ab831503c2245a112c7f52355057e0968069173600145a6841906ae2254916888110fe27e487a82df02be0cbc5b1822506a2219c58d8907173e16b419a8083134626dc36c8cdd101a1ebc2c9435182be00145a68069173604b487a832f16c6089420c835705be225491689f90ff22e7c2d687de844b01a45cd8895245a17d438588650d822e220afc005169a1064096806917360d5c87a82df112a48b4791888510fe27e43f48811074e2e7c5d181a90f521ebc95b82250eae244c0af8369066a253411b8977045a244412b8472865f00145a68419025a01a45cd835721ea0b7c3cc8359112a48b478089f9065e0d44228848b091e4aec48884ab1d8a2c6c54781db1cbe401442685c912260fac1b48f7886a32254916855f1e463c040028b4d10da01a45cd812d21ea1e64539834f0f221e3c074841906ae0b7c10b8895245a27e4b44886721c62e7c58d81870b5a0d2435b86c111860da447b8237101e1ecc5bb882317390d2638586370b961fe2197cf2322a23c02183c807173d0bbe1d2822123c2495483e873d0b661a32159c2b31256213406881910cb50ace49a836920e20c1c1be427798ca286c2b542758772319450d84b683332ea413a8ac1063e2b840028b4d0332288c58d41999b060ee40cc42759bfa2e8c4368ba500d22e6c0028b4d13f20ec40f1820915c208fc1b595210e4202f458d8ba108a638dc6ba81310102532c258824b01de010419082a50ed22e7c5b1825d070e3752104c005169a01a45cd88cd24fd07f62e6804483ef231c25a41b38f3216a43d987ab174e2e8c6328d848363076c18584ac8357311c18a804709520a0a0b8c0e3279905760028b4d00d22e6c05e80e313be2b02097cd6b0a0d04761fd82c11ac9044e83e8662813b20443df8d8524de10e42dc8e3a800b00145cf406d844e0042002c86d174a044c57f8069173600145d3806d013a2ddc08e8633025e114423d847505aa2ea458d85c90726221c7f883771742097c0ae86c906da24e461b8d1d02050576228842f10b6130a097c005174e04740348b9b013a2ddc036842f02262bfc4fc886910ca04bc1fe83fb16362ea45d1815d0fe636f40d58887115e40a45d0846d1d42393c3aa875718a603a41ba8ae119560e1c5b181710b9217e4b2c954082e327e41c080dd0daa13845ce817100c906ae5d487f300d22e6c6de83fd13f21b24363849f1c9e1d5c629825f15c20e0482586d5092a2e74a87860103362d8c032c76900c905a634b8274825f23842178c25093104760028ba700da04740738ba9085e216c4eb411d800a2e9c036811d1742221c0738ba8823b01a45d1806d000a2e9c08e80e717523d2c261411d813a2ddc5c4806917361df40028ba700da10bc1f4811315fe12844fc830b02fe04745d488cb18f22e743ab86d5060a0e0208ecb8900d22e6c250830b00da0fa40bf94a70efa27e47378757060a05143e1409d800a2e9c0368cfd1746039c5d487f307d2128403489f90eae1d54293809d17123d2c29b91930c7205140c184c2813b02740028ba7059601b40738ba919fa044c57f864d013e130c228810f9c9e359204fc86d174a1adc455864910d203b47f88b1a813b00145d3806d01ce127a036c005174e044c04f8551013a2ddc0368a86813b) (ReplayFast.packedGroup 6 0x307444f8ea51ac9071e5c68d9316cd06e62e385b90f2506be1d3902c82bf1a4c92892712c69036e0d3844e81732b7c5b08529172502be163826a811b076c23184ac80d319cc1c684b32996105440f404981b62d0200ec01d17bd011e21b82c10171001601b849f008e2e9c0468aff000a2d344368ba500d202bc59a83a500922e740af88f5035e31e20d9c2171a8d057e01b849f000a2d344368ba5011a2bfc0578b3500922e740238ba7074a057c0d7c4050cde49ba0afc037093e00145a6808d15fe02bc59a8049173a057c1608047174e1f1463c8d6516ee29ac3108a4b09e61d8c3a4415f808e2e9c01b849f0f8a023457f886d174a00145a683a500d21e543c885e7140e351c3a4821706ae101463c883f11e901260348005169a21b45d2808d15fe011c5d38037093e02bc59a89f9032e012447a815f033230745bb419984421fba0afc86d174a001401b806911ea2d340468aff008e2e9c1d28654827f39643ca879107b6179c0a5404990da2e940028b4d011a2bfc0238ba7032e01245b180af166a057c2d48f5724de2ddc6b2813f033200dc0028b4d00d22e6c32686651e96368c5604199811a2bfc4368ba5000a2d341d28d9c827f00dc24f8005169a023457f80af166a0b040238ba70f7e085c113813e832f0e948ab415f905201245b18069173600145a6886d174a023457f83a5008e00dc5d4809f110e27e43468237058634a44b6815f032e0664231871f094a0da44348e43171106660348b9b000a2d344368ba5011a2bfc1d280371752027c4fc82371052065c0cc835116860da20ccc037175201a45cd86c7060e22ba0cbc037175201a40028b4d032e2c6c4348b9f1e965a0a0cbc08d15fe21b45d28005169a0e942d68b9e82bf2b843b78829011a2bfc4368ba5000a2d341d2806917360d5c8f5821703c62b04025815f09560c8419882ab1cbe0f0c58d415f800a2d340348b9b03b600dc5d4871f08c221a41b48b9f23262e2204fc911115641f2024c0371752221c24f8047174e023457f8005169a21b45d28069173602bc59a83a513f2311c5bb8c1d11ea20a404f85011aca057c168804882bf00dc24f8005169a21b4034808d15fe02bc59a8047174e311c5bb8c1d11ea1efc6b282c1113e1cec6948217027f2b8405cc34105ed027e002803700d221b424f8047174e27e45d28b9b169a023457f8ba9110e311c5bb80af166a307447a8829074a1cf439c8229009217ec88983e70e16156c5608b890a4e194404f40498d1a1ee448881e1135a118c230901b010500de0028b4d10da2e940468aff015e2cd40248ba3008e2e9c4328b8924d22ddc04e8ba1006e2e741d289f910ce2c6c6aa8677173d012601b8b9d011a2bfc0028b4d00d22e6c05789f921f602e46b3879b0e76088409f8049032e066411b87051bda057a0ccc069173637b47da4197800a2d34034907d1735057e4af8993056223443c24049809200dc5ce8005169a023457f80b90f3646ec09f873b0442359c87d80af070225844ca82b10ba637b43c2413f8fe2595a05cc037173a21b45d288a5008e023457f8005169a0e940348b9b015e27e44928927173e02e426784171222078495b84b3120220c43aa854d0e1d02e65cf8069173600145a6808d15fe011c45280af124e0eec112838103b61c34024c08d15fe00145a681b70372219c8038b1a806f22940028b4d011a2bfc0578b35008e2e9c01b877b013a24944938ba3173e011c5d387c500d22e6c05c8ae1009218045b188fb0ed237745bb404980d22e6c0028b4d00921c2c389832703b60e043ee9164809301a45cd8839009220da05cc08d15fe00145a6886d174a01a45cd83a513f2276c05c8417046e17fc70f80491f1502e619692b7096606bc0f083d7117500de0238ba7011a2bfc0028b4d10da2e940348b9b015e2cd41d289f917422e7c01b8ae113b64bb405c8ba324d237f45bb8865080a412c5c48357186e1df40d8821907d502e69c087de806f2e845cf80b9008e2e9c0468aff000a2d344368ba5015e2cd41d2812d006e2e8a096cdfd07e21d8c2028e9e806f2e845cf808d15fe00145a68069173627e46ea87eb183200dc0968b77027e057c3cf85ff1f5d057e8258c37046e0e840a8c4e30c4104fe12e87de825b1fac0238ba71baa01a45cd8005169a27e42b98b630c0214bc37987128173011c5d3808d15fe00145a68069173602bc4fc87990fb21f3c0c38ba31baa1fac1128faf183200dc2ff823712be264c10584e70f0902360238ba7000a2d344368ba5025a023457083af01722e8c1968151163604fc20d853e827f02345708151163600145a68a23166902e60af80b9008e2e9c03488c7148a04fc543415190ce057a046c15f10ce02e45bb8b1b011a0544310408d82be04b403480b9008e2e9c1a78005169a1144229845b08ba193c59a84350a7e085c11f8197011a231c09f4197966a22940238ba70ef608141638927151e17241c0415190da2e9405c8b77000a2d340348b9b16360e640af812d008e2e9c4fc837901da065c202843518ca241c25684ab150e34342d481d303c607845228ac1118e0f3c75f815117462d8c020832b0ce6140c300856110c233020cbc0b916ee057c4528047174e2c6c0cb8b3503322e745438a45118e2e8c4368ba5000a2d340348b9b07320de41bb812d13f2)))) (q (q (ReplayFast.packedGroup 6 0x1cec8af91610e7200cc50a8c490c7e03fc0268acf09c213f427d836916e22e142ef894d01b24574132841724e9013639c84f70dc1010e006922d10ce00ac006800511062ca44148bc117ba48643bd8bcb009a010c1ce82570eb61d5c2eb8309101a26dc1bd81b50105010e006800511062454414831b245a48643bd8aef00862d6c22d845d012a1d6c3ab85d70233203405dc33d13710256006831b245a114404a8a49000a220c1ba88651bea2e5a026c02b001a00144418bdd17962ca448a81870f32285418d922d28ea2bbc0218b5b073200cc12f825d0e761ce41bc915f009a1234247800f0b9221945cb80ff01fa0822026c00d063648b404a8865000a220c5cb8c610606013204ac8d31181013650a8b9718ee0512021c8d508f610b41a2824729ce0ff2019c39906ed004e006800511060c6c916854916523924539813b00560034916831b08f600144418bdd16b60e64228879917821cec1bb821704963c7a006c003282a00340bd801301d60b2401987971a2a29cc618859d05aa4f2424e403380065054006801301d60b2434280330f2900ee0159418806712fc0019415001a05ec3a687e9002603ac021956f10fe0bcc78f824b05d9004e0158003282a00340bd81750cfa00cc009803b012a1fa43a68119045e01344ad4095ac065b42026c7990b3e05cc03a87550b8a415a01dc00d10fe010a009cbc110fe2552006c0130006003404a887f0b3e323c35b941508060ff416387e51abe13c4b678b988027000c006809510fe167c64794150686073c3cb8715058e2e1c14f8012801b000ca0a800d00760ff420089c70582057c05d887f009a047a0afc1cf03961a2489f8a9a823f00ac00194150076100416089c728a2292492883fd274a21fc0f88119170e2d745e188290c42140c282862321fa02f454d81cb001e17242ce837f212900ee015800d0006505401d887f02be047c218912921f251442df88f11afe046208fc00d007621fc0af81a1000600ec43f8b0f282a00340af811f003a101406d90f902de0b0486f80bd0f26114454d859d01da4bec00782011fe21b7a0afc0030099047e001803b10fe007408f804d2a45047e001800d282a30fc894403b80560034001941517ba057c5ad811f07620e941cc8acf161a2ca40b0803b1bed047e001815f001a505408f91290866165c349844b170a1a2405d8623039a327a0afc00d00065054938859718ba057a08fc00d0006505408f820102c200ec54d81a31e8215d41f984890dfd00ee0019415001a058401d80ba82c33174aa5859d2791047e5ad8b0d001a000c3968b29023e05840d0c1a70895058654d80ed200d047e76c8b0c801b00ac00194150fd2047c2cb859d0f1a1e1c2018401273a0b546d584052252003c00684892506069c06d852102c22a6c05e816f10fe0e0a0b7c0032835058600194152aaa092c0b7802b04964a0c5f08b5b22962ca208fc689000650540b085ed18025144928834308060b1c6af811f2dae2a6a0b0c2c108020bd43ca4043800650540ba868502c2010c07541738e7213cc29541618d0a000ca0a817b02ea2f841648c5d0f2a1d342e38bd900ea0bccaaa824b19662f2a05dc0950006505405d80eb0d0a317205dc003282a025405d8071034e1a440d293a52b92271c5da817302c2003c1668b5b1932566c9ab958e8177000ca0a80bb0592148a05dc09502be2d6c183859d19321a245cb86b70dba2ed46d18acf017603640d043078006505400782c70b764e9204ac003282a167c183830f172e167c0019415191e1adc04a81cf07fa1f94b6784f0812b323c00c8003282a0cacb01871528a2025407a432b93fa5144abd822f05820bd418e83fe861f167c00c8003282a0c3c0af8c8f0de2357c163820129a21e5c87c81af07fd0c3e2cf8003282a0c1e0ba804382f600cc0218306806705ec0ba859f00665ab4a6880750b1e003a183cbd90006167ca0a8be117820c1c52b84f30b861ce403a879929250c1e29390a882bf057c0b0c0ed000650540b082d50b3a32643448d9f172d0586001941501da100cb0c82c70b721a2435b8d5f29e1057e001941502be068454d8003282a025416a8c8f02c2100c1638d5e82c32e5c00194151536323c04a82d507fa1f940b04095991e000c04a86dd204a12fc88741a1984e2e120b0c6b70ada18da04acbe12656204c5f0932b245a505404a81a10b3a1a2436e8bb5172e1c548fc8b85245a2f849958161034a16743448a9b053f300c79441a19abe4fda0aac819001d0386025876f0786000c30b866b0dd21d1c39985850342170c20e86b2808f422c5f0830717b633f45ae8ad1003a0e640aa8bc3053e2c3c18780bd01c210f41ad8cad15e2085c34a8d65008e127a187cbe1060e2f6c3258be115a2359434a919d0c8e127a14fc155178643bc96884350d2a13cc338884082ab43bc0aa84351b71055600e8cfd16ba0e641b78b0f065600ac3e792f319fa43bc328919d0d4e1aa428a81172abe2a6c0bb8f1502aa054c748829f08cd0c1e0158ad117c220a41878306865f1a544468004865702f407087d90c5e4a82187c02b2a8e1a7c08543078d3e1a5408580a7093d009e0138b6c8563000c01b42af83c21d02135c003112200da108c211055d08ae4dd830e844b2d2c8cc8ab884171c2c386860112f108262c5838083bf) (ReplayFast.packedGroup 6 0xc6c9168013074e123c021878907f6204439a960d05ea01d43c3814510ca0132021c00d063648b400983a7091e010c7508701008600349168013028a0c6c1d3848f07f60b043c680e8808700ac006922d0026204439a814500861dd4139800511062f2c5ee8b6506360e9c0d487e9142a224490c840502e603dc04480ed027a13843ab825d04be0de404a84a124e210a423885a9161a25d406183cc812b00ac006922d0026204418d83a725f61e3416087350ee6025489480da812b04f40a28094811300ac0a2804301ee0034916801310221cd43b98551000a220c5e58b65074e06a43f48a15063621945cb810916b61d5c3aa825d04be087c29c808906d2059458691290b5237d40594165805625340b9800d245a004c4088b65000a220c5ee80f717961fa43ab825f080a1cd43ba82730ee60e9c0d48a15063623e40cb8359033e20f45244109805600340028883245a2194009817301ee101440887350eea09cc5b28bcb074e06a43f48bdd142a0c6c2509271085216a4586810901871d5c1ac89e304be030c11481688167097c12e80d9043e14e429b833d06d226144cf894d0c0620cca8784cf102a059428380c50165067e05e90bf018e2b3c5c281ef04c905ce006922d0636001444187e302df00ac0b78bdc828b0034009800511061fa42938dfa80870034916831b00260e9c2478043028a3a8438041458056003418d8005110648b45ee814510ce2ca40b7c39907262d6c2148b0c828b1014021800d063648b400983a701ee05140bb83f702c30034009800511062f2c3f48c530eae2bbc1258215042e08c40afc35716190516006831b245a004c1d3848f2a9602ac4328109801a0014441922d00262f2c4088b65074e06a43f48a15021104f6006831b000a220c9168013179620445b283a703521fa450a92fb059202ac7c080f702132e5c06cc2fb0111010e006831b00861e54a4980e907ee03dc06c802b001a0014441922d00262f2c3f488110636010c6298aef103a00641b782710e6a04245018145225228fc4b882a3054a04f4a8c414589e200342798511023f188437a4109a60649c206cc4e1001a48b418d8013074e123c432810903a2067c06c4109801a00144418b9700262f2c3f48a150d6e18dc3ab8539028a18e207bc00d245a001444187e281d30034916801306360e9c24783fd02da219406cc075009b003400288831796013493c80958a1613c2026c00d000a220c00987e91bf5010e006922d00260c6c1d3848f0f1a0fec01585950026006439a800d000a220c9168bcb17ba20445b283a7035220743f4831b080a49c48948b5b14062c3492783a50eae092c1ab89131bf64adca52822710ca2e5c93c853912e20dbc438401380560034916831b009a010c06c8791058e1bdc374878f0bca03d424781a9000a220c5cb8bdd14920b042ca807500261adc04a8bc1142a093c31c88672b0213445948bcb161a10142168be306ae2d6c11085ad043d0366021878f001a01342f28d06802700340218013063603563c880e90f1d0136015800d000a220c916831b10ce2ca4021801317ba1e443c780e9009a0e641c98b5b19262c32026c02b001a0c6c021879100261e3c07480d5245a0ff4202800511062f7404a8bc1179621945cb82c710ce09c44618b29009a03dc5ad8c9304da235c2668b0d16ca31844f182fb01b218e207bc02b001a0014441922d01aa2194461831b00861e44009878f01d20ff42028bcb172e219c5948a1524321dec25089070b5a03dc5248c6111ee093c63b88290e060cf4a18875681ef00340028883245a03545e5809517822194461831b10ce2ca42d680430f22004c3c780e907fa101448384a1172e01341638271055a28544698b65139a03dc1bd825d0b4a1bd47ab863b0a6614dc3a98623018a0d2c2c440f7972e285407e80d906ea1d6c1068532809b00144418a15245a0ddc1bc825d04be03fc07e821f0112093c5fc88d311ae2d945ad87f5062e013206ac02b00861e44006831b00261e3c07482c7000a220c916886716522f74228848f08f6003c5ad859b0b220e6423b8865172e0de462480ed01aa2b3a04ac00d245a2194006831b00861e44009878f01d203dc2db910500560034021878f01ee16dc18d84ed08ee281c2e484f3000a220c5cb809516b62f74916886716521e4400980e90b0e2854228810917961d2ca3a8aef0ed218fc93c84e881ef0034021878f06361e44163922d01ee123c00785910b3611dc4338095002603a43a7810980561144002888316b62f745948399179651d4577823f06f2523407680d581aa2a6a07bc02b001a0014441809516b62f74916831b10ce2ca41cc80430f22004c3c780e917961d3c1fe8217080a278c5869129047e0d842ca8aef204e2a6a04ac02b001a0014441922d0636010c3c78791002603a44338b2919262c3423d8bdd07fa101493889e30b6e3032021c00d000a220c09d800d245a219c006800511061e640218b29012a0c6c68a82c12add036610b8b971782285407f80f7159e0dd43ad8e0b0a6e14c410f860904422bbc586804b079e0a8204ac02b001a00144418bdd16ca2f04009831b245a48643bd8451091a123c23d800f16b617241cc873b0066081c8b0837902122e5c07f804d01061dc44ae8d9704c501360158bdd28ea2bbc1cc837901da)) (q (ReplayFast.packedGroup 6 0x8ce1178233055a2d4c65b8b56846708cc021869f001908ce117804315ee0eac55c866b07163d4c0258b530a4e2d241a5800d12522cb44338b5d152e3f443ab824b07ba13cc31280bd06a6055c39e959b16a208cc13343dd8cd6012c2be90bd0c22182c424926f02950d2e021822f0a4e0d2c5a4886716ba2a5c4448361180613c21a5c86716ba1a7cb3a405b8d860d2a02cc05b00b10d7e0099204851f11d414740d594e6035201ec35f00790f6e46587d485c3232c170406f80de5ab21e2c67d0d59061633e8184802b19f400a41818cfa06021dac67d0b4d0e7e33e85a081d719f437d400581d600121cdc69b00090e5e3428004871f1a0c002417582ea00120bdc17b00090e3634a800487071a64002437f8de200121bec68f00090dee2ce800486eb1bb400243618b3e00121adc59700090d36643867686971fcc340405980b20d2a011c02311fd0d0e39f87d086570d34024428f877e0a3a10fc0ff043d0c6e3b1846681030e5c040419580e6218a010c021032902d64df80b48447008c111431791c628d2083c769020d0c3e0128766860f008c3a242f580e648ca003c025000d09de1dc827685c310fc17042f391c6330a164c7692d450b161e786ca854f33a40d042a38f0604f214fd22902dd0a26ab2815e84db524404a4269a786047a121d3d10039070ea91801c829b4a240b740939476073a01bca450019000e001888d006d010e0e183a516a6070c1d2804304da2d2a021c09303860e94021924681a72254006409383860e94136819280cf2d3c0c98dae8087070c1d28f53045e0e2c4348b4b0326010c069876f16ae05341564043845e070c1d2886904860a7c12581c3074a3d4c11783ab157221a45a5804b169e0e2c021809320c219945a48067054e0a245ae40678086070c7a9822f0c1a0e941d58ab910d22d2c025838b012641843328b4903260a8a021c29f1ea608bc13480670496070c1d28043054e0ab64338b5c854f3f443ab40438386010c00642a38c6e149c601857e853f070c1d283ab15720e2c1178f5300960a9c433952310fe22245ad826598720012121c0ed032618e45a541c39ea608bc1c58af707622acc1368afd022a070c1328af9009606f4a9194e104862c2431c814d111603b40698af5143e0e22132c26d04ca2bf2136c869045d099631981151a422c120e1c24b29c2070c65a8af8838753841258af707622acc12181bd2a46400c3ab41bd90ce08ba086c6890009010e1d2810d000600dc0218a16821b08bc1d280912a462224002888b165a221c1328b5480331dbc162804b04da2d3c4348b4b0386064c00c85f10c1a1c4400781d3021a4d940de81d08033012c3b780190b06024c2938ddb20c109b63b782c500961d1c30b8ee111be0a7c0074243845e3d4c3b782c500960e2c006826d04861d1c30b8ee111be40ac14fc5eb10a63e5c9f887bf1a09090e1c5822f1ea6003413688672a46012c3b78b0110d2289457e95ff110e2c1c3df824315f60a7c00c85850126204c286906114e6566a14fc5f107cd09b67a9804b0ede19ac32c866516022bf457d826d161e0a26001806b006d09b68e4822f1ea61dbc1628e1b11120014132c7bf1206003c24495b681c31dbc16288d301c1091e443816e8463222c024402b80560e6a117c02b2505063e015818e83d700ac0f542158056210a0fac02b03e9082601594d6826b00ac09a410b8056042a029c02b00a504e6015813881a700ac069420780563702100c02b27f107c6015909083df00ac1f241cf80562bb20e6c02b176506860158a10833f00ac5ac4177805623d20b9c02b0ce905be0158bd082db00ac1f1416980562c9a0b2c02b17ad05860158bdc82bf00ac5b74145805619e209ec02b172904ee015867a823f00ac5c1410980562c2a07bc02b159903a6015886a81b700ac3bc40c380562f2204ec02b0ee502560158bbe809b0034021c8110f7e3614021872b1915010e021809d1022069ca5a40438f7e231c40888a30e56319200cc76f19b5004e015928b164e0a245ac400d9aa200349168867009a00340028883245a004c18d83a7091e010c5e0813b17961fa4594809500320ff41fd816d058201d4289874f047e14b200cc00d000a220c0268043178200642798515023d0066006800511062ca49168043178204ec432874f001a00144418b0d009a0064916801306360e9c247947f042e00ac006800511062e5c5ee8393245a004c1d38043178204ec5e581a90fd228541ad8755011249e406388fb17090256006831b000a220c594816f012a1014026800d000a220c009922d00862f045e587e910ca030c2879508818700340028883161a010c5e0813b20ed0256026800d000a220c18d801300862f045e587e92252144c2ca90570ea902263ab87551b7a097c299404d801a0c6c9168013074e123c026954b01560ff40028883179606a43f48a1510ca219c5cb8b2902de022407687551b7a430c2994089801a0c6c0028883245a004c1d3848f009a0ff44338b2902de1014aa58043178204ec54d80bd06b22c34045836108261bd2026c00d06360014441922d00260e9c2478043178204ec40d81771d4244c42028a0710ce1d3c5948217047205bc0af4043801a0014441922d00260c6c1d3848f00861e241fd8403080a219c594816f009a05840bb404d801a) (q (ReplayFast.packedGroup 6 0x220459441078562298c6568cfd278216fc1e2406584da05a4746838b00aa08bc0c7834514c62c7403281d30e1a1af400b8289001a0e34054cc4704d101961c58055045e063c1a284df11c2003202ac00d045e10bc017cb111122222c3da401780aa00bc0b48e8d02b608bc12191b1002e029ca6a4017845e05a4746806503e6005c58e802f0486056c59080550e3a07b43f980a904da18cc1a9826881533a3432c818f009608bc1c58769020e42f40548527001e0ce43ac82a882b705a474680170f960a8c117806503a6015438e8b1d005e090c25087110bf22c843f98cb31116056c31c406582d2015438e8e8d002e00bc121822f09422c843f9806505461f2c31c888b1966464c0adc183115d019601791b100ca05a4746818f009608bc1c586590532056c0d291e50e1106960b48055005e090c746822f014e0216443802a80cb00bc121888910fe0e6c594405582d23a340c78065071608bc02a87cf00190156164807b0ede015402583450556083c26d885711c2184c59480752b9607cc26a842d20410196117818f02d23a341c5876f00aa012c1a282ab041e493c51f806480f701543b7834500f50196032805500960d143b782ab041e572c59483fb2041019602a804b068a1dbc20e82aa805f05a4746818f009608bc1c5802f068a1dbc02a88d5098e33d41558a7f0b820214107914118161f3c124402f801a08bc0b48e8d005e074c38e8017163a063c032826d034a2c5c8d4800300550696158816919020d4c590406583e60b24032402f805e02f40d2862304d1069600682b1045e46a4064c88d005500be00b8b1d031e0e2c75686650cb20a8c3e5841a802f063c0258169045e0e2c0fc866b055a00bc0ad80170c2203240d28b2b11ae07c426c833f034649c422641a5914a063c1178169005e0e2c15680170c2203248d8402f9d1a0ab400b818f045e19ac1c581a5005e090a0d2ce8d045e099c3748e46805f07e4017833f1ac63662017c4dd11c6366200bc66b0716063c025822f03f2056c67981cb1642107c00b818f045e0e2c308860b001e00bc19c8243010a0aa4150865f1b32238c11540178cd6012c2c1857d034a18bc3b480171a01107e0c7804b0cd60e2c11781f919e6072c7088b210a8a19140078085005e0ce412182a90ad236644718732855b3a340c7822f055a56b449685e900a90d4e74682a30cb2063c025855113c22bcc1c590fb0842107c38985cd0bfe188c06783530f6e018439e882b132213f429d8754883f3a341c5841e88431c3420fc1d31bad106e0b48e8d04d2063c1c5841b0c4618e431b870d017a03b471881d31d7e0a2220ec20f2b9633aa20dc62104d1106638e8269240e1fcc80487fb08320d7459044198c6e0db44c58cd50c4103c635c80f0882728dc00643a9869e0ea404944118ae60032206c3b926cd02de0c080b687230e4407b4403911a05ba0f7c36706d608fc0f743ff800600720a0c763028205d43a485c3063505063b1810d07360e0c2a385a3241e01d42ed834102810fde882874b0e9e05ec00283970ed213ac9fe800e87e7228c1c1926e87e3591c10843ef8336005411a83b7870601d2108c401274a0842048c091042202d21bfc43522763274b23836706d60edcadd437586fe0dd400743ed91460e0c64543bb848e00721a5c88700390a06256826b83c2076c40f4233800605ba0dec0c1061d06d629e80d1126626420b9c26b16022c141588281077605cc158826b16022c144ee87570eaa372435c87030ba105ce158826b160205cc35c8dc882e70ac41358b01069601345848173160608cc57b81bd160a27746e4824f0a6e0f9c09781ad036a332a097c7dd12fe04bc39c882b0e150f9e12785370fee188c6c8871720fa407441583d70fba21141e643bb856209ac5808df51b910316311862109fa1c5c29d83e51322261c062833d099e0eea1f2c53b131226441e69083067909ae15891b3001a2324265834a837b08cc0de4173856209ac0b943dd8e4e4baa1cac7ff190905ce006817316020ac446488bf23650d263a4874f0ed2292a157c6011f1620dc19383950a5e0d2435f836d121e1c4c15781e32112581a1cac6012a1e3e2c2b0855b2112462438943498c021c447cd82ae82e70ac40b98af9160a0a067038dc882e708cc084870700862bdc5848b0513ba0ac41ee804102e60e54569832d10ca2bf408a82810506093c12a87531b2e0b7c1a4439585620e541198af700961da455981e310ca1c1c57e8115049e593c38843dd87ba05ce1198af70e0e154439a8b050562219457e8115049e14dc0b986651b462aca0b9cafd0e0e045457d81730c463644310907d22da04841f1d01d1f090f7643282b1072a1c1c57e8115049e149c7d0857c872b13cc28d862115f50d2e0018b06855b3a34482818e84d701348e04267831e235c241833903e108ce006826b01ce2bd20f8c38b228a3a320a7c14f02d20e540e740e1906a16c441b4019845e573c021822f1ea62d4c57b83ab157208cc13381f117c60e2c319834b168e1dbc025866b0c2e456c00c80e116ba18dc2e486d31572099c156863a8697010c1178f5316a62bdc1d58ab90466099c0f88be310ce2d746908dff216e06dc156c75b1b1621c4000828c84cf149c434892d1b8a2d2a119c22f16a608cc5a38b5710d22d2c66e87f30559) (ReplayFast.packedGroup 6 0x36ec6b2820900ce1a7c6b2838d017a022c04e886511220d7a04ec205074e21d2045c0670286226c15f808b0c5618bc05e838d0d3e009401e817701a6150c04e80411096160204ecbf911122d74a248ad080cf009411d82b11b76019c07186650f4a085c31884f30e7a372a033c23b10ce045c11d88650476219c11d869f123602f41588bf9044a223456491ed17210146228913b0e5d013e4448031976e2d7456882491b45009601e80dd25961a7c6b2804f10ca038c0d28d83071a0094abe911529ee364c01840259aca013c3d2821701ba027401e8dbb25961a7c3e6886501c606940288d8302420afc16886a9071a08147278a7b05ea07fc007845125ee06042e4815301561984604873b0e7a00945fc837704a602e45ab8067168d02e63fc86b90d7e0f4c05c404f81ba219c08b80dd10ce219402740dd9aca02740a186a70d520e3434f817701ba038c6c180eb0237222437140eb9c9e0b0417a80b5059a06041cf818e81bb027406e80eb10d2037408bcdbb04123592075cd650f9a36ec34f81450c62296ca49965106d503760758869013a35943e682bf0116138405e869f071a00f45fc80dd111258dc38640eb8d3e0e345fc82490e36222425c8b7281a71a7c1c680eb1aca1aa40a1817701a6080c6dd81f10236125c0c281d081a71d3471d923f0b360aea04ec23b10ca36ec11d92cb013a038c6b281a51b061a9c34f861d0d520e3401e8bf901a64454a7b8d932af9034ea1582f51d76493410b8a21091e22dc45c818101a617bc293824f17222e346f98b92813b08ec43381310476219411d8867009f4b2c34f804f071a027412183d904161ae41e38192813b4b2c6dd86a91aca0e3408b8a7b0312022c103809d04e20a9417184012276123c0c0423b871a2224879413182622a1a104c36b046a0822098cdbb0d4e359408b823a81bb329c35e86bf0d7627045ae8ad116562f340f19113025604c4077855701ba1d6a104c20906d508eea15820984760822124c6b90d7a2e62121c54f167d08be444801c8457381c06141f18f7e0afc0a1889f1aca316410381890411063e3a69252807b1a9c01e416196ba0ebc578403d82c200f41c58c651b060d9c1b280e500ea08ec1434161807a219c083801c807b004c0a792db007a1a7c0c78161027a057c69080c2834b111442e416180260e2c0b087c70026053c96d869f031e00f41cc954c831f07ac0c983990f95058621a90e4829f053c5f6819e82b71fd464241098d7e0e0207fc6b90e05034e2dc83b481930d6c3ca406582ea018c73180048077005c1588064802f005c117803b1106058405280c8810b2194032c22f0076005c03280a50019018e1b0878e80770034117803b00c60f6c083824280c70694117818f00c6005c1c580d3010a090a069cc8b01a60ac4465815b07890216444822f031e06941cd8075067e229407f80630076042402580170716021410081f1041f0ccc0c140ff845e06946458017031e018c08482c903ea01d407f824283e300a487541a58706005c0aa822f00764964444824281a7593406941838582524c16a83972b0904260c18243001a005c0af8165045e069447181cd111601240f88269002e00ec0c7822f110e05bc6d786bd07360e0c03a8109188e09b20f8c22f059602120f6d0890c4d069600b81830486003411781a5085e08c20d2c03b114600320c1c00d007608bc92c82b1002e05520a8cdbd0eae1d5412f838682130cfc21582c11fbd03fe444839a815322241c140178152005c1c98173161e03fc586810791120e3203dc07b014102a600b839301fe2c340838269021218cc38e8017072605cc587888906fa2c04801801707262c140c78173161e09cc11784a1015232f445786c90eae1d5412f836d0106262c4b68f69022b054429d40a9802e0e4c1b880a88213005c1c980ff161a05cc587810715fa22241be8b01022a39bc20c8373115d041e0c78017072608bc1c5800d068a05cc5878e1d1c3503fe00b839302e63a8a01dc03b00c501561a28cad11c20152031c0171d1a0e44084405381fe03f4029403b80760ac40648107071608bc01d82b1001a232c603806302b707cc26c847b02ab2244024403b8486041c01d8887111205bc1cd8c06820f005c1c981731d96005c1c9817323fa005c1c98c07073605cc8f740a98eae2c12032c0850485015622188e8802f08bc0c781691d1a015400b8b25068a1d8c0328b2b0562235426380a90f9e0c92054c8d5068a4504774815480cb003402a8017164a08bc250903d0f9e00ae44483ec802f005c14480a9163a36bc02a822f09422bcc0b483ab002e0a2403280a9163a20a4083824310fe2ca4443802b1112180439a8e8d13c2063c3e580a704d20e6c1c1871302b601d40c680a31c11056e3648cbd110e180438981e50876251c3fd87d32a1e0c4c4304107802e0a240548b1d1b5e21943e540a9845e104c02a406580aa08bc0068a37002e0a2458e8daf0f9622ac4328b2a80ab05a4746822f00ca01540c780a901a7238cb02833f1ac502a606991b080cb00340b480170512019438e8b1d01a6090c1368e8d045e221c0158daf0f96029c05440d380aa005c144826d045e0ac40698b291196311c58b8c050191019602a81691d1a063c117838b068a0194595804d11aa131c01588e909ae120c0078817020e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54a5382fb1b7a31dc38180591eae253c2c486d7209602ca0ebc3e917322e1c50c877b0aa21c1c44a900903ae2cac5e687f703fe2c3c1be81f11eae2bc419680d306d2247c8b5812a83ff1fdc5cc8b872012286487d904b1eae074411b89250d9e034c31c882d01f6198a0f8c4350dfa5482069c30b01a612c20ebca190e0e2f343fb8f57129e0da4095916b08a2056a0a8c0e102a107461c0836904de133c6b841c588c20c9c95b917101c2109a0ccc19900210696185916a82572664095413f886a075c09f418f809e00720c0c017009e2e1c0c0862083132d14448837c830302d40c087c509e61d2406d8e091ac50606027801702bb00d499d415b9c9e358a0a9c3690ce6133c41a41518db620da095c4cf023b180c339883881e71b4c8c740ef8d4609da05dc0bb1015034e36781c4816b011c5ea804f91120df2023c88d06f9009e6b1862304821ac2012c73b18c6009a00bc0b5008e005c012804f04661f1428d80ee809f02d434f804710ca030c0af813d03d63482023c017004a011c069851b009e1f14077ce69069222c43c8404f809e011c50b82b081a7013c5a980470d3e2d3c5a382b11c0e02fe4328b4a809f00940238173114a1a7c0218017017e013c28d80ef01a61f146a388fb0692085c3c887e9074e06a463e8d3b16762cdc59f8ad7065a365c7c5827d0bf2095412b891f068d03be6fe87cf1aca0bc4411404f817e011c0278865056222446878b3a81a72a1c05fc047002e236405f80ef002e011c93480d308220ac439a88951aca0b4443282db01e62e4492f8867189d03ce35c81452d1231c43858a130bfe22345048ae9152a21843fb8d9681df005c023926901a6104434f8bb1175a306c5718c5310ce2c72069c017008e034c02382b1199e011c0278d6505a249a407782b110ca03cc4fa8b8f17262e443cf8593055d03ce5c78b9302ba2e42077c2b10d72381c67240d391b202fe19d8d64809f1a7c1868047808e041c5ae4047850a005c06987cf25e60e3408e80d31052009434f8043112a054c0ad810714322dcc5e6804703c6013c1978869165616b405f80ef08ba03cc80340ef81062a4c0a840bf817e03bc095415b93a622245b98e071731054e1c6869f17f104760128107161d034e34f801702ee39a446c8a86802f005c05a82b11c5a02d443380d281bb0abc3fb80dc81a7005c3e380b510ca034a06ec60102a6056c05c40d3802e009434f80b502e60ac4153811d009a2fe461788910562187c5998b1101ba2cec35c824f1bea1544069411d802e2a1a069c5370301005e05a8865002d02e61358712802f02d401280b90562219c00b40b98d3e02d4069811d027a08cc04a81eb0172219c0b440b98d3e0734158824f004a05cc9348c1d0a4e30ec07b866511363e9c6ce81cf1aca1aa4353889f042e012c16080b910aa160c2be829b0c5e447208ec0b524d200940b982b10d3e010c0c4830d023a2d2c5c68b9321f62e3c0c789f50b5a050e386870b022217fc135411d8d3e009405a804303120ac44468c7f02862ee45dd87c1183a18dc29b8c710dc2114444f811c828702d44338142825f18dc29b812f0616076c665414383a202d4012869f008631fc0a182b1031218dc0b980d3061a37d41f48895034a07c40088b1304420bec10f41f1804a1a7c02180b5056218dc29b8c7118fe22346fa855107d205cc452861f112a051487d81810cc2367411083df0f56133c18889930742403445941a5983a18dc2938df501da545c332889b1f4e36746b2889f034a2b9a0e8c0b5004a1a7c0218c7f056222340a1817301a606241868df50c6e154430f8b55178a14dc0c088671231050e34f8025008602d415881890c6e149c0b980d3061a37d4076855124d228345de8b57111a065c5e78c1d178e31c40a18acb0cca226c7d38d9d1aca227c57581a5842e320438582c10096074c2f8885502b20a6c2c141898d3e009402180d3016a49a40b982b1032613bc18686b90d7e1aec5c6888d17222e3c0c482fb031f219c58c4189a1f627d42a8836906da262c0b88739070a1d543f4818590ea35920b8c4cf0f56164c48881e1082e43048b140d3816a0ac434f80d302be0734115813c81a705c40c28b4b01a62d1a0c2c1710d3e02d493482b117f206145b38daf177906160b880250d3e010c05a926918fe0ac45fc8173030a2d846d78b92830b49a4158861f049e37d49a28daf16d214dc0c08867162906066aa80fd025e03620b8c0250d3e010c05a926918fe0ac45fc8173032613bc35c86bf038e2d840cb86010e2607845c782af0fba09bc0a9c7ab1b0105160f08c80816b0a1434f810702161a9c937838d1aca22345ea82c110ea02d43a6414383c6475455783510e2104c618282ec80cf019c5a7406580ca05ec3a64019874a006208bc8910cad03ae8778a8681c7224459640dd85621ae459f8daf165d034e6908b52811746045964067976e116459b404f8bea1aec388403d962608945a74025a50a00f40128067009e038c6c186651b760dac0b882172b76022c965869f0d5218c427988650562034c448873d1671034e102840103fe4bdc0a9873d00822ef457293ab0505022e027817100ce038c6c181430d3e0e346b286a90d4e05dc075888928e1013e0458867009d02e630d8c6910361e4a027c69f01160e34434804e8117) (ReplayFast.packedGroup 6 0x8c0468889002644ba046c00902ee00b401180690fd2005c16980430f8a31e40d384050216434404688891116004ca968b3f13ca2bd4224904b05a20b9c17883330dde209419582f907ae458a034c7c518f2069c3c8878f05ce0b3a011c02d001205dc0858017112a008c4f48b4916ae2d44444813100862bdc01bd0fb11160662011c02d0ef600240bb810b002e225401b8043198e43440c4812700d204545dc8b032096038445789d52d06118c0a885f907020f5c339802322a9038682586c70d9222ac8ca812b064e152c0708860825704ac844862082a317fc8b1412b949a19cca8784150a39045644a80170012042c016877b006e010c86881770312049c0348cc71f6a054431981531f6a331c36386c902b61b243638fb51116331c5828757196e01640e2833d01722644300811480d32dec09580692bc9049e8688cc717022ef45e38b090eae049c319809f20fa5a0c45782ef1eae117c92a82c30d1a25740c7cd2904c1027e3aa86c71eae311c04f925504de1a344c483850e71049e5c084ef17265a0c8c9812683130024085802d02ee06243f988891116060459d41898012042c01681771112222c59f818187360e0c9378e74824f13bc5c98d2120fa3d5c92a8351024d00de016800902ee00da0b1c7c50f221e3c52593f51a8d054e45789d520fa118c23085f902a50546016800902ee042c4448131008605447da8c9502c622bc83e846308c2054a0b1cfb5192a1b24512815b813e22ac339968a82a31b1c2fc89d4827f0a9c4ee413187360e0c6328e74825727c45ba86c3099222bc4ea803708c23ed42fc804315f60e0487d809f04dd01a64f8845f073248d465e86c9006e2bec7da891100d219cc194412784d61c4202fd07d209208da016c02d0012042c0bb888900262a1a016ca97150e0024085802d110e017c434829e80bf002408583f5198e4e9c016863321a2016c4438bbb178a1d5c02c875500be2c1c7e18c470daa2624093846308c222ac1eb89d4824f32f408a405f801205dc01384470b8e01d431180bd1a99016e00b9328805b002408593a7198e3aa44438b9117762f14361907d00b5009e21a88a280270fcc1cd87d88013002402f801c8013009c02f8009005a2f0cb4d8b0f0386005c5c38b5d14321dec414889500262d14091cfc5032e1edc189868c823b065c34640f98616247c184813080bf017c00440d3802e54b2042c821046d00b6016837c80bf43bc68c40479a862b42016d69b0f7e237c8778c79008e38fc0168d62808f237c25e8524805b0bc419987950fce0e7a013ca87002743bc004c18f001221a4009872f004e34645958bcd28ea2bc2013c181005a048c54380138012004c1e08f1702b621a40d74013801221a40c080090ca600b401380850026053a013c047152e4e9c0c080090ca64d3442794d4802710d400b8769058a08fc0f79647193a10049d282cd19522734014800f054a072c32485671ee230f43a84009804e002468c801c801306040168013004e017c0698009050e1a8c13a40d38386006470d40098ed2058c11f9663034622743ec800880bf004c01681810aa21c1c00b804f14322d745c38bdb1732009c5a2813f179a0df463880f915e20cb402f812b01a6365c7c580e102a246b430184550df103e63b485dd1a122c3c10b8d3880bf1fdc638832d0256034c1b48947133203e402f8409023a12cc16f81e705060eb409387530c7503e611b80f90626387a09fca87004f005c0278b8717322f6c5ae802d0e6a06042a88707112a0df4023877b004e2f341e08b0f18e21fa40918af1065a365c7c580e10c06266c4d5963082471da447640f9a2da1b6a009c02d030203e401d8013058a053a07cc02d030203e4091813f16ba2cac0a4876928e105265a281fb1a120674587413f9a32048e01680f90f8a1dec39a81810aa21c1c00b889506fa04fc0278bcd16ba2e1c5ed8b9916562c3c7e1894f0b5a31c41b4899913520f043f4833706261eec301950e81f303e4023c04717a903e600b83f5269a38f473c8c83294e1b4444388ab0dc22c8a016c18f024600b443480f90732013c59540f981f2048e0278b5c81f303e40c48d1901f300b4434804f17862f3405a802d002e2e1c50c818103e215443838b2b05f607fc1768c531b7a01645788203161e3f0c103815101de0c840d4845d06f2048c07680f902920c3c331800f0e7a1e64163821705ee358a103c7551b7a1aac29a87ab00424522101c017170e1bf415b41ff809e2f0c0c080b5002e07c45e68b2b05f62e1c50c85510e0e1fd40ff80ef08ba0fe4483803306f212c416c825d01f220b4187873883ff005c5c381871f86301c09f8b0e83e3013c5ed41d78962474c25641a58b96173431b402d809e00b40c4412b881645a425940ef86d2074402f812a8167101c043402d809e2d7400e802d038605841d8839915a203bc595402d87d2013c00b8bc317b62e645c38b5d143202d43bd81810aa21c1c0eb80b3179a0bb463b8059005a2bc4196825502a206940ff402d97322e1c02c8c7716560fa450c85510e0e225413981f1161e080c0ff8f57209609bc11b8959124a0984367855d005a18e456880bd01da19ac1e18aaa84070c9c393841702a107fe48f916b03a102ce00b8181016a013c5ae8bdb1786075c5cc8b87143215443838bcd05da)) (q (ReplayFast.packedGroup 6 0x600b80090196010c09f80450ef6008c41488951492000445488ab2aa2118422f8abd162e2c7c82592550e321d5c137868d23c225640c740018012292402280230196010c09f877b1052225403b800101062c7c57980b19eae2394825868d0f6d020e02280230f7e01943bd882900b631141bc85ad01da01fc45787e900c629cc6138a9a80ff1b1c3648335010624ec4b681d703c602c2000c13f17722c845828f5700b60ddc1bc904b232a09bc346893712b226cc6948d1d017622bc235807f0002098a05dc6c9016341c431140778012292402280230f7e019400b80cb008604fc4148b7b162e2df40588c4511ca16b405d870d00ee22bc0ed81e30c6e1fa440383d300c629cc05540bb8d6e1b1c36186c901760cd42d491d5127649bc081810d138e0d8405540cb808a008c040912f00460114040872f002e0024414952d069e2254868888b16222ce44f28b3b073251d4019825f1eae239405d88af20fa201c135811281771b1c364812681031efc032843508020e6c1c195d2808b0eec0228a2f111a011654380bb10d20fa405d8009008a2ebc00b8b7f16aa2f54504802301022e443618bc501962c1c31b907d0a7214c45b596832d1203841c08ae912c2276c15a93eb0929032e1c18da3081a2b2205dca87008a0024011882917aa2ebcaad8b23053e016c5c88081178a03e4a3a8ae880b71b0c07988af0c6e40246d08077017501160228869150e221c02d8bcd173200245db8b5d1432008c04080cb00862c3c825877d01be34845b980e115e24bb4b44838113b61c6413740e18ec21f3c71580e1039203d44fe860d10ae0d0413240df8efa412c50c86b70d8a038457892ed07020db448789db04de12543108d1d09fe094410c8ff28197032c011404580b602040118009110e2d745db80df161e412c0748a870c662f3459583990b5a286402280f915e212eca3a89db18a611743ff836d092a24e46d180018002040a07cc0130f9e05041ba838f113e4e92022cbcd16561adc0708af10976314c0db85d9008903863e7814081bf008c04080cb8f9e0e6c1c1807504823f540ea40b9933a1812040c0810775027e1cd83830c42188c03a82d10379020604f8bd5111a0202042c1e103220c5425984ad13320bfc1b44081802e027c5c38009176e2f0c5ea8b5d1432008c414808120fa02e40218b0f179a35cc41082c304de25b404280e11a3a2b448458af1105259fc1988d5307021ffc1ca87551b7a2dcc29385350ede1964025802101461602042cb87143241f404289351ae620844148b990c7234843be8b7306a21c440ed81e304d603841a68ad110022bc4595810100961d5c3b783c3220e31d205cc081002e027c5c38009176e2f0c5ea8b5d1432008c41480fb150e223c7ab883b179a02e45cc80df03c62b44065886915e22cac7b192ed18a61ffc13540b997862f347ab834f20fa286444a877d01722b440658af11ec64bb411b842703620da205ccbcd0efa2f0c7ab907d143230ec07c80b881f7005c5c38bc316ba008c1c5816107620e645688b2b04ee21a45cc81370c6e13cc01a85270ede012ca1c40df87d22e1c5e18d73069e41f450c88950e2203ec434811306a20a2c5954081802e027c5c38009176e2f0c5ea8b5d1432008c4148bcd1ae62a1c4478081008647f48258821010a0b0c070896d188e037c5cc8869165659fc1988d5306d21ffc8b240dfa096021449e88211ae60a7436280df02d620046c58757294e18d412d8cab074502060048bb716ba008c00b808102c20ec40658ad081032e1c5e1883b111e2f346b98a191052020456880cb15e23d8c97680df173221a45958f192b8e182206fc6c50efa0cf4135899f062902061a78b8717862f346b98a19112a078c8f3808101f6109c1378b9907ba0f444ff40cb886a0f3c9e6836501be0e0c343408187d20d3c3198b87112a21a45e18bcd03c603ec6b98a19165659fc040811304de09cca3a854d1e3102060f180cb0e2602040fe4113884e0b0c96140fb8f4e478a070cf57209610f41138061053a03341ab899f121e06aa05cc1e30f1627fa04fc88927ba4cfc0048017013e008c41480b910d2002404f8017004620a475a8ea9110e2f14b418a0920fa22545c896210efa3d5c0708b07032e1a3454a80fb0225038600b8009004620a404f80b91d523ad45438887178a5a0cb108b911eae03b483e888b01c222bc3ab845104960dfc1dc838881c30d3c5e28895115203841d7814d2aba04561c1827681c31df450488e5152a109c0d840b99d6a2a1c524888720fa28245dd829f2ab62c8c5e28f57115e2394235880728ea0b0c08a409f952e4cfc00b8009004620a404680b900863ad43618895114e221c5048b07013e2f1205cc08d0d8e1b2400b800901c23ad444a8023105202e443480231052383499f888714120a7c5918bc511ca314c2d68f57024f020c08ac26b12da075a05cc34f0ae23db443488ad0d921b1c36180b9053e2c8c5e28809022a04841598622822b239436386c9067a267c04189ad159216648ea810b862a1ee468940b9915a1b2436387fd100a178c5908399017102166b9808481c34d3c04640b9933235cc0708237017209ac30284ad0a0631ea070c7a710bd023600490d0805b44e413240238012042c4448023040200b400481770301008e00481770216) (q (ReplayFast.packedGroup 6 0x1ae47de87ca807f00044328017000200540118b7d07c201345a48b1707322e045bc89f105622dd41278df50d7231c429b80ff1d2e53cc321827916622b7421a832d17d61c82011ca870046005400082b1086a37f45f48623017a14fc10b823f05b622345e78b2315d2095c13e832d16a900f692f8c4e8047000415880171cfd00560188001056200f4716803d002a0004011834f0562005c01f80e300020ac43728001056201345fc88650e2e32540228c2f11222ccc35c8df501fa0f9c06c40458c4213f43118c47185e04444bd9199049e37d40a280fd036900fe51482b0807b00540008023009a0d3c1588017007a2eac5de8b7b163e21943108b510c46071c5c685510d7246640a283030e320f8a01ec00110ca00fc00a8045169e0004011804d05622d5c3118111162600f40c98b4b02421c341ae8b53031a0bec21d40458002219401f80150002008c02682b1069e01147ab8c950c42188c38b84fd017a14fc10b8051164a1f2c58c8b21022241f480e8d1b0d99014631084fd0c4632547ab8c470e76014402d8b9302221eb406285930ea9016e35c9199049e36440a28c77203a03fc0688757126220ac05c4051988e2f1c5c781110f5a1ae41278c3500bd011600a830d000100fe0008023002a005c5a4803f009a2c5c1cc8b8116f227c41588b750d720d746d78df501fa2df409780d8807f21940004023804600c643380008047000401188c7150e009e21a8027195a51840cd8210804700041588dcb002a0004158801714262fe4543888d086a2d545bf8b23053e1c5c7ab8623017a044429f821704221cec68d8799004e066c45e807300464f34564859923ce532c54a4023848a56ec1f7848f2275005600088c909360004b4d88c9088e2a1c004c03f056210d46b182e91a9a44ec200848f002a02da000c001045e00c40048051004601143df8017112a016c5c3862109e601943a48d470ec6292c9ef829506661ad40a54065970e2c3c310862320962d7450c877b10522f0c7ab866d023a1cea031c86900d62e6202ece0705ad00c6000805b0dc6005c004805b00022e1c31180bd00a210d41b383b910d200c2028c05d008a0144011801700b62d745c38b2b161e18842798d4720aa085c3b0876311f2058c202806480bb008c022805119ae053c000877b1052002400b805b16ba2e1c5db8b2b15e2188438b84f31a8e415410b8bcd0ec2095c5b9827f04fa15542ac83230eba023438540518002008c0228017112a0174448805080bb00ec3bd8829111228645ae8b8717860ecc5874051800208bc0008cf7000201140048017086a014402d8b5d170e2edc6d1862315a202f429f93cd2b7610043a1819b03720f12028c023008a10d4000877b1052002400b889500b628645ae8b87176e2f0c59586bb0d7e0e643108623188e141405e853f06ce021410b873b0d1a23948eb805103c656ec1e78ad080b72224000c0450046002400b80010196018c02e824d00b6012202ec0cb0ec655c452c839b0635016e00b8023008a000402d80cb00c600240218869168a2cb459b8af52a4a2cccb448b3b2d060172032c83f18f10176598904b1676279459994af0e321df43b083811a1209bc10b915480b70174100801700460114000805d00c6016c8c0801700460114000805d00c6002402d824d0ec6222c0a48b2a80b70024021872f008a1dec0118829002e2d1458889e5165a2cc459b8af5232a3f0c8a5837900b62ceca3a85ad04ba2b5c03f8763115e55c440385510e3212541a88b4280c70b4c0fd87611e220d6c9fa85fd01010006000801d046201761c1804500461efc03280b28003011401180cb0116008c02280cb0ef620a40048017112a019c50c8b8717862d14000804302462c3a000c00900ce2edc00b8b87008a2f0c011800101962d145e6808300c6115c22a805d20fa034c058870b0b9e1d5202ec0cb168a115422b8bc3179a1dec414889507360e0c03a82d1011a1d542ea854d06d202c44d5899900ba0784085408d8bb20462041c067000205841d8811515a1018e0988b8700c6227c6d18ad1077215ba031cbc3179a23940658b4501760d3c50c87bf0ef620a444a806305da1d542ea808d0162095412d808280c704c43f4806307360e0c44f807501be0c0425881e315a20ee4109836481bf1764079808d8d8a0b5a033c023008a00040658009002e023403394a901961164598845901962cec231846101c222a43aa80d3a0fa4c4c058c39b07064b24079408d80460114065877b10520024069808d0086222c44a8b3915ea2794058408d81be034c0468023008a000400480e9075e0ec444580cb15ae045455b40e98196225444580e881e70da46438f57046d03a61a78b3913ca23947ab80e12d0622bc83e8807084e0a02070c8692a49037e011804501964e4a069c023008a034c065c7bf00ca0e0c059d26f08020b04040c39b00e90006022877b004620a40048017112a000450c8b5d170e2edc5e18b2b07322f34040872f168a23940be8a4704ba02ec05980839eae020a05dc1e1081612b2041c3070d1a1cea040c39914321dec44a83e901022c3c8259255123a3d5c16140018012005c06580010e5e54b43e38043027e222c5888b3915ea2cec1bb88e504ba1fba000c0170012032c021813f112a0fa40008b4916a22bdc03bd2550331) (ReplayFast.packedGroup 6 0x1f603e956100ff400c6298b0480fb3474569406b994e0004250889516f62becab6801080b301aca63801700d601f408395330d8e1b24a96888b198e2ce45888ab716761fcc17d875700b2479c0e8407d80d6531c0358017020e54cc444952d11162ce45888ab7155e4ed43f98dbd013d01ae000806b0792041c030805e80d701949de8065274e041c01d806500020a4409f8037910e47f400084a1112a00dc5dd4067827e00ec4438b2315922c1c23591791b7e2abc16e877680cb0184083888b15ea411c59840619112011202fc001087e33341f88cee80b7221c5dd8d1316d5015e445952527c90126082810c808b00041cd8383180e01d4160820e807f0004353808e80670b2c00040319c96024a00cc01916f5008e000843f23e500865928bcf178e31b4575401996fe2bec1489326802f00040ee80b4802b0774000400788ea015a000c0010562001c0198031000e00040cf801502e605a400c80210092101c00b40218032001c0b48021002f000400b8007023e067c011801502e6188402288f88043008c000801502e6001c0cf8019082a0fa43bd8017023e05a4032904b02ca1c1c0d08735112a188431184f306aa030c01f815f09fe13d413782c310c200844b2825d041a0ad403e87dd1ab100fe01187c50e92005400082b1002e1da41a48295066616e45108c130789006602d8007800e008c0008dfd034e10143e7804d002a05cc00c82b1002e00fc38383c50b5238fc4328e7f209630dc16d888d06ae04b45c88ae9049e14dc111403f800e00041588023009a231c4468061175d001e00080070aee005c00a800102e6006403282b1000e2d245ab8111186e2d4c028803f01c5014e1e68042807f0ac41f489e9017e093c29b86e102fe0222003c00110ce0054000817300320194158803f0c4213cc31180c70e2e34748258c7f00461cd445280530ef6351c10b8357082a017c033806b000e219458c406b8222105431180c70e2e16b41eb84951b221c4c6de84a507a5019e08886210c46031c68e8b2100d6019c021908904dd017e000801502e600640328023056200fc31084f318fe014c6a3821706ae10542028d3b0f8a1dec31180c70e2e412c4528b25178e2cfc2d68c2900be36f41f585c9040a003a02fc08d0e321c3438585cf04d5014e3108623018e1c5c68e904b1426044416d888d164616b4448838106d224fc0c5805300be0f5c54a86b90e2642242d9809907a500fe0188023002e0004158801502e6019400c8c7f162e2df44468b7f0f8a2e044488b3100fe0d5c10b8d471a1202043f4878f01aa4fd42db876924de0ff4228803e81031d5c1578f1d0ed22d7a03fc01700020ac400a817300ca006463f8b7d0b5a2e0420a81430d723a12032c00105622fe4011800111920ac4030c8bf022d014635f83f90e19010e49b83810206430a019c04d0805008e01180010066013411940338002005c158801502e6008c0cf809502ca219c06181690076047c82582fb0342223404387b721f630dc3108407099e0c3c1b1895f04ba0ad410640078222188435c8df51a420c0c38c828d2106001a011c00110ce00540288001002e2254032804d0ef6010c0b982b1027e008c825803316a22eac58f8bbd1772188c38b81110b5a30dc31083350702250c448818b00a6293424a814309f2468412e86b907ca1d6a029c41506ae08746ad83cd09ca19fa019c02320963d5c01986230c421edc3368929003500ce7ab904b17f2065c311871700c230dc31087ef0cda26bc27e873b0f7204443668fa91642116c12c803280472de45a48b1716f62df45c0805301ba008c2d681e1028a244420b87130966044422e882f10620db43aa873913160e12011c5ad00a604440a186bf00460da41eb81710e2620e41a184a7095221341ac406b8222188435c824f1b260c0c38c831880cf36843b84065802a014400081730562005c43280431cfe32545fc888d00ca2d545918bbb172216b40f4406597f222345048b5517762e4462386230c4230dc35c80cf0a0a13f41b1863706ae10546c8829d034a44aa029c229082a23e2028c00110ce00041588051022e232426540518002219400a800102e61c1c158801701d6331c73f904b111a2f3c5918bbb17222f146d28c6705f631c40778b5480132324b4d84470011011627981b2802b0004432801480471aec08440158002219c00a8001056201140288155002a05a409e819f03d630ec07b843500460c7c0b2814f039e0cb40328721042e44940614051802a01140e68001056205a40cf81eb012a01440e78065009a059406181a105f6014c3d6814280a7030c17d813d295a314c3fa863900a6086c39d4051802a04f40228001056205a40f58c3b01ee01440aa4065802a016e119800080a3005400b811f086a309c9e64045802a000415884031192126a01fcb7d28ea2b72011c001002e07da00ac00110ce00044328001056200fc00a80230f8a0f840268735008a07ec5fc86230c4213cc4138d470b0e08fc0a780db29ee15441278df51b221ae464084e3035a02b48b6867f031a14244488167128a2612022c001056200fc00a80230f8a0f841a783e9086a30a404e820517d21c841d3800f047208fc311878f01aa166c2c880ab017a161c64e807503de11440c3812101a224ac49e8bf9008a1c3469b867e808b)))) (q (q (ReplayFast.packedGroup 6 0x2f3492a8c770a6e03c2008c00f17b62f0c00b801100272f543cd81388023003c5e18b0f002e00ec50c800109422254008803115e1004600b800f1786004c0118b8700222f6c5878b2b00762edc50c8001008a311c5b98025173204a45e6402580962d147e283d517b62f0c5db8a190cb22f3409c925505f61eac1379149017a3ab40ab81d301da3fc4386857b0e25008e1c68011802e003c587802315e200ec113824d1432000425088950021008e0078b0f0076286400084a1112a008c5c3904b0c46031c310836311220042011c00107aa003c00b8bb717b6029c5cc82491bea03b4011866500963cdc0ac4023849236bc5b94013802e003c5688bc3161e00ec0098b870043467c09c4013871a003c5688bc3161e005c01d8b2b176e466468e8b99170e004c57880330c9a30b2009c00f002e2edc5ed8bc3143209cc2f981390dc61e6400084a1112a0fa400d82171aca0b040ca400f804a003c0098021015209d2010c025001e004c00b80010016008c01c80210082016475480db07ea51946ac87990e960904132405980020f2c1c19366808300041e5843f277a05e48659367042233bc0488071016d00e601180010026009474a8a868047003c000801300160094011888900ce036c0fd4013804a222400993a700ce531a009c059002622240078025002e000401c80050082093407093930fe60efc45784510eae092c963838923f22cca020c025111200e4007805f000100e600981071112009401c803700ee2a1a01cc107002e004c444802500522a1c0008475148605d404086af0fb209941c1838f047a55ac15e83f680531f14033807c8027004c01c93a68027004c01c95aa802722240078001004a017c01c93bd0076041c09f80590002003c1ea803911120094009829104ca226c11e833f032a00a41508041110e2c1c61b83f516462dac7c48bc51b5e20dc2b08dbd0d92397c1c340399112009403394c7004a22240338107001e005c01c824d00fd020e000840519160d5c28c81b280ef019c06d957080cf1f1400082650706019a01cc00107aa00e402fc2c904c900e602280010f8a0fb4ab894652a66180401c805f04ca08f419f96092a52471201cc041052e17842b14037800a020a007c039004a0004007876504820192007c039004a00dc4448077150e00160008a43010205ec132839705720af400780050a8233b203bc88900ee00dc01c8025150e020e0008a43010205d452587d901b61d2a03bc889007200dc00b8076806f005c0838039004a222401b806d049a417ca2c406d806e020c3b4806d1a11020e3e2807d84ca0e6c1c18e0927ea147c3c795411e2e17b46c6810c80bf00046458441099a03241ad88cf2ca20a8202bc0011a8e146c165403980724e9c0838039164a2b2c5c0802500922c240118aeb111201d403e4049819a015cad74039804a041c024808311122a1c000843f0072017c26083fd2c8e3aec13240838002012421f8017004a2224035c26504821c82024c1070092020ca1b808500d62bca042d1591a3a2b24b178ac68107012400b824d000200943e2888904ca0e0c033807f95ae2c44a9d939280cf060c1bd806e80af085c0518d468093009401180170092015c03f90d1269e019a03fc057002e012401284111af9015e00b80491112011402b40798f8a000447d82ca80932224012804900db08f41324049802e01b402c810700ce1adc44486af004a2a1c000801300921da444d8265070638ac19f956b04e20fdc2608e88809304ec44d83830e9e147c9fa84eb0091019e00093bd00ce0a42036c02500da08f4032406d804a01b43e280171a8e34243b4813b27ea55043c785ed0bd62224024c0490c9101b60008079059500c6126806c804b00c49d38031004a222c0308b3e80e756ec06b824500e61e541e283608063222c012800100621d9497480bd00fe56ec0408889071a4772040c00108ea461203fc001087e447c032c88904c900c60328a8700ca00c40128017000221a44438bc52c4232cc076824b2589019603294cd00c20092032c88b00ca005c01280610002128457a8b3113ca0dbc59d87f319661b544ba88692a4a2ccc457830b060a11ba032c0251a4a018644480368063041c0188ac5230e2c0a01bc00108ea290c72780608063005c032807f0062093401b407f802e0194012888900ef2a1c00083bd085e11d45218e6702ea326c1db406182ea0eda017c00108ea043a012c02f004a5332017c02f004a4ef2017c001005e01841e5800b087e0094019888b166234ac5974061804a00ec64380610002128444a888b15ea01dc59840619a4a00960128061274d0096030933f00c200bc000802500fe002c8659547042e37cc5b58c6316fd01fe1f4803b006f321c00084a1112a221c8fe937100210096030802f000200dc00590cb2a8e085c0128290806f018401d8001190e22241c68037052101ae03f8ad280b3005c868402f80d601640178b2515d601f659f84692b3100be035802f00b201ac4458ad72a764ed2035c06b00b256aa035c059020e222403a806b177a2c945758b81161255845654075800210bc098839b070601d41608e4f08021304500406b820e01640358b1f162e2bcc55a8ad5019a10f2035c059020e3cec653800107d2128444a806b010201f4559806d156102065dc87f319f1) (ReplayFast.packedGroup 6 0x97c2328376803f00ac009801f150e00041a288e119fa051c0268023170e2c3c3a6847f037651a2015c8890026005e00088e1002d008e00a87bf00020d14470885901423cb488d401f80020ef4217847519d5004e002801302de007c1ff4021800a000421f81f4803f00141238013800a0004009801d00330ac407381548027229400280128023000400888e1068a219401080190f9e1d8c3bf90b9003e00a401180248053000447087cf0b7e59ba00fc00111c21d8c3bf87cf003e136a010c00111c210fc62b8c90803300440008cfd0022219400088e100320154010802390d201ea010c15d00220064444800100aa23841f64019804200444328019004600943cc8cad030e00a45878bc30f6e2e1a014c01110ca008400c8023004a1f5c032402580020d143b788e11976322c0508d5d15760c740e0402380020d143b788e11976322c42d401990ca006401188891d6a000400888e107da1e6402d40238002004447087bf005500860008011004633f40104023800207e41ea83168043004400082f310ca013c00c401f80020d144708cb91aba42e418e8615191636a200ccb0f170e00d4023401787da1f5c132401391120114100401190ca001400e8009048d002e002801d00c20802004c005003a22240228230800b000400282b11196003c0058a370936002408b400b8002001400782e10562002c1e2819b19262a1c007800110e60012007c001000a232c158800f0026219c0088aeb178e2c944468c53179e1fa40344011800a05cc000800f146e004c1d48011003e1cd415884a117f20064a1b904b186e347448c80170d7200f45c84019800a05cc00983a9001e00044658c790efe020c06d4017822218846d787190031004e0028001001e28dc15888670022004c5928b9309de30ec5658a130002007c465877f00d20e9c3778293098d004e002800f000228dc433801f002200ec39a817305622fe400980170d72498200bc70b0bfe36bc08884a1002e34748258621186e246400cc70d00a210ec0f290c3128e252449a897f17de040a00bc291150d004e01d8001003e05cc4658c791d361bba008c8650009003e0028867001e001400082b101ce30ba007c00b000a003c00a800102e60ac44328011209622345dd8b2317222f147ab8c7118ce43ec17d8a9480230064514400f800a003c663803b000205cc15884a110ca039c5148e2d1a3a3d5c04380111632008c5904011822230dc68e904b00a2004464086d50085004621d880305f6103c59d400f861a0012005c005000246a424840058002003c0028017170e09ec007801115e22cac1ce801717b62e1c0098735000a0004311862109e62f3412b938117aa339c6a38749042e036c13f800b024a2b4200bc0131b760012009c001000a005c0078bdb1786004c97480bd0fda00043b2821725d210fc6c180e51be62f546038d65251a0b941758333037d004e0078bdb1786001400b8b2b00222bc41ce8013170e00845e6813904ae314c416838304fa085c39b81d48043005c0078013170e2f0c595801115e20e745ed8005176e28640008c470c463d5c5b986210222002c27e8ad123ce03045e6813905f6025c3d686bf0eed004e1c6800f165600445788bdb000a00045e6938117aa04cc3714011800a00041e4800f00221e845c34011807e001600780170022004c00293df006e0014009800f002e4f7c0408a4b161e0004217801100422e1c68e862115a213cc147874f03e61f62010c0050026003c00b93df0102292c008805721e5001600780170022004c0108b0f071a0094002806d150d00965c38bcd04e62edc5ed8a19000212845b980290c022f54249883718320bf40184021801e005c5db8b0f0022004c0108b730ed210445c38d1d15a2012c0314021801e005c5db801300ba2f32009c00f17b62cac0098bd50ed60084017800f00262f545958011161e005c5db8bdb143200042508273004a2e1c5e684932cfe00c402f8b728063180482d90452a1e412c34b402f801e004c5ea8b2b17b61dac00b800f176e2c3c56880131656004439a8bdb143209cc0128b8723ea0334ad782dd179a124c6de81ed045a254c82582c2804b0e34010c00f21e6004e008800f002e00043e2801327be019c0108b870c4213cc6a38295149616e419983c505aa304a010c00f002e004c57893df165606143f481d88027004c09080110f8a003c5878b2b0076005c5db8001094201e45c3802100be1f140338017001e01e45db8bdb16e609941cd8daf1c121adc9fa8d0317ee043478b8d8c80432f6c50c904b0c461884063811100a213cc3a48bcd0ed22dcc30084f51c0e1c4c02990830875004e00887c5001e2cac587801700022b440248b87071a01e49ef816d085e359435382c100de0ccc16a839f03be370c73382eb09a900460078bdb1786005c5db8013170e0004008802102422c3c50c84a110d22e645e680238efa43ec7ab904b186e188453b84fd0d8a1b32009c00f17b62f0c00b8013071a003c00b80010042029c5cc8011176e37d4076802327be10bc23a8081258a3a840574023802e003c5db8001059619945fa81d31901008600b800f161e2b440118b87075600845e14023802e003c5ed8bc30026003c00b8bb700222f0c5ed802f27be0e345878ad10756286413988690be62e642ae824f1bea)) (q (ReplayFast.packedGroup 4 0x4e000843f1bfa0082005c00f02de002c1a54011801e0004004843f03ea00741188003001200440008013026201d444d826507360f2c865823500e633ba009c009001e000421f81f5045d000e007816f00060eec007c001001200140a38a870002051c47080268017000421781f48013002c00080190016000400780a50011003e1dd800b801e002c007800119fa003c00b800f000200b4000800700760044250889511122f0c50c8b0f15e22e1c1138621023614141f4801b0e75002e00088e10f9e002c543800111c2004463c887b1915002e7598000800f000400588e1000e2a1c000800b009a004c04d811a8027005c005c867000a00740058246802300040088a37003e000400980110f9e1d8c85c88e10efe0d140148cbb0062322c6fe802480230004008802b0046005424890f28047004c008802b0562005487793b8802300ac00080130022008c5cc802d81ce01345434023802600ac00f8023005a0004248802e80630004470805500f500be00f80130056008c879802d800223840088cfd028e01343df8b0f176e2f3412490e91a4201ec5b94023803e00ac000801311c20ac40168955003a28645db8b2b19fa00ec5878b8700462f545e6967f03d1008e1588001002633f45c388e1005a2c3c5db8a19003a01144ad8b4503d2) (q (ReplayFast.packedGroup 1 0x3c000800319fa001409980070269003e0008cfd0041002e0008009087e0044005806b00120044009800f045d002e00780090022004c00e800b0461) (ReplayFast.packedGroup 0 0x68001002a000a000c0010012002c0078cfd000a007410a80090016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2819,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z3925,Z790,Z790⟩,(R (R Z1479 u89 89) u125 125),Z2028⟩,⟨⟨(R u7 Z297 7),(R u61 (R u57 Z3110 57) 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z3991,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1567,(R u110 Z2304 110)⟩,⟨⟨Z495,Z3321,Z495,Z495⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,Z2432⟩,⟨⟨(R Z628 u69 69),Z3635,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1355 123),Z4119,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1849,(R u61 Z2714 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2854 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3942,Z854,Z854⟩,Z1500,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u110 Z3204 110),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z4007,Z998,Z998⟩,Z1587,(R u110 Z2368 110)⟩,⟨⟨Z527,Z3384,Z527,Z527⟩,⟨Z1163,(R Z4071 u115 115),Z1163,Z1163⟩,Z1742,Z2471⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3750,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1386,Z4135,Z1386,Z1386⟩,(R Z1900 u69 69),Z2757⟩⟩,⟨⟨⟨Z141,Z2892,Z141,Z141⟩,⟨Z889,Z3959,Z889,Z889⟩,Z1522,(R u123 Z2206 123)⟩,⟨⟨Z425,Z3257,Z425,Z425⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1620,Z2387⟩,⟨⟨Z565,Z3445,Z565,Z565⟩,⟨Z1202,Z4087,Z1202,Z1202⟩,Z1773,Z2579⟩,⟨⟨(R u71 Z720 71),Z3867,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1408,Z4151,Z1408,Z1408⟩,(R u70 Z1947 70),Z2782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z919,Z3975,Z919,Z919⟩,Z1543,Z2262⟩,⟨⟨Z460,Z3305,Z460,Z460⟩,⟨(R u6 Z1077 6),Z4039,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2412⟩,⟨⟨Z583,Z3519,Z583,Z583⟩,⟨Z1312,Z4103,Z1312,Z1312⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z755,Z3909,Z755,Z755⟩,⟨Z1424,Z4167,Z1424,Z1424⟩,(R u71 Z1994 71),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z798 1),Z3929,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,Z2040⟩,⟨⟨(R u71 Z303 71),(R u61 (R u57 Z3117 57) 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z3995,Z985,Z985⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2444⟩,⟨⟨(R u6 Z635 6),Z3644,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1369 u89 89),Z4123,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z1874 u5 5),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3947,Z863,Z863⟩,Z1508,(R u110 Z2154 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u61 Z3226 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1601,(R u110 Z2374 110)⟩,⟨⟨Z538,Z3390,Z538,Z538⟩,⟨Z1174,Z4075,Z1174,Z1174⟩,Z1748,(R u110 Z2475 110)⟩,⟨⟨Z686,Z3810,Z686,Z686⟩,⟨Z1390,Z4139,Z1390,Z1390⟩,Z1905,Z2764⟩⟩,⟨⟨⟨Z164,Z2899,Z164,Z164⟩,⟨Z896,Z3963,Z896,Z896⟩,Z1528,(R Z2218 u105 105)⟩,⟨⟨Z433,Z3293,Z433,Z433⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,Z1626,Z2392⟩,⟨⟨Z569,Z3470,Z569,Z569⟩,⟨Z1212,Z4091,Z1212,Z1212⟩,(R Z1795 u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1412,(R Z4155 u115 115),Z1412,Z1412⟩,Z1958,Z2786⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 (R u121 Z3041 121) 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z929,Z3979,Z929,Z929⟩,Z1547,Z2266⟩,⟨⟨Z469,Z3309,Z469,Z469⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2416⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4107 u115 115),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1831,Z2689⟩,⟨⟨Z768,Z3913,Z768,Z768⟩,Z1428,(R u71 Z2002 71),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2834,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3933,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2048⟩,⟨⟨(R u71 Z311 71),(R u61 (R u57 Z3124 57) 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3999,Z989,Z989⟩,Z1578,(R u110 Z2359 110)⟩,⟨⟨Z510,Z3355,Z510,Z510⟩,⟨(R u71 Z1146 71),Z4063,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4127,Z1378,Z1378⟩,Z1881,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z3951,Z873,Z873⟩,Z1512,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z379 1),(R u123 Z3242 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2379 110)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3417,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1186,Z4079,Z1186,Z1186⟩,Z1754,Z2481⟩,⟨⟨(R u7 Z695 7),Z3818,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1394,Z4143,Z1394,Z1394⟩,(R u6 Z1921 6),Z2768⟩⟩,⟨⟨⟨Z190,Z2905,Z190,Z190⟩,⟨Z902,(R Z3967 u115 115),Z902,Z902⟩,Z1534,Z2253⟩,⟨⟨Z442,Z3297,Z442,Z442⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,Z1631,Z2399⟩,⟨⟨Z574,Z3491,Z574,Z574⟩,⟨Z1280,Z4095,Z1280,Z1280⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,⟨Z1416,Z4159,Z1416,Z1416⟩,(R u7 Z1971 7),Z2791⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3085 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z950 u115 115),Z3983,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1558,Z2270⟩,⟨⟨Z478,Z3313,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),Z2421⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,⟨Z1327,Z4111,Z1327,Z1327⟩,Z1837,Z2693⟩,⟨⟨Z775,Z3917,Z775,Z775⟩,(R (R Z1449 u25 25) u157 157),Z2011,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3937,Z847,Z847⟩,Z1494,Z2059⟩,⟨⟨Z315,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z315,Z315⟩,⟨Z994,(R Z4003 u115 115),Z994,Z994⟩,Z1583,(R u110 Z2363 110)⟩,⟨⟨Z522,Z3376,Z522,Z522⟩,⟨(R u71 Z1153 71),Z4067,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R u110 Z2465 110)⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z4131,Z1382,Z1382⟩,Z1889,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z3955,Z880,Z880⟩,Z1517,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z4019,Z1032,Z1032⟩,Z1616,Z2383⟩,⟨⟨Z558,Z3425,Z558,Z558⟩,⟨Z1194,Z4083,Z1194,Z1194⟩,Z1763,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1404,(R Z4147 u115 115),Z1404,Z1404⟩,(R u110 (R u70 Z1940 70) 110),Z2777⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2909,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z909,Z3971,Z909,Z909⟩,Z1538,Z2258⟩,⟨⟨Z451,Z3301,Z451,Z451⟩,⟨(R u6 Z1071 6),Z4035,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2408⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4099,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1812,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z746,Z3905,Z746,Z746⟩,⟨Z1420,Z4163,Z1420,Z1420⟩,(R u7 Z1978 7),Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3097,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z957,Z3987,Z957,Z957⟩,Z1563,Z2274⟩,⟨⟨Z486,Z3317,Z486,Z486⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1698,Z2427⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4115,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,Z1843,(R Z2698 u115 115)⟩,⟨⟨Z784,Z3921,Z784,Z784⟩,Z1468,Z2019,Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2820,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z791,Z3926,Z791,Z791⟩,(R (R Z1480 u89 89) u125 125),Z2033⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z3992,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1569,(R u110 Z2306 110)⟩,⟨⟨Z496,Z3322,Z496,Z496⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,Z2433⟩,⟨⟨(R Z630 u69 69),Z3639,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4120,Z1365,Z1365⟩,Z1850,(R u61 Z2715 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2855 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3944,Z856,Z856⟩,Z1502,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z4008,Z999,Z999⟩,Z1589,(R u110 Z2369 110)⟩,⟨⟨Z528,Z3385,Z528,Z528⟩,⟨Z1168,Z4072,Z1168,Z1168⟩,Z1744,(R u110 Z2472 110)⟩,⟨⟨(R u70 Z676 70),Z3754,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,Z4136,Z1387,Z1387⟩,(R Z1901 u69 69),Z2758⟩⟩,⟨⟨⟨Z161,Z2895,Z161,Z161⟩,⟨Z892,Z3960,Z892,Z892⟩,Z1523,(R u123 Z2213 123)⟩,⟨⟨Z427,(R Z3261 u125 125),Z427,Z427⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1621,Z2388⟩,⟨⟨Z566,Z3446,Z566,Z566⟩,⟨Z1204,Z4088,Z1204,Z1204⟩,Z1774,Z2580⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4152,Z1409,Z1409⟩,(R u110 (R u70 Z1949 70) 110),Z2783⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3029 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z3976,Z921,Z921⟩,Z1544,Z2263⟩,⟨⟨Z463,Z3306,Z463,Z463⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),Z2413⟩,⟨⟨Z586,Z3521,Z586,Z586⟩,⟨(R Z1316 u89 89),Z4104,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2686⟩,⟨⟨Z758,Z3910,Z758,Z758⟩,Z1425,(R u71 Z1997 71),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3930,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,Z2042⟩,⟨⟨(R u71 Z308 71),(R u61 (R u57 Z3118 57) 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3996,Z986,Z986⟩,Z1573,(R u110 Z2356 110)⟩,⟨⟨Z504,Z3351,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,(R Z1875 u5 5),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z3948,Z866,Z866⟩,Z1509,(R u110 Z2156 110)⟩,⟨⟨Z368,(R u61 Z3227 61),Z368,Z368⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2376 110)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3412,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1178,Z4076,Z1178,Z1178⟩,Z1749,(R u110 Z2476 110)⟩,⟨⟨(R u7 Z688 7),Z3811,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4140,Z1391,Z1391⟩,(R u6 Z1912 6),Z2765⟩⟩,⟨⟨⟨Z187,Z2902,Z187,Z187⟩,⟨Z898,Z3964,Z898,Z898⟩,Z1531,Z2250⟩,⟨⟨Z434,Z3294,Z434,Z434⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2393⟩,⟨⟨Z570,Z3472,Z570,Z570⟩,⟨Z1213,Z4092,Z1213,Z1213⟩,(R Z1796 u115 115),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1413,(R Z4156 u115 115),Z1413,Z1413⟩,(R u7 Z1965 7),Z2787⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u123 (R Z3050 u115 115) 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z947 u115 115),Z3980,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1552,Z2267⟩,⟨⟨Z472,Z3310,Z472,Z472⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2418⟩,⟨⟨(R Z604 u5 5),Z3548,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4108,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1833,Z2690⟩,⟨⟨Z769,Z3914,Z769,Z769⟩,(R u61 Z1432 61),(R u71 Z2003 71),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2049⟩,⟨⟨(R u71 Z312 71),(R u61 Z3129 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4000,Z990,Z990⟩,Z1579,(R u110 Z2360 110)⟩,⟨⟨Z512,Z3372,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4064,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3661,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,⟨Z1379,Z4128,Z1379,Z1379⟩,Z1883,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,Z3952,Z875,Z875⟩,Z1513,Z2170⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u123 Z3243 123),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2380 110)⟩,⟨⟨Z554,Z3420,Z554,Z554⟩,⟨Z1190,Z4080,Z1190,Z1190⟩,Z1757,Z2486⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4144,Z1395,Z1395⟩,(R u6 Z1924 6),Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2906,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z903,(R Z3968 u115 115),Z903,Z903⟩,Z1535,Z2254⟩,⟨⟨Z443,Z3298,Z443,Z443⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,Z2401⟩,⟨⟨Z575,Z3495,Z575,Z575⟩,⟨Z1283,(R Z4096 u115 115),Z1283,Z1283⟩,Z1800,Z2613⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,⟨Z1417,Z4160,Z1417,Z1417⟩,(R u7 Z1973 7),Z2792⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 Z3087 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3984,Z951,Z951⟩,Z1560,Z2271⟩,⟨⟨Z480,Z3314,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2422⟩,⟨⟨Z613,Z3603,Z613,Z613⟩,⟨Z1328,Z4112,Z1328,Z1328⟩,Z1839,(R Z2694 u115 115)⟩,⟨⟨Z777,Z3918,Z777,Z777⟩,Z1456,Z2013,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3938,Z849,Z849⟩,Z1496,Z2061⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u110 Z3198 110),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,(R Z4004 u115 115),Z995,Z995⟩,Z1584,(R u110 Z2365 110)⟩,⟨⟨Z524,Z3378,Z524,Z524⟩,⟨(R u71 Z1155 71),Z4068,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,Z2466⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3690,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1383,Z4132,Z1383,Z1383⟩,Z1890,Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z3956,Z882,Z882⟩,Z1518,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3254 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1617,Z2384⟩,⟨⟨Z560,Z3427,Z560,Z560⟩,⟨Z1196,(R Z4084 u115 115),Z1196,Z1196⟩,Z1768,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z709 u143 143),Z3854,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨Z1405,Z4148,Z1405,Z1405⟩,(R u70 Z1941 70),Z2778⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2910,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z911,Z3972,Z911,Z911⟩,Z1539,Z2259⟩,⟨⟨Z453,Z3302,Z453,Z453⟩,⟨(R u6 Z1073 6),Z4036,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2409⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4100,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z749,Z3906,Z749,Z749⟩,⟨Z1421,Z4164,Z1421,Z1421⟩,(R u71 Z1988 71),Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3098,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1564,Z2275⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,Z2429⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4116,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1846,Z2700⟩,⟨⟨Z786,Z3922,Z786,Z786⟩,(R (R Z1476 u89 89) u125 125),Z2022,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z792,(R Z3927 u115 115),Z792,Z792⟩,Z1481,Z2034⟩,⟨⟨(R u71 Z301 71),(R u61 (R u57 Z3112 57) 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3993,Z978,Z978⟩,Z1570,(R u110 Z2311 110)⟩,⟨⟨Z500,Z3323,Z500,Z500⟩,⟨(R u7 Z1127 7),(R Z4057 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,Z2434⟩,⟨⟨(R Z631 u69 69),Z3641,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u123 Z1367 123),Z4121,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1851,(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2857 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3945,Z858,Z858⟩,Z1505,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,Z1590,(R u110 Z2371 110)⟩,⟨⟨Z529,Z3386,Z529,Z529⟩,⟨Z1170,Z4073,Z1170,Z1170⟩,Z1745,(R u110 Z2473 110)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3756,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1388,Z4137,Z1388,Z1388⟩,(R Z1902 u69 69),Z2759⟩⟩,⟨⟨⟨Z162,Z2896,Z162,Z162⟩,⟨Z894,Z3961,Z894,Z894⟩,Z1525,Z2214⟩,⟨⟨Z428,Z3291,Z428,Z428⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,Z1622,Z2389⟩,⟨⟨Z567,Z3449,Z567,Z567⟩,⟨Z1207,Z4089,Z1207,Z1207⟩,Z1777,Z2583⟩,⟨⟨(R u71 Z723 71),Z3870,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1410,(R Z4153 u115 115),Z1410,Z1410⟩,(R u70 Z1950 70),Z2784⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3037 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1545,Z2264⟩,⟨⟨Z466,Z3307,Z466,Z466⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨Z587,Z3524,Z587,Z587⟩,⟨(R (R Z1317 u89 89) u122 122),Z4105,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1828,Z2687⟩,⟨⟨Z760,Z3911,Z760,Z760⟩,Z1426,(R u71 Z1999 71),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3931,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1485,Z2043⟩,⟨⟨(R u71 Z309 71),(R u61 (R u57 Z3122 57) 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3997,Z987,Z987⟩,Z1575,(R u110 Z2357 110)⟩,⟨⟨Z506,Z3352,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3647,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,Z4125,Z1376,Z1376⟩,(R Z1876 u5 5),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,Z3949,Z868,Z868⟩,Z1510,Z2158⟩,⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2377 110)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3413,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1181,Z4077,Z1181,Z1181⟩,Z1751,Z2479⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,(R Z4141 u115 115),Z1392,Z1392⟩,(R u6 Z1915 6),Z2766⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z899,Z3965,Z899,Z899⟩,Z1532,Z2251⟩,⟨⟨Z437,Z3295,Z437,Z437⟩,⟨(R Z1053 u69 69),Z4029,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2394⟩,⟨⟨Z572,Z3488,Z572,Z572⟩,⟨Z1214,Z4093,Z1214,Z1214⟩,(R Z1797 u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1414,(R Z4157 u115 115),Z1414,Z1414⟩,(R u7 Z1967 7),Z2788⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3052,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z948 u115 115),Z3981,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1553,Z2268⟩,⟨⟨Z474,Z3311,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z609,Z3550,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4109,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1834,Z2691⟩,⟨⟨Z771,Z3915,Z771,Z771⟩,(R u61 Z1437 61),(R u71 Z2004 71),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2836,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3935,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1492,Z2051⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4001,Z992,Z992⟩,Z1581,(R u110 Z2361 110)⟩,⟨⟨Z513,Z3373,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4065,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R u110 Z2462 110)⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,Z4129,Z1380,Z1380⟩,Z1884,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,Z3953,Z876,Z876⟩,Z1514,Z2188⟩,⟨⟨(R u65 Z396 65),(R u123 Z3244 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1028 u5 5),Z4017,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1614,(R u110 Z2381 110)⟩,⟨⟨Z555,Z3422,Z555,Z555⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,Z1758,Z2541⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1402,Z4145,Z1402,Z1402⟩,(R u70 Z1935 70),Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2907,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3969,Z905,Z905⟩,Z1536,Z2256⟩,⟨⟨Z448,Z3299,Z448,Z448⟩,⟨(R u6 Z1063 6),Z4033,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2404⟩,⟨⟨Z576,Z3496,Z576,Z576⟩,⟨Z1286,Z4097,Z1286,Z1286⟩,Z1803,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z743,Z3903,Z743,Z743⟩,⟨Z1418,Z4161,Z1418,Z1418⟩,(R u7 Z1976 7),Z2793⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 Z3088 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3985,Z952,Z952⟩,Z1561,Z2272⟩,⟨⟨Z481,Z3315,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,Z2424⟩,⟨⟨Z616,Z3608,Z616,Z616⟩,⟨Z1339,Z4113,Z1339,Z1339⟩,Z1841,(R Z2695 u115 115)⟩,⟨⟨Z778,Z3919,Z778,Z778⟩,Z1457,Z2016,Z2812⟩⟩⟩,⟨⟨⟨⟨Z35,Z2847,Z35,Z35⟩,⟨Z850,Z3940,Z850,Z850⟩,Z1497,Z2063⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3199,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z4005,Z996,Z996⟩,Z1585,(R u110 Z2366 110)⟩,⟨⟨Z525,Z3380,Z525,Z525⟩,⟨(R u71 Z1156 71),Z4069,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,Z2468⟩,⟨⟨(R u70 Z670 70),Z3692,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1384,Z4133,Z1384,Z1384⟩,Z1892,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2889,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z3957,Z884,Z884⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z421,(R u123 Z3255 123),Z421,Z421⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1618,Z2385⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,Z1769,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3865,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1406,Z4149,Z1406,Z1406⟩,(R u70 Z1944 70),Z2780⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2911,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z913,Z3973,Z913,Z913⟩,Z1540,Z2260⟩,⟨⟨Z457,Z3303,Z457,Z457⟩,⟨(R u6 Z1074 6),Z4037,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2410⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,⟨(R (R Z1295 u58 58) u154 154),Z4101,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R (R Z1821 u44 44) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z751,Z3907,Z751,Z751⟩,⟨Z1422,Z4165,Z1422,Z1422⟩,(R u71 Z1991 71),Z2800⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3104 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z3989,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1565,Z2276⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2430⟩,⟨⟨Z625,Z3632,Z625,Z625⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4117 u115 115),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1847,(R u61 Z2702 61)⟩,⟨⟨Z787,Z3923,Z787,Z787⟩,(R (R Z1477 u89 89) u125 125),Z2023,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),(R Z3928 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,Z2038⟩,⟨⟨(R u71 Z302 71),(R u61 (R u57 Z3116 57) 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3994,Z981,Z981⟩,Z1571,Z2317⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2435⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨(R u123 Z1368 123),Z4122,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z1852,Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2858 u115 115),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3946,Z860,Z860⟩,Z1506,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u61 Z3225 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,Z1595,(R u110 Z2372 110)⟩,⟨⟨Z532,Z3388,Z532,Z532⟩,⟨Z1172,Z4074,Z1172,Z1172⟩,Z1746,(R u110 Z2474 110)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3757,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1389,Z4138,Z1389,Z1389⟩,(R Z1903 u69 69),Z2760⟩⟩,⟨⟨⟨Z163,Z2898,Z163,Z163⟩,⟨Z895,Z3962,Z895,Z895⟩,Z1526,(R u123 Z2216 123)⟩,⟨⟨Z431,Z3292,Z431,Z431⟩,⟨Z1045,(R Z4026 u115 115),Z1045,Z1045⟩,Z1623,Z2390⟩,⟨⟨Z568,Z3469,Z568,Z568⟩,⟨Z1210,Z4090,Z1210,Z1210⟩,Z1783,Z2586⟩,⟨⟨(R u71 Z726 71),Z3871,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1411,(R Z4154 u115 115),Z1411,Z1411⟩,(R u110 (R u70 Z1951 70) 110),Z2785⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3038 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z926,Z3978,Z926,Z926⟩,Z1546,Z2265⟩,⟨⟨Z468,Z3308,Z468,Z468⟩,⟨(R u70 Z1091 70),(R Z4042 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2415⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4106,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1829,Z2688⟩,⟨⟨Z761,Z3912,Z761,Z761⟩,Z1427,(R u71 Z2000 71),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3932,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2045⟩,⟨⟨(R u71 Z310 71),(R u61 (R u57 Z3123 57) 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3998,Z988,Z988⟩,Z1576,(R u110 Z2358 110)⟩,⟨⟨Z507,Z3353,Z507,Z507⟩,⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3649,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,(R Z4126 u115 115),Z1377,Z1377⟩,Z1879,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z2869,Z88,Z88⟩,⟨Z872,Z3950,Z872,Z872⟩,Z1511,(R u110 Z2161 110)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1005,Z4014,Z1005,Z1005⟩,(R (R Z1611 u64 64) u160 160),(R u110 Z2378 110)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3415,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1184,Z4078,Z1184,Z1184⟩,Z1752,Z2480⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1393,Z4142,Z1393,Z1393⟩,(R u6 Z1918 6),Z2767⟩⟩,⟨⟨⟨Z189,Z2904,Z189,Z189⟩,⟨Z900,Z3966,Z900,Z900⟩,Z1533,Z2252⟩,⟨⟨Z440,Z3296,Z440,Z440⟩,⟨(R Z1056 u69 69),Z4030,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,Z2395⟩,⟨⟨Z573,Z3489,Z573,Z573⟩,⟨Z1269,Z4094,Z1269,Z1269⟩,(R Z1798 u115 115),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1415,Z4158,Z1415,Z1415⟩,(R u7 Z1968 7),Z2790⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3083 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z949 u115 115),Z3982,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1555,Z2269⟩,⟨⟨Z477,Z3312,Z477,Z477⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨Z610,Z3551,Z610,Z610⟩,⟨Z1322,Z4110,Z1322,Z1322⟩,Z1836,Z2692⟩,⟨⟨Z772,Z3916,Z772,Z772⟩,(R u61 Z1443 61),Z2005,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3936,Z845,Z845⟩,Z1493,Z2054⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u61 Z3167 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z993,Z4002,Z993,Z993⟩,Z1582,(R u110 Z2362 110)⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,⟨(R u71 Z1152 71),Z4066,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,(R u110 Z2463 110)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z4130,Z1381,Z1381⟩,Z1886,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,Z3954,Z878,Z878⟩,Z1516,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,Z1615,Z2382⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,⟨Z1193,Z4082,Z1193,Z1193⟩,Z1760,Z2560⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1403,Z4146,Z1403,Z1403⟩,(R u70 Z1938 70),Z2776⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2908,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z907,Z3970,Z907,Z907⟩,Z1537,Z2257⟩,⟨⟨Z450,Z3300,Z450,Z450⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2406⟩,⟨⟨Z577,Z3498,Z577,Z577⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4098,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1806,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z745,Z3904,Z745,Z745⟩,⟨Z1419,Z4162,Z1419,Z1419⟩,(R u7 Z1977 7),Z2794⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3096,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,Z3986,Z954,Z954⟩,Z1562,Z2273⟩,⟨⟨Z484,Z3316,Z484,Z484⟩,⟨Z1105,Z4050,Z1105,Z1105⟩,Z1696,Z2425⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4114,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,Z1842,(R Z2697 u115 115)⟩,⟨⟨Z781,Z3920,Z781,Z781⟩,Z1462,Z2017,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2853 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z852,Z3941,Z852,Z852⟩,Z1499,Z2117⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u110 Z3200 110),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z997,Z4006,Z997,Z997⟩,Z1586,(R u110 Z2367 110)⟩,⟨⟨Z526,Z3382,Z526,Z526⟩,⟨Z1158,Z4070,Z1158,Z1158⟩,Z1741,Z2470⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,(R Z4134 u115 115),Z1385,Z1385⟩,Z1895,Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2890,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z886,Z3958,Z886,Z886⟩,Z1520,(R (R (R Z2196 u41 41) u59 59) u171 171)⟩,⟨⟨Z424,(R u123 Z3256 123),Z424,Z424⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1619,Z2386⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,Z1772,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1407,Z4150,Z1407,Z1407⟩,(R u110 (R u70 Z1946 70) 110),Z2781⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 (R u121 Z3026 121) 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z916,Z3974,Z916,Z916⟩,Z1541,Z2261⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨(R u6 Z1076 6),Z4038,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2411⟩,⟨⟨Z581,Z3517,Z581,Z581⟩,⟨Z1306,Z4102,Z1306,Z1306⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2684⟩,⟨⟨Z752,Z3908,Z752,Z752⟩,⟨Z1423,Z4166,Z1423,Z1423⟩,(R u71 Z1993 71),Z2801⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u61 (R u57 Z3106 57) 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z3990,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1566,(R (R (R Z2298 u41 41) u46 46) u173 173)⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2431⟩,⟨⟨(R Z627 u69 69),Z3633,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z4118,Z1354,Z1354⟩,Z1848,Z2703⟩,⟨⟨Z789,Z3924,Z789,Z789⟩,(R Z1478 u125 125),Z2025,Z2818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
