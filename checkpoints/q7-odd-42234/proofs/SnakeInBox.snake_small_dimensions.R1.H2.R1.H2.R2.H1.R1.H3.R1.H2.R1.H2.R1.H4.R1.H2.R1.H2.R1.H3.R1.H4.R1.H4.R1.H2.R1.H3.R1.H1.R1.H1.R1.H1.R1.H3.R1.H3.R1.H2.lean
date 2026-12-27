import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 9371954918371161129118)) (node (node (lf 647215) (lf 3211569) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 16912449560) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 56631493189671)) (node (node (lf 963857191810515078) (lf 3162463) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437260579666835849238) (lf 16644571256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 16711885015) (lf 17181909208))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 196625) (lf 92919941079177) (lf 92919941079177)) (lf 11953940565910645915652) (lf 123710025212065)) (node (node (lf 663569) (lf 3359035) (lf 663569) (lf 663569)) (node (lf 132503030849705) (lf 139649252048936) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 8121098341)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 126458199326806) (lf 66524279136281) (lf 66524279136281)) (lf 12544200349672429731908) (lf 69826438324327)) (node (node (lf 1008894837821505680) (lf 12214255621) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638576148511) (lf 12839366271999003951132) (lf 1144052859522465978))) (node (node (node (lf 581639) (lf 3277079) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 1785873) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106338197510) (lf 6778806339)) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 12886392886) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 58830516477995)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184553) (lf 128657893703776) (lf 136902151184553) (lf 136902151184553)) (lf 52232775720983) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 139103053717661) (lf 210015244501054))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 17046683665) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 6778560549)) (node (node (lf 1237015) (lf 3342675) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834533905444192282) (lf 131957099724906) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1777753) (lf 141303419347153)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 123710025195679) (lf 141304224686305)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644359235) (lf 53332690051161)) (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 15973802182)) (node (node (lf 31337759301653) (lf 3408225) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 14631469140) (lf 105015642742935) (lf 105015642742935)) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 16711950553) (lf 140754200232120))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 97318121808009) (lf 12080021521) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 1712273) (lf 3522875) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (lf 100344827939109294114947140) (lf 1621361844068073572)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279021593) (lf 138552827412566) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 6644080675) (lf 1572869) (lf 6644080675) (lf 6644080675)) (lf 69823216672815) (lf 123709890977997) (lf 208915598770236))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15503777987) (lf 6913024035)) (node (node (lf 46732801122323) (lf 3162443) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 6241361941) (lf 3457393) (lf 6241361941) (lf 6241361941)) (node (lf 1116998273120764072) (lf 139653010145376) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 52232641372183) (lf 9372022478413690945710)) (node (node (lf 88255274378863047984037892) (lf 16107044869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 1826911) (lf 141304359002361))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 12214255640) (lf 15906250925) (lf 15906250925)) (lf 14564335753) (lf 15839568068)) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167217803412) (lf 131953878499386) (lf 101167217803412) (lf 101167217803412)) (lf 1712209) (lf 68726792429613)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 66526963769431) (lf 1085498367919390896)) (node (node (lf 56628540153895) (lf 12214255623) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 140202833862863) (lf 141303956250817)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825541159) (lf 16107044871) (lf 3825541159) (lf 3825541159)) (lf 13624729795) (lf 53332555800657)) (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 14631108648) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 130857387475110)) (node (node (lf 48930482233367) (lf 3162467) (lf 48930482233367) (lf 48930482233367)) (node (lf 855785096552431766) (lf 128657088397396) (lf 855785096552431766) (lf 855785096552431766)) (lf 12470386349580669698066) (lf 1957999)) (node (node (lf 53328528793625) (lf 1187845) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 1810525) (lf 2072795))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 792726454291169416) (lf 12482723857) (lf 792726454291169416) (lf 792726454291169416)) (lf 15369609413) (lf 9445746397716005191888)) (node (node (lf 5570207763) (lf 3211583) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 1925227)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107974313) (lf 15436824678) (lf 101717107974313) (lf 101717107974313)) (lf 120960776315076) (lf 132507192090799)) (node (node (lf 87650737709102135901454371) (lf 14362001413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405495) (lf 139103053766869) (lf 17249050861))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 1876069)) (node (node (lf 46732801187861) (lf 3457359) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 131953610063926) (lf 33538661720085) (lf 33538661720085)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 136354743648356) (lf 34638710399003) (lf 34638710399003)) (lf 12617996333166656798742) (lf 7584211025)) (node (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751483038) (lf 69825498701903) (lf 141304358969569))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 14362001432) (lf 1433647) (lf 1433647)) (lf 118760544960648) (lf 129757741613220)) (node (node (lf 84022336846697872777953286) (lf 3408215) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 14228652116) (lf 34638441930775) (lf 34638441930775)) (lf 12396716465226540220432) (lf 132507057873101)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (node (lf 68723570810925) (lf 139654620758136) (lf 68723570810925) (lf 68723570810925)) (lf 53332287332377) (lf 811091)) (node (node (lf 88859811084653856798556166) (lf 1572871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545776) (lf 122610245099679) (lf 9482770506747171569856)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 16912449543) (lf 2751766537) (lf 2751766537)) (lf 55531042021443) (lf 12986944728738600452128)) (node (node (lf 1187857) (lf 3506487) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 128654135607336) (lf 62125695672361) (lf 62125695672361)) (lf 6241755211) (lf 6913040425)) (node (node (lf 84628054252200188107210772) (lf 3375461) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813337) (lf 139652204838996) (lf 31339772813337) (lf 31339772813337)) (lf 51132995625029) (lf 62129856929839)) (node (node (lf 106113677910173) (lf 11274616837) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401632412) (lf 68725987057741) (lf 2089147))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 14227767313) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297257) (lf 16913219708) (lf 136901614297257) (lf 136901614297257)) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 123709890928797) (lf 2089087))) (node (node (node (lf 368645) (lf 3277089) (lf 368645) (lf 368645)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 14027382981) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3244369) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 12886425658) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455804051498) (lf 131956831289446) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122060287959190) (lf 132507192107185)) (node (node (lf 125906229469349) (lf 1187847) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 12913153249393488019486) (lf 141304358772929))) (node (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 15435874328) (lf 4228243499) (lf 4228243499)) (lf 58829040083011) (lf 7449927751)) (node (node (lf 118208171532435) (lf 3539287) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 15302393956) (lf 34638307581975) (lf 34638307581975)) (lf 16174948559) (lf 130307900350637)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 14564384981) (lf 2039929)) (node (node (lf 100617059377319) (lf 14362001415) (lf 100617059377319) (lf 100617059377319)) (lf 9445602263833815416992) (lf 140202699579551) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 9371954918370892693662)) (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 17046683672) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 963870385950048390) (lf 3277151) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437260579116744491030) (lf 16913006716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16175079633) (lf 139104396091565)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 15101272277) (lf 17181909176))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 1187864) (lf 101716705222823) (lf 101716705222823)) (lf 13758931139) (lf 123710025179345)) (node (node (lf 1187977) (lf 3391803) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 100067638165556) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 7584129065)) (node (node (lf 10404224882845128286226) (lf 3408231) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 128657222615126) (lf 31339638497305) (lf 31339638497305)) (lf 12544200349672429731860) (lf 69826438324303)) (node (node (lf 1008911880453062800) (lf 12214902838) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 69823216705591) (lf 12839492374438441746460) (lf 2072701))) (node (node (node (lf 1122439) (lf 3375385) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 1786001) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736550504384708614) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 3375473) (lf 4093911069) (lf 4093911069)) (node (lf 864792845495992488) (lf 131956428636256) (lf 864792845495992488) (lf 864792845495992488)) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 8265136760400524181660) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 14564253833) (lf 59930162274341)) (node (node (lf 30238247673875) (lf 3375445) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 68727060930637)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 136355146301546) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287348821) (lf 132507057660081)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 123710025162959) (lf 141304224686273)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 53332690051153)) (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 12886278184) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 15973802150)) (node (node (lf 48929945346069) (lf 3440993) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465954168998) (lf 123159530176596) (lf 104465954168998) (lf 104465954168998)) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 1117015867454570708) (lf 140754200232120))) (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 12080783412) (lf 101716168319113) (lf 101716168319113)) (lf 125907840311491) (lf 123709890961569)) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 117659824472116) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 1621361843396968488)) (node (node (lf 120407194837147) (lf 3178857) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511308765289750265880) (lf 139652339056726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 121510599237829) (lf 110620845065368920025317422)) (node (node (lf 2886000675) (lf 1572997) (lf 2886000675) (lf 2886000675)) (lf 69823216672799) (lf 139103322218715) (lf 208915598639164))) (node (node (node (lf 9739988966106397196292) (lf 3522841) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578930204834) (lf 15302008932) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430101703) (lf 7181459523)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 125356540198966) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 12617996333166656897094) (lf 1974385)) (node (node (lf 95119098552483) (lf 16107217008) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833759) (lf 53332690001999) (lf 141304359002353))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 12482723864) (lf 12684992677) (lf 12684992677)) (lf 118761216065732) (lf 15839568036)) (node (node (lf 47832447000599) (lf 3490133) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366241058964) (lf 136351925076026) (lf 103366241058964) (lf 103366241058964)) (lf 53331750412365) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348761) (lf 9445818464107209818288)) (node (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 140202833862815) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 16107233392) (lf 2751782921) (lf 2751782921)) (lf 111063963566275) (lf 53332555735073)) (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 130857387475110)) (node (node (lf 48932092846103) (lf 3195235) (lf 48932092846103) (lf 48932092846103)) (node (lf 104465886920854) (lf 131955623329876) (lf 104465886920854) (lf 104465886920854)) (lf 1744981) (lf 62129856929895)) (node (node (lf 53328528777241) (lf 1089553) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 53332555767885) (lf 2072763))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 828755251310133384) (lf 12483436602) (lf 828755251310133384) (lf 828755251310133384)) (lf 15369674949) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 61030211084387)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297269) (lf 15705260138) (lf 136901614297269) (lf 136901614297269)) (lf 120960776315028) (lf 140203907735783)) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 121510733455517) (lf 16980484285))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 15704662122) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 7315693667)) (node (node (lf 83418980732527781374738436) (lf 3490127) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464596172608782372) (lf 136351656640566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 3473779) (lf 14832345243) (lf 14832345243)) (node (lf 33539064487979) (lf 138553766936676) (lf 33539064487979) (lf 33539064487979)) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588483047582) (lf 69825498701855) (lf 141304358969537))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1785880) (lf 4228259887) (lf 4228259887)) (lf 118761216065672) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 14362869846) (lf 31339772698647) (lf 31339772698647)) (lf 14027448525) (lf 132507057873069)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (lf 66526426865689) (lf 811059)) (node (node (lf 88859811120685952352403462) (lf 1572999) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595545760) (lf 140202699612367) (lf 9482770506746634698944)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 16912539772) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 12986944728738332016672)) (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 11215841098488869093392) (lf 131952670539816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497035) (lf 8121098343)) (node (node (lf 84628054252196339615170568) (lf 3391845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 14631485526) (lf 66524279136309) (lf 66524279136309)) (lf 51132995624981) (lf 69826572574823)) (node (node (lf 123708011454623) (lf 11275378728) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 68725987057693) (lf 1925339))) (node (node (node (lf 73735) (lf 3162391) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 138550545711156) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 59930564976683)) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (node (lf 106115288703145) (lf 17047437438) (lf 106115288703145) (lf 106115288703145)) (lf 1761367) (lf 140203907735727)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 139103322218701) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3391779) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 14564253893) (lf 55531981545509)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 116560715481146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051482) (lf 136354877866086) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118761685827734) (lf 141303419363537)) (node (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 123710025195735) (lf 141304224751857))) (node (node (node (lf 647175) (lf 3260715) (lf 647175) (lf 647175)) (node (lf 7449468971) (lf 15704342552) (lf 7449468971) (lf 7449468971)) (lf 58829174300739) (lf 7449927719)) (node (node (lf 118209782145171) (lf 3178845) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947558) (lf 15436611686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 136903762043093) (lf 8120901689)) (node (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 9371954918371161194702) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 15301640199) (lf 127005875364007) (lf 127005875364007)) (lf 5033746499) (lf 9371950412022486253726)) (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 963870386419851398) (lf 3318163) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 17047224446) (lf 105015777091751) (lf 105015777091751)) (lf 8855446076609906966672) (lf 139104127590605)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 136904298930389) (lf 140754200232120))) (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335497) (lf 11274616849) (lf 101716168335497) (lf 101716168335497)) (lf 14295802051) (lf 123710025179297)) (node (node (lf 1319057) (lf 3440955) (lf 1319057) (lf 1319057)) (node (lf 106114751766697) (lf 102266661453876) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 8120999977)) (node (node (lf 1270031589472165906) (lf 3424615) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 66524279119913) (lf 131955757547606) (lf 66524279119913) (lf 66524279119913)) (lf 12544182333624451366932) (lf 69826438324271)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 12839492372788570325020) (lf 68726792364093))) (node (node (node (lf 1237127) (lf 3408153) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 13893165251) (lf 7181492323)) (node (node (lf 46730922074131) (lf 3227975) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538930286643) (lf 117659958689846) (lf 33538930286643) (lf 33538930286643)) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 6241394717) (lf 3408241) (lf 6241394717) (lf 6241394717)) (node (lf 1116994424628740264) (lf 136354475212896) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 52232641470487) (lf 140203773452463)) (node (node (lf 55528894341157) (lf 15704342533) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 9298154428528259072156) (lf 17114718399))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 11274616856) (lf 11879686309) (lf 11879686309)) (lf 14564335813) (lf 13134568224772871192612)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366442524836) (lf 126456320278586) (lf 103366442524836) (lf 103366442524836)) (lf 16040845519) (lf 68727060930605)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 66526426882133) (lf 1153054011731837136)) (node (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 106115557171361) (lf 140202833862871) (lf 141304224555201)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 15704342535) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954168982) (lf 125358553464916) (lf 104465954168982) (lf 104465954168982)) (lf 5839151171) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 14967087323) (lf 2089213))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 101716705222793) (lf 12214255633) (lf 101716705222793) (lf 101716705222793)) (lf 125908377182403) (lf 141302345474257)) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 7084346957107568115856) (lf 14631206964) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 1621361844068073512)) (node (node (lf 102814874558611) (lf 3211625) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308765289616048152) (lf 15034171488) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 11732412989545260630046) (lf 123709890977949) (lf 1711436585126035516))) (node (node (node (lf 9740061023700435124228) (lf 3162395) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 7181459491)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 126456051843126) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 16040960235)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 12617996333166656897046) (lf 7584211053)) (node (node (lf 99517145063587) (lf 16643981317) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548590) (lf 69825498701911) (lf 141304359002305))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 1572888) (lf 15906218149) (lf 15906218149)) (lf 972891882010476680) (lf 15369535652)) (node (node (lf 47832446984211) (lf 3539285) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163456660) (lf 138550948364346) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860077) (lf 139654083887216) (lf 68723570860077) (lf 68723570860077)) (lf 66526426882073) (lf 1153054011731607728)) (node (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 106115288670369) (lf 122610245099727) (lf 141303419248833)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 16643981319) (lf 3288670245) (lf 3288670245)) (lf 1613893) (lf 12986944728738600517712)) (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 7584145509)) (node (node (lf 31338296188949) (lf 3260771) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 51133264076883) (lf 69826572574827)) (node (node (lf 10625473221738958618640) (lf 196613) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298023808194401697964) (lf 68725987057749) (lf 2089195))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 828759099802173576) (lf 1572881) (lf 828759099802173576) (lf 828759099802173576)) (lf 125908377247941) (lf 9445746397716005191840)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719529) (lf 16107913328) (lf 106115288719529) (lf 106115288719529)) (lf 118761551593620) (lf 132507192058063)) (node (node (lf 11476967587) (lf 1785861) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 123709890928845) (lf 141304224653533))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 7315267629) (lf 16107044881) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 6778806309)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782356) (lf 138550679928886) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 1941613)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (node (lf 34638576115755) (lf 139653278580836) (lf 34638576115755) (lf 34638576115755)) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 99517413531813) (lf 17046683653) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 69825364418639) (lf 141304358904033))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 15033171992) (lf 7449485359) (lf 7449485359)) (lf 118761216049288) (lf 7449927779)) (node (node (lf 84023517546408279781031942) (lf 3473751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 1786048) (lf 34638307680279) (lf 34638307680279)) (lf 123709085573325) (lf 139104127639781)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 66526963769369) (lf 679987)) (node (node (lf 100616656707747) (lf 14227767303) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595480224) (lf 140202699612319) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 17046683655) (lf 97318121824421) (lf 97318121824421)) (lf 11953868503918561476612) (lf 12986944727638820388896)) (node (node (lf 270353) (lf 3178809) (lf 270353) (lf 270353)) (node (lf 11216124826914795126800) (lf 136350717116456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448837) (lf 7584145449)) (node (node (lf 84628054252200188107210760) (lf 3424613) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772715033) (lf 123159664394326) (lf 31339772715033) (lf 31339772715033)) (lf 51133264076821) (lf 69826572574799)) (node (node (lf 123708011454621) (lf 12080021509) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 68725718556749) (lf 1925307))) (node (node (node (lf 188423) (lf 3211543) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 10403111059) (lf 3227973) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (node (lf 136902151184565) (lf 125359358771296) (lf 136902151184565) (lf 136902151184565)) (lf 52232775721043) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 139103322218653) (lf 210015244632158))) (node (node (node (lf 630813) (lf 3457315) (lf 630813) (lf 630813)) (node (lf 97318390292645) (lf 16912449553) (lf 97318390292645) (lf 97318390292645)) (lf 13356277897) (lf 7315693637)) (node (node (lf 810733704834072708) (lf 3227987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 117660227125306) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 68726792478797)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455803985946) (lf 138553901154406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 999917878962077846) (lf 141303419363505)) (node (node (lf 6641602578041397330052) (lf 196615) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389105) (lf 123710025195727) (lf 141304224751841))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 16107044888) (lf 4228243495) (lf 4228243495)) (lf 1486230763086635074) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3277149) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835947542) (lf 15705047146) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15101206733) (lf 132507057823949)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 15101272279) (lf 206716306915384)) (node (node (lf 127005875314855) (lf 1785863) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 8265145767599913156766) (lf 3227907))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570617411) (lf 1843297)) (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3375457) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (lf 5839167571) (lf 139104127590573)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 16711885013) (lf 16711876792))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 11275477032) (lf 101716705222821) (lf 101716705222821)) (lf 15369543875) (lf 141302345490641)) (node (node (lf 1450129) (lf 3506491) (lf 1450129) (lf 1450129)) (node (lf 132503030833321) (lf 12886376500) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 8121098281)) (node (node (lf 87421711769747) (lf 3457383) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279119897) (lf 136353804124246) (lf 66524279119897) (lf 66524279119897)) (lf 12544200348022960848916) (lf 69826438291535)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 123709890978005) (lf 208915598770268))) (node (node (node (lf 1368199) (lf 3424537) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 14430036163) (lf 6913024067)) (node (node (lf 29139004465171) (lf 3342663) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 14631223350) (lf 31339638579221) (lf 31339638579221)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 4093878293) (lf 3441009) (lf 4093878293) (lf 4093878293)) (node (lf 1116998273120780456) (lf 138553498501216) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 47834326425623) (lf 9372026984762365821102)) (node (node (lf 88253503491431971867082756) (lf 15704563818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 9298167940976408625308) (lf 1153061708313116862))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 12080021528) (lf 12685025453) (lf 12685025453)) (lf 14564237449) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3424597) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366442524820) (lf 128655343566906) (lf 103366442524820) (lf 103366442524820)) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 48934106603545) (lf 1153054011731837104)) (node (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 123710025162911) (lf 141303956250849)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 15704580202) (lf 2751782949) (lf 2751782949)) (lf 13624713411) (lf 53332690018385)) (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 15503769766)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167352037526) (lf 126458065109076) (lf 101167352037526) (lf 101167352037526)) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 139269) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 999920078253801626) (lf 2072811))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 828759099802173604) (lf 12215001142) (lf 828759099802173604) (lf 828759099802173604)) (lf 14295867589) (lf 123709890896033)) (node (node (lf 1812111379) (lf 3162431) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 1621361844068057128)) (node (node (lf 120407060603027) (lf 3309929) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 15302606948) (lf 106115288719541) (lf 106115288719541)) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 121510733455565) (lf 1711436585126035516))) (node (node (node (lf 756683911430455428) (lf 3195163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 15503909063) (lf 106993846205060452603936802)) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 128655075131446) (lf 31339638464533) (lf 31339638464533)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399019) (lf 131956697071716) (lf 34638710399019) (lf 34638710399019)) (lf 12617969311018801217558) (lf 62129856946257)) (node (node (lf 125905424130211) (lf 16644087928) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751548574) (lf 53332690001951) (lf 141304358969585))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 14227767320) (lf 15906349229) (lf 15906349229)) (lf 114362498449544) (lf 129757741613220)) (node (node (lf 47832447049751) (lf 3359063) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 62128917192781) (lf 139104396091627)) (node (node (lf 4228112411) (lf 3391869) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 66526963769429) (lf 1153054011597390000)) (node (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 140202699612375) (lf 9482770506747171700960)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 16644104312) (lf 3825541157) (lf 3825541157)) (lf 46734412128323) (lf 12986944728738600517664)) (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 8121016421)) (node (node (lf 84628054144109948558278664) (lf 3309923) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772813353) (lf 138552693194836) (lf 31339772813353) (lf 31339772813353)) (lf 48933972369429) (lf 62129856929871)) (node (node (lf 10625756950164884652048) (lf 1089560) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808194401697948) (lf 53332555767837) (lf 2089179))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 828759099802157192) (lf 1573009) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172895966150788) (lf 9445746397716005126304)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 131953475846196) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 59930565173323)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 16644784248) (lf 136902151184567) (lf 136902151184567)) (lf 120960574849172) (lf 132507192058031)) (node (node (lf 11476983971) (lf 1785989) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 139103322218709) (lf 1153060608667254972))) (node (node (node (lf 237573) (lf 3211553) (lf 237573) (lf 237573)) (node (lf 4094009381) (lf 16107315312) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 59930162520133)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 139650191573046) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (node (lf 34638576115739) (lf 128658296356966) (lf 34638576115739) (lf 34638576115739)) (lf 122060287959238) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 17046741118) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 69825364418591) (lf 141304358904001))) (node (node (node (lf 253959) (lf 3195179) (lf 253959) (lf 253959)) (node (lf 3154468903) (lf 15301640216) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 6913024039)) (node (node (lf 100615985488019) (lf 3490135) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 15033958496) (lf 30239992635415) (lf 30239992635415)) (lf 15101206735) (lf 130307900350669)) (node (node (lf 6375858207) (lf 3506557) (lf 6375858207) (lf 6375858207)) (lf 11658900734477227884572) (lf 123709622509781) (lf 203416228479026)) (node (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933327044768) (lf 140202699579599) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 17046757502) (lf 101716168335525) (lf 101716168335525)) (lf 11953940561512599404548) (lf 141302345490653)) (node (node (lf 401425) (lf 3309881) (lf 401425) (lf 401425)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 8121016361)) (node (node (lf 84628054252200188107194376) (lf 3457381) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136297) (lf 125358687682646) (lf 66524279136297) (lf 66524279136297)) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 864779649745649808) (lf 12080685108) (lf 864779649745649808) (lf 864779649745649808)) (lf 34638576148527) (lf 68725718556701) (lf 1794235))) (node (node (node (lf 319495) (lf 3227927) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 12027664488512300269574) (lf 7181475939)) (node (node (lf 84672462880915) (lf 3342661) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959840803) (lf 102266795671606) (lf 3959840803) (lf 3959840803)) (lf 1695823) (lf 61030076801067)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 48934106587159) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 139103053717709) (lf 210015244632126))) (node (node (node (lf 630829) (lf 3522851) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 16912621692) (lf 11879686315) (lf 11879686315)) (lf 14564335815) (lf 7315693605)) (node (node (lf 954848892909928580) (lf 3277139) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 14631256122) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 68726792478765)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (node (lf 11584825526706189451290) (lf 139653412798566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122060220711062) (lf 132507191877809)) (node (node (lf 8412490009117514285188) (lf 1105944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 140202833862875) (lf 141304224751809))) (node (node (node (lf 647199) (lf 3178801) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 16643981336) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 61029808365607)) (node (node (lf 819742003734659206) (lf 3342685) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437233557518980268054) (lf 16107700336) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16174948557) (lf 132507057823917)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 136904298930391) (lf 141303956054201)) (node (node (lf 100617059360931) (lf 1785991) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 9371954918371161194654) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ea642c3330f05320e0ec866a98fb1a6c4e04c7b8f2626925c9c5070a4921c6199830c8853203443943578eee22144be894c86a31a6c4e4425d885214c202cc70700dd000e1a889b102da015c000898906ae300c4d4839d0006043c0c7816d024226444c5805900ae263c016802b0052009c000898905ea31ec4e08c7713aa0e8c1d489a502460974426884f133a1fdc3fd82d710aa21fc4158885110e065c04188131012181c25f85d112f621c463e8c811332013c10d829d0e962e4a640c3410f0531fe2ca852898fb1fa43de871d139131ee4d4839d031e048402b898f005a00ac000898918ee27541d183a9134a048c426884f0fee1fec42a882b032e020c39385d104ba31e64ce82d7110a312e409897b0f79097619e837907de0d8c172879d04ba0a0c612c1b504910e7e427896b10790d5e1a8839d13620444087816d01c2015c016802b000226244e689a9073e268407a8c4f107a26743fd884f02460d5c624439f939a05b407082f5184a2734016802b189626a41ce818f06760e7c3038c7713aa0e8c4d2837907e60fbc3c982ab0fdd31de3cb89b498eb2574639c97112dd0e7e4d4839d031e04844c8898b00ae263c00089891372065c42a87f71052213409183a3073e275404185e50fb212fc0c683f7053e025a638c57f18bf1fac3c0435193620d444e68003021e05b402b80011312317c6014c6f8af61e1a636c57b0f0931ae0fe830e911f1c9c4474c698fa61e0a62fcc5f133a26a4633c33d18a131963e98c63867a1e0a630c5810f01317e016802b05620b5c17d8c5d974a22121a8c9b100060444087816d01c2015c000898906a2300a62dc5c90ab1313e197830c989b140c31c45778aee17942ac435186a230964cc899113161a9c34f89c91382113c34487370e6a025c4da8c1d8be2157a435c98f13121df44ad881312f61f043df84d1111d0d46017802b06a21dd415882b9133a269443589c113520cec1bc8c4d1316009c17282e7039a0364012845317e121ae4d4833b06f20f1e34b8c1f13790d4617d8c25112107ce15583f880070444087816d01c207cc60e80eb078e26844cc81e300ae000c0008989073a09f40f7886b0ff6213c091835706a20c4419c89cd005a30fc4ce8c17988e0b4a1e3c0e103e6307407589a11332078c1e389cd06720c3a1e3c0e102da043c08881f3183a03ac4d0899918b6078c02b898f0002262461f8313133a0acc4d28123182e0f1c42784bf13aa1fec415877d0106256c13f8c4e98b7043c08881f3183a03ac4d0899903c60384016802b187e312a62ac7df0f05223e3948082902320444474c1d82da015c0008989180626c40f989990222043c17b8c1d18aa273262cc34118af0aac11a4c559352314e1a08c518b021e1a626c9ad0a4a31144724c1d9332078c6268c1c989f204c4bd87be989b078c016802b0d361a5c4e489bd13520aac6178c4b933a312616b8c47910e31164048c4392ba1df2620c38d00dd30fe198830e987b203c4754c3b85ae30e64758c37921e223261ac97111c930ce19f8786986315642ed89b4985f0cec0ec822e985b1efc615c95b185325f44bd4c1f83b20b920f9c111021e05b40708c1f01d626840f989cd03c60c3c19b89a8980316143c041f383c61a9c34f89c913821a2c388873313aa30040f9827d0f7e309e4bd8c259026256c3be41f3931e000c4c4808303e620b4436c95910d9300634f8057000600044c480811801307e0b68057000226244d88c1f1805308e3ef8c21866e1e0a60fc1e303d23072604cc090f0530765f189c098370d6460cc8131141305e189899113160f141e18096982b0acc609c02d00560b5a608c3370f09303e4d68c0d889e2fc2605c43308e92ffe0418bff1055302619e82d71339301e3fb884d024930162c38780980703d45ff883c980307cc4358bff8ff6213c0924bfd8fa626a25fdc8f317f325844c04bf7867a2fd63f48782918b25644624bf3865e2faa5f8c5790ab52fbe399876c97db1f642be85e50c712f165e2888697d70e2c1fc4be986660c3a5f3c57f17cb1f9c3c04be3889e1a3a5c9c44f0b022e4a5f0c85310f724f443d4bdf85660dac169492192fa24825eec0d90a652f6e2bd855897b30ffc24b847d083e2f5e464896911712f56336866b09721bfc0374bcb89c62f2a5e9c74509c6025a5e8c63f0dae1b125e7c63f0db61b0a5e6c96d126325f44984bcb8526025a5e4cb3f0d362d0a5e3c69516852f164b8895c978703bc0768bbe978329d40678aae924f252c4934bbf83d607b45cdcb9b00212ef60608522977710543344bb9901a247a5dbc0eb05f92ed60f482fa97672ebc4774bb19012221c16a4baf9026238a5d6c82b175701843fd881e8feb1fd40084ba9802201843fa896910392e9e4ad8ba592fa22425d1c82912d223525d0c3a30f7d2e7e27085550c052e7622785569737020c3fc896b10552e664158082972f1e9c5cac80b12e52e4e2398471096214125c8c69b167d2e3e0fb868e971b113c5c5c1fd0d1d2e260e682e8970f1a6c5664b8583b219b25c1cab30d362ada5c0cb0f0d362c4a5bfcac106362a9a5bccb7916fb2d445ad869516d12de65bc8b4b16f71a6c5a74b798d2e1a845ac4b7796ee2de4583856916152de62b7856516392dde58a8b270ac62d125bac0330176053c099808500dd) (q (ReplayFast.packedGroup 6 0x201e041880710652286417880112061762001c0e1197a03ac4d08003181e043c4508cc099330e7464d4c0386d60d6a450c31519b2300c4ce89a90fd61f7c65389b913a226941b58cc51141300e66c8871073a26a43f587df0fa626e44e889d50b9a326c4bd8813120e185c2ca88a18b0e26b2001ccbd01d626840708003181e32fc4508c03137122864d08cdb0efe26a43ef87d3194e27444ea89a511422674627839d1932326a450c02d05660dac5ef8885102622841ad8cdd873a0c3266dc9a119a226a266cc3150f0d32f64d88581197a1e0264ecc9d13a132f64d88581136203844d487e91392156c2278cbc991f0ccc3c34c0f991e303a66bc6fd00dd30c63de87110ed9303e60789cd136203842ba8561186226e266ac69f1331334e3768768981f26c44d4856101c21e042b087eb0fd226e44e48c0f197b270434e8cbc99a30cdc3c347278e4e1ef2643c3390f0d2ff62b087868223158461940038006038408880eb1342323c5fe8c871399333e37d8cbb886619a2643c9a91976321c18a8329064e26644ce89911316313c61f83b9077607f404b8ccb13813336380876e99972644013869b0d2e0f1c4e489bd070e0e241eb84f900de332637e876e998f0674658c701196132ee643831506520c9c4cc8c97133932861de8c4e992f313c61f83db03fa0f1c4e04c87805600a465d4bfd822203ac4d080e117fa0e7464389a8972b2e544444bfd822203ac4d08003191e328464b89d517fa3302662c59502463222661cb9511cd325e001811101d626846478ca1192e330618a8782992f328418a89a90fd61f7c4dc89d10b9a1f044bd8813120e185c2ca8c96994300ac014811f1086204c4bd8ca1197f30844d44ca787620c32651c1fd0d1532864d487eb0fa626e44ea8c9b8b9a1f02647c5610ada15ac4e689b90f02300e3f589a8822305b402b8001131204441778c029917113c3444c7d83fa30fa63cc7bd181330a44834baf805a00ac014811f05b6223e17b8844909f0a3c04b43519016242a178c71d0e3e020a091c8eb0f56203c4bb4113975e25ea088c9b1000605b4070802b005226844d4811105e20bd40898351139a048c65d47fb9092203c4b2877c8f131744262c61b048b13143de4123873a048402b898f000226242b98575194226b44dc89d507520e8c4d28123109e1fec4158083097e15844c8898b005a00ac5f88559089e111c2e485e71382025c3938c791316009c1bc8363048a009406c80be86a326a40158029194a047c4228809110e223a179c33d0f09044e01580290226273465d8c8f0aea26b44dc87ed05e6272217bc971110d0bce63e8bf082271f4c4ea83a31915044600180e1005600a41a8811305e60bdc3c4811f108a2124404880f110e2594088888f805a00ac6044789994e15843c489cd0ae615d44d689b903c626444c58bf10ab2138422785c90bce270404b81e913320a7c3e0897b10262214016802b05ae1a5c4ce8c2f13791e262b081e317c61e244e083411945044e1a8800301c2044c447831506421e0c4e6491b92e2246a447c02b0052047c421881311220bec15c89a519361e644ea411386a205b4070856102261e044e6888f19422752658c70300dd0d46001816d01c200ac0148cb105e60d4408f88431092204c407897b12ca32fc4dc8cc113aa1f4c0884cc180ae263c00089890f821efc2e8827f17fd32fe3f5811086a3323c4d6856117e2113c4e0835117e2113c4e081e9197b2664659c3410f0d32c600180e1005600a46588cb313aa1f4c4e6832119771df465cc11f196f259465ac90f109132ce017802b19360c7418c8321133226744e687eb0fbe1fa44dc89d1139232cc4d685950a52238c47288e710262024405897b121225cc3df861d0e9e1e9a659c57b1865326e017802b0052047c42188451092204c404880f112225ec4728965193532c60b680e10226223c4ea87d319422732447c561111d323e2b9857119610d464e6857513721fb41a84bf997f21efa447c057000215642ad85c90872113c3e089c11302202c44a892505f61dcc15c888f191e048a658c9b90fd62732447c98f1312223c3424ca7994e2752607c571181d32be227855c995b1c843424cab885e14c2654c80b12bd31f62278c7c909b25a44264ca78ac232843c089cc994b15843c04ca383d22662650c5730aea26b42bb89b8993f1f0426887be993b1e444da4c9b8f820bec3be85c90eea27342928bdb1359323e4158c0792d6213a458c5ef136904463be89cc800705b4070810f0222000c07589a91342063c60389b911620e741de89d50b9a323c4e687c1193325ec40988e3066e322464bc9ad192b161c3c34c8f8b9a325223fc42d08fe104a458c9a9134222c44e68c87866e0c32458c9a1135226e4643877d12b6204c4bd80570002323c4d28123109e1fec458879913aa17343e087bd05020eb2647c9d10efa25744048887005a2f7c627899c990f325c647899d190e00b40158c48992f015c4c7802d005600044c487cd0fc61df44ea89c912b625742e68813101225ec44387c10f7a0a0438e80831056313c3fd899d109e0b5c16d834d0245301e02b898f0002181c0cb8c0710a932563be8c2b0f81324e2a584cf0f79324638e87bc991f0e2c19783f2991b086c4cc4c8b934a1e7c4da4c89805e00ac5c94c878566) (ReplayFast.packedGroup 6 0xe161c28a369013330c3d74385870a296c4048341067a289c0e18a2a90130e1452d81bb1012289c35187830fd2295a404c0a7014608da400c33305c91f2e05380a3067208da1c2c561070a20244ae81bb014e028c3528a27046e0c543be45a58a1a1fd224fc49f00c2208c40088fd0b490e163e58a27070a1a9452d4d478f22290a472c5090a162ea21c2c7cb144e070c515896f129e23940dd8661070a351c2c08a3e9a8f15846a38587147535263ed878291230474448897d1085351e283852501820ba21c2c333145e161c2c08a3b147e141c1c24d1b8152029c36a86d71a350e16529863f0ac2149406082eb06ca350c519838514be351636d87a89a870ae43bb47cb8376029c05187cb14b608dc1a08a369a6b0bec5fccbf911291f2e69a8a4f0376029c051823103c607f411b86510d42295c3e58a63062a28bc2b0877d12b6204c4488bef01c2158418a877d12b6204c4bd8a2301d628fc227855f0b921ef46a0c7110d112fbe18a82ff05622fba3fcc96b0ff12eb65d680829a7f03ac2a747cb8152029c03380650e661f2c38787689a7b0ac417e4d3591ca34d269dc6cb0d8a126c23e4d39867e08da69bc0cb05a934d60dd8561014e028c34b8661046e296c19f85870b0228ac51d8a3f14462e4e0678b9297df28ac19d8a368f9702a405387cb17dd17be2f78a42903b20740304d33814e029418a831b07de0ec45174d179a2e1eaa5cbcb9712bd34c611a81fd145d34be2838d2d819e148a695c3270ef934a62a585251a4f10e4692c41508dd1fde2ef8a428feb1fdc3fa4d23873a0d941fa4d218bb6290a68fcd15145d347618a836507f228da68ccd1912c9346e3b78a569a3330f42914d1792e6202c4af877c9a2b0ef41fb4d13819e0b52688c0830e5620c4482893e919325a44644397881e12b421b4395872e01a41ca4d0f8c7a18fc5ad872d16c534363d5896d102625ec5d04d0b86ca0fe2664c5011991342619a8d0783fa08d2620c38f1881341625a84b10cd1340e39b82010d15340619a830a99ff1d2c2278b7899fb06742de863499ab115466a4cfb897601bc2de870e99f304ac2c74cf788a633dc344855f0e6e1cd407e809699ef008c22986890d1e1cdc1034cf58b02162458e4cf3896e10da678c7370ed933be05280a9147e291c2bf863899db2c7c34a8b2099d71e4459b4ce98ab2117c2af4ce782f6061c1fa4ce5889a1a22671c565191133863b782890ec9337e2268cd58e6a1a22665c433197b1b543344c9783c61a4a646c4390d2531ee399868a98ef078c17d4c498746326a622c9c50db626f2607cc3512b9263e0f1868a920310cc29a48b3862a1e12458c81311de152a443c7a710e730a44b6484997f6152a407c96111e51f360008994878f2ecc2a5405792fa23ba001c1130f7900060708003139a000407589a100ae0ca41938999133a26a418a8991131630fc62781f903fa0eec04b89c1192e332a14bc083075a20bc49e88b280af000407589a1000627340748c0f01c226a402b89d50efa0ef4627899d005a00ac014895d12c62594404880d101e221c439884905b6047c1b2818f061a0c4c19a81e31332086c14b86a7078e0fd202bc9a9005600a4013877d12ba2594404880f110e23944248c89023e26b402b899d182a269465383b1066a0c4c4cc869f0d4a27044de8203086619b4334826d03b9015e3be8963101a21cc4ad881312f626a402b898f005a00a44c48c4f065e0e7418787c10f7e326c0f185d5032e21543fb88290f9a020c4e0827503fa3232435c50318150f1e3eb89c8800303846078003139a26c400083c7134226a41938c45005e00b4015888711ca305416b89a50eea329c2928335135a21ac4cc43c7800627341938c0f05e300b401582b11891000600189cd05e226844d480e1133a313c4c8898b07760ee404b832f061e0004194899903fa27041e38cca90771bb433543c787b60f1a000c003139a0bc44d089a901c226744d88c4f077a27541ce8c0f00ae263c0158029000226243be895b12ba25944098809101e25ec47288490f82047c0ba8cbd01ea065c41d896910a921ae34f8c7a848b130c12247cd90d60e74186833119a90bc61788c7713a90bc64ce82f10f991fee227847283e70cec0f947cd805200ac00189cd0642303c4d880e101ce26a43fd811f031e015c4c7877d12b625744b18813101220344bd88e510e61f343df87c109a232f40cb88550fee24042ec47cd805a00a41ce82f9074626941bc83f507e60a5c19d8c8c85e3000c4e689b1181e03844d482f113a21f343f289d513720c84458877c98f730344e048b1805600a44ad895d12ca204c404880f12f62394424811f197a1f041d18c7a85e326a400189cd0642303c070877d12ba202447282f113aa1f644dc8c7f135a15e4458855898ff00bc0158c7e997f0de417242f1933a00a40158003139a0c84607877d12ca203c424811f12b6204c4bd89a901ce038402b898f197e26e40cb87ed10aa27243fb882905e2336e3de857d18b50bc64c7898905e132fe3dc80290056000c4e68321181e1df44b2880f1092047c0c7895d101223944ad881312f61e8c07086070fde32f43e087bd073a0e8c38889a506f233144cc869f197e1a244e04cc586760aac1f74cbf8d3e113c4e04cbd805e00ac2e4860d0a5226b4419c5790ab1))) (q (ReplayFast.packedGroup 6 0x30416a48bb92d622ea646c7110f7632342a84e1d831e0fba70dc7111c3310e43444e1781d629ba70acbfb1a35384e00f80bd06c61e74124496f92e225bc3d44e118e421ef25d1c4f11746020a707c575023938360f182349c1705e40a681a09c131e7c5844e078d2a2c4a702c7ed1c07140c3b64e0186f2307a66bc4310cd11c2e37f8cd68e131c24036870a918325a44604dff83fa0c2a6fec2b907460d6a6fdcba1158137e61018312879f113434743cd879e02441e64df792e6242c2cd87ab0286185a6fac3ab0bae1f026f9c3c5179516fe2e085bf00dd37c62dd85bd00dd37be2e5861b0982152a1e8c18b07a137b62b18d069bd70ba4172815b01bd37a63cb879f15dd379e59d879915bd379601b866c929f253c3bb4de38df62cba427c047109d3786150873b0ed9377e01980370a69366e4ff8096911f223c16a4d9785660ac455f4d7f8af614ca6b6c1870abd350e31e863f16ad34c66a18d6d1a3520a64b48828881f103c2474d278b0e2cda4afc7771ada152a48fc033006e14da473c8e711e7247c53148e7949e239c52f806314b6292c6778a430b2223cc52385a71476159435086a514ae289c6dc87a712e625844af877d1a62288a479c8e700c6296c5278a4b19de164430385690b9a297c52d87b9014e028c35086a514ae289c6dc8d970f4e1fc44b98d0912c228bc4af8d9b0ef9239e0318a5b149633bc29d8a430152028c2c885ab0b62291c5bb8a3b0a0e1a8452b878d1afe298c38885cd0f7a26044b088e711e6349a6eec08301e220bc49e88409bb70acc1694dd9820e35726ebc7cf0f0137564438d4a9b7b1b6c3d3406394861e6c0314cd38152029c3968cd29b1f161c6054d658f4e330c2904d5f92c2239a031cd8f0f02357c5298d8f1aca33bc521859100c628ec2d38797148e297c52b86d914c61734443881280c7294c6c78d6500ce018c2898dd10b8d35966778a430152028c2d585b1148e28ec3c085070ac61f243ed8a6314ae1c542e687bd130225844798d650a9524764b0891c9b1f019c6a380630b12161c2e34d798d46289a677ca430f2233ba423c961108d33be6778d7914b628fc03180670af615fc2e34cef99de28bc52f8d7914b6290c2c88d8f14561e6c3cf8a53146636f41b58d0d0e2a295c51b8dd38fd21e026c7cd7914b61e1c19e8a3699df35e452d85ef1b1e181c6778dd18fd628da6c7ca3f1af2296c03180671b1e171a6dec79714c535e651f85ef00c6019c6a38d790b8e36f45278dcf8af22e726bcc5ef015202946bc8dcd8afa18e26e5c79f148535e66bc8dc79b8e295a6e4c95d12e225bc3d380a9014e1b543b74dc78fda28da6e2cdbd149d370e3cf8a32913722dc44d4dc181c2157a6dec697149615e46054d799b7a15e46bc4dbd94861e446de4dbf819e14a26decd7900c6019c2be85c69b6b25c46da4dbb98561ef26dcc0a9014e1b5436d87690e5a294a6dbc7110f7d36d64b787a69af302a4051869b1af211ca4a4c94b129130de607852091d723ac61b82d49b67226417e4beb814e029419e8bea97870bf45e182fa905b20b40414db1921618726d7c3291a62289a486c90f121936b636c87a69b5706ec3364bcd979a1b126d4c42d0cd1369e36a87689b471b543354d218fa6029c05283bd066e0fda30fcda3144d17be690861f0bde022404287970bf936961b587aa9b4734245274da180ae241a690cd211b07169c521461f8bde348404480850c06169c30245ef8c3e17bc6c18a5f14c634842e485911b3e296c2bc8d9714ae1a846058a4a9b2f02a40538d96981702a40518c0a9b3f15ec3c0461f8bde0224042861e9b3b02a405186a508ea10cc5254d9b8642288a6ccc8730f55365e3b7876d0daa1c446cac7a71b2721cc3de4d8d948e15d4511461f8c3e36326c8c6a7144d363e2bd8787066e28da6c6c58d0c01362e3ce8a529b13185c3d58d8798e624226c2c787066e1fca6c1cd21011202142d885b70c01348603380631a4216342e14d8183b208da6bfc0a9014e1db43da87689afb02a405387db0ed935ee05480a308e535e62278a4e9aef1a6c5274d758152028c6b9c44f0b0211ca6b4c0cf05ad34866908d689ae30bec6b7c981112b258444a492592c224925f9c0a7014a021c0428bf307aa0fd25f9c0a7014a2fca44cc8f7121e22626b6c8f112e2253a6b5c54b17661482693c54b1a4e14826b4c089010a019c031858d0b8a1e343024d1f814e029418a83211a3d0d461a8895e9acf0d943d543c7878e35726b2c43908e5358e02b895a9a5319a45254d1b81d61532406c80d05a9341e28385209017202c48fc797148523be62e82fc91d3029c05183391a0d203602b8884901716245238587147615845298a630b9a202c4068a5710271c543de480d8b12291c53185cd0b0e28ec283838514a618fc2b080a90146346c69488e311d2204c40688ef123e152c69386649a5315842c38a3b14c6162452385cd101602a40538d5d0b2a297c3ed8c3092f71c443de480b8a0e02a4051897b1302204c40588e311e634a268dc6db1a361f6c52f4d61867e1e0a6afc7e9146d357628385229ab7064430d4d31814e028c18a83211a613566101868e9aaf311c16d4d55814e028c3528237144d354e521879114bd35465f48a2e9a9f1c546a54d4d94c6352e2e687bc9013141c2ca88090a45) (q (ReplayFast.packedGroup 6 0x2cba755c41f117223043fa864908813aa641f882c9d4f281c752c8dd12fd3a8e0ca8ea1900a216274fc041098e110400888c69d373a0c59d8b2d15222c6c6608af50a0e070c2b18a4113fa26d474d897f1d3b281c6108ac69d370acc61a82f711ba0b5c6ed86410c86034406483670fea207474cc5931d2f106c2904e958d4a2a42749c85703293a3e7478b369d2321540ca4e8f95223a363528b2e9d17185c3c4859317593a265458325154d3a1e743831f064a2a8a743ca8506362a1a742ca07158d3a0e59d8b2d1d03173458d4e7f85720bea73ec4d909c211ca73dc9cd168a285452c8b6914fe185c30a8193032213b627784ed175939e606d838905cd39de07585509ceb39d4543832914d139d6190831f14c939ce56786db159539c65aa86a5154139be0bf81a09cdb0a3414881b8840308043494e6b96a235145b14e69885a005c73485ef0b661c2c3344e69884a14da733c049008a156a732c1890209398e5358a0714d1379650d8ad8943f0e8c5604a1b940e2b0250bcb670db62d52509ca0715a2204c5674a0f8e261b0a4f9c9f316c21b6c5a74a0b806a3792503c3a30f81280e04886028bff00d401982e88bf717fc04985fa93ff023c045860293f7062408049cb93b6272a4fbc6a30d4e2d424f9c6d90dc22d324f7cb3d0aea29da4f5ca7301d62b1a4edc9db163a15b453a49df93be2b7a4f3c53502ba14c24f1c0fb0619277e3d4836b1559276e2b4857514e1272e5a28b270ad629fa4e3caaf155615a455c498b86d61b844b88b950f5125f602480470d25151e2a382fe92d306d44b4497183862f7a4b5c2e905ce09ac0ef496984c20772404c563101100964e5802492c326cc4b44959935e25824abc9ab12b125564d1895692a7274c4aa49519376254a4a7c9cf12a125364eb894e9297271c4a6493d933e252a48bc997127924564e18916922726fc48a49119336244a487c9a7122124164db890e916b264c48240438062010a01cc98d0071025e01388b4809f00c4027404b8136012a026c09b0099012e01d804a809b00ec026401d803a025a00dc01b012d006600c8096804b284c012496993f600924b0c9f7004925664f9802492af27ac0124955943600924a9ca030049254650b8024929f287c012494d941e00924a5c9e7004924f64ef8024922f282c0124915940e0092489c9e3004924464f78024921f27fc012490593b60092046c08d0049022e0458024809301240124047808e0092021c043004900e601c8024916b262c012408f811e0092022c0450049018645a8060802322d4008481b916a206a041c9050105200e4828802919f24f44674823927a208a402c93d10091ffe49e87fe90b7256442d47fd92b21ff2432c95910c920fe4ac883e906f256441b481992b22062327c96b0c9d232e4b588ca90ef25ac43b486392d6218a468c96911a122be4b488ae90eb25a443a486992d221a246fc96111bd23764b8894e905f25c441748a392e2228a45bc97d11b9209e45b8826915322dc454484b916e212a418c90f106123de48788f689a7252c26944a9929612a20d8c94b03611dde4ab877691c325543bb48df92a21dda46ec94d0eed234e4a987768c9f244c32748d19222193a467c9150c9d217e48b864e8a23237c288485d91c2144242dc8dd0a21134e46884d29063234c26944a9919e12a20d8c85d036120be42d81b0904f217c0d840839062020a411c82f01050186413806090432084030480590460182008c8050021200e40180108fff1ffc00847fd8ffa0042730c69b0d3e2a6c72fc1d91cbb10cc3364cf7803a33da5dfc03f177d2fce1c58bf2995b19146564df3809237ca67ec7e519f90bc618d82f097a701245e940f3807a03ca14ec09f0539065604e8194832f02740cb40d38056034a14dc09f0535071e01681c6839300b40e440f5807a03d2078c03d01e107c601f81f083df00fc0f7443f808210fa221c041088511060208440883f00bc20f4bd9805e2f6220ec02f083910860178420809700a402544f1814213c2026c0290099380619d8e0097d71f7c5f54cf3806e33ca22bc04908ad1416054850481bb00cc06e40df8066037a157c0a7055d0ab605382ac833f02940cf404f8086013a0d1c0a50345068605281a0979701245e54b9f83122e7a07fc04501fd04060228100820b01140824103808a040a103c047040d08260238208886f00dc21b41e1806a07820efc03503bd077601a81dc9c170294705440f895a103a6f3cde91bcd0e5e01b83969cb715b468d4e598dee19aa72bc4e509b21db272ac76709b61dba729c6a11619394634b8b0e9c9f0c645db4c099812186a726c34117e924de4a5893692df25bc3be4e4b844211ba724c3a90f7d38e66138d4a926710c4336488992c22222415c9711265207e71d8723010620ac4b5881f1c721b7c36e80609c8f109c209496f92de2572722c5010c6d390e06181189c831bc4379806e9c7f05243d548299052020a71ec263049138ee2cd83730f5538e63d487a706e60dc42cc80609c6f0a0413f82fa9c6b0eac719c5d30f81032e065837305a938c60a482d49c5f1dd417f48a19142020a412c061120a2092716c6d90f5138ae0bf83f69c530ac4075831905fe22642a84e27902638964398dac9c4716643d34e21833a0fd23fcc7f9002122f64ac88bc9c3f) (ReplayFast.packedGroup 6 0x174c2e882751e8e20a45cc881510aa21fc40e8c071e120654092861d06c213bc0d5804b053a086a13ac27504f609fc10d8361024a214440c804a9ea709ec5d64f5191ba1494201885e9e8f15bc3be895d186a3d1a7a6c56f0efa256c61487c10ba2174c3df895d05ee3c8c4518c35037a00b41598f4d114630d40e081bd038600b415985931e123bfc4128b9911ba1c94394827b10be100c1ac82d10a493d367a28f4d0a1214847a7c40311b93d363ff87fd10a620b4092827b06c13d0e0df877d12ba0bdc79188a305663d147a682d11e853d363be895d186a34642948ef5083620727a5c82917322074784841b0a513d262b7877d12ba0bdc791895b185230d43de87bf0ba617441d28f47905220b45cc881d1e12105c3fe8f458a16032468c44178a12105c2904ea985fa38dc75480f29e870d6c78583589e8310543374f3f90aa215c4148f091e7b091430a4f3b8ade1df279ccf2f04853cde38d8afa9e6b2d3c38a8b4c9e672bf438a8afe9e630cdc5344215842a1d4a797c5090c96237a796c5070a993cae28388de9e470acc1b480d105a93a760d88e9d0f223c8c5b94f2982fe0fd2793c01d0032011a791cb6f153e2c5c79185c90b9a3c5678a8b289e4b0b5409d835a89371b1424d86ca9e472c5c54f8b6f064a3c644ad8c290f7a1c4478d8b530d3e2d74790c4330d163b96336866903663b9278fcc0710ee090c1af8f1d815e0492216c71113a61c8478e8b5d01ae1a2c3368203085a011a78eca5f13a6204c5ea8b6a9e371a945b74f198efa3c5e2ba8a809e2b1a7c789cdcf16b93c460ca86189e1f1a945864f0d911232a416a877d018215842994e9d83621e4458b8b731d3a17346cf8b289d3b2a7c7868e9d162e0acc4c088951b3e2ca45818c2115aa0e8c17e80eb15013c361918a80893f274452e8617093e186a785c27b17fd386670c835a83632ab40d88b2c9a3334643be4f078c8e19245cd4f018e5a1a2277cc715174138664548986892b2cfc38d8b4283632cec70c81b115223be41928f070ba6174458489b513fa290459c86a50ade2cbc3be895d12c6256c4b28c3505ee20ac2148c29121a3c045cc882d1052215443f84951dc63c2469685210a4603445d5849d1dd93c262cb859317553b8e1928ecb85663b2a24ac819161215bc52089fd136a0c9415987710a12142c3fe81bd05ae376c06880cf0a360d9c0ca8bab0c3a13a424a84ef00962cd414e821b0f1e3b8c0d58b330e221b2a783ca91064a2c242b7877d12b630a43de8b390e221e3c599872119162cc2782c77d0aea29ba781c71b17413c061d287bf0e4a3a6a77fc1bd0382239277ecc390a513bee1918c3b819e30ec6964ef998c22cda77bc4150cd93bd6284850b0fe934b62b88d2c9de7033c5324e19952238640d88e8d1b3e2cda747ca4d14122eb270cce190b923a3c0d88a91166e373c778c69f16613bb60ca861c9c33386459d4e1b8d3e2cfa70cce8f03622ce45568e1b166e1a7c34d8e189dd306ec3354e1b9dd23bbc2b08ddf05662d6c54b8a4f1c360c944c08889086614c429a85bf01821c1c16b81bb0ce13ba6774898119523bb4777cdcf181a322c27281890c013bb65ad8a971dd70c943be4ee98f7a1c446458e1a9dcf19b43348ee584da0772771c6fb0ec9386e3de87111386293c57d8e1b0df61d943b382a90b7e341462087b69d970d9c0e082d29d1f367c0d84e1b8f7a3b2c409872116b106c674781b11c362ce2755c5630a0e26044c28d5f101e3aac46f4e9d940e2b546108b029c372cec58d8aad1d063a745bb878f05662c245488b371666141c1928ed10efa2cc44ad80571852152c70d87bc916322c44ad4ee1921a185274ecb3b16363a745564edf940e3b765518edb98422a9a74ecca51d060acc58485070f060c5453980cf1d3a26046af88891dab149416b8dab882a36aa74ece9d15e906c60d88b3b1daa2ab276cc6fb0cd53b567418b1b05663b5457a4ed7824a034c41b88509dab3a744c088950f060c5419b8ac713d63b4e1d182fc9da3191439088dd1d9f25fc3de4ecd9a362b42765cecb0e361e3c5b04ecb8f1e2d5a0d8ce8f16722ab40d88b3a9d8f1a9c5b641b183622c9c54786a7199e2c920d8ce8303622a4c54e85691d8e2604764cca91a562992763c78f1532204c70ccccf153506c674181b11c3226046548ec71d922cda763cb450d4e3b1a764c3251d6f15a43be4e198ee21ef43888eb7064a2cb42b4878f0efa2ccc4ad864500ae2cc470c854a83632a441598ec911ba14342878b2d136a27f45208b370ad20c943be896312b630a43e087bd074e0e94388878f16661c843918b31105a1ff434581bd047e078c0d84ec992ba25fc75b83250efa1a9c2b48ec7999e2d0a760c6fb0cd13ade7618813199e2da2747cb2f06963a3c7608eb69d8b0e9c1d28bac9d871e3c5b14ec19d062c6c2898b3b136a27f45488aad1672070c1598af50f1e2ccc31f8e9d1302222444a88df0a1a143c75f8ac707460c5c17d82fd1bb60b5c0f280eb06d2034c3ff88389d7f308457a4ebd85723a9275dc785066e29b275cc0a1013a186a75bca911d6b1a9459b4d9b9486366a755c90d0a963aac30a4eb3883e3ac600888be9d57102426085230a42032424e8eaa9d5f0acc46e4e9b8f1e2cca747ce8f1d363ab63c68b389d372b7c5568b091d36)))) (q (q (ReplayFast.packedGroup 6 0xdac6d28e3b0f5216442cc8fbd1f6a22246548c131bb63b2c16a8971037a2eac41288050182230c41c8fbf0ac2182430886b70aea034c00680b111be00142218b988d6f14cc58a44438ad21a7c221885f103e1adc3de883113093efe159836b05aa03044b8877d162a3ee45a84fbd85660dac52c8a390d4a29247d9877d12ba0bdc7ddc2d501823ee621985369f6b0acc7da8fb9005600a44e68001182615d44468cb502353ee67da8981114a36942cc836b0f5238ec1d283a705663ee401e8007007628542ba877d12ba259417b8cb51d963ea408e882506be183443e87bd0d6a090a7dccfb513020dac6d28e3b074a0e9c7dc85990b221ea42b085750c12272c58a87bd1f621c445a886e917562e643938c8b16b53ee67db881112ce26041b587a91b4a166471d83a5074e1df47dc87bd103e3e9a7dcc3a5074e17445cc8bab0dbe3e9a7dbc981114a36942cc8e3b074a0e9c159836b1bb63b2c7d481bd175620941af8b9910fa1744121881f0f793ed66d285990b2238ec53f8a6f13ba26543528a771f563ece2b08fb09f570e941d38faa9f6310cc2984faf9bb63b2c0de8ba89f5b143c059854c9f571df44ae82f71d962eac5cc85d11d753ea61598ecb05aa2014057885302493e9e3cd8b629c3f387c29945118016003c2884ebb9302242c42b8ebb17313e966238ee29f4726044858853109a208c42a85d11d7709140ca861a913b06c444e8b4915423aec7d0c32315053e5e0b486169d7716546d2897311120acc1b582d51167033c541489d836222744598a931d763e5c7cec32314e93e5e159836b1f3a1f047cb89809f3b0acc1b5817106b622947cbc88905aa033c53a4ebb9f1a2a4c7ce8ebb148a26e4159836b1f3e3e5c3df4f9f85660dac13d8359114a22a444489791bb625c43d481bb1b462cf27cecf8d152628044dc8a451f323aee57b83171d753e6e159897312da222446f8c1906b60d640d786bf0486016c0e0812501920b627ccc2b306d63e5464f8f97930225fc4448c7311463c8c7658da506b616747c8884d10393e56159836b104620a44298f951b4a1ea42ce859f103a306e7658253183622127cac2b312e625b44448c191f220d6a7c6ca9305660dac5a283251f0625744ad8c73114630a43d483590f7e1ad47c3c79b16813e0e7c38b4491670acc1b585951b4a25cc4b68889183230a41ad83590f7e1f0413d85d30ba23e3c7c185610ae23e3451289e11046214c4598f909f1b15844b9836b1f1a0c5c7c44f8d84f622241598ddb1d960b547c881bd0a2e214c46f887b0d7e090a7c1c5951b4a25b461487c10ba2174c3df836b056630641ac827b06b625dc48689731112357c63f8f8b1f0628944f088231732214c09280d105b2148c0d38f609f07357c7c587c10ba2174c3df827b11120acc7c18323144227747c64f9381a20b627c6c8231732214c7c64f839abe3e2c3e085d30f7e09ec44482b31bb63c8c76582d5037a033c7c14f8f8ba2174c2ca8da512e632a47c78a9d1eaa3cea7c7cf8f0ade15c453f4f9185663c8c16a80c902493e3e2ca8da512e622246af82b306d631fc7648325142a29645cc8c071f163e3609280d105b2148c0de8f609f17142c06485229d9316546d289731abe31fc4bb890d12da30a4654888905660dac79d8ddb1e463b2c16a8a1514b206f40648f3c913b06c41d18ec9113a2bdc75dcc211591324e2ea8c92909317544248726913b0e941d183a706d616546d2897312da25dc6af8889185224347c58a871f1a0cac2b085711d750cae5458a87066e278451287791d3a20a444e832b019e35746288a8e9f1b0acc779cef305a93e2e7c5832314da3e2c19183a3184229a27c5c5951b4a25dc486896d185225cc4448d5f074a0e8c1d382b306d6304c6ed8f231d960b540de80c9019e3e0c2b08f899d7629a27c1ca2113ba3cf2764cf8315262a742ca856f1b4a3b244b94f83874a0e9c7c18a01137229145a283251f0a3e1e3be857314e93e1619282b306d625744ad8c7305ee228c6d287a91dc6376c79182d5094e06f4064851b103a20843fe88b7109a21d4325812504860d7a7c1cf7d1f030c947bfc32314fd3df62ca8da512e632a444482b306d60b540678f3b14fd3cf620b8e9d8ba23cf220bc829082e2e620d8c1b11d3a1e4455d4f7b89da18527bcc63f15693dde55b871b15653dd655a8715156d3dce1d18edc9ee315bc4148b991e123dc47b08d189ee303340628417903a105c3fc4f6f8c8619043fc4f6d8b9a3cb274ec1b11d3a3d763c88b469e932d0c38a8b409d3b06c474e8f5d153e2dcc5408f4916053dae7848d2d1ec3142428587f89e933d247b08b6e9ed302cc07a4f618ae23d846108ad518c22ca42e685071c2a326a7b3c829173220b43fe881d1e12105a7a4c0cf064615c44e88a5d14320acc695895d05ee3c8c76582d7037a3d347a483a7074a3d1c3918f658f362d927b1c1b7048d316e449897f05fa1f040708c5a9ec30e8c6108ad49ebf15bc3be895d05ee3b2c7918965121a256c61481bd1e9a3d241d383a50f7609d27aec79103613d6e2838b2a9eb323ac6ae4f578d462db27aac32714c93cfe74582030abe17b47934e8b8406115479342758ade3cfc0ca8e8a80970acc2b7877d12ba0bdc16b80cf01923b2c7918c1312ca24344ad8c2912c610a445187bf0f82) (q (ReplayFast.packedGroup 6 0x9ec2e9812510a2214c41b883f10f6034c07a82430d7e237c42d80091f6a027404d8e0f14b113ae159836b1b4a1ea42c8859918363ef47e387c1130225fc4c28889114624346098ddb05aa25c41ad83591756207440281bd018202bc7d488d710ea20e403e807f02ca034c12186d91f9215d42754fc989e2186a7e3cda506d618243068fc31f8b2ebc4ca4fc39b4a18247498fa30efa28527e0cf691f860c5c7e08ac29f5b3eb4069812505b205b40de85510a9a101c3fe4fc385660dac7e08ac31f863c9671d897312da222460c8f249f8728e44d682b306d63f0c3e0898112fe222444a8c7311460bf46d2835b02da16647d44fc393ea28e44d68fb514dd3f066108af09f7f38ec5ca80ca9f6b17442e982b306d63e8c4b9896d1112306461482d506b60d643df80c31e153e8e2e885d305660dac6d287a90b32306c5d58825173224e47d187bf130225fc44488a31f520d6a7d1c2b306d61c9413d871f06b21bac452888912e1306e1598c1a9ed328e44d68b15064a3c14749c2b306d625744ad8c7305ee228c6148da51c760d6c3e085990ba63ea2086c1b1074604345438a8b1d26308454e4ebb92ee243430b4e939eaa1aea497c83d10ae2e640ca892e9c871e6c54c4ba38aa2152c05a80f08d7727844cc8a25074a0e9c159836b14ca15d43be895d12b6259463982f7114630a465a8da51c761ea46ed82d50b3209640618ba31756201440e88250f7a2e6442988751272207c38e81250dd60d7c0df8242821b22740d8810d19821aea6f7cbab0d522e62497c61b1bde130428780f10aa11aee0d8889d1f02043235bc32514fd19d6154876e8c271c845ad44d38182131610b82d8821b110c652810c895327c44f48219866e3252086c3a3021a28d46108a2c821b0e8c08684c5043227c461089e884330dac159888905aa030c0658ddb037a25c47658c130ef20e941d3821912ea25b44bb8937183230a448684790f7a134c7d4881d06be21d4254882889a71ef41d283a705660dac2cc8e9d0c2a020c5cc84ed125e1adc78f4479874a0e9c159836b0ba21eec4168b990ffa2eac78f84790dba192c361421986d60acc44482d50186032c4b88ecb1bb6304c1d283a3074e36943d485991f5220744128faf105224e42e8821906be22a44c387bd103e1c7437542199112304c0658599103a20a42e88875100a21040de88470c9e090c46f881f0d76143420387bd01ea260c269861304320472262c88906d60acc16a8779074613144bb890d13ba19d42cd81410c2e17345378f89110715ec5384675898a25dc486896d185230644448ecb0566304c1d283a70cea1aa62e88e9d048a1664751861a8ceb0dac4448ddb037a25c415982d51d96304c4118083173220e442c892f17563c7c06981950b3202c430e88df09da191435444c586d622246ed81bd05660b547658c13074a0e9c6d28e3b0f5216647d4881d1756201443a8857107206540698005016220a446f85d10c9e0d7c45388a9121a261c262464f8d72090a086c8a5121625cc4c08da50b2218444458885111a10a402b8cb50cea0434020803d007627d408d811d018218346bf855113f1043614e8da50b320dac3d48e3b1746043214ec02b0052000408d410d8f7a015c1b587a91b4a166471d83a507460e9c40f864f048a133c38e861b1c86043412ac79b159d04361d283a7073a0dac14e81c104aa367c749855101c2043410d81e306250a76159881d104a2084426888312720a7437581c31b3e3a4c2a8854b01ca0434286812504361ff40d5835e9d2730845794e438f362c42327c3a5074e208c5cc88530c9d2e8e1d283a3074e0acc2e885cd0c1a208c5cc8baf10a621045d5825306be04947b48e428ceb2774308888512e636942cc836b0f5238ec4c088a5074a0e9c7d18ba31d761ef44ca864f9b4a16641b587a91c760e941d382b31756207c12986e906be049405b800b001a22dc33a864e97470e941d385d1173226545d586df0f3629ea308c9731b4a16642c8836b0f5238ec4c088a5074a0e9c1598c131bb63b2c16a8fb71f5206f440e80c113ea0d7c43a8d7f048627e435a8d4a8887110c4b98ca90c2229643be885f8aea2882308c36b0566110c4b9888905aa03046ed81bd037625c47658c1312ee24344b68c29183225d449b8ca9074a0e9c30884eb0aea108434f86a700ba166c063814102760d7c4ee8831906218641228ba2906315d42b485c90ba21eec041882d10fa1ff4121864b11be102c36186d514de20c46e78a7890632c7c360c4330ce113ae2b08b1512022d42210c57513ba0dac4b988891bb606f44b882b305aa3b2c6098977121a25b46148c1912ea0e941d384210b3218247d48bab103a1ef41af8b9910ea12a63918242884315d41d283a708422eac42b8b99032a17441228618884315d41d283a705660dac21087bd095213ac39186191e3e3a4a254c823173220e478f80d3016202bc46f86bf06bd10862ba83a5074e0acc1b585d10c1e208c4038b99107222fc78f80d30dba003405880af0842237c1af86c109511846159877d0c22032c53f46118efa0dac6ed81bd12e20acc16a8ecb182618442c88fbe8c2328541d283a705660dac74e8083105a2e644978bab1e3e1b7430887bd10261ade39086a88c2328543dd8a7f01861ff432584790d85110e1d283a70566) (ReplayFast.packedGroup 6 0x2a1419485750efa25744518c73145227944ce85c90ba617442e68aab1f8e16642cd8fcf0f7e3f445cc8c0717560db43d4825306b20d7416081249fa31ca46e78ab29f9f28a44f2899d074a3dce5cc8bab06da3dcc3d44fc7950a0ca42ba877d12ba31cc7e34fcd81c215627e3c7a71ee71b5476ec6a519762ac220bcaad1ee62ae4542841714ce0c7476e4f73882e2a1449fc32914cd105e5578a85127e2ae47b9841712da31cc6148c9b15562a9c6108aa30572160462d4417955e2a1449f8ab91ee6165451489e5133a1eac3d3836d06de299c2b884170f8226044c28d5f112a243430b86150942207476d8aa305720bf473f810703ca3bd42914fc59456006400e801b1279105e5578a85127e2ae453385710b2a1eac1b7836d0f4e3dcc51489e5133a174c2e88edb15460ae47e287bf1302357c44a82fd1cfe038c0f281e7082d3f1655785d10ba628a44f2899d1f9a3f1249fcaaf0b2a28a44f2899d1e7615bc4ae895b12ca31cc614890d0f561e9c74e836d06de3f1c3df87c10ba624fc7e6c725084124fe5cc8083175624fc37186dd0d3e1caa7e5ce7f15453f1e51489e5133a0e9c1d28fc597322eac36e84218f362ad2004c00908422cea7e1c1070c2d3ede2b48b2a884300245488421064600245394ca58b2a2c22210c0091522002459680090362329421089b514823a4c75f8b37148227f44da8e0f194a29cc7da8f3d8f8225fc63981649d7f1df42b4869f16363bbc59844218746108475f8ac69d233ae474e8617106320a40a08e9088433294063c3a5074e144c159836b136a27f45208b370d4a3cf44b9897512da25dc4448ca9126e3064614890d1bb63b2c16a877d037606f4210869f0d4e01742cd8141018e04ec418835e9e7b29044fe89b51e7a20444b3877d1f5b15d45394f3d9b4a1644159836b1e1a3eda652c2b306d632944da89fd14822c242ca8da512da306461483590f7e1f0464f827b0ba63e52652c89d194a2c22764cb0f0e362c4a652c2b306d616546d289731112304c6ed8f231d960b540de80c90b2a36944bb890d12da30a44b98d5f074a0e9c4fe8a41194a3cf244ecb09074a0e9c764856f166d00260048aa11f422272059c16d0166049244ec89d001206c455088cf1f5a2dc27ddc79b16cd3eb66028b189f3f05cc0b4811c98db05bc7d448cf96320acc1b586a516aa31b43528b55163236942c888cf06d62c643528b5505663eea004c89d036200245498fad1f3a2ffe52289b914020acc1b58fb312e625b44448c1918520b541ad87bf0f82327c09d80af1f3e05c45ff4fb385660dac6d287a9094e306c7a9813f02920d6c16a888911493eb67ce8af707462b241d388fb18422d127a9c5a1100a23f247dcb0b05660dac3528b3d11f631b64b9888919520b543be80c10ac2240247dcb0b06d61a9459e8a4513720acc6d287a90b223c34452810d02920b54467c81112ce3ecc3be410d894e0acc1b585a111f623fc47e884d00c23b2c12986df110a0d7c092800b001a02dc34f88cf116d002644e82b303620dac0868009151a28944cc8f5318da1f044c0897f111231cc4518da51c761ea41ad83590b32094c410883710ca3eb454e8a6506322a2c6108a869f5b0c9c7d64fc1803624427d6c2531f82034c16c81a71f593f0600580af05b23eb632f81c898db0c542e68a8f1eaa31b454e4f5393322894159836b1c1e3d4c3e0898112fe222463988a31bb60b546d2835b06b2093c0d380af0b322084412880510ca21f442981c9024a35147d1c07d04853d4e70789e1144a0acc1b585d30ba23d4c4b9896d1112306461482d506b60d643df80af1e153d4e2e68a8f0ba2174c70789e1133228941b58da50f521664304885b0efa367c54e485b856625744ad82f7114630a46ed83590f7e09647a9400985660dac7e08009062a0c94191885b0f8226044bf89851112203c451890d06b60d6463982b306d6369471d87a90b32094c53f89dd0f0a3c962b088831d7226544108805106e214c7d648ef85b202bc069488f8036253a42dc5cd14fe220c3c240099f820acc1b58e0f09d605944b9896d111230646148c131bb63b2c16a835b06b2326c3df87c1037a02bc13d85d3024a2144429883710f6034c12186bf11be216c0048fb51b3e28f20b2ce0f05660dac6d287a90b22166460d80050f8226044bf89851112228c4868c131bb60b541ad8359037a030429985611d722eac4128fa911ae21f403e807f02ca090c36c8fc88f9b1f3460988ef134100166d2860d0c1217342e4859105660dac7e28005013628f46bf8bdb14420304070888f023900166d2860d0c12174c1b587a91836166470782b31f462014002803d0076214c09289dd06b6047442388a49c1f0acc1b58f2489d70acc1b584eb1c1e25cc4b68889195230646148c131bb63b2c16a835b06b2326c3df87c1037a02bc13d85d3024a2144429883710f6034c12186bf11be216c0048fb514b23ef62ba8d2a9c1f0acc1b58da50f5216442cc8c1b1f7a383c3e0898112fe26144448895114624346098ddb05aa0d6c1ac8bab104220940de80af1f52235c41b887d00fa01fc0b6816501a6090c17e86d915a615d47e44e0f9b4a3f0c30489cd05e30bc44d044eb85660dac17784eb12e625b44238889183230a46098ddb1d960b541ad835919361efc3e081bd015e))) (q (q (ReplayFast.packedGroup 6 0x373c70d449f80122bdc3f18b4310261e3c5a041859e1206145b7800916021f8c5b488131d8506167768a811dda3c24025818516723c2c54f83250aea34ac4ae82f71a6e144c4b2890d082e127c4ad80570f821ef46d8832505ee274452e8a190e220acc3cd8b650e463f3c34484390aa2041c7b88f5e830b3bb459c8eed153e3c245038ad50f7a06142f885ed1b62297c4e987110d16080c1028f26885b114c34441859dda2a7c2ba8d2b12ba0bdc7848a0715aa00243f787bd00960acc6d8832514be274c388879b16ca10b43528b531cd21a2c3448203040a13844ff8b9f1e4e061405f442d81820b5c0dd81c3085a2d4a776cf091dda002454587e31536204c3c78a989fa708143454f1189da3c427d5c195104621627c8c2050d253dee070811a9ebf03943fc850d11ba10242a54f5183fe0c2a7a6c14f0176037203cc0790ef93d0e3e083a5074e0acc1b4847b1d220b52784cf091e2b33ac5b74f098b9a17240258f091e173c5454f4f098f0a3bb6004879115ea1f8c76dc6a7166938c63538b249b631a7c5ae47858f222a4223dc2b31c6109d653987911501012e0258b47168a2a4c0d8800883830acc16a835b06b203240b88f0a83632bdc3f186a71685012e00481b100962a4413a8b0903822cdc2cb85931e8509d658487c104ea165c2c989b513fa290459b83250ade3bac6548faa84eb2cdc2b78eeb1b6201e64b2890d1d71012e2e985d1136a27f45208a9116722c2459b856f00f2105c775847b009625941d28fcf121a208c57a8f0910b21f8c0ca8b3509da18720d8c00903621e143e087bd074e0e9413a8a9f144a26644f08a9d151a2a2c2b787e315361c745cc8c071e1229941938d2b178a0d9c159877d1bb63e444ae824f11460d7a13ac2751dda165c2c98edb1e87033c2b883230f820e941d387bd056634ac20b895d12ca30d417b890d182a0b5c75c81c3037a3d7c412807b0e4e1c8c77f8f5084eb09d47764e3186d238c277dc19509da186a13ac5971db61f041d283a7064a15bc20b8eeb12ba259417b890d182a3ae44ee82748f0b1e143c88a9e8f0b1e1477683230c1218340678efb0136296408f8cb71dd53bee03c8ede8f0b1e143c88b169cf71a9c52a47859dbe288430485d1064a105c775895d05ee305478487851f9e1e4450c40798ba2174c7af83a500f1012e192856f1dd6257417b8c15009506c6159800903623d0c3e083a7074a39ec54f8a251332278454e8a8d15160c9c2b78d2b019e1f8c4ae896515360bdc4868f2305aa18541b384ec9cf71f041d283a70646070458b89ad147227d458a8af10aea34ac20b87e312ba259458982f7121a34dc7bd41c186461f041d283a70f7a0acc2b880cf1f4a3d345b789cd142a2c043f18b690e3a3f3c6038e7b06ce07047658efb110a142c7b08c1904720d7c02d81249cf728544e683230ae2033c7d28e7b1216357c4448f6b1ee306f416b4f4d864615c40678fa51a563d7c4b2890d1d393d0e15985d30ba23d3454f8a251332278454e8a8d064e15bc69580cf12ba258c61a82f7129214a479182d505ae10541b381bb15161f8c54d8f710f7e1c547a18a99152a1bd43374f718ba2174c1d287bb1f9e20a42768bab10fe129414d87529e9b3d347764d3785660da469b4f4d864615c40678fa51ee21efc03c8b6f16021f8c5b483230ae2033c7d280790e2a3e9a03cc0cf0ae20c8c2e885d3056634ac7af895d00f20bdc7a682d69f4b028404e809b0c3a047c423890a9ee30e942e885d31dbe3d7e067857106460acc695841712ba259461a82f7196a305416b81bd1ee200f401d811a836306c453241e79536204c72141b1801206c40f38eed962e2c5457887e318731a9c58941e783ce3bb452c8c391d713bb66d88edb96de2c043f18b6910263e9a6d8c7c1074a0e9c192841708f63bac4ae896505ee243460a82750c2e185450c89f1032a1f8c42b8a1109de2eaa0d8ca6f0012079c0d88edb0142027452c861d18730d4477541b183ce06c461c80a1013a36c276fc79116dd3b6e53f8785932a2774025c3251ebe012a0d8c1e718721e140d84c3999523bac53f478594fe11ee192877d178a3c8a0d8c90b0362079c53f8417864a3e921aec4ed1dd906c60d881e78ade29fa0d8c1b1005e00ac4e68529064a30e460a41b18362285450c89f10fc61a9c50841b1874a17442e9882910aa065430e84ed150229b43f18a7c80130024556800903622af420b8aa9145227944ce8aaf150a0d7476f898112fe261444a8c73114620ac48687850b32166c76d8aa305720e8c7e88bab103a213443a8a67063a0bf473f80e701c602cc0f281e706b60d843fa8b990f4a090c325872308f61b0a7e8c36d0f52094c1ac4fcf874e0e945cc478598e61eac1b28aa70f0a299c6cf8aab0ad6185c0c78fcf18422a8c15c831d176d3f3e1ce83a307e60cdc5514f738c2e18540ca84a11d413b7e00481b1157a105c554835d155e3b7c2e68d9f15551e162e485cd155615ec5ed878501c20c54553833715463b4e15c8ed286bb00245578a8515720d744c08ca914ce0ca42ba877c86bb002455c81b1157a105c5548a2913ca26745578a8514ce0ca42ba877d12ba25946548c73121a0d743e08df7074e0e947e385991ee62af43de872308413f1e3e083a5074e1eac3d386151d3a0db42508bac86bb) (ReplayFast.packedGroup 6 0xe941d3836b1b4a38ec3d485990b2a26b451c89f516261b9476288050e3a21643de8985121a2ff477d439f874a0e9c1b582b306463efc1cf897312da222460c8c2917be0b5476587bd037a033c51c89f51626204c38e8f1f1f9d0e7e15983231f7e0e941b58da50f5216642ca89ad147227d458986d90dca3b14412871d10fa1ef44c0897f1112228c0d8cbdf18da2e8a002c1850f46012c00480050fe60e7c2e485cd135628dc57a8af30af6155c53681b1064616442d98da512e622244b88bdf15f206ec5ea439f94da0c8c79e8af506460e7c64a449f8a1a152a1cfca3713560dac159877f073e0b545ef8971018206ec57c85330b662f521cfc885189627c451a89a9074a0e9c4088979103e05063cd8afc800b012c0c2800902820014741857b14e629044fe89b505660c8c7df8fb50746334456340058b9a174c1b582b3093e18243068317000a383c4b9896d1112225460c82d505fa0d6c05780f3073e02ca306cf310b9a229a304c5cd11060e8c798878689a71e6c59144a9805600b416c449f8ba61fa41b582b306463efc269849f000a25cc4b6888918320b545ef8ecb06b60d6406181bd024a214c43d8c290f7e1c7c38a8242893f0c8c1598fbf06d60e8c42d849f1b4a25cc4ba896d111224dc60c8c1305aa2f7c76580c3037a12a42e68ea108f1127e3dd83a305660c8c7df85cd0ba217241b585910b321824306860b175e24bc5cf89e9093e27e25cfcfcf1d8a2e7c14c86e5111625243a9492f945a127c51e485b87460acc1918fbf0b9a17241b5877f066e377c4f489a1145a28bc5628557036216442d785b31b4a01bc4b9897512da0934444893718320b545ef8611818606f423c41b197b635fc05c81b089a70acc1918fbf0b9a28444e48a55164a3ed42bd83a319a22b420b2c0a1013a18620a0c04b00121fa40c28611028226044bf89851112203c63988a3121a29f44ee836b0f521b946d285990b2238ec28982b310b605941ad8f2509a614ca42dc36b0f521b946d285910b3238ec159892f1106216a497c3a507460e9c1b582b3125e216a276c0a109d924be2b08eb9125e26545d5485b8a66030426282d4828327745038f3110b6229a09cc05b0566050409c82d917470d7c0de8242914f220c3c3485b940e3cc43f48a7d0f821ef438e871b10b6203c38883a5074e1e1c2b08a2114f2208c420868908722e8a42dc7bd0e3a1f041d283a706d6242c4b98e3b0f521d3c5fe8eb91f56186a308c04b00121fa40c2836b05660c8c7df8611130225fc4c2888918e6228c4868bdf18260b547658da502ca1ea40de80c1018616442cc83a7074a14cc6bf85611d723ea440e835f10ea193c12188dd0db22844592850d1f5d184602580090fd2061450388a70c2227a46d889f88c23012c0c280090fd2229c3de8711140e39a438d8611158a322c56646118f7a39a438e881306461f04289833717fa18444238889053a216c750cc6f147939a65038ad1164a36c619b8c6e914f1ef450387c10a2615ac10c8ad1134228b44f488130e3a216c444861090b70c8c5ef81bd1d960dac15982d5074a0e9c7df8fcf09da2e7c78f85991dc2229a308c3a5074e0acc1918fbf06d6242c4b98eb91b4a1ea441486110b321b94446881d196a0a720c2c1850f0b1e1454f41858096002442d8e69162e2c0c0c28db115013a4e283854a9b6326044448d5f13a2297450c82b30646033c2b88d3705ae06ec0e18db11dee2d4a0c2ce930b9a2ca43f48b6b030a1efc388871b19162d720c2c5cd16520e8c0c28c509d271fa45b587c1140e1ef41ce8ad5030a1c4438d8b5d14be274c344868b08921134101820512a63c9c07b830c9cd31f7c63ac79115e922762c08b9c90b7216c44e8b38973f0c8c69b8ecb17552276004889d009523ee23a866908e212d426b8504913b1f7c57a485b8096002442d8791113a260444a8b0315020acc191821915aa0bf417d80e101d607a45948c0d16b9227664d8b290f8217243df889d16d61fa4581489d8e363c4a42dc00900960e8c42d8b03030a325242dc7df0fb62bfc2d886a315f21aee2c38fb0893f15ec5ed855701f606c62bd8d7f0a623d3406e840d0b1e01ac3cd84dd091d061619b87df15a9031e37686688097031c54e804b1efe2d1454e836b056606140d88b150b2a36944b68c1918520d6c1ac87bf093e1f020c2cb45153a061459b40c78096031c50089b9148a2a4c1928b2d0d762c2c7c18f8d074e0e947c246bb8a260c945ff83a711f5031e06384eb864a3d5224fc27b1f1d031e025836b0886127c4c0897f111231cc5ef87a90376197c36a80c7151a1b0454a449f8096031c4f08999144a1aec3e08c9f0ba6127c7de8a64893f383c1b5895d18e636943d4859910b5031e0258443018e06c47b444438b2a3cec63a8da4836322747be8442818f012c0c280c71d7e26d45208e92830b144c2218e0f0a26110c275404b8012012c5a38a9303622d12025c49f00962e7c0c28b369b6314a429285931dfd2e7e4c08ca9173e2a7c58b856f1dd52e7e4c08ca90f0a0c94775856f1e09127e0c2849f166d27fe5b1863f16a1065630b861502ce06542778ea0893f0614025898119523ef44c08ca914ca3bac4ed869f1dde29e20c2c04b130232a43c88a9f16de0c9478c404b809606145a38a93168a127c2e48f5d1d06)) (q (ReplayFast.packedGroup 6 0xc5419b8cf714ce2a8c0f182b905fa1a3c075844f155533de18a83371f9533461d18aa3066e2ff664a878718a22aa45338561155616545fe8c6d8f7a26044c28c4b9abe203c4868d5d1f863cb25fec7510e9a18545d1cd870f4d271e44187a304322af455780090fe21fbc5d189c70b9217345558ab9155e2a1434f8bfd15663a1c6458dcf0e222aa43df8c2b1e75271e5d187c1130225fc4c28ca918e6243455c8a29133a2abc542869f1566271c3aa87370e6a3b747e28aa902c616542b78f3b0f561e9c194836d06de3dca4e3ca8515721a7c5598c8b138e24fc3be4ba395722abc1d18aa3174617242e68bfd15552ffe12c87a897fb28ac542869f1566113c67b8d590abe03ec49e4baf874a0e9c4038ec512820db439586df0f512e8e1ce8ab9155e2a145d187110eaa1d743de8edd130225fc4c28aa9195231cc48685950ade3cec3d58617062a0d9470e4ba387462a8c5428ab90d3e2acc3528ab1073a28a44f2899d133e2abc645868b0d12271c1018205089211344be8fc501ee0c3418a877d12ba256c4b28ca918e630a44868df71f8e165455484331dcd220e10c80091576220c3ef8aa6973f17242e68aab0b02155c227892f8d3a2aca078c0f10a9923be0f48e7e9107086455c8009154e2aec54287e30d4e2ada308c6a715090866004800504322a847d08aa10c222dc44418b55131623ba453c79b1675220e550861116e2220c4088979114e3692477cb6d0fd22c12453cb490b2a2c642c886ba91072a841b582b3114e220a467cebb1b49229e5ef81bb1cb918465a483250886233a10cc00500122dcc30882189107183c58c487b8d462d52327c819104118463ef8b048c1f017c541460d85ae14a40dd8f408c1706ec76c46098f222cea2d8c64b0ff908660028b73001208643f18b048a2f10cc23cc5790a6108660028b7100b73b1c550404b8b6214ca002c0090096001402d87e915ed05964bf8c731f65016e00280090096016c5a38a931686059410c84790f7e1c545a0879b165913160b88f9488f32c2c1b58a4513720acc4c0897f111231cc4518da50f520d6c1ac8fd10b3a167c36a86e1100a209459e832b90a621f433581bb05b2032428d812511be01f414cc1af0c9d08667ce851317fd06164bf8c73114636943d48fd106b61b8c09f8f5282cb0024025800500b61fcc5a18b4715260e8c564833702ca2c2c0c28a7506d629144dc8a010566017c40889791b4a1ea42ce859f0dca3b142ea8c5116390616002804b0012016c5a382b306d62a4c5858a01137229140c2805f14e906c6412887d06d60acc0d8418586d622144088c2912f21ef46d287a90e3a16742cf86e51d8905960258009000a016c3f983a304322b2202dc7df15ed00160258009030a0dac002805b151a16546d2897312da25dc6af8889185224340b287bf0532079e0f38a9082cb0acc1d383a3074a2994067857106560b5202dc005030a012c004816500b60a6654d87e91515016e548805b0f7e079e38a8e4280b72a441b5805a82cb0014025800915161fa41d18a87066e061409c85cd18de2a3a09cc36b15362a440f3805b92fe31cc3d486d91c8500160c2836b00960acc004800500b604e43f48165053216546d2896d183230a41ad87c1193e1efc0b884c4853329bc0b2c36b056611e4578413986d604e40b285d30ba20a642ca8da512da30a43df84c593ba2884159896d18320d6413d835b12e62224254808310462e6443e88531f36142c7b08125037a3e4a14cc13914dd05961b582b30f8226044bf8985111231cc451890d0952369471d87a906b63f440b285990b2a1b544108b13106e1b84586866b037623ba09cc36b05660a643e0813908f3165402f835d972a369209cc32302720acc7df89ad13ea3ed214cc32302720acc7df836b130225fc4448c73114612a402f8bdf1d9636943d4835b06b22c4c0de85990db208e64128fa910fa3e8a02dc36b0566016c57885951b4a25cc4448a6d00bf0c8c689405b8fd2016c02f860d14de28844ee8a7d05660dac6d28973111212a44b68c1912ea24dc4a48d5f0f7617441d283a71f9e20b46038609098a0324068812506be0d74372829904721d4c7b087fd0c1e237c201852086bb0acc6d2896d18320dac1d380d10ba23f3c60380c9024a0d7c1d2882310b225cc44484a912ee24344ba893708f20d740d7851711bd1826159836b09522f7c16a8ecb1e4606f4064847880bf0dac15983230272017c4fa8595019e36941cfcb9505a904e651c8595019e15c47d2405f85660c8c7df836b00be36944b9897512da222449b8c1909522f7c16a8ecb0c21017e15983231f7e1eec2e885990b2a182c4d68b9f1625016e1d1839f1e6221ec4ee860912ee24340b2896d18521ef41d283a70272016c02f860d0d52201c7d588db0c321d4427846a98e3a29f2306c59514dd04e63048977121a05944b68c290f7a0acc1b58973111212a460c860d02721aa406884c48d530acc1b5888909520e941d38bfd0d523eac30b41398f7a0acc25483a5074e2c4c409871d1f9e208c43b88591e2204e43a886188c1b166c306487b8c1225dc486816512da30a44b988891d96277443d4165947216540b2487b86d60acc44482d50f7a12a41d283a70f0e15847a1860d1d21216e7e78f1f1e5e1fe2306c5990b2a3b1438e8b128c13) (ReplayFast.packedGroup 6 0x1c121408182ca36942cf8db10f9a1674402890306d601ec159860700be0b5428d851d01023ea470c85d906b6010401e88a5101e153a040c17102ea0d6c452889505fa3e2203dc07f00f602047cc41658f9a3c7c0b247cd85663f6c3e6485b8376368a0b2c36b0566181c0b28fb3042b25cc4b68889112a30646148bdf1d960d641ad8f110f7e06f40b88715048621f4041803d05fa3f620b2c165193d05162c48144835f033c08d4145836223440a281af06460e8c7c441af8f760e941d1836b056626847ec8fd7035e25cc4ba896d1112252460c8c291e462f7c16a8ecb037a032442d8fa30429216e1d283a7048a216a0d7c3a306d61ea436c81af12732bf412ac79b15e906be3f581af182209520a2ccd903620e8c468836b05663ce40a2897311120b540608f5f035f2bd47bf8ac6828b0e8c79c8fd71fb226841d285c906d60acc3038da50f5236c42c886e30db23d4c09b847b0292051409f8885111a306465a835f127217547e78877048606bc45b853d0a8a04647c4ca6d0fd63e2279ccaf11efe2b0a49cc9391afe2f6c60dc0b901b924e62698b1a91a306c450889c914aa234460d858514fa2c4c1918938983729544e48a111f1e3e8449cc36b056624e44b9896d111230646148bdf05aa3b2c1ac835b0f7e327c0de80c902e209ec41680830ffa21f479c493986d60acc6d287a90b3a167c60d8825175624e47e586eb12e2221460c8c2906b20d6c3df8c9f02e209ec5cc4fcb85663e544448f2f05aa03247d74f95914a26047ca4f8f9f1e0c8c53e4f8f96260dac15986071f9625cc4448f8e9f9729544e48fb291a316247e541b18b1206c211cc7eb184106c61b582b31faa06c43e0898112fe222463988a3095236943d48db106b20d6c37186e10db204fc78f8805104a207411c885310fa0c5c7ec8fdf1fc2090c77a807d11be0494006869d11a13f8644481bd035e0b6428d88de9fbf04fc78f8fdd8c0e3d4a78fcc5f146908e644482b306d62f7c0de813f095208e20d8cfd519b20e941d183a706d60acc7ec8fd7036225cc4b68889183230a45ef82d51d961ef440981bd0e3a2e6443b824306be04ec78f4fd7946a3dfc51641b186d61ea436c86e31b4a36c41d189a11fb20e947eb8ec50e3a1ef44c0897f1112228c0d849a193423f6e7bf89a89fb327c47bf89e89faf11ec4428c290e9a1ef27eac36b0566181c50889c914aa3f2c3e0898112fe31cc4518da50f523f441ad8fd51f430c5c7d04fd5827e129c4128939104222241b582b312e22f7c16a86eb037a02bc3fe8f2f1ea53f2e1d18fa195a22bfc7bfc7eb18212e7613382ae8d53086400486a9173a1a9c7d08f7f0d4e3f2c52c8a15139a3f544b684c51f693f563538fcb14b228544e6836b0566181c7d984c5110a3f527e5c36b05663f2c4b988890b063f5a7e5ca59142a27347da8fa50baa3f0e2be8b269f6b160c58a4e1986d60acc7cc8fa91c323c42262c36b05663064614835b1e22327c2624fa19f422e743538f7e9f432e74353836b1f8620444bc8fb4973b0dac159860716d228444e48a55064a1a945ce85611dd6105c4ae895b18e60bdc4518c291b4a1ea423d84a7104a24e43758e691f2b0d6435a87be9cd325746398da506d61ea417b832508f6228c35283a7074a3e140864b9d96d21a945a785c91f2a20444b38eeb0d3e2d647348b9d16493e561b582b31f423e545894fa1864a0acc1b58f8e8d53086400486a90ac23f2c3538fa10b060dac1598fd7962a3f5602f8a7e9f970dac5b48a111392295419286a51dd6105c4ae895b18e60bdc6148da50f521f043de847b094e3b14412872312721baa7c0c3a5074e3e1477546a9843200243548f811f953e8e3718fa29f973e847e1c2b306d60b5406086a714fe033c58a8fbf9ebe2cda7dac7a90db23e72078c507019214740784fa59b4a36c42cf859d1d893e8e36c81b09f43221461488130d4e3e765b18f9b8f362cda790c6a714b12ebe3538b368d532da450889c914aa3c845898f9b110a2044614897912ce1f043de8da51dd6167c2ce869f0ae61aa45d74f9b86d60acc7cac05f14f93c86192836b0d4a2d3c1598f2105aa3e4e06089009e43221461487bd0e221a7c7908b589f1f0b540608f5f16693e362928f83987a23827bec50715193dce7988f6998ea2c0a7aecf5d17313d7e2d385329ebb3dbc45b4f418f222b1a10cc21900123d045818f438b121f743c04f4184323cf60048f318fd63c962c48780843308643c24f198bce178c7934f138d422a52788c3a51e171c7c3df40598e0a0162784c78f0f222cca77dc167032d17be2f78efa9e0b00cc01b89af0b6e14e22f7c0a5015217bc31d4efb814a02a431c4ef78b6e14ca776c041007a153a770c79114813b7632288dc84333afc10c86a719d53b1e03088da9d7f3afc5b54ec383360fd275fc79116693aee1928b009d432bec6e78af29d2316dc7d84e698aca2cd44e38b129c87033c2924b9f8b06271e2d38fb0910715f45ce421996de1a9c5b54009801208644e388830fd22a9a441c9c704322af45578a85156e2e7c4414e1d9b62376440e8e0f8b321b8c3d34dd98b362ff61b787aa9107002444187a30fe6086455b89c7157a2abc5fe8a849b630db46c3c6e50f5133de4078d5f1bb23cb2668c4151bd92ff666887c11302225434e8ab317fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c2b68b0f089e2c1a35bc36b00f6304400445d986560dac03d82b300121adc2ec8cb7064606c402f888d16022d4440887ed0c1725e428187a90daa182a65bca7f0ac20e941d38eeb11772574159836b05ee12a44ee8a211f0922361b582b3064606c4201c0cf00be22144468811187a25e46d287a90b3a1b546148b010fda296450a86510ac2140c2be8b270eca141c3888525116e1ef4201841f0baa22ec7e745d98d6e0cac2ec8e19107b0dac15983230362017c40889791f3639aa2ecc83d14fe29b4192832b073a01ec00489b712e622245ef81bb0fda17bc3358a0b0bb21c2c2d68a72936f002403d87ed0bde0dac6d287a90b221b5402789b6907b1adc195836b00f60acc00483230362017c52d8b011022013c65b46b78656002441e86b71de7160c70f46b78ca215841b583a70c0e3c1435b8a7f1dd626545108ef29e0b19442b0836b074e181c1918583162a28e44d68eeb12ba31cc17b88a31b4a1ea469b810c9d97078c75dc72d0d1520f6195807b001220f475d89ab146e2c0457886a51d962be2779c95d18e60bdc4518da50f5211ec0864ecb88663ec42c885b91b4a1c2c4b98671111206ec5ef483d907a268470cca770d4a29fa4d0c00900f61fb42f7832b009e387c28189a11c3216444b98da49c3f3c3c58a4e1986462224654897116a21df434f856d08e62d2c2278b1e9343140c3f6836b0c6217244d08885102230a44bc87bd0f521c446f1c6d50ec92686191836b0566387a41ec07b001220f44d08a6e9a1f00cc01b853893431fb42f789a0907b002403d87ed0bde013c41e886b135d20f6004807b0fda17bc027832b06d620f44088cb792f230466d287a90b221b544db4a4381823efa4e9c40f0b1d26de3f685ef0a0611cc31d876f0eca19ac271819b05460aa400d81dc907b002403d87ed0bde013c191832b17be06ec3f685ef073a21ac335870b0bb216b4584432b80f600240b282158b122f920b2c07b056600240b2821506ca0cac5b783250b062c5c0d88a8086570cac675460b80be221430585071f85182e45b8d0f0ec916ae21a8668882f16ac52189b686571a9441e8365064a0acc2b08eeb12ba0bdc30582d2842b15841d183a70566181c1958a1914ba27445b78a81064a3bac20b895d12b6259461a82f7105630a465a8d370b062c5c06781b10d4a0b5c1a78b53037a08546088ee90daa1bb44e98b6486570cac67549d38e461ef426486c686570e74195862b0b562bd42d58a430fc20fd415489b7936e37c2195c6a5065518361548df082cb01ec00481650c1a3c523e6c5ab166d183615983250c1a0d940d88a8105660c941b281b10d4a1f3453b49c78a0218ea3e6c7e10bde0acc192836503621f342dd85ab15ea265c62047cd8f222bd43f085ef1416271c620460d864a0acc30686a503622a0453b87e105660c940d886fb0f9a1eda306c32507460e9c159860706d21a943068a1913a22d4c5408573019e3bac4ae8965186a0bdc65a82d7037a08542c889d298233b147e784a31ec2149210ac0cf0ae63d146978d191ec208524e9c39d1502033c15982d703762c0c52f89d30cd617663f685d90e151836352860c8bb306742ec460d8fc217bc306883d8f222cba306c325073a18344ae8eeb0ae620f4536460d8fc21bec3db8591056618343e6483d8fc21bec3db8a0b10791f362d58a728c1b0bdc61a85730433033c306416587460e7403d800902ca273c52d8b6f162a2b4c58087e10b6e14cc10c8c41071e140431d83e518360c3210cc7e10f6e1f34658416580f600240b281e70b921a9410c88d18fc216dc2818630898b3b8452e4165873a01ec00484c50d4a059458b8a3b135e2bc458687e10df623441c68c411be2271e280863b07ce3322468c7e10f6e20f66f882a907ea18bc3b74165864a01ec159800902ca1ecc35289c68f671f842db8f050bde1ecc78685331302056c3de87110ece1d94133850100dd05963528165150216dc4684165864a1a9415981651dd615b434f883d0e221ef44c0888905aa030477b89c794be2d4c4d0c04f10d5059619282b312ba0bdc0b282d492070aa43b548d18fc21edc37d8a76907b20f45ae8c8b165120f63f085b70f6e1bec5a58c8b163d1f360aa85d987ea1d8c31d44c586ca1a940f3813904320cae3f087b70f22378a10ccb39138e2d4a10ac83d10ae03d40cb811883cf2c5c3c88b0882cb030429981398b6e169c59c407b801208640038a9b00f604e40b28999144a0dac159898112fe222463988a31b4a1ea46d8835906b616742cf86d50dc22014412832b152906c62b980cf1a562f1416a41858aca3cb20b8c1a7049e090a09cc999144a181c09c816583ce1efa09cc36b0566061203dc3a3150e2a2c11c8a9d027201ec7aa8583151a15841b582b30efa257417b8ef280f72a6c7aa836b0566181c03d816512e6222477941658b920e9c4f08999144a36946d88fa50b3a167c2ea8bab151e215c2ac819714ca03842b980cf1a5632dc08c407b86d60acc546807b151a0dac3d486e1152a271c548414583520722040c5650a0e15346b1877c80f725cc44482d30d4206ec72e8a94800f086400486a9036223440a2858919b23c7c0b287cd06d60acc03d821502ca1f3400388850101001e6d2859f1b621674412887d06d61ea436c82b3183230a426283591e22) (q (ReplayFast.packedGroup 6 0x201447e85a29a1f3e943e04027804e26aa4d1c69b004923ae067856711d634ba4cfc7e90f15264e1cf87a8931b1c545e849798e4620a20f2c6a503c905d61d582fd02ea1f02013c027002e0054009879f1209247e1b88d8681cf0eac07382fc8a831df46b1854e83cb282c4df41c191c21ddc61e88110a4a198416b413b8aca1df2019c5611bbd009e00a8013002e009c7798952804f269c7e589a30276009c4cf80331fae273a019c9a31f96009c4cf89d71fb60e8c15c8993131a02b43be895d12b632a463988a318522e943df8a07193e0bf417d8e3702ea020c43e803282db16743d3403385720e8c7e88033002e0054009803505d20bac19d836512221ea41ac81e51f2a090a056c561002e00540098ddf1fc626ba013c60713ae0e8c15c8993131a005c00a802700260dac7f7891f129e070405682d5110a22246148ba5183225cc3df8a07193e0bf471b835b1fa236943d481751052129c09f881c815b0dac1d182b9132626344bc8da51a1a25cc4b688951852306417e8a07193e0d6c056810b02da150475449798ac2005c00a80130b221474687895883830dac1d182b913262634013896f0efa25744ad8c7305ee228c6148da51fa21efc5038c9f08f6129c0e08f52923f3fbc1b589d707460ae400b80150026317c2bf8585136626bc48b80eb019e25e209dcfcb13ae269c4d183a30572264c4c68017002a004c4dd8fed127a0dac48f8da51a1a25cc4b68889112a30a460c8e35193e0d6c1ac827b1732301c09d8fef8632265a09dc2d505fa04ec0594fed9f96275c4d389a307460ae44c9898d0066005c00a8027002600d47eb82e905d6253c18a8365122e15d43be895d12b631cc4518c29174a1eac6ec8fd106b238d464f82fb0b32207413b88289fd70ffc23e4f978b9e3e5a7f4c0ef0a993f9e40288ad06e93f5e01980351fad3f9645b895a9fc715cc48b4fe1806600d47efc38b05d53f6e18a831b1fb317fc4cf4fd7867a0ba27eac695137d3f2e00b801500261e5c4824e33874e38ca0d8c32703613f0e0a581471ab93efe38e85d10f793bee08d8efb023d3ed61b5896e9f6707e41dc83109f530ea471b87be923f005c00a80130b22165448f89589f4b327c4504fa38d4a253a32bcc730cae1e9a28fc51f05ad3e8635289109f331cb46454657986a237432b85209f1f0b5c33185289f1313c40c9861c9f0300c401a8f809f0b140c23a4f81855608da79cc6890d1e1cdc1034f1f8d46009278dc6410c861fd278ac0251e1f1a5448a480d8a0e159c067880d1a353c3634a80249753106c20c8ba89e0b22dc4b64ef78ac6141c68d8bb31a593bce00b8015002639ae3c889049cd309b41724e4386521df237cc6f90dee01ba387c06b00d21c3a70fc89b0eed386628385671c85331e2838567019e23ac2924cb78a0611ca5d8c40d08ad172e2b585cb1ced290e5af8699154126de34a8b6c9343159c697497985fa240e5d8889291a309dc0d5824091771dcc169488d892e1072435c1d90df21bdc17282e902b601ba41eca47003600644a847fb86e21ba43d447cd8c860ad446e47b386660c2a306c0411756183235bcba5116e0bf417d864701c6039c5df460d899a05dc5cc460b85fa09f417f45d983fa0ce4119453981860adc16a432b8fd2308209cc7ed0bde0c8c1598503065604e406785d903860b5c44288111852259c3e087bf0b921c443188639033a182c2b989cf0a722dba305ceeb0f9a2dba2ecc7ed0bde2d445a989bf0ae63bac4ad8c290f821efc2e487110c6233f429ccdf11962240a09cce1f0a061fb409c85390bb2221461487c10b9218c42db8f1a8bb3070c19182b305ae030477b8f1a8a73140c3f685ef16a22d4c4df85d90ada31042db8b1f080710bc23c41398a061fb419182b3080614e409c85d98fda17bc5a989bf0b6e1edc663863a8a730acc1b28ddb03862d445a987b30b922342201c885102230a44b387c11dd617245b785b70c6104e60e1850305ae030477b8b6f1dd6256c61487c10b9204e4318432b8a061fb42f7886b08ea105401b843106562dbc58b80cf0ae63bac4ae895b186a30a429487c1072b16442e4863086571fb437d8c410f6e18343b7410d86561e8c03d8009069617641ca87ed0a72043470c840316a20dac15983231de625c4408860a8807158435289bd140a29247c08ef2821b04342018a7e8953006c00e804488070dac15984031f6904363288561074a0e9c77586b711761584775895d18e636941b587a905ee0c9423d82b30952228c1d386071442043235bc36b0ac23bac4ae82b305ee12a419286070362160c51c89f51cd114e629c8e190a720d2c19587a30bb20e5441e89a08a731adc53f86b70656176429c832500f600241a587a3072a1fb42f78503136e25cc654877d0d3e15940278a790ff629c229cc3250d6e0cac2ec807b00120d2c3d183950fda17bc1b582b3136e25cc4448bdf05aa06ec0608a6f10d610cc01885390ce216e438546b780f600241a5832b0f4617641ca87ed0bde0dac159804f111a017c40889790d6d2236004832b0bb20c8c1b582b3111a2c5465b89731112290c16a4cb7996e2c52446c34b06561e8c2ec888d072932de1b587a3069636943d485910daa14cc0ad839b182309ac335488d80f600243f685ef009e0c8c281886b08e61adc4b98ca90efa) (ReplayFast.packedGroup 6 0x40bc52d902712b6015c8168c93185225746398c3510b2276405480a501322644697891f0b22167c2ce8bab0c6e2e642e4871f0f79239e51190130ace141c6a38a5f205e296c813895b12ba31cc61a88590152029481185c90c6e239c6bb502380ae30a405380a50f82346c1ce8a2f065e0fda473c6730b22408c473502f90b216242f74dd181c221c242cc8591a53374452d4859944621641908a37205e28ba42ccd4714be34a42cf90130a0e288c2b3877d12b625946148057196a40c451780eb02d6181c4ec8099146e1fb43ec8a5714c640b4819882d1046206442c8197023a1a9c02650338e3e3922818ca37205f1fb48148a56a05b03a42eb854ca0570cd46ff5029814e028c34d86a70c3d324e02b8c291925400e3cb8d9a9b8f074c1754d299a52371a6b5c7290f7d34a66948a630fb228da694cd292026141c51185670152028c8138a5b00c61624801847508e6105421c8d6aa04f1df46d78d769a53404c2838a230ace351c52f895d186a31cc29087a7082a1b543708d28a04b26044bf8d5f18e6408e6128520a043105465e501399de28fc05480a5010e02140449012a03f28cc80ec79f1b35404e2be9012a037288c18a8327065228ac60f8a2692f730a44bd50198152029431985db11ee28fa809d0130c65405e17480b9135d405605480a3086611ba71fc2f718e60dcc71f82daa027176c6cd4ec79d8e13c2808c8d709e1403e36c8d64a01b16546d6500b91ba224c5db500991e2346a803c6a714ad401621c8f0091ef23dc2b68a229ee30ad47b84c25882a32f43d348f7984a23dc47390031496293c05480a308e610e4800877d12b630a402b855101c21f041ce8a231cee28bc18981fd0d4a289a801c0a9014a17242e68633148d23de6128a4f0152028c605847308ea28ec21c8415200a23dc4b29002a00b141c6128a4f015202942a585c90b9a291c31985910a4230d44ae90038efa40066d78a22984b14ec33980a9014602245d8c473176211d2141c3b1065e01a47ff814f02aa0d8c1f7879d050630941724fff865e0b9a7fec2ab0ecd3fc619c87829fc31b5c36145478eea151a7ecc30f1fe20c327eac02101bd3e8617482e502b63e821c0c381070601ba7d1c2e905ca19ac336815b09723e86137806e9f0317343de854b099e1102785c2731e153cfe3d387ab0dc60dbc40e4f27867e013a78fc04f08dd3c662bd85309e1f12ec0af806e9de7140c2c186309d1707ec34543ad86d60dc41d688af1039399e3e98c809c8328bc00d8019003a25526f8cdcf181a062407f4deb8fc633ee155876e9963140c3f6863a98831a2c3448449040601225eac06112761baa48bca230036007400c891689df13bc2c985fe941723bc17d82fd03d203ac53c48ef964223bc56e449f87fa127a009c0131e3112a600984a880b3004c02c46f980261be2435c01310d5275e0098e8a939f004c79349c380263cfa046c0130119022e009808a808b004c022408f8026023a023c013008d26fe0098e668093004c024497d802625f22dfc0130b7d1c2e009870a9377004c6f849b3802639024d7c0131bd526ae0098cfa934f004c658499b802631024cbc01317a901be009806e929f0544099493d8d4e1a8448881d91225091e130824691fb05541fa46a982b20682346c2e705d60cfc0ef41ab835607c22ffc5cd0c291766009804700921a5c48a872d0d190d76281846e82d7153c266854c815b03a42a6816b023100ce19a83b11bfd00c60df82b505ad009e19a8310802f16244cf401581fa0c32009c017002a004c018894f015a009a018c033004e158400b801500260d744dd80311336176448a88fd1fa90d762b889968063282c4df8033004e005c00a8013122e159c4b080311de500ce0138017002a004c019895883cb0d745ef40378302040201ac7570c6d009e50589bf006a009c00b80150026255c19b83351f4100c601b8031089e1604238416581fa0c4a09cc5d50e4d00d64d58027002e0054009803513ae0ef463489c2806b26ac01a8017002a004c4888a0b137e3c7c00b80150026244409c89ab141626fc0138017002a004c48b8165121e329c0708fa3002e005400985ff133e24f42c385890b0226bc4dd89b30b2a3db45d98d2e82cb04e44d581e5002e00540098165139e17fc4cf893d0b0e16242c082b306d626bc4dd89b30b2a23aa0b2c139141626fc0f2877d12ba0bdc4b88fd8827326ac0f28a0b137e00c400b80150026254c7f0893d0f1a275c62a894f0efa257417b89170f26269c159803512221aa400481c302ca04e416b8583019e26ba01aca0b137e009c0188017002a004c01a82331f0200940fe8f0e9ff71c843df49c39386253a7fcc4fb0ec93c562c4878a99bb038466e49c3941626fc01386970d4a270c6ff899a83cb00540098017062a07944e785ff127a282c4df89170646266c4ab85d91f023c527fbc5951a0d17660138031006a17620f2c315141626fc0138031006a1a5c4e181e51fed3f560128a0b1fa93fde4cd81fd04653fd6283854e9fe7191c32487fc82d305a40b587c09fe30a3c1044fa19f42253a7f7c2bd0a1623727f6c61d098613c27f1c6d512dd3f6e2c886309faf159c68d4fcb8fb61e027d2c1fb0d213e162ca8da49de71a6448a4ddf90ca07226c3c86d03e1358e38a87be91fb00dc0188f848b47))) (q (q (ReplayFast.packedGroup 6 0x26452580630c3e28fc4748a6311ee3644219858a91d3296c04c8a4b00ca019c474866919a226443c6870c91d3187c51f8099149610cc51d878d14be2eec60788e8901714ec67780990a2e292a30fca370132292c40586690c3e393a7cbc3a31cfd187e51b880b1f2e187c4ae88e8901701940338cd113221c343c6880a9f2f02645258087190619ac51381d30d3e081c5f18a4e8c3f31cc61a8d91082a20c40318a470152029c814832f14ae33443b787e314be16543d5861f0a513db62ca8dec9b23026452586690cda33440ec8d9114ad2eee05286d50132292c3348bbb1c9f10cc51d48318132292c0318a471062296c6c78a3b0ae2288a6aacd4f1aa92eee04c8a4b00c6291c05285950daa2eec6f64dcb803e074c4d748f380c6291c2e688f29b931b640524dc59bb23b126dac7e30edd264604c8a4b0daa1bd44c84d1f803e0372668c09914961b5437d899098cf26bc80b801f1fb1264652f80a5932228ec0318a470b2a02946338a3f1b6a296c6688a571a3e370e4b987a69a3f018c52380991496357c6f684150d4e2e145134cd19b6a296c0318a47132228ec51b859519a2298c3eb87a712e632a44748d1f144533460318a47132228ec6338a3f0ac6165405480a30f4e239c4b984391abe33442374db9a04a352a6dacc67147e28dc052833d132228ec0318a470ac6165451187830fa6298c3d385cd189725cc625897698cf28dc0528db518ce296a6dac0a5132228ec0318a470b2a0264525856f1b6a25cc6af8ca911d236e40608529082a19b4171901a9b730c5404c8a4b05d207646a3ca270652288a474c0631e76291a052cd47146e264451d8063148e16543d38db90112021c0428fc5132228ec0528a2f0632288a052c3150112021c0428fc5014a289c1918a228f97329c0708d24814b3484531832b14ae25b461489731112357c0318a470b2a029c05288e90f96293c0dd871b0f7e0e7451183ef019e34b41b2877505b136e60448087010a3f1452d8db7864e288a684c0a7014634226dac9911476018c6bc8a469a8f351c0448087010a3f144c88a3b00c6291c2ca836b05661ebc4b9888905aa033c5114daf8ade16545cb877c9b1b0dac4c94d7b819e0c6416a49918132292c4c88d7a9a73026452580a7014634e24c8c063148e021c042808913223f1451185751a5625746398d9b1afa370a5bac5d10e4d264604c8a4b1816018c5238a230aea02645258b7503b2363429682e913220baa6cec36512dd363604c8a4b170a2dd269cc1d91a7135f61b587a899a7076419d82e496eb02645258087010a02240338a271afa293c6c68a5b0d4e295c6ce8433202a113c66985610892288c2478e4312ba31cc3d385910a6e366c031808500ca022403387970f3e180c5ba858e9b1b02646c78a4a9afb0264525869f1af7363c52d4d7783ea0c2a6bac43d0b9535563c68a6297e7007c0d989ae97df0ac417f4099813223ca4ecc885174a39fa30fc0c1070b0d941734099810e0214044809914b627647e28bf312ba256c17b8ba50d2e187c5278a2f144636bc15883851ad228ec5f782fd0746351e6e58a3297df03840758c0d147d0e16511861f145e026452d86a114ae1a5c52786a5144e2fcc4ad8ba50152029c05181bb1aaa08c40f18bef01d628fc645844f0e5a0e142394d29814e029419a83b107dd2fce0448087010a27647e2809914b6018c5238fbd1445276604c8a5b106227644ae877d0d2e400452749d993b228bc30fc09914b628dc05380a30d4a1a5c30f49d9810a021c0448d4714be366c639809914b628dc3dc80a505de1e7c3cd83d514a6351435286a106ca289c6628a569063018c6c6480b8f261ec45f947f78562393a04cc0991476161c51b8c950f020d043f48d768133018c52389d9013235ec52787f714be34a42ca87a712e625b44bb8d5f185224346ba8a3f0b9a158c64d8d4b1aba185c74e8f97050233dc41847f79af6293c51b8087010a02245f58fc51b6a35f47e5872d1446033c40587f69b6b28dc3ef8c811aed35ee51b8d7b14be1f7c6db87829af735ec51b8063148e1a542ca8a570fd236d46dbc3410d32289a6dac0a7014a0fdc1fc839d06ca360e6cc87be9af728dc05480a70e221c6c52b87e90ed935e62ca87a69aef35e452b48e78b9a141c2ca88e70a9534be25384a10c3934a63708db914ad34962b18f6c986306cc0ef489980c600223fbcd75147d18160dd8d69144517be2e6856b176e226473b40638bde34a40318a3b0b0630c405280a90c661fdc044808514c640643028d25089e3712692c0631476160c6bd47f7814a30c405480631476160c3fb86329a3b074c33545ef80c628ec2c185ee9863018c6c18a3a94571f040b9c1730a9926461b2831512dd239e6da88f090b3167c3d5406391e6216405480a7014a239c52b80630c6e172461890130152029442c80630c6e17244738a570a0e288c2b389811abe203c6548d1b0a9a152c517843913220cac51b49918a0e288c2b380a90146296c3be81091a4a1492031cd4714be404c42c8a230ace029c052859100c6296c4c8898112fe32a4639877d1a3a1eaa4c8c85900c6239c52b8d4714be264442c901314b6239c52b8a230ace029c052877d146e0c541fb8e05073a36da4c8c5911b91239e4c88a2b11ce28da4c8ca232026159c2838d4714be) (ReplayFast.packedGroup 6 0x19b2813c1cd05c90d4e4c0897f1056237c1a986c486f70df41bd806ea0470d1c1724d118f7e327c688501fa03e2a5434f8b4aa03f1a5c3528a969e1f2d4c3528a9e80c7018c7874f2780c63c9a7d0c0631f413e8e0318fa28027018c009405980c6016237cc0630df121ae031886a93af018c4eb49c380c6270a00dc063003500660318018803b018c00e45bf80c616fa385c0630e1537ce0318df29367018c4d949ab80c626aa4d3c063134d266e031899a97a7018c5e9499780c6265a027c063009d2f2e0318bca80df018c037501b84b63f9a7f2c5071fca04ea80cc5090a162efa80ac73520271134348500780c616cc2d7806ea0031e343044fe184d60782447c063003a223a7e0c0630b7e1c327d9c06303b2320c33684b91f413eae56481e9167d0e0603183809ec716546de4f1f80c63c7a01ac75500693bfe031801d1f8125f6031830f0d1e25f43454efd8d362b42763c291040d3a7e2c185329d1f018c2da85b900dd39b65978b371ccf1a8459a4e4f8d2a2b8a6e4c69f151136de031801b003200744874db58d362cc26d9c69b166936463518a909b1f018c2198fb10cd219b44f384bb04da01ba6c5c341133d360626e84110919355607d83129aa7073c7364d5180420402519c1811465353634b8ab29a8f112c2ab4d398e422ad2699c321154534a63f68ffc90c321a44304d2185520fe24ddc0630ece1d9415485011376266c3db4d0981f2022a0a3c5950b9a158c283898112fe26146af880f18e624346838d5d0a961e9c3d585ff0836051c21e86e91d8d08b65d88063045a013a67bc97f174133be1d182b91b6533461d182b9060532963518a84981f00245524c0b84be0ab25f5c1f91a012f0e47b8616977707dc1194a638afe155a52fc8dd12fe1f0a52dcd931b79295e2b188e6881b018c2818589133e18c41a0804f08ea11cc2068cf294a72a9415c8aa2949f141c525cf050f4d291e5748ae30d2a2b9251fcae303862a222e3c0690b8d28ee57486e115c528de0678d8c946702f409944a980c600642544a2f994a2cb2513c4d509561412511c1f90615273e283856312be1ddc21e843b11362f0a481c903176d254e031801b003a00644a9499188e211cc258843692fb061c5e549578522021248ac0fd0ab102160318084821b0b0c08640078416001a03dc7b900f500161618004901b0ac440641959d7206521d6c373075903c606780f0821b082c08640078f72001a47bc56719ed01ee161807a91e700b477f40058f720012406c3191019226604e8faa911b2704747484f8c7e3f822d5c6fd0b5520c62b68e429017101474f47cb8e6e3a2a30fc3351f6518161ff888c8533094c14c424785163d8a10cc1b5048d02a623884d708e90296031801b0032007448a40a380c6006c00c801d12ad02666728088806f02f401b408980c6006400e801b12f9021e031884e810b006c4e74067962e2dcc6928b2880cb212c47640638112021c042861f1f8a28dc0328a5b00ce288c18c8a2f1842018c3ef8a5e80c728dc0328a5b0112021c042861f1f8a019c5118319145e3484531809914960c546288a3f1b1e28ec0318a470b2a2eec4718d5f00ae25cc6d287cb1465019e0448087010a187c7e280991496019452d8d8f147628dc0318a4701460cdc5178a23056215c4067806714be02942ca86d50cd619a40dd84151dfa35a2033c0670f2628cc3c6861f1131028e033806514b628dc05180a918aa297a054c089010e021430f8fc5145e0ac404c8a4b18a228fc6c78a3b014a2eec36a88ed0cd6204430240a3946e019452d8a270112021c042861f1f8a0cac6108d2114ae1f7c531800714be28cc6e48d8a80cf0264525806514b6363c51d8a3700c6291c1a08c51147e158c283806714c6028c1958c211a12295c3ef8a4f14be1c6c053c5951b71028e04c8a4b00ca296c6c78a3b146e0d046288a3f0a0e029c05182370376022404380850c3e3f140318a47145e0ac464087df14be288c2ca8c3a80cf019452d8e67146d019604c8a4b00c6291c0328067015228ec605880b1062158451f8a2319a2264452b8a530e1a409c4ad8c291aa902a651b80a9144e354c0318a470ade022404380850c3e3f1405285950daa23cc4ae8c3518e60bdc47b8beb145e0ac45118089010e021430f8fc5013208645254beb8112021c042861f1f8a36945198d671a5123de0318a470b2a022404380850c3e3f14479895d18e636945198d671a6523ce0318a470ade022404380850c3e3f146db877c815302a452f8063148e029436a8831147616540448087010a187c7e283250132292c33581bb03ca407a418c0991976292a054ca37200e02a40538cd11b69187e4188a5b0c3e351c30f83150132292c05380a31b0120c630f831518a228fc51b8beb14be2eec471805711e602645258d8f1476187c18a8c51147e141c4188063148e1e0c5118d1b146e28bc5f587d314be3cb4531859501c240943e0839d189d187e41880991496018c5238a370c3e363c5f5833d1476297c6288a3f1776141c4718c2900ae23dc2a58c0f08721a243c187110fa63532607c0991496187c51b833d18a228fc5f58a5f1776238c02b8d8f147620c447b8f2d01c2029436a866b03a6141c69c80870412288c68d8d5091ef187c51b833d18a223cc51f48e9865e0ef4185461f94b6)) (q (ReplayFast.packedGroup 6 0x7e414a51ad89b213943b551ab956e2d0c5928b1323122b4477b8a7ca3532b3c591880d14f5469e54b87211531469688c87bca23b1cec3eb911ca34744646c94bcd8db22f34716511fa23e2a7a8d0c5b1105946268c48b12a33f2be436d8afca33b1654588519b8d4a2a628cccae30d462a22501c095140517be15c85ee9e1b0234047808b1e19465e03d8ab0a32b294c8c78a46a32726046f251919862431c172518f80f62adc5598a8514ce2a8c0f4871b063a35c61d18d71174117be18e85eea31b4544587518ba2b22ca28c4cb6b0b2a2d0a8a8d15116b9461e3d59185a1fe2b628c1c7a715fa1b6457f51819e6e1ef28bfc0eb1da53fde5b28b2316823fdc588516f95fa1c8457d4a13942645bc573517d8b9236ea8bdcae900f62ada8bccae700f62ad205ec0bd008945de8519146a2eb2bb4570859515b545ce0c49172a137426c5b851738302163a7adcf5b163145c68a487bca2df204c574516d808a011c013516b95c2173456e4f379e6e2bfa8b4c33105c9459e1ac916582de04928b1cb211a3629e28b0cb231a3629ea8afd101164e2c542b38a7ea2034404583856d14dd090e1af835b04f2090a8aecadd22b23692609cc131339455e8ab8ada91fb056c47e515b9d7229128accb1d0b2a2c1a8abc36b1551455615c8ad2a2a702e402251518b2a2cfa8a7c33b05d1453618d832714d1452e5718ba1159545268a3871b15a2281c574514795ca281c5664f0d8032029400d8f0ca28b2ca458b8abb17262a028a1c1cb037145065748da5156d44fe3708d7ca27b1a5c5ae513b83aa0b9289ccacb0d2a2b4289bc69515fd44d66be8aaea267137c2075131833632c2897c36b06bd44b6582912b95e6352c57b5129a1720baa529cd9714a507fe186830b008a07fc254512787462b0a892c737054642fa891cb4514fe15c458a512195da0e8c56a511f83862aea88ec2a30ed5446e57c8dbd15f9446688c871b0e2a2d5a88ccb590e422d8288bc33d05cd4456565831b1561444e5948abb15aa1fdc5405111801236da887caeb1b4a2ae2307caa10c1e2af2886c5ad00dd442e58b8507165144266d28ab71b5a2ad2883c15d02be0baa1eac09307a9441656e80eb14d5421681d9084a2072b6c58c807b155144062b9856514e143fe1b58aa6a1fb40ec17343d5812a0f52865c2a9219543ee15c8fe487030e0417550f995960c8453b50c595d62d8c5b78b69218a2ae287bc7ab0b2a2c447168b12a1eb2db455090f38d3a2d7a497c92f00f643c65728a890d3a2ba2497cab7125e2a12877caef16e62af48718d7c9eeb3dd455e50ed95d643ae5b8807b157123be56288ef151d43a681d82eaa1cf2bb45b9807b1575439606a80be853b0a744ca50e396ce1b645b650e18c8a3a947fd50df80122bba60acc151349437657e8ffb15f5436e39087c2947f28fc5524d399a722aca86ccad706362af286bc32f12d543565748d8d156d434e5b2872116b943465718aeb219f1a8457450cd803200925bfcb7f1601432e3f1876aa17302ec85c509196ee2c545b78b270a0e4242864c9f30f51431e035806d0731290e5218b54a18b1b646be50c393e62d4c5b286d716d543063e087bf21421c6c85150bf8fda1daa85ec009148d42ee85780db03a201ba85cc14f026542de0048aeca16b1a845b54c038566300a859cb130a0e2c92858cb110c8a2c3a7d5cfab152542be81d90ad865e0b92855cadd0a0e2b6a84ad0951619184e3098b62a1532d343908b4aa14f0cfc17250a596e62ca42e68b46a12f425c58f50a3967e173459050a196da2c942e68b429a87350c5a686451695427e5a48b190ac62caa84ed09d165542468488b68a13b2d247b68b18a1232d8c58a90911689426e59385cd1689426654d8b4f0d4a2da27dbcb491f6e2dc2845cb6b21162dba84bc5cd167942562ca8b3ca127424c84a8a6f0ad62c2a84ac5630ace29d2849cb1d160e15c453850918b2a403a847c7a715e242362ca8af6a1171a845a94f07956e1a8455846b78d6e22dc1d48f06a1131b9c12d8bac9e1b3c34489508780d601b41cd508583b20cec176494d803625324e3c7ed138d420e25884b70c7542061dc83f6988f14dc29880c10ac2311c16a507f884611bc2558412977707345dd507d8b06363a83dc2c1116d41e607c855ea0ef07541765075889e1a42839c28f040d1a4e1cb846e8403081418986930aaa0802838c5791a8d037629a89e701b9404e3a19012a087114c0244693a0e20c4c6aa90430d260112838c3cb02c941be07e83bb0625418622a83bb07724182836c6e10f4d1a4e2298692a0d70cd4635506983fa419e19a897d2055419623b8412929b006400e894ca0c70eec043832f077212a418750618036415a82fc76d0eca09a4156505d90ca208282dc7330fae1f1a82cc3311bfd415e22984550032012282ac157033d258600e801900362582829c20513ae157a828c73912ad413e3538a96a09b2054026504b82ba037a824c331144526be4d780df00d2077a823c68b040a0262822c265055d410e3a18745095141065508abd170a2d52430c73105421da213bc1a504ee093c430461998f2186281fc285055d25e63928978a07b15cc695503b87120e1c037486183e221840e450398fd2318281bc587190d40d65368321158140c62c38dd6a05f08141855029839e) (ReplayFast.packedGroup 6 0x67c2bf8b5316ba2f94703419f93162d744e7819f0fd62d4c2068e06833f262c5ae8b53139e37f470387e70b12067c3c54dfd939e1f463e88f249317273c4c58c711bf9262e91289cf1bfa262c5a58ae3169e1fac2c487970f162d5419e834124b1262e9128a471316273c9128f6b1bf9331e15c836b0632331a7b5c7eb0b121e5c3c58b5f066e0cf41a091949317273c6fe87eb184218f44e78dfd0fd648942c4878b062a0cf41a08a530f2e3dac92e8777131620444b88a9a9bfb44dc57c41ed912a0ae46fe88df06b202cc14c81ed19a144de89b8afaa4db1e6c88c5137a44a44da930c5890f0d08b621c84e908d5067e3f385030c7218c40ac910d033e024c048822d24ab1dbc3b686f30e91489610a89cea2ef0c645364f6b8d2a42ca4e7c797139d2f8615c8ac0939f273c5f08f6b15f63dac85ecaff0d2a2be25f0c9cf17c22f1e59e8bc7167d3dae19e834121792f865f089cf16ba2c3c5a5918d16b248944b98d5f101e25b46148977121a45dc5598ae505660dac4448b5f149a28244e08e331e2229e42b880cf1d3a0b645cc81c5037e3daa8bbcc5116be49848bb48bf96e62ca485288be97c3273c6288be116a6381e34a8b6a97c3273c4db89d921262f842ca9255163e29dc84b8c6c97c3480c34a85cd139229540a3879b234927667038b0c939f273c57d8af7139e2c0c4ec89cf24da2bc42ca8be0a4db0cfc57c8699151527664ec926d0a7633d43c3526d93b22d245a38b3f139e1e6c9228873242948be757897e93b3273c57d8c5113b1431e05d82e705d2431c917526b84d601ba4ecc9cf1606273c4ec8fab8b2a2bc24ecc9cf0f36446c4b68c29248a2c124e7c7e917ee2fd418a8341066e49a44e78b47167a2b845a48aaf15262b247d58971074627624e7cc6124d649b42ca926e829f0c644e740bb8176053c06f52718d322be2907caa11da62a1a5dec775177a0b9a5f0cad915e20c54004833915f218f45f050ffa30e25cc46f850715e5306634c8a8897c32c145818a1f14a6461c87f897312da222446f8c291832142c7fd8e330f7e0d641ad8aa7241e1ca40b88f2317c149be529926b001242ac5528a3f187629aa936cb731652448452989d1143229745a98ad5153e429455d863d062e273a935c00915b549a60048ae4a4cf1a8c55052659f061482931cb5d161e48944b9896d101e30a4930cb3f16be2c848608d251ba30e746e8525f862e0c8c534525d94a62a948c78abc9317393c8ca8b5515422b5c55e83171315496e8bd8b6ca4b31a548cb525796d61c6c5b95255969e1c6c5aa5221a4422a028a5d14b16a9494e88c871316cd49462d385850a61433600d90cca49f21cc6bc524da2a625aa925cb25162620245a15219803248624dbc9b716a9393e7278ae89c4b2d3c5a68b3d212a2c7c7128d4ea48f1ee49018e070d2a272452a8b432142491c56852498366011a923c147140d3df67be8a8e83ff418c0ff524595fa1c848965127a24e2b6a921cb2b0e422c8a920cd39157948fe8548b54a47b2c443908b18a477099413583f4a47315945895237862e2ae291ac0eb063a0bfa919c895176d293e2ca8a4e9e573cac593523189be123a867d0cf15c548be135815100dd2f865f08124a45b2b245618aa31a5a29a2915c4e309be104c047522995ca2ba457386d9141d489e8ae8aaa90d70cec4354a0f8c8a283a87ec33b21f948965ac8b4b231a41b2911c2a507dd488658b8b2913422aea90fc73b077e1f1a8ddcadb237639fc5614db79f8a0dac6db521d864a25c290dcb170aca2ca290cc01b003a244a90bd19d16c9485688d9095233a2bc47b18af6a427067431b5211a1fe1ea2907cbdf154d471e03491c6832b065479648bf8a0e3b3a40dc81b117d48362ba85731615482e557857514cd4826552832714d53b3e7578ecea40f1dd42914f179e2e2d1a69ec31b1a7948160aa815705cd480e34a8b24a40301bc0ea90aea0f7207477a907b0fe93ca60c58f28a3ff0acc45b51fd8a0e2b0a8fdc703071a1eda41ec01d107947e600f80dea3ef0cd46bb89e322d947d6050809d0c390b3616685249b8b47b46e251f385560cec3f6903b07e147c62cc86e70f4d2396294852101a223928f7cab506d62b9a8f6c6e906da1ea28f5c7a71afa45d28f4c7fb1039479e3f681f2a3cb2b846d28aae92a325642ca89509ab701845d588db173213c46ad4eff80323bfa8f1c4ff0979478633e854aa3bf235427851dda2b628e42b78a449f1323547c451c3865e112c223906313c607fa42cc37310b13f0e2c191c29187167c7e187aa8a87126c202843f08fa232c4614179899a150c203843e829b05e40a6819ea3b7140c2be8630a38b169c779435392fe0d4c8e251d9a0c60c328ebcae50e422b9a8eac0d90a6d260e49b8982a3a7167c2ce881c90d70764435866e9b93372457251c781b6471a8e8c36b05660d6249fc325127d473e2eb87c2a39b0dac68651cba2321efa8e4c7390f8d221e44387bea38f401c29b51c598e638b2447c019111d44362d4910ca387169c29845c780da171a8e0c33d12d546fe50f8b04a37b1a7454951bb951a07a4561494f809201142ae4133826642e44a780690d1946e63518a9ea36f13943a351b595921654561519da33a2d028d9c2ab066a0fba8b7d16f0f7946c60758beea35f2bf44098afe852b)))) (q (q (ReplayFast.packedGroup 6 0x1c6c56e8ba112fe31cc3d386d519064962826c19f1bfa000c5c9904d20f631b619e87870ac238542838c690f36446463680a716822b8459f86450db20cf41a990c1073a313c80b81d92379029e3c385610a0e029a636cb43231242846368a7ca0f741340cf8dfd00062e4c1818e14a09b37f40018b931c2a0cf46348aef07ff2d242ca8b6d213e298450e89d516be141c541879b24de2d9c87192530ee60afc6d6900f12e625d44b68d5f126e357436186c5019a125c1ff823b20f5385619e8c691c2a2c627bbcfd91e6f0f6c768c1d922d138565878b130e362c1c58585cd0f7a25fc4158c7313ea28e44d68adb1c3a1e6c58890b10db21b1411f83530b4b143c2d24cc783a63e8a0cacdb10b2a158c2e68c7f1bb20652181c50721260c0c5728ae115d22afc53585cd0e3638543de4303a126141c1818b3f159a428c8b18bfb18910c0e8498cc70e3649d44c08985121a0c0c15c8a69159246d4340c5cd17850c0e4c0880f112a141c46f9025229246d453a83a301d6153c3408302998f45245a14b939bfa2fdc0014369896e19a2001cdfd06d230843e987eb00062bb45ae8b1716522aec5b990a50566141c76840039bfa0da461087d3066e1e1c2b087eb0656000c590918b15ba2c9451e89f9163a2aac8ae8b2b05660dac38d897312da25dc6af8889124a30a448690c11c661ef47888e9d1f9e20b44628b1d13f226c45838a71019e34b416c877102f23d840d2868493730acc2838da5204a25cc8608d4b0272357c46f89b9140229147e78f8b0c8e19243fc40039bfa0da461087d3066e1e1c2b087eb0656000c5548aaf157a299c7bb85950b9a31b2001cdfd06d230843e987eb06562e4c5728adb15c245d48558aef15d229ac2e68d2d0e36000a5c9cdfd033e0da461087d30fd60cac3288b93248a1e6c7ed82b32232331c79b4fdba31a3dac53c4cc78a0e0dac1598cc71ed646743228f051c593dae6d28cc313413cde5a189c9142246248508eab1a95331e53a922514f52e4e1b58b0f16162c6458985cd0e361ef44bf8c7311df1e6c87b43699bfa067c5298f370c0e23bc57689d114ba2c5c5948abb15aa2a042b3831901d61e5c5b991211da6240c449836706d230d44d091450946168a477ca5311de2e4c5908b0715ba2c945628aab14e20dac067831905aa221461487971ed52e4e47787eb0f2e2e4c6638ae515d216243c583410819331e663925d1dbb16246594cc797f21fac529904d06d61fac56b8cc7150610542b380cf063219a47ac86f90b2206742c4863497f32c3c58c8aa915862c4c8938a6f0e362fe43fb4b938f2e23bc3f58a530ca23f6c5728adb21562bbc5528abf15ce29ac76e8567019e0c640758b93125e4384422811906ca0d041ce818f07e53f6e3cb88ef21ea3f6a8c7c3a321c143d63f58a53209b32048c74fdb8fd643d478ac3411e29282e8e68b1891df1fac52987970f36282c5838add158a2aac5958a7107460dac067831905aa22145d28c8111dd282e3cb87eb14a63f6c5058a3115ca2b6c4f690ab154a2afc5738a6b1dba159c067831901d6211444988f10236039c3058bef02d620a40f4904c94171fac3cb8fdb14a647345058ab3159a29e41b583a31205282e3cb87eb1fb647342838a5314162a8c55a8a6707463b74075889305fa0c5478a4a0b8a0e1fac1b58a0b14d22b3c32287771022017c6408a8694170dac28387eb0746240c53d8edd112616243c58d8b062a282c5324903819e0c6448151cd94a62c3c4d68a3913ea2aa45619127162248f4537836b0fee0c64449889505ee228c76e89810a722f7c8e8850d0f86069c11e85d50bae2e6a7edca5315de2c6455e8ad715060dac2c4850306323f6c4754f3794a637f48e68b5d162e2ca42838f3716d649e45b990a51da33b447b252798fa6320493bc69d153d47360cf86511e6e1e5c3cd91cc83db1c6c1d187bf12fe228c639898106d634342cf859d03d945262b185070b2a173481291491a9549165a48b19157a16546d289731abe48a64d08a82a39b294c8e6922915c9473692291cd1641491693b89c114122c3c8c69245167d49de93b8b0b16322aa45898b11247a352c1b588731c5949de283926f223249d44bf8c731dba485c88452759a9649ce5d08ac8a4df2d248718b670c8a293a921d2431631496634e8a8e9e6f294c0cf86510f2e1e6c79b8ae513822824587918d167e2c84922cab316be2b342e68eab1891490e5858aa91586449c5378c491ade1fda663cb19157a2b5c6638a829e6f294c3cb8f3724532b8456e90ab15de2b9c912c5cd1da147368c58ac515562cac92191cc9e6f37f43cb8e079c9a00226fecdfd1c0e3cdc8cac33324c13cde56c8dfd0f2e085457d8af115e62b045828f370a0e0ae45d0897f1dba050289bc1d9067e3e8a703ce0715b12e4e2b38ae915ce38b44b9897512da357c49b8c9317262f649144e078f2e37f47039137154e2c1403d833924c1381e3cd8e0683db247c6be881d109a21d40f64e0795b2294c89b879715f62bc45798ac1160a3cdc57e85071c0e2e8289bc2151bfb2c0c6fe8afa9ed73c0c5954e079dba25fa4e7c563139d37f60cf879715e22bdc2ca90930f362bcc5828507204a49124e7c59515e62b045828507204a31224c5c97312da30a49228f5b16ce191446f440d8d3a2a220cfc9cf1316) (q (ReplayFast.packedGroup 6 0x2dc42f085dd111e141c2e48b6f01e23b3c5b440f186d6141c75788f1056622dc442897f124609c450a8a59139a1fb415185031c0a1dbc38887310daa1f0c5b187af0d8a0e8c1d3859d0b3e08ec11f882510423b14437883f087a03c434282d9041e07ba4c5c14f16010d5e0a78b5b24a6053c5758edf1629053e934814f06ae262c5728645117d262e2ef85dd0b922fe44c58cdd16bd262e3c882c30c8a26e461e898b0fd6320403d498b86561e6c4c54cdd8fd61624505807b19830d043c54c3d8c8a3eea5fccafb11c319140a04357829e0d5c57d88e10f222d72470c7eb161e2c842838ae5056622dc442836b14f2033c66082d486af49a40a785df0bba17241ab8aef15b242ac2c48a0b15d21c6c3de8f7f1302365c46f43578f220d5a307cced16490d5e1599269029e177c2ee85e10b920b0c47089b906ae2ca45b9850711ba25fc2c48a0b24ae1f0c7bf912086af0b0c2f085dd0bbe172447089b917f21fac78a836b05660b0c03d8f5b06ae183a5fcc8e1141716242818d8b009e2ec24dccb17160e1fac4dc8c2117f126e6583832b0f36282a470caf115e6141c15982c3160622dc4b6921101461b54406922f160920363f3850319c1053e934814f0f2220345908b0f15ca3f6c5ae480d8c8a1e4445f8797101a30f42e488e116562c94594871b1b264572470c797101a18f43228c3d19ba192432387730b923e1c16188e1212626e44e88a1916e6495c54087bd13023aac6af880f0b264514692841f01ca3ac24dcd093058649142ca8f6b13721c6c53e4cdd8b922c2c58c8b130e361ef44bf8c7319b930f6161895f92be00224c5cb6506d646a24afc7e906820aac72b8603031638aa470cb53212a3dac53b480d8c8a203445fc79b15cd20363cb86450ee61e44578879b13162d947c28b40829f49a42e4814f14122cfc58789c116422b942b1850705661e5c5af8eaf11be2384484897f12e630f490f879122a23f1c5ae414fa4d21724161895f029e1e5c4068b2b164a1c6c3de897f18e6489c3c88b28901b1e5c2e49243117e2bbc535879115c2141c8ba880c917f490c3cb814f0b921e4428388bf24ea2d0c7678b48917f495c45f52438f2e053c2e48adb16262c2c58c871b0f7a25fc639879119bb2c5c1b588ee829f1e442e4814f15ba42ac56d8ae122ea1e5c5778a6b101b158c6968ef711c62afc6148057066e326c66e8f2c829f0b0c3c885c90f2e490c195814f16562ca4562915d10e6281a0a7c14f14ea2d1c564836b1019053e159927513a2297450c8b73150244840a78ad4a4eb141c782526f9506346c56b52438fd22c1c9218ff1001148be917918092bf257c3c88b02a1ff12d4282495f95b20acc3d182c315e2257c8c590fe92bf141c7828af68877143421d895ea4d3000c5ad92530f22000c5b7879b00062c5457582b3164e141c46f8981116e25b45ad8a1514b227345b1879716e20dac3d488591ff604e436f86dd1d89134649b88d2898713442618752a4b71e6c86252538c8a3e9a666c4ff1999487e06885970a453b3e38d8ece9dbf2d1459385071e0a3b7a40fc725103d0d4e36c83529e7f36c479f49038562240a100c3c9040147ee3038004a39b1d2c8e6428387060a0a7e3ceb91f8d356e75c8d5a9f0315a47c0410d8f720432424c43d109107fe19781fe84031d1410044ef8ac613ba003c2c3000d26ee3f689ba9b1b0acc6c649c3840a270a8e6c67324a5432e38190caa25f0acc8974fc189763f027b8c3251ee1275e10289d6a2c71f8c8fd4feb8fae487a5f5c3b917d5125e24b8fea80c709bc0314f05856616547828da48cfb1ef433e8fe4a1e32d7c34b8b549eef17347084ecd815e090a001c7910005385e84990b3164a29f48508ecc925f24bc86f4bd98d2a29da51bc2d523fe22122bfce17160d000e0018bd90afe1e5c63887810f0e15643f3831501c228dc199833f0f362c1488c90f11bf6260444a8ed3241e2b4434e8acc946f000c5ec857f0f0e0c543c087e718e21e5c7bb83390f36439c51b925b21ea103457250f580f62a9a51bcabd15de0acc51b4f7780062f642bf855901c21e043f3878718e21e5c3cd83151606294c51b91cd15b128de58c8abd15de2a0c8718a3697b33ddc5ec833d06821e5c93490f50f021fa492d8009081943d62c0800297b343d48b180031eee43d43bf879b0f9e15640708bd906660c54912cad9160a473650f8ac121ba46366b78ed2a1eb31840014bd9a1ea2c0c8b187970f0215843cd8bd8a1eb1e6c8c687cf21e946363cd87810ac21e5c8b7cb0317b32f6457851638f2e1fca87ad0f5160543065828c0f000a2b6c57090c117b143d65788bd915ee43062b88a6c9eef31440014dfd87d208da5eccafb15ee2c142ca918712e625d44b689771abe24dc614890d18fe3a748b78afd0ba619143908aa715b230a43df91ff074a28d44f885091732232c7b0819f847e34ea001cdfd0006067c5c9c7eb18c5067e0cf80031bfa0cf46638c6917262f645ae8b4716522dcc85292570f7a2604407806701c2430456a8c211eee21c2860cb170a0e2d1c2b1904d9a362a025ecc19f1bfa000c19e8c6917263854826918b15ba1e1c2b08b2b16422c9438d8b1d13f228f44d886510f362c8c36c86451b5a25d44b68977126e30a448686c30d8a430474e8bd9047e3f3c7b0900ea0f7) (ReplayFast.packedGroup 6 0x48a45954f359e6a2d52846cb17168e158c5944421957a2d9c5aa863f0841260e31f8715130541ee0a7808717961a2a826c2930e8d408638a86d70c7e260e36189830f7d3f6e2268f1e853f0d040fd829f045d3e9e3ef8c809bab2d045918b65242e37527c1cd7b14e9011e0238f6580921a3a7a4d0431e293cde55882b115953c56347868905221d1a76fc71516213b3e7a48b489d7b2a4c3518b3c87ff0ce46ff414f8d1e255c34440f189be13743444003814e03c42ed879f000503c605387790f3e053c0788b9307fd3ac632286c49d5f2bcc5608a6d1d4f141c7eb4ea59c421c2a727c7c110e61ea2715c26d03c138566c98669095e01ba6e8d1fd158935ee1588d7a97b329e45ec8a7c9b4f42f457d4d938cda09b4334492fa2722b32053c797139e029c81c879f18a20cf41a0892e9acf033c16c49b785460ee44db4ceda3461e9a5d6d23d161d27164e28a0d14a22eb2670c9bd140a29245d64cdd809201142af4cc195762b541588abb15aa2a04636c3191ad12fe615081f90469273e3cf80030b92029c4e78bf90f362bec62883150b024894070855b08722c146f28981124a2bf46568ac1187b07a45454bf997f2029c2c08c32939f2fe4053879f000617c42f68333139e154c3c34bf98f3e000c2e48bf90f222c145818af71bca25fc612cc731f56461a5fcc79f0f221e6c5fc90c1216d2fe619c87870ac245ba5e3c76f0eca0a241564bbd8db62ad25d8c0fd09512dde3d587a9242e1b6c84a4a23854208d2505c0cf023d14162398471096214124ecced315b1273e5f4808710e10f0e1e18a229373075c33840a78ef21e7c05349b787ee0fc40ab81a0885710ac334439f873e1eaa4c5cf831a5905e60bc8cac822716542e687c1022635724afd24b16d523865a991b916d522fe3f98d60878f141c1e3483f89fe1dba40dc6fd19ad1e2e03580690e1917d603481db132d177e15a8eb289b3013440d841e89a7165c0c9861688432c645a48f5b16e62b5c50b85950562292a1ffc0f10fd6000c2ef83ff0b1233047bf925c87ff03c400185dd141503c600185df01e22b9455290ab15b62bbc1ff91950b922b74574871b0f7a26044078357957e3f5c53540f1954e2bec4709195000617241ab8af101e22bca1ffc0030bba1f9c2c485030f163c9c5d843578006177c58241958f364322078c507041e2b02053c0a7162a2c9c5ad8b4516ee141c3cb8b71213603c431e8b510f222dbc2ca81ed204a23c48f087bc81e3029c3cb8b71164e2bac5bb80f11572065484d8b450f222c542838b5b16de083c2ca8ad3065e13644bf8f771f4d0c0e33c854a841f0ae475341ed8b2a30d46398c251ed9065658080a781e2000c2e481ed014e1dc43b98791032a0cf41078b3f161e2c848a88b5d0ac631a45af8303186a31cc32b8f6d1af240845a5430391e225fc69291471ba21f02107c1ed01e2029c3c886451eca03c40f680a7032a319431e820f06060d5c56e8aef0bea2b8a181cc650c8a0ffc2698e1508420c0c5a44421a2923eea1ffc79b1a85083e07881ed17ee06560538ab30c8a1082053c0030b92065459f8b0f16422acc283879116ba1e5c5af820f0656029c931420f95ca2b3475e9146832b06543c88c6517ee083c56e8adb15da2bbc72785f50605083e3c88c6517ee000c2e4820f06ae2d1c5b98b6b24ae1ef44c0880f00ce0384438869516a61a746428f37153d0d5e00187910b920d5c5958b2523161c6c3de897f18e636b426943579c2a0d5c2fa83fe814f0cf493680a68beb1e4463643579c2a1e4400185c9178e26dc3cd91a52186493a107c79118ca2fdc00185c9041e2ca458b8b4716e6495c56a85070ac61ef44c0880f2099083e6328bf70f22083c5958b2523162b14901907b163d083e632800317ee17241ab8e150606141c84f820e86af2f1c4db924713b22b2c28382b91d4a3122107cad71a622a0a0cac0030b922a945558aaf041e2adc3cb8abd0e361ef44c0897f130a31cc4868791101e357c5548563157606542ca8bc2841f1e5c4af41ed95f607b432288bf03da03c431e80030f2e280c1e88aa70f222bc457c8af3041e0ccc3d98cc71f660822107c63d15f22bdc4e78b0283db2bec56c80f115e207b41ab820f0bea2aac64287910fe517d60f683570006280c1e88aa710e22bdc07085070b92158c2a6880f1302460458245f38f222dca28ec981101e3492107caf1041e000a1abc791000617d42f981ed0b920d5c28e8abb12a62dac1e4904924ed147600185c903da17cc2fa83570a3a2aac4b08b250792412492c451d800617d42f985c9154e147441e8b43079241248de451d8666141c2ca856301460f2443880e10a9a23c426ccc3518e623746b38bbc86af2bcc57b85631582141c6988a6c83db000c3cb879114060f442e48aa7041e21c40c484a909b2139458188710f660ccc579850701c21e1c2b0854d202e23c40d98c73041207b410e8da6841f17248498a6d15e6141c6988ac083db42343d340f1858649a42e4814f162a2c9c4e68a5916b62bac28382b306ae17842ee85df111e2dc44c580f10c7a19145a88b631e122dbc1b581ef16d21c6c0f6807b0f7a2b4c14f861f066a26044bf81f901c208bc444880f18e615340dd910f0a3a0b620f7c7ed05461bb4398876681e30acc5938b5b1e5624d44b987910bbe))) (q (q (ReplayFast.packedGroup 6 0x141c5854a179eb61e5c70949b9a37e2b623bfce7315a90c0673f9105060114b650b8b7287032cbc59c86db16650b764f58b1a81f303e40e9866b0efe1a243aa87810b121dfc344873301f2331c199802303a619ac3aa8c610f021bec37687110dfa37744cb86d5220e19b45fb89b90a5a0b741c080bb1aca17242c78e809acb31743de438187022bc4974897f18e635e4581452d8a5a4b1c175838125d20d944bf8c731ac91dfe21c8ec10fce1dfa760c0f903a619b4473c45b0f011dfe07c81d30cd61bec36a8cc706660c544cb8d0317ee1f3c3bf87550d16078c0db8c8b220e239c06d85329acb1ea458148e78cda026416e8af711ce1e7c0948e8307060e743e08c5d9302203c75748e7a1262bc447391bf18ba39fc5604c5d9126225463989811af242946f242dd882a2dcc5a48b191eb616546b240f981f200847608c4105ba03e43aa8c5c9d8333c407c4e13a5ae2c22678c42708922e1479c4bdb8a6e018c17342dd81f232146b084491e7105468df8e7e81f344dc0a88c850f023ce42c3858908b63b04023913702a2321479c84390f060c543c0856101f217d45fb881b00de116c226845f0cda19a416e86d519ae0064103905f18f61c445ed80e1030e384c5828ac12256260444a8ed311ce2b8266bd13919e1239e56e8adb11ce2bb20a8c7e70f9e03e402391370bea2fdc0a8809119ae049c5ed80e1030e03dc103868b0d1e1c443968755049219a465d838308b62bc43e48787062a2b04582912b130222544078ed31a4a2b7266bc5f519ad054602385f5091a3c640a88cd78e16335c0374f198d160f3c39b8018891b1a2439a814e82a3011c06a806b0f9e1f6c07c91370d0e05441998207020a025414680bf025a04bc24687a10dda1b4a0a8c68701aa0b9c0a880bf01320414147902e81f3011c66a8be301f2113c0a7438387060d8a07cd137012203e46454bdb824e439207cc0f90d0e081c5ed907898bb109c3344bdb831621c24dccbf715ed1f263c087e70f0e0cf457b47b58f9217245ed80e11372461c2c88d7f0182276462e87b493734b9c4b947c98af61f2406085330b224aea3eec79f15e91f266f2898111122c0c3daca53154e0b541b58ad88097367c3e4857b0f0e0ce43ee804b25c610cc6cf8f190b7e1ed44dc52e39b3e1f7c9718da6a5d337ec56c52e7912a27664ec8ac0a5cb44ec03752e38fb6367a025cdf1181a373c05c80f90096180473e84e5044a41d27abc2ef05862a841a183451ba63d5a970c00316754b7e0ed806ea5bb4af45774f2d9e6a452a6eec0f1091d003640388c70a0e3cb42a58ddd001a110296dcca317160eec5e552d98892109c237527980de016466b4603a4f22c822fec5fd0f2e180a96bc5071635488e81d922300dd087610e868ea5ab1134279846ea10b42142188b84a5a71a8459b52d1945e2ce283bd03b20ee01ba967c44920fd4b366ff81fd12f94b2e26d84e50c714b2621989e6a58f2c1419e8e78a58b4b0c334828908ca1d92961c66908ca1dba960c787257f0d0458252bd8f3e2cea95dcde510e6461a95cc00315bd4ade3cb8adea56b2afc6be8aa2a5672bac6c68ab8a5631a845aa52af8efa0c8454052ad86763eca2e7cf5b0b9e2caa955c69b16bd4aa6579856515e1387e5608af914da0ae470f52a7a2ee0bea952c1db0cd5433600e90cca547257409d52a18dba1b7c410526d827649b24a5c01d0032006c4a546e395160ca4536416d8dc605b294fc98f05f54a7611f83589acb2bc48498d64a5370ae431f8a4a9c3f2bcc57e8bb70c7e387a94cc1cf045d4a5e20a8528a41b4834537856f14e9474e09281a706bd3cfe6d891d31e7d4a560db8206a52718fc946c31b25194a46092835e987330e4546528f83b219c2130c26104914a361588fe49feb010401e8ff513f14a2e3538a8aa1331a9c544427784ee0d62729ce5316253c4e84c89f793ee3c4c54e5289967e1a5c59e528795b615bc57052858572195a7f4c99703ae01ba2e7c5cf1fd1289e35381f08d27289c3494eed95a21a8456544c1807a37720b3c5950a0e25744ad8965195230d402b890d1bee357474981851dda185430b84c102cd4a0e574869b15c94a061f883f706f640ec13781570735059e0b38107113149fe2ca9186a4fb2b648ff8aa6a4f71a5c57152798d2e2c7a93bcb0f0d2e2c3293acb0d0d4a2a32936c69b164149a65858d5d1639498e08e8a20a4bb09943b4501383fa404a92cc6971a5629da92bce890ef9494e1028c7a852b0a8414a51b196522a0455d8ad5064e46c2699d14d1a66299a925c1d7045d491e5b58ab706d62ba2901d20315c949160c884ec97af18145eb8496a487128c24e8614a47b2d9431f8b52a45f112420952298d362d72913c8291c3910ee323843aa2cb45941af5225854e075411b485b90b62f7a901cab306d62d728fec0f1081e19a43c58e14a3c340d43be484f96d62d944278b52a26b44d457051bd96c62d4436d8b6e8823104434451b98f9e1e0a8d4c5a51039468e00c801d008546062c38c32a2df07f419c897d1bfd45760788411029d26be4d7896a86af2b7456d90ab06ad3abe7578af0a2931b5433490c2a28b340c00d4d999b321ef289cc289050a1a2a311c6230c4e1e02146c28b051a1a2a860c4e109ca1a2285ecb2b157a2b5c3fb8a829dbf3b7c58950b79632) (ReplayFast.packedGroup 6 0x19fc720833b0f8217641ce8e7903420fcc66287ee8073011c4478049107a400c4a680250032007400d80891cd6254c488895b185219fc7208917064238d45d2895d18e60cec45a8043012e00e404282b9174238dc25488291c3a0c5a044c047111e009400e801b00323f1404481ff0636256c4aa8c290cfd02267e28049107a011c4479003129a009400e801b00321df44ae895b18e630a45d289050cfe3904158808901ce007400d8019116a025c01c87910f3e1e6c4a9890f1296207c5d040899f8a012441e8047111e400c4a680250efa256c614867f1c820ac400c801b003a24145d2879f02ea02241d1890e8cff012441e9003129a007400d801922da0e7466e44a9a006253400e801b0032010c042871d062f315c8664089808e223c012877d12b62e9417d82fd1852257400e801b003222d401c87bf1936327c3888ea9011202d4052867f11b908d644c8616809301244a741e185563812024c7b9008e223c012801b003a00640248043010a24444ad8c29062e078434889050e221ef42e482350e8e0aac3f6850306ba47143b784b9086d08d600e801b0032244c0239089111d07860218f0d05561fb428182350462495419d81e0862f3d946cd80a5008e223c012891112ba0bdc00e801b00322e7c4ac83170556268a18bc01d003600640218085046a08c418a833b066a06ec7e28e41122e0ac46b440478146011c18b8c5f1079011e00e801b0032011c25443178032006c00e80470c0e0c5c00d801d0032012402185050953161c254494fa006253218bc0a32006021400e801b0032010c62c831717ee3f1218bd01d062d24f62c38dd2862f26fc7208eff062e0ac4161894d0036007400c890f074624f44a78961122e1fdc44982f7120a1e444a98db705aa03047609110937f0cac05149918fce30024a7c57b137d24f6254801b003a0064024848c8abb162465b44a98006366a012c5610036007400c804900863d940528025111e1a5c34d893c804b3d9405285610036007400c8049008612a401286952432141423884730866256448b856712c2188c4a744a98ac2006c00e80190092010c254855d13222fc42b0801b003a0064024804308e6140c41e89610ad6245a2aec5610036007400c8049008611cc281883d08e23d9425484331bae000c4ac86010ac615744b04f658032021400d801d1ec924f6866921908e211cc219850312b215bc41e49118efa028c0ffc315003a006c00c8043010a07fc052869b0d3e4bc486641ff862a007400d8019008612a404281ff1222315c1198025127a3f1418d8c6b12a907fe00e801b00323bac18f8fc503fe2552748c5831d21422600e801b00321a84977450d8a1a192c46e4cdd803a006c00c87c1193617244a8ccdd12c1176630380190036007445a80970072468c042895912a215bc35090cd0bb21f0471a80a30752422479d8315063e4bc662b8910a11325744b28ca918e624346fb8d790f563a7484445d9803a006c00c897f18e63d8c2ec894aa5df176486652ed867e154a975c7f31b3d4b9e7268b0297bb06245ee8100995f15f465744b1896212dc31b52e3963216545b945558aaa06240a752bba182053c0c4855aa37f03342915193867a1ecc627820312d53b1e2a983331ce537e62278d731916136c78a4d558d123b1c3474d539716114c0fe83cf194635540238df91aa62ec28c8cadd060222544c08c9aa20f138c23950e594821e5c53050c78b9a2b5c7d5c797158d3b062c28f5e87a30f445fb8e81960a39fe3cb8af497c314b43e4c79707010f465fb87dd0aa60cfc19987a30f7239fc18a821517ee3b0457b83d10f922b621e8c3d101f22fdc3cd911a8f931ee44dc896d18e630a464d8be10f7226e45798ac10af6316a2a9cc51237208543e48bf715ee154c5fb8af28f932fdc3e48c5115e53526576879f167126be7408ae08f9308545fb8af717ee03e41e891b91a921e1c2b08c950f922c0c1618a3513e226a45368af915822c1457889af0c2e134c47b897313021e9c3d58fc70dce406a4fdc203138725f418549af920e30a44848c730f56326c1b2839d05ca37fc3d98871036625aa3e4c2ef0a762c147578af5101e1e7c8c945538b9a2c121e8c7c90666325410a87c906663524968879f2372323c07c8bf7259a26bc1e885530be2270c18749af842a16443e483331a924b443cf8bf7218e4b3407c858f0f3603c44fd830f040626bc0108ddd00da46424fdc33301f225ac8a28203030e1eca4b5c96b017226ba1e8c33314060f443d988710406493401089fa9e3346d456a4d7f8f3e4b423e4cbf7042a1f2419f8d4915ee460478c47c99f5640c45fb8af521ca1f246bf87871e4e1e045fb879f220e10e44dc8b0515e6326c2e68981101e2b04536856b1ced441e344875b08e537c644a8301158135fe2c88fab1afe03646f850e597ee08547d58af7160a15ec5368ac115162bcc57a831d01d617343cf90799bca463456c4fcb8b2214da7d5c2151ce61e5c3c692d09eb71e5c5964e739ce639fc2c08fca9cff3b045fb80f91ce61e7c73f879b1eb625cc88d8b029eb72b6444a8a6d15822a2c18e815103c62f8a73fcbf71e3239fa79cc79b16ed3c667d58b029ce739cc3cf8ec197ee2bd2740c79f165939ce5fb8e731cff2fdc10a8af69ce726e45798b050b9a317464d4d65963a)) (q (ReplayFast.packedGroup 6 0x449c58c44658fb61e343c887930f061e0418a84650af616145c78c811fe240047418af31bca260444a89eb13b12e3e3c887db0f062e3c19e8af4971f1f6c3c084650b0a1e4c3c890da88cb1f6c3c08783062a1e3c3c987910f1a11942c08e13171e0ccc19e89b91c3d2e3e3ed8f250f261e443c68b8f21b7436c8004b8f9e4a1e042c08c811fe22e3a86dc7b92163002456f5089812602443a450818d322cc27bcc0bf0115387e70f8ad899433de45584bb38872325a5c7cb8f160917ae1e083f481ef2bbc1598abc808b03dc022452b8746436a232c7db0f0211942b08ca10df619ac0dd8669082a1f6c3c8878f0f1a1e4c2f58783062a089c489833707c6294c3db85910a56160410e8e831c264204844926517662ad43228ab2a1132b6c5838ac3216234c25d9cc3b17662b22840ca6f14f629e4322926488cb328437d866b04ca19a43ed84170f6e1e0c11383e308ca2f1a650c6fb0fb61dbc33484650f010a1614882850ecd244e96189130cd52f762c0844f113a13948e749b781fa03ec10282030116007404c84272455189604889b68c430ef418586210bd21f1c82d873912ae08240cd81b307ee42bc633875f0b6a18da310c3bd19420a8c7f590811ea20fc42f286290c4a055c310911d17ba1c2c844901687d31da41f48764a62b2a6436d8a949eab3d545424d21882e0e34690508185464202922c617248a1852989c38b26231f943db5297a52e11ba6a7caab155a17343cb8abc99df03ac18e8cef1a35147628e8d4ea61f10548a440a38146155a282c5811ae6113c64584db0a094b160018b38843b19ac334878108b64b0c347821d04ca49240ee4913a58a099415645eb92261bec5fb87db0f0217d496192c50559035606a808a8bd317a42f5530d873a464c893530b89ca17f2157c3f307f20a1c15745eb8bd600724e9c9d30a614c26270818900394c1e966833516094c168008b72a6070cc496653018b0e363a924c023003e492433547318e5e1cc400e4c41803e356462084e30e8d4bfe19c87830f0e4bf62c487f2863f024c18f48738f7e21cc90847c392e625b444a8c290f8642f297dc69716bd4be619a8ca6a5ef1e7c74143ff873a0ffa7ebcaf3154e2b0477b8a6c97672abc58e8a7513422ecc7eb52f58bf2007206bc0d7011531b61588c6ca44f174c91350dd98524372979c3331fb202440c382090f654bc681f83f6a5df48140d052e58e520e943df52138fda484a95dc79b1b021b4a82ac3d920a9450e21990288037072c00d9142a4ab1124212846aa43329f42b68b24a41b114c8eac5570bc6473e2ad85550aad471682185611b1d468e335866903b610d403745b981b616e4299516d95061c5453d512394fa15cc5895111a41a448a821d04322be1584866d2bb0aad422613681dea0f343040a75043889e457a80ec7a716e5404e39f8688a0070ed400e4fc5a0861a249158f1492fb07f44be90589ecb1a2c1e787469e1b2a0c1908ad69dff2b441908a7c9c8327bc7204ea9889e157a6b6c18b1ad9390687c877c811b0cec04784b9095e12ec8ea808d07160b940e68e409d431f7c6314e7d8e2a2da2368ce67165d023604784b9097647545c2833b011a07dc0e681b91cd61c24368868a9cd70aac1174e41a45e022a6fec33b1bfa318a70ed06320b1023670e808b8116023270ec08f097212bc9174dd790aa065a047c33b1cf240ec972408d811e023400e4d9b92ba31cc3d38b3889571cb403686f10ed212ac3ce8d9b0da536de1bd83b507e9366e1238eba9b2307f475d4cdd8e6e1cd400e4cb78a0618da62ec0130abd31667e791cf173130063f2899b07e52fc639f809897972cac3cb8b1a971f1ee47418c5d1bc9287e3e98c20937f258459a49a38f2e2cd24b0cd91165d25663cb8b3692ab3e9400e4953984e281a4a8cadd05722b1229ec53d121d253e2c18fb08a7b14f457f903512a21a8434d877d0d4e2be457d85611516253c6c78af315e2322c2278be31e762e3c2ab829100262bda4a8ce81143e14f457f895b1852358c49c453d921e14f4740494d8faa17943e3453d8a7a2bcc50f894d12b630a46fd871119162bd43cd90dc929b14f457990350efa158429f8af11b1e2be434b8afb1d42303466a85548a7f15cc536453da06a2b0457a87970f3e2c1456c894d12a2256c3be853f0a7a41e24a8cc29174a281c2a28ed2929b2b0457a879f15b20ae43cb89b90f362bf4582894d206a438446e8afb0c7e2be44a7877d12b630a45d28dfb0e224a7a4a7c53b0ac2363c954494da06a25743be894b8ada29b248bc7dd25d1244e37d8c82922306cc103490f8fba2b62482c7f91ec20ff429243c987920f2c809801c916b328c6a981fd17162f2c0c3830e911f00f401f8bef13d120f63de82810f8119fe2b486168c5b32542198c051e4e11d431686ba8bb315b43be44a98d2a2cc21e9c4b90a610c7e04a83d2862f0ccc17341ff86662b5a052c57b089e373c051ce7d0a09007600e8f650149025e36f83710f5102262ce80858dba1e9a023d2430a41007600e8eff008e1a7c4474049863e07a47cb4043989e002201cc583196d007600c80a28037097c1184019803a006c00c8049107a400c4a680390b9217344a84039803a006c00c80890072243c700891306f2012441e8047111e400c4a680251cd6254c488895b1852) (ReplayFast.packedGroup 6 0x1eb68c287ac986f2dcc5768ad516522a7c6778a8097e31e6c3768b3517bb4b0c5984bc3a5c62d225ddd09922f52e2696d8d529427165469649e395de2c645418aa1157a0c8c0678d8c92bf357c44485291b5631b2458c1e311622bbc9718b1915062af47b58b2a9163257c2ca918b0b9a22c24afd0930f4e25cc44a895f1a9e173405f8add14e20e8c18c830092bf1e9c4bb890d12da30a44b988b112be2f0c73149d9967e3ef453c49d393c635dc04549a38d3a3ecc54e412f825e022a4c5ccc701aa0b9a4c1c6a71ea922c656d8aa916321f6c458495f95562cac5628add074622c61b58e4e913b141c2b288b1027521ce0ac83f4909f141c2b28c92901315942838c3702751f0e5f8801c8ebb1dd42b785228d1b0cec89d458d89760fcc1f8815904d201ba25bc9a32141059e2b4895b02ce30a441e447784b63a8a210c143029619fa208c9a316d90fae1f58ae8846b17344718c351abe30a464989091bee37d441e823487d71e7c59a43cda0c20eec34790790612414a1ccc38907dd08c60c5907a844b02e42c28be50265068e2c38d8a8267006c09983411b4d04ce64a80b8803702e42c3801a8263337434840dda2ee2b0205fcac9218e2b1200dc1330f021e443cb878706820f343f9875b003608943438472803702e409987810f221e5c3c38341079a1fcc3ad925517ba1d7466e833916061c4418a8c330d1e0e643cf801b0116068c09882310b2214bc8c380bf12e6038444a89d91609006e00f80dd226610bc22e801b200e33e40374399817204cc3c087910f2e1e1c1a087f30eba0ce4388831518661634118c7970a6214cc22e80c10f3e08c40dd912d14a60e621e6c1330e2202e43c0878706720d0418a879118661e5c76092510b4e1f9c0608f4d2266163c3cf85c9236e17842ed90791372294c0fd828908ba1f0c11890ef037646bc1ccc98111120b5c553413381721e1c19c8341062a1e4461987810f2e3a2c099801d01be1a2c34481e303ee088c224808b02620e642d385e113a50e663cb87810f222c0c3f981a308b21da436a879f13720e6489a9211256a46445774399937237c44b941a3811604c43cb85310a6a279c8a981a30f3e16341e6818c82671134348822508e613dc27c87f281bf2f7464540b981be393406f8003026602e444e90750be2337205cc7970f3e000c05c813322de26e452980df0f22078c5f38b03242a25cc44a8ac1254e2a9a099c7910172037c3cf821515f22c0c90a896d15fa18fc5788af30a0e49f206fc0b90f2e1e7c3c8839907d64bfc09980df0b124b02099d0c316063ccc09943eb8732000c1f585db11050fae3c887970fe631821ccc34119021fac05c80030f2e1e7c3c8916f18a2037e84984210732037c91e8aed15020fac56a40df81be47ba14fc4490d1104ce4dc887315b1037e8498a530732430c712863f22ae037c1b58aaf149e2aaa06fca6b15c22a948ba90ab131502e6001879725da30cc19f80b901be430478a846308922eec04540df8172037c3c8879700064bb46b084670fe630cc2b0833f0f3e04cc2c7904b08ee008c96682e721fa0d9425b8fc50731037e00192ed0f2e104414f806b01be11da099c0b9017604cc23bcb89011504ce05d80b908ce000c6198561067e4bb43cb879f0f22008c96682e702660d940498f490731119e2c48c32853f1e5c2418410817330cc2c4801f262e000c3c892ed21860cfc3cb879f08ce1a3405c8c7d053e2c645b38b4915de2d5456b8b730c7e0ae46288a4f16550a7e0019317003e119c34680b918fa0cfc976879f0f2211dc14f8ae715c22ba45718aed22ea1c5452d85cd18a22b7223bc003067e4bb43c88ad51e322b445678ac915961c546288ac5218e296a14fc003262e007c233868d017231f4060829f037602ac61985610f224bb4861833f0ce61e5c3cf8c5108d224746af880f1c2e11dc404923d15020fae85283ea901325fc4158c730746430c71287a72316467431f8715131a260c1a98665047e3594283802f101629bc2e58bd688ef0e8c5d08d631dbe485c6ae8b2288d325cc4c08a131742429476f8d791d9d119e3c8879700064bb46b087f31866158419f879f06ca0f6c82c8c510733430c1cc8b6716922bbc5aa8a1715ae2dcc971929a8733430c23383992141119e509898112fe203c6398357219248f45408ad507d7442c6988b28873342943d4896d18520e642e68ecf24e62b821cccac516462b748c587151a190a7e98b8003186615846b0879125da1c24861833f0f2e1e7c853901705d20d9463e80c10176056c1cc806f0fd637f414f83db07d6118c2348c5108ce202423b85c9214a06343d4801d12e612046af84bd09ce16443889269110e173456283a315b911de861895f0e12213c5098477130225fc4c284bd1abe31cc486859124d2432430b8b17150223dc594480996322d24595880916e5213e509897f18e620ac864884f0e2a2d9298bc0031866358497687970f2201b40ea90a720764bf2918c3f907e205f435450b396c22b4485090b30c7e083a5c4c33f1711104691884111bb948c626f8747246202448ae4da18c36368468d52c38d3a2a4293fc293003948ae3c68b3aa2ef45dc553511d80062c2263acfa718e9436e5818af124fe2bda70fc847023934863158d20971f16ec4cd45c380da01a42e191628fb7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c5a04a2b8bae28aa5decb230db62c7a51fcb110db62c3251dc3b907760072425c00307011f1e425919f10964c541308329237a430c3e3832b0efd26365de8ab090971f1c3bf8a9f15020ca48de83231576430c58187e919091f1e3e38a9f063a2a023e3d315063a098653d86db14ed06de3f6903b07e60fc40ce82a900dd06062f487c6817b13e43b2402192e632a43be8b36803f0de4141832f0762329c185801f06c60a2c0db8261197d007e0108181003d008605e818100411e063ec8d148bd7066c2f547178dfe32ea0cbc169032d196e18d82b102e9147e32d851e8d0315b44b740ad95be1e5c6488aef1e9233ac5768c190e2e087451d87a712ee24344b980ad157e29ac56d8ae1081a15c42c0868115b91c5e675871715da02b455f8a6b043a3d2456d8c19146227b43dc8c9115c215c4206858115ba42ac0f685cd204a23c44848c9b107a40b474e8296881b36143c040ad95b202b44c68c62815b3d2456d8a6b147e2b742b3910505de42ac60c840d0ce628c44f68aa514a6033c18c89a111c623b45d28057109620445f7860b02d6046c0568c6d034a20b41068d86931b28fc8828add15b208747a48adb18321f7c3e987eb15da2bbc5708d2511e231cc0f6898c947f2b6410e840d01471604630844f0fd6028c659804e8a0b31442828341009d087656c8dd3043a3d242c090ab183229ac2c48ae115b62b645fb8aa51a5a23b4408832b1c9a28fc55f421d9e9216048558c1914d616245708adb081a2b645fb8aa51a5a357c4b987e908ca2bb410e86d523d53d267a48ad8a00f1d8423a4f499e2a24f42068f491f86013c7e2c587086611c423a844d1b613f0e2c28c5e9e933d2449e8ae89e933c548cc4f198666080c1858be91ce7061c0804c199ce62b6c2c38f1915d230643c04f199e322a247398adb0b221aec3518ae29e332b647398adb1e2b0d0464a4ec783660772739c5131ce6181c760cceb22e901962928065023539ce6488ae09b4333ac5764c919e622b62523c5d51921103695c8ae5148e16145f28ae91b421032523cda1148e161c6028433009e11d423884d71b621d8465d4db1a1fe32ea6d0cc9506822b6260cc7e915b1291e5718a4715ca4ae460c85871b162b623dac57b08ca30cc72680dd0f6928fe51f8c6c99d71e4456f4a63985237d2381c1fd06251bbe2c08c33009e31846b9844f0146189c53140198556140c0f0876f0dde1bec38189a71356484c0ce84e51e520fd41498018979b167c0668d18941f080c02249b782762574639859d101212943d3498d94761e9a434c5d302d2185a38cc2b701920b5a38bd2b715dd1aae37c91a288bb15e46c743858d8e1b2438c87172341073e0e7895916e109c6213922e8467074c04541cf9b422da44c68b15039e2d445bc89f704e22c9c119850707462cdc3cd879116c62dbc38a863f06a61efa138c44f19162e345f1871115a6078c5d08981112a33440708270839f33ac0e74211889e15f48ea41cf9f362dbc3dc81cf16d22a7434e8b5b131a117458a8da10696273450a8a5916c61e848fe87150db20e1456982b907462e84443898112fe164444a8f2f18e638b479f83650d563c542278b270a0e0d4c32687f501da33441088ed28d57024c04a83cf21822444894858e870b36845b48b630e2a1b64580834b065e1aac1878c4f040a0e7483183bb01321efc44384e512fe16442c78c7321720e1471646ab865e3e8c0ed8b6316d203843558b270a3a2d14886917310d2113400e9063205d21a68b99079006e163a355c44f136e1a3a22ed0eb1b4109c62af9079183a2cda0e7c98d162a073c7cd82711f660cec580427196b62d8c3228b690e3636841a589cd142a296455c82b319d62dbc86286d906d625cc4ba896d179a237c49b8c29047e3d8450791a5239613247e741cf9b420d2c0e7868f0d122e2c0f1871115a62e8415c83a312fe34d463983151f6636c20e7cf9b0ce6082c328898d162a36844e68a1516d22d8c38a844f0d562c9c4958507039e08ce56990691601073e4348449089a082c15c83a31742260444a8f2f11be19343fa827101560c5481481cf03ee117411942718ce61ee494f8d350e8e09c40f84db19f3636c24c6c98d1f3933fe02289a3824e3de24c6c7b916d21ac44d18b27131a172484d8583166e363c7af8fc30b4e2de44fb842f084a3774580858f011e3d324d1cb690af2363c5bc8cff1b9e430478a498d96d21ac4409897f18e626345698e73086632ec6c9866d1f8214dc76081d903a6036c170804f011601bc4d192cf16b53b0663986b11b420d2c6d84e738d6236841a58b6916f227dc96683311b6333ac862498d96d2204c4bf882b18e6260444a87150d6236841a589cd142a296415c8b370f222dbc86286d91ce62d446ca8db10f5218fc4c68bcf06de237c11f8499235139ce219866d14fe0764075917f153a08446684da195d61e7c59b41478d2a051a678c56b1b41008e0118cf093471a6c4d14dfd8ef204320a8c2ef02a1273e9768e7289a715c42694135a5da3b1a06cc797139d022e06c808a825b04b40454127824e022a07dc0fb011502ae055808a8043008409a401f803e04d207fc01f01fd040600f81008207007c0814df18d36413a6d5ca791a631a6c53e4d0d86760e6267ccaad00f62b7a677c79b0f2a2cea63ec7eb2161) (q (ReplayFast.packedGroup 6 0x166c5d5881d070200e480f923f010e26046548e41130a2434451880f062a28142b489f30daa13a427c84ff0c36063c5fc875b027228ec8d980e106f615342a885e30eea169421e8fcf25392fe61558ffd225a0a4c1fb4be18bee4bd2406c7ed101925c619781b68abb00e4894448d93e61fb401c86d51ff233ea216c33b05560ef45f5878103020c2c0cd9050872f1e7c05640398f4600e48de848d072e30643d18039237a08544f943978f4627cc01c91bd21fa0f444c64039a33e0e5c60c80390aea098201cc7a313e610b4399852d0e2200e43bf855d0f46256c614838117421e7c2f1455d8aba1df21cbc9f30daa1fb41cb880d85561a1e281876e872f1e8c01c877f0d0e10b44f987330a5a0e5c3e3877d0ac240a48278bbd0aca28fa1cbc19b13e61fb438886d50f46256c6148ba10f7a178c2e483970ebf066c3f6875f0a0236da216c9f30daa10b460c88098fda1b9e2818764885b1e8c5f087a307021b9c30388090efa256c614879f085920263d180390aba1dfa343c7a30d0e0e02373c56919162ef2216c7a300721dfc2f182b907463064339877d12ba256c6398ba51f5210b2343c0390daa27cc6c387970f3e178c3438bbd19ba322a346c76909f20072343c7a30a5a30643bf8c910ad2254c2aec32104c110b664f87c1079627cc3a585d319d601446ec855d0859178e573855d8db62b8a216ca0d1a210f2e37386dd16990c262f185e7003908760fe8690807327cc66f83090d1a27cc10e84490d12053c399803921d60f2c00480ad078a0c3419b919e8797013c2ae403980720982043c5691c7100e63d189f308921a24399852d237a021c5de871106121a343e385d9009e25744ad8c351852352c3df8c19073a0d7401c8415147e38648cf8c4f131908764f9842d043a33747c8801c843b1a340278261010e1e8c98a89f3079626346c2821d237a1a1c01c8a3f0d4a40b45714687810e1e8c34687c7262a30647de895d05ee1a1c36d897115cd1a1e60c8bbd0ada1e8c8319074843b27cc2ae821d21fa30621e5c3cb065e467a1e5c7a313e643ac8de82610612021c5de868d0f8e0c341ce83cb0a5a17644ad8c291a821efa216c087177a1e8c34687c7262a09842168c190ad61a1c8de85d912b625946548c29121a0e043cb852d19221a948304687983227cc875898d21fa3614056442d8d1a013c13089f30daa1e8c281842d0d0e46f440685890fce264400e847502fe420c21b46878b9227cc2818309010e2ef43d1868d0f8e1b5434387650faa1764296895b18521f041ce8313070208142f0801c885b27cc281868d009e09843d186d5085a46f434387650fda467a343c309010e2ef43d1868d0f8e27cc38887330d0e14b4189839d185a1762216c5030b121f9c4c88bf88613021c5de87a30d1a1f1c4f986d5061210e4226844904c2013c21691bd21d62634404880d0b12140c3f3899126122fe623a8cf30c6120263d18c1921fa123682580ac885b03843d1856d0bb215044ad8057070215443cb85c90a5a32444f985030f46141c51f83810b06169c319817b228a454c7af43978c6e1dbc154910d07010c2604387a30d1a1f1c4f98309009e1a2434787110e660c1c3d18261177a27cc216855d00720d748de8a3f072e1054404859122e60e02216c7a30a5a27cc60c8c910ad636ec3be8381237a32548534309891a27ca043c9f3089e356404380fd0859021e3d186d513e6021c346844f009e09843e38c0d0abe156c51f85c90ac215f42c08c19237a165479d895d12ca467c61a890d189e18544c684e9019e4a5a043c44f1ab235b466e8691040a0c14184808718a2414c62e80bd09f217dc3f883e10ed11a364f986d50d1a0cd48cf468d83fa40546ff8c6b030e007466e828717f23e94230876889c704e438887a30f2e14b460c83350c3e44d45de8d4b130232a4130856b0e92136c27189f305561b5489687e9237a34ac4c68c4f187e0f6c172822108e61a34047858a8d1b11cc237842f0b1504e630f89f305561e5c3d186d522ae46f489687690fda04e489d8ce882733064130857509d21e8c296861f066a27cc5de8c9109fe13e451d801d02c604e4695898d20763314346920500dd04e62ba87a30a5a256c4b28ca9185224346fb883d0c2a418425386db19d604e45ab5157834602e289dc5f10bda007289ac7970e92138c2f6855ea25b1d9c72a8748a1fb1e8c1c090fd0586181c3cb8008a2532d2c36d8b56a1fb27cc726919e8f931e8c3e450eb8666154a863d17f217335bc6244cfb99f6407a853c797000604d43cf80b92133002405650758efa32a460c8965121a256c6149060a0c7173459787970a5941865a686dd0dbe29244de89f30e961e8c6fb8061103a236c83084f1048a2f82830ca49140a2d343d1861b03220e043cb852d12f2352a827c6d513e6361c0cd87ed1ff21dbc31d82a91d1d3fe628189f29b0f1fb466e8ff91b0d3c964f987ed1e49412e3cf8380a05b4c543d187c7177a141c2b38b4d0dba1b7c52489bd140a0dac159838100be23ac3cb88851112167c2968bab19263f3c7ca50298daa27cc7a4ce6b110510b666e842d01f539ae3f685e30bce361e66e801d05461d9a6c2c79f0f460e02696c1cd1cd5345666e87689833306459e4ceb997e2d3437489c4997f1b7c36d8ce0992314ec2e690971833) (ReplayFast.packedGroup 6 0x4cc060868b210a22c2208d2ff03fa40ac348844d14750e1633f87971229031633f8385018a1dfa1c2c7a30ae2104414f87110daa438c36c90c315fa1a2433487d311cd031614f84110ae21c4c33f80c5070a2d9c50f8afc870b1e8c38885cf142e0e145828bc31632427c807841511ae1e7c35e89e3191e117c34446bd866e3c7c7ed8449147640bc185830d141e00722e7c7a30b0e10341c2c79711ad0316208867f0f461c4c14f898d0f2e2d9c56b8b05018a32542c39301067a3cd47ab8f74818b1e5c4ea8a1d21ca285c5e1879f203a2c6484f80ad12e625d415c8d5f101e24dc46f8a831aba173c32686bd0d7e03141c2498d8cfe245614f88d796762bd43cc87d318ca02b46028aad145e2c247b58a7290971e64056467f853e19fc2f9c7970be519fe33f8b388f8f04cc59d477f9eb63b3a389c5710d531c44645467f8f1a0a7c304457188220a7c35487971662104414f86a90f2e19fa208c411053f15c4147871316d50a3e3e38edf0ae21ee41478f7516c20a7c568877f14fa0c6415880cf0f4602b492390d50c320e8c4448f94853f15c414791190e221dfc46b428f9e661c4488c884b0d16078c2b8829f15a21f1c3dc8a7d17260cf47678cc71f662a6c103831d012244e414792ef07de0d941bc90f7015a25cc15c83a3112a0bea425c571053e212c3e387b91e6a1dfc45dc7b9015a2bfc5c990b290971bbc88c429f991e160488c87110d1215c43e38b25053e1e8c8618c8f1dbe10e452b858916850a7e3dc87a3053e1f2664792fd19090a7e88c87111fa60ccc6638c8f0ac232143e38edf0ae21ee45c98ecf053e1f2488b83db189e011404c47c98182454c627839d079a044c592429fa2321c4414f47c79e661f1c19e8c948f8f15c43dc8f331f863b3c5b08a55139228447ba87c712e6260440f8e3307d51f1e2b891191422272452a8a7d16c21ee47998fc31d9e1f1c59290a11eea1f24568884b0ad61c4440788bb087215440708ca711af328c8bd48bb9a8244623e4c56b0e22064c18c87c8909729f42b58a55139228443888315066e2b440c987c981d622544078bef176615423e3d11901463cca2b8c7150ae22d043e38b931e651f1e38a857116822ccc3cf8f330fd632048bc477f8f3e1b2a2b8c7b90e2a1c4c5b2877f1eea15c44848c730e9a35f43e44571a2321c543898b650f7245b43e38edf0ae2181c90b875b1646141479947c9872e2cca3e3c7b90e2a1f1c54c804f0f921a8c79a47c98c0e3f1488c47c79e2a3cca3bfc7b922da3ccc19e87870ac2181c38a871316ca16042c38b231dbe485c3ad890b1212357c6398ff7261e35e23adc5cd0bfe185c3a788f712e635e2389c7910d972cd438a8b328d5347345af467f8e262cca30cc36b1af5178e05687ab23060d9488b910881731e6c05c45c186e22ffc45d455d8b9a3a022a1c0d300163b3226bc4330b0e11d423884d71b6114be5798b0515fe27c44d48a350b9a17542eb8af70f222c0c3cf8ad90a5e25cc4c08f1110523cfc5788585191e4ba43cd8f328a5f173457b9195112a173457b879f15b22b04930831522fe29b2296c28d18161da2278c5bf072216fc0ed82eb0b7e076c2e080590a5e19ba271c0590f6d13660cd801c891b497c533831d154510f619b8af4884329cc0678b088797393457a43818f720022130d17b015a465c03d8ca4832725cc4c08e35103d064649e8ac08273441c3a440cd8bce245201cc009072d00de8cf8191131a1e8c01b91bd027203344f987e90aba00e4818858718c20cac130852d1b162ef43bf93150f8e03ac0f48bef112a1a644c0923f0f7906463d18037237a0cf45fa89f282731e8c01b91bd0072212a066c7a3006e46f401c884b0f4600dc8de80cd1e4a3062066c7a3006e46f43e4852d13e61fa42e68d9f177900de2468c190aba00e46a187a30f9214b401b8697169a2814524923f019a25744b1895b12ca20ac4938c29121a2dd47088ffb0ba609844f7813904fa09e465685430d9504e61e589f30e9633ac414859b1f1103362ae8697091a390401c901f006e2ef42ae833502721df492c898d019a28ec8ec9049176103364c682610aba1a5c5a689f30072407c155869f006e2ef43e487a30a5a123460c83cb0daa024c04a84bf09f21da427284df20e228fc84a84210322064c066843d1abe211c3ae852907023cbc26c913501c2045a21ec55d13e61e8c4b9898116ee3fec1b2839d19890646246855d0d2e425451f8b4d0dbe292450287c90f4614b460c8c4507964a8440e88bd09c604540c8882909e225cc4c0843c89e3357c3ae85291e5e107a271c3cb13e61d2c622855d0d2e2d3436f8a491756235c278881d091a42543e48039247e28143d1852d1832186430e85d31212241c4148c73185210f65bb92e52035108670586a90b1e0e0209cc55d0d2e12344f74037891a1e8c3e4852d192230642b4855d007231141e589f30e96407c34b82ab169a292491f86df1c22021c4c08985062a32a44868e41006e0d943d284210bfe19fc5d5818f11ae0fbc27884bf147500de3d18039091a407c2ae86970f9214b46488b4d1c2226046548e4112fe31cc4f982ab0a761b543d58591070204e43b4908926162fac3a484df0b1e00dc2714139988a157434b8b4d0dbe0f2c524848d18321f243d1852d192238444bf8c730f56))) (q (ReplayFast.packedGroup 6 0x2dc21c2c32715050b2e165875c862f373c606818901fd0a7e5b88b6d0d4208ce5aa823319960a7a179c57908f214d44f3804f011601bc223846c853f2d545b9823321c62db436a8b0516e22c645e182f312e61a9c5508c830f3a0a7a179cb4919520bcc208423396aa2c145b68b49062e08cc1c28b1916e62dc45cb84119e761a6c3538b5f15422e1483490d8870b2cec5aa8233062e2dcc5b88b4919760e142d787a708f225cc5958ca9150620c47de9040870b0c5c3cd838484672d5418b8b3b178632ec3cd83c7095e2d5418b8bc30b222cec5b98b7116da4aac5aa866d0f3e14dc5b8922f0822082c11990de88232a0c298856120820c9c7da8de8878f19a41c2cd930e190c5e18b843317850c5e5b98b0516e22db46e182f3882a10cc6548d5f16922c6484e856f0a523cec34d80c10d4e2d7c5509085171a436214fc4d715dd09ae135815b00dd0956089801f01ee09543e486ef053e2d3c59a879f0f3622ea14fc0f705e60a7c3cd801f12c10bce12a801f0dde044c3e4896101ee1e7c297425580062cd400f825482273cc4089425580062cbc00184a88227007c19e8c5102261e1c2b0825500062f64709831705e61ecc3898870862f3a0c30780f7125e346c40789810f3a45c212ac33d18a2044c00f8ea101ee09544c0897f1abe22544078c73062e1c4439f83c71c2e0e1484b90a51d0602fc370879f0f4e02b48c585cd152629d418e917e870b0cf43c385610f360e121e3ca3b23250e169688e1301ee0e14060911706ca0de46cc8c36870b4b4470989811abe148c5844317867a1e1c2b08c511d421a24345843917e647043cd80c11c263a0c968854b0a462c1a12ac33d0f0e15847508c5101ee095438886890d1610e422d845f17e61af48e0879b01823a0c968879d0f8202b498683a3078e2b1212ac62d0709044e07b829f003e3a8419e825518c6013c84983170f3e02b420885c9214a044c4bf8ba1017e3c648c990d712d628ec1ed80bb17d211341728c310d26171c2c74411a12603dc14f838512fe044c470439796a61a8c5b54113905631cc861829f1c4a2ddc3d38365242e462c8c4911717a203041a78ebd0d46044c54643858f7a03da18bc0f7003e430c14f8e8325a2365459c425580063a0c86192d119da2ce200fc0f7072e09542088385067a314466384691c260c5c5c992d121263a0c8d2898112fe203c639857125e6007c7ec8d5101c2454c2a685e3165115c674192d11c262ce484991a5130225fc4078c731c2e36b48b08ace862f09541c2833d18a211a47098cc7072e104407b829f1e621e1c18b92d121263a0c6aa87bd0872116c4c0897f2292203c639854b0f4e2ca2234c38504aa0cf46638c51072e104407b829f00061e7c7988787015a0c5c6aa843908b645246ea846915aa2dac58b8a8116522d1c075851c88d315c42348a57151a29bc89385ef158511a65648a9314ea0ae41d18469063a48ca2b8cac522b20e8c4434317867a3e8c0ed83170cd21af425a870c870b09542b883970822013c12a80f7070a37e459c8f3125a20a7c74187bd12fe31cc5998dad166915c63cf8f3d0159104612a8411067a331c2e78bf10cd619a40ed8431084e40ec2b8806e8b9f0cf466387870be63554224845b0b9e19a22f9c33d1f46076c5c98787062e19a435e845f202643fa18bc33d198e10c4213903b00de035418b441184aa3cf4208425584aa177e3ee80f721ea02b212ac04f072e03dc3e48255053e2bd4001879f1bf214be0568dfb1302203c2978eae870b0e1459a44ef886211d21cbc793072d08b66f68563082a18541168e92896726144868981101e357c6f68563191213bc24f8f8b0bbe3aaa1cbc397015a3d0c00443978f2207fe7508af481ef03a407b81ff157a0e5c2c38433192a4b1c793870b08ea19c427f92de872f03dc0ff8abd01f24b820ffc46516e607fc5a48aa1160a374c19590390ac2161c56b925f15062cac58c8bc30562033c77b8f591d060dac1cb40f78c12290c59d88a701ee0f442f9446d896611b2389cbf312d50bce19e83bb05e6354438942f3867a0c3c7ec8bf30366161c40083db05e51c4e080924c8d7f2cec3c88bc28cff0ab403692ba8c5b1e6c741460983fe4af486f45cf8dee1be481d857181aa445a26bcda5157910463ce80ac81d3229c074438580062f72074c60901d207fe7988b0481d307fc55080e902661f1a074c1ff154203dc55e80e912e6357c5e190b7257e31420ffc0f7157a2db407489731abe1a8c5aa813317862c145b690b70d3a14145af40f796da07fc550887b01ee161c3168609026503de0ff8aa116da43cc59d8a8301d225cc44a879f01be2cac1c28315067a0ccc07b89b9176e2b5a1c2cb191506037c5958567142e17cc3c881ff009e03a44b9880f1abe49843c1909d0fe610543348d930e1a12d435e846f15ae10e469f41ffa26e1f1a074c1ff163203a42c28c5f160903a60ff8b190c1203a4099cc05192a1fcc1a0804f09ad03a65b68b55167604cc93340e581d203945cd41ff967607fc5a48b6716da40342f941ff870a4c1207bc0ad057207fc07b43858f462cec3cf8b05172643ba062c29f018a1f445828f31018b1c4c14f8bcb053e0e145828385053e1c442b8867f0f46031420890e30efe1c4c1a08c951786407458c909f12e6357c59d8d5d0f3e) (q (ReplayFast.packedGroup 6 0x1eac08686490c8f11ec32346498fda0b0c18a914d04a63d52323c2b30b9e02c40168c7306d61eac6be84a7028a237412c860705ee1dfc16a410d816231cc6be825906d61eac253802d027e173c17b82b3243a0c9416a847b17aa1dfc08645e394e606c458445b189f61fb405881bb18e60dac6be87ab0daa164472a876505521cbc2728037242619c4218806e853300ac2ce851b0b622082129c2ab14761cfc406414989f639543b68e5700c600d2058c2f705660dac16c802b027e173c4518c731afa1eac2538149053219440588253100a2f5442988dd0d72178a086cc731afa03dc45182b311ba043435c91d084a70bdc159836b18e635f41298d670dbe196453d425385ee0acc1b582d9114631cc6be825306be02bc7e8816f0f5605246ed8647064e3b5a323c0f7162a31cc6be86d519760a622f7c045003902c614c82f705660dac16c8c730f5605246be8ddb01ee173c451851b016217bc36f82531fa20d7c0b7812510a220dc06983271f3917be058851b0292164425380c10056201441c80d3064e3ee458a429985ee0acc1b582d918e61eac0a48d7d0056376c07b80370532146c05885ef01a60c9c7cd45ef98e60dac3d58d7d094e06542e788a3056620d441c884d100a1fec1298fd116aa150e1af83a702490a6617b82b306d60b6463987ab029235f4253802b1bb603dc2e788dd05320c9c0618a1516a23c6c8f44299856623746398d7d006e1ac417b836b05b21eac0a484a70f6600ac6ed813f032a03dc2e788a30586150c5a88a0516aa2f54192911504a63f447aa8d9106be2d2c05786490c8e1ffc401885310fa0a622a1cc7306d61eac0a48d7d094e00ac2e788a305661fec3e68805104a214c41c887d0a8617bc12147b3827e0dac17b8ddb01ee2da41adc32714f904fe1ad851318e60dac0ca87ab1afa129c48f85cf05ee0b0c3d987c7005a04fc1058325001211ec7ee413f8f661f1c6398d7d0dc20dac3d5891f1c5a228c09f47b386960b0c3d18c7301ee1d2c92d8b3686b731cc2e780f70f6627340ca874b162a3cfc43a884d10b22dc41b587ab1afa228c17b82b3000e1f2416c851b019217bc46e829906b51ece63981950e9635f4370891f06d638b43d588a30f8e1f7458c8007027f1f2409f912f0f66069c6ef88788f9300b46398d7d0dc20dac3d584a7123e38b42e788a305662014412814510a6219c43e88dd03921ecc05b87c88fbb1f1c0168c731afa1b841b587ab094e247c71685cf11460bdc15988591e7e2094426887510ce1ecc2f782d5064a072400587c9834e459a2f7cc7310b20dac3d58d7d11460acc28d80c911ba04940b785ee8f8f31cc1b581950f5635f4253891f1c5a173c45182f705660b0c6ed82d9062a0c94193802b02923d5440288251042214c41c887d0a86146c06488dd0bde0e7414c8a1d21b237fc7f98b5e85330e941d38299252117be8e88c030bde0a620b8c17123a11ece1b582b306b644bc13c81708b6316c446e477f8a363d4a39fc3f1210e4a02389ca15139a2e6a0cac79701ee2cdc0ca870d864e29ca35ecdb3166106563cb819518e635f417b8bdf0376368c59741958ca2065207bc0f70d7a06566398d7d0f2a00da0a2c25920ba051207bc0f7032a2cea35ec6bd01ef1e5c0ca80f718e61e8c161834b160a39343cd90ee8d7b31cc6d289b50e1a2b1c4fe836b032a1af459d87d1165a173c17b87a305664b442cd85990af62c6c53983190a722bd43e98c8115223ebc286871284634304118470d832a2cec639836b0e1a38b4389c79516651c3657a832b16691af617b8c730f0e0c5442d8d7c8bc70d641af816f1e3906560a081951f861af40a081950b0a0bdc6398aff1afa1b8436a8af919b2178a35ec19513220502246c2c3091a2a1c18c8a64832b065435e8af70fd230140a046bd98e635f436a86bd1dd20dac0a082f71bb60c5464a46bd98e60dac3d58d7d094e38ec0ca874b0b9e228c15980370d621af457c89bd0fd22f547e883a318422b2a35ecc731afa00dc358836b0f56129c71d81950282173c3fd860f136a2bd441288050fd221f441c86bd0386068c54846bd8a26228c17b836b0566376c16c854306320c8c35e46ef86324634503419598e60dac0ca8651227e43243cd8b34832b31cc1b586ef032a2cba377c1410f461ee4099414185ee31cc1b5869302821bbc3868f850e262d0c7168f868e270cac7c18ac88e1b1bbc0a0869318e60dac3d18b0b0e1a194479c470d98e60dac6be86d505ee2c3433581bb1bb60c543c187e911dd1bbe79881418d2631cc3d182c30696436c57882f718e60dac15986ef15fe38b40a046ef8fce1e0c18a8d1314d91a4e17b8c7306d60acc5848af50d261fac539861900be1af65638ff115211a4e3d192d11b4919663cd8a728c5b19ac01b45ef80fa04922e7ca350b9e28e42f78a59127a31cc52a836b1c5a29043cd8a508bdf29042f7860f98e635f43cd80368c131a5c44645ef8bde17ce1938a208bdf31cc6be86d505ee178e7748bde8b9f31cc6d282f70b2a29142e78a590bc6033c51045e386d60acc16a8a210646289476e8a348b9f0dac15981b11441171e8348a4c828b19640a245718866160c29a452f8f2e27f2200c4011e9d135e03680690b8912a64488bee88db1a6c5b644698d3e2a8222dce4d01ed104607b8aa1064a) (ReplayFast.packedGroup 6 0x7a425442998fd240e45108a3d0ace301451c421b822e28d410d8a2d067a02740508b932072267c6328a45144228f42c38a610b9a000c7098cf084370cac51a41dd884a14c208bc05300ea0154039805100e2045c6708299070a014c02a807100e601d4028811719c227143518a55042a11945228a5d197e07746308c05147a129c51c41dd8fd228d208bc20b022e077410d82eb14b21a243478cdd0e661cdc530891106a228f414d81dd0416045c10d82eb0d1e1a243888cdd0e6e1ccc530891106a228f452c881b07b629043cf8a3108521efc1ce8dfd146a25c45144429930232a44188a2087b729142e68c7923b90d4607e8c1d14810bae10a846526021a245228a5d14720bac06f8a3c8437082c73d8a5926020d420eec20b03ba295410d8f2106a312b400f421b83ba0e142198cbb1b263f0410d86bb14b1086e73d81dd889e28f408b820b0436296410a846501f2291452e930114720bac3458ee50366199c22c925d03b90bae2ca85630a0e1c443998db914c1086e10d844f147a439414dcd8f0ac2160c5228a210b9a3ae419483510bb1086e51c844f147a141c2b281171036112421c81bb013e026c14d8a2903b6074c03780d507b604ec4b1895b0852015c10d854f03c6038417543db862a0b9c1c48a3485d7112434589a319b90a6e2278a3d0a0e159421c81170376027c04d832509c6258c4ad84291852015c10d854f03c603843458c7b0e2229843df839d05f20c4c5164117853629643528a490536296408b8a2905d6297433684331472138c1ed895c89c740f451042eb853629643538a5500a601d402a807300a201c476c860e853713141c281171452014c03a805500e6014403889c505d628d414d9039070a027c0508a55018a1d4c1ed894485370e14514805300ea0154039805100e227141758a3509c6291451e84a7147213c4670893d053513c651e8a2909c629141c2805300ea0154039805100e2271417584a71cba28e2271c05300ea0154039805100e20e144e282eb146a027c050821514aa03143a989471abe1a8c524866d1f8631c420a8a211472386451e44a78ac616545d191f487b7173c1c9c4a714610bae03a807300e2015402886d50cd632fa08bc2eb14b2045c174833d1469045e1758a59022e158451a833d0f0d045e1758a59070a045c1c98a5508ca0f4452e439380a601d402a807300a201c44e2874b018a0e4a08bca2101820bac52c809b013a251c423811f022e0c5418e80e105ca28b451a8c4f07b61e0a1c9c09f01421d4c36a86d70cd62922175c05300aa01c4039807500a2183c17580c10b62026c04e8fa3062a1df44b28cb5023e28821c8c0db09e2138a175c62d14ba0bac1c883930d4a49e4524462d94420ca42d8838505d60d944b786d50c59183e3528ce08b631de435291c5149115c62b08a4514c2456c2e685811479150e075811c895b1ee487244a78f3e290223dc79d1461116e376835f018d1046366868a870b1e6c520435f8e5a1e6c36984ad1b023c0214dc6a314a90a663528a58844b15b451041bd8baa2c6a0d3cf0b053505be7f68616828b066c3178731217d0436152806e81ef01bc7478caa81d31e6c11240b1960a116c074407d826a22fa016c2f7032a02dc03e8411005a34dc541402d85ee0dac1598195016e01f420882d5018203dc5b88aa1243a2d541618009027e2db405881bb18e600b408687af0b3a15c458c410d8dba20ec5b3402d832a02dc17b80f716e201f4550921d16aa0dac05881bb18e600b46d187ae805b02c401682f7032a03dc05b8b7100fa2a8477185cf16760b0c004860706d60acc20882d5037a28747a980c905323eea03ec10d041602c401685cf114631cc1b582b31afa1eac12c84a7100a051442988dd02de01f400581a722c9090e4068063024b160c658410d832a02dc07b8b7105ee31cc1b587ab070a11ea05bc0b7024a31cc1b582530f560bdc16191fb1d1200140868646816f0494639836b04a61eac17b820b016e11ec0b8c32714d902de6398d7d06d61eac25380b104b200b42e788a3056620140a28853016d05be05888a323a2069c03e412581ee094c58040b791ba01f400581a70a860d6203ec0b118e635f412c836b0f56129c2e7802d104a21f44108865100a214c45182b30392351412180b7024a01f40b7817084a702c4016813f01ee173c45182f718e60dac159825316d229f40038d7d0f560c9c0d880cb0a720964253880510423d4c324885310ca3ef46a281c912b6069c614835f1c660492129c2530b62183c639836b0f461eac9688513000a082c6be84a70162096401685cf11460bdc1598a73165a0c9c06585391f7a2014410864912b6214c4328d450cb1183e6398d7d0daa02c40dd866b0c1d196661481c91c66474a324cc731afa0dac3d584a701620964016813f0b9e228c17b82b3064e032c40288251ea62f54429887d1f7a06fc121895b024a30a471945b198e603dc3d182531afa02c436a81bb168a3e1458a86c11f3646f2129c0f70c9229fc12980f706d602c40e18b5105ee0acc02f8b1506460b54060857084a703dc3248a7f0b621e8c161834b153a094c56983190cb1094e3f6833504a51966639836b056603dc32482f714fe0b540678b150cb21ebc2c880c11d3d196654e86d5101919262d8860705ee31cc1b587a30696)))) (q (q (ReplayFast.packedGroup 6 0x1ee408b8a250026296404d809d146a0d0403c8fc30f0e28842b0857101d60c6470f890a80f300d451e8ee114ba439451c8a410f3e28c41b583a31206288201ac01314b216040098a59022e28946598a34804b027405085b11812326a009c025148a014c02a807100e601d4028801319c21a5c52684a9013602741c28a3d089e00d451c856f0efa01e44b285c9196a18842af403580a60154038807300ea01440098ce10d2e29340128a45070a28f46e785c910be01e2012c05300aa01c4039807500a2004c67086a114aa1a5c52684a9022e2894281802514ba28d415587ed044a07844068a610e22337436a819b006a2884253877c804b014c02a807100e601d4028801319c21a8452a87e1022e28942f98a348027045c5128013190628a4254809b013a32ec51c8a210ae634ac0678cb88027004c52a84a9013e028436a829b149a0a143be896312ca252465a87530e22322c0128a3c850b0a14510429b80260d42142c5610ae61312009ca35022e289414287ed002608945304013850a0a6c51c80130dfe1c2c1cace8f033a049201ac95d12b631cc61487a91a461efa00cc7110eae00d431d85c90ac2309c3de40138fda045c51282ab0032078c0098a2d09523ff472a876f0e22255c3af8a31057235c214dc4a905361df42b98a208537045c512801903c6004c51684a9013602744ad8965174a32d451a90e51f2e28c47008a291442033c2b9811e850b28d452282850fc6297414d83851472117451e4285948a0e5452e8385147a0a14385829b147211462bc92c8853712a42b7859505363cea142ca45022e2894155839514ba13c41c28a3d003239547fe82850ede255c2718ce919ce288481d837b0aea28a42288a3089e31bf441f4395822e289437d8deb1a0a006408b8a25055639547fe89571bd629144cd8ce71e520e146748a3c872713ec72b8630804b150c5104019804a291400c8a4d17c628f41c2c56909e1009600c8a4d013e01d4039807100aa014405080530b9e29541ca87110726024c04886a114920e144e2874717c628f4304896312921d4c36c80248c1312a43be813b0ac213166c78a3887270e5400c8a4d072629443a087c28727173c52a83950e220064526809f01421a3c5e98a6107261d4c36c84c48727004c516894318522e841c945cf803229342e785eb99ba1a2a2e7c5cf0fda28d22e7c019149a31ec53085030952026c04e83950e2228d40cd8a21094e1df44ad8965185232d43de8543023a172451e80e1195d129e2b0856d0c72179c51e439580321a2c52642258a0637842f481e1101a0aac39c801d033617ac03186368033006451a40258f1a297200cc351003228c41128117144a288425480250efa158442f85730d2e291451c8a49101a1bfc085ce8f1f61009608b8a251442006451884a90ef2026c04e895d12b625946398c29196a243408580e1023a158442f8a450fda07844068503004a1c4436a8a610f4e0e543de410b94420274050810b148a217c30d861d0a8617242ca8a3d106628e2085ca21022e28943bc81e10e22129c2b68025021628f2253ca210a8628f43cc810b99b6298200cc01914ba1a6c52a84a7022e289400c8a5d0d3629541558013145a12a43bc877d10be1a5c5228a49101a30bc36a8a29144236342e780250216224c7698a60894f045c51282ab00ea01cc038805500a2014c4ae802d145230bc25340198c1e00644cd838f0c11183e3f183508c13045c512869b14aa0aac4d3883e8033004c51684a9022e289403a807300e2015402880530f1e1e344e28a610e422e8434d898114aa32a43f1877d0032217c52245f3901a0064380899a8a87004c51684a9013602742a143518d362952009c013146908963c98a5c8027004c51e822506a22914278c5b100f312a403c435180e201cc029807500a2015408b8a250be641a4446833506a2182452a8a5d05561fb4664880d0c1e4a02112c013044a28f2009c013148a217c08b8a25066a13c451484a9013602747708a5d08a21df45188965194e32d4310c0e124c5114625485cf1885004e038807300a601d402880550be6045c5128335116a22347708a5d0c1e045c5128d77061a0c2c07d80fd03f2004c00e84510afa155a307c5f309e228a408b8a25073a0ec41de8a3b14622984129869b12fe29547fd82ab0fda39543768a508c1317cc08b8a2506a2295437d880c8be7014c02a807100e601d40288ce1022e289434b8351149a29542e3c1fd2056405451d45b18b9a4392278c05300aa01c4039807500a2045c512833119c213c4304433186623eca278c11726062892254ca35095229542788117144a12a452a86a1149215de0ec83151f4513c6514831b06a228b2271d13b148112a625485f3145112a608b8a2514420c8451684a9149a12b60fe90151c3912a608b8a25062a01d4039807100aa01440298fb3094f1a5c67044298e6a38721edc417033a269c9894351822e289434d85c6843713f423a411780e201cc029807500a2015408b888d04361a7c52c42eb871642b214dc965121a47d2012ca590ada15cc51e8a390a0615dc2f2907117da3fac0bd802485330cbc310421b84362954038807300a601d40288055022e1a74446421b946a086c514829900e201cc029807500a2015408b888d0136027481c832b1442497c51e8a2d01d6) (q (ReplayFast.packedGroup 6 0x20e01a80130105138e009880489b7004c412406180260182262c013104112b60098baa8953004c40e44a7806a3aaa24ec013006a207a23dc013177d11de57b855d15e5119e1878e730615103629e8b0087ff45545754395a28e2d7a107cb7115d62d6c5a88ad30c7a083a1c2d27b15c90d462278d54850b1a9c54842438d3e2d620d1ce1b152503b691c8b248167254c04fc79315bd0276272876481372e947698ade80f325440ba407786b20d8409e80b280832a243538ae8807b00f401fce31151d00f609d8c3880771a5c5664035806a285401d803d13d20c844ee403d807600d450a89f1013a28244ee832920d2278201dc03b013a282401e89f91b9e172403c8a05089e00d450a803f12b630a44fe8797227628743de87111f4a010201ec03d140200fc4ad8057013500f601d8077013e00f44f0409f8076160c01a8a150346284404f86a11409027e6c7803a807f00d450a803b013a282404f89e101da28040d18a110d421df401f8a04834700ec2c189f1013a282415587ed0a06078466e819b04860616794863881db00d450a877d0aea277204fc035142a00ec35286a7140a284465d80790e2e1c2c04f8eb71401027e4f88395007501e601d845d13f1010635289e0807f10cc03c403d806a28543528a04807727c401d8041140900ee01d8a11006a1a8450a403b93ea00d450a89dd0ae600ec4f0809d141200f481e877d13ca0c8425689e8807b0274504803b13c2010404f8a01140a14bc50e89f5007e00f44ae895b18e62e9402b81851f3228347b18a1920d227a4668879313d9010601d89e113ea027450480ed12b62e9402b804117120612076c9f5006a28544ee85730076278481e877d0aee279204fc9f5006a28544ee85730076278404e8a09013e40f43be89e5064227a421481e0813f00ec4f089f5013a28244ad8057030a220c0f085e719b9010601e852f143a00fc4f48cd113da00ec4f080411c02027a020c03b13c214bc50e8035142a00fc01e8cd1063627b470089e4807727c401a8a150d4a28143538a1101da082c4fa89dd0ae61df404e8a09103600d450a8573007600f44ad896500ae32d40c2811b0082113c64580c113ca1a3c39b903b21d20b9c1978910830b00d450a89f90aca3fd208bccdd208d03b601a8a1506522772020c035142a00ec01e8573035d00d60208a01006a015c07689f90137026c08b4041830a010203bcb9f13f9010607689f9006a015c4fa8ff50ace277201ac0ed13f200ec01e884313e200d476e8b930b123f0c4f089e51efe27d44ee925f019e159c08d40358a5e28044f88a1d006a279419e8c63192a068c4fa403581da27e45008a1d0b9a27c4020803513ea158c74988f9113601dc62a8c23062a223a03bc01313ea238c07689f90a0e158c90f8a1d0b9a241c4b680771312010450c85951eda295c50985ff0f56185c24e8476834703b44fc85cd0082158c749880f130227c448387e90fbe284450c859514ae352c3a785fe806b03b44fc8a01143a173401f8041180a24f42c387df081a277401a89e8822f00f402085510b9a045a0c2cfc313e103b604e80df141102760768a15013a045a050c5f72391027614280a113d2277419081a3140206141908697140a00fc01e8041013a28346568929113633445f789ed13ca38044f8409d813a27e42be86ed1b1e320c4fa89e50ae60ffa0d1c185007e1a5c50280a113d200f40d18bef06a227920d1c041007e1a5c50288971136249c4b38cad0efa28342b78384814306144ee80a113ca1a5c1ff8a050ac215cc0d143ff864e00fc01d803d00821a5c6958a0512c625944938cb50d3632b408d8a11141a033c1c2c6ed197627d21a8c2f513e1028619880a085eb0cec60f829b83b20e244cb42858d3628420d1cd8f13e9061634f89e081db03b408bc52f143903b608b80ed0f72278404e89f90d3a28445f38009015a1e7c4fe41178ce627f4001809d13f231bc19e89f081db02744fc867301da000c4fe40ed8af632cc4f8409d813a27f204fc88f13c9027604e8a1501da28042b48797143a010401e85cd0aa200fc04f40ed813a28543cb8a1d0a7600fc02080ed13ea159404f8ff481db027450a8b9f01431a5c502409d8ce6000c04e85850b4e028450886951f622812050c991000502763cb8a1d007e010404e809f91ea249c656879b141902763cb8a1d1402173401e80410aa2026e2b589dc80f3158403c89f90aca15a44fa907d140101e62278c8b08d6136c8e740758ac23132039c01300ae06140768c29109e1f0441e82f51eb901c66a78aae80ab2cd42328b3680a72e8405f87bc80a336941b589731112359a01ac56b1c5100a62ce8e96804b004c014864f0099004e029805100aa01c4039807500262964012888d1482000c01a8585173e026c03c4035802629640128a41000643945108035147a01c4039805300ea014402a888d022e289452285b10ad6456c4838c291a961c6c52a81a31469026e0098be514b101e6670869514a9009687287b9022e28940098a59006a28f403c8a2918664bb42b08a55013629142b885b1004a241c1ce8c2920b2204c5168a51074611ea04dc01314b2045c512807908ce28a203cc117144a004c52c8079145a321c2c4801314b2045c5128079145a321c2b08035147a439452283ff004901e601a8a3d21ca) (ReplayFast.packedGroup 6 0x373c3118d72872f0e5c54f8f151605235e85c8ed2872f0da41cb48c9916a1bf6001843c86d322d41b4858105be2c0a06cc0df01b10da6464821506d2232407c8abb2602442c58b86fd15aa2ca445a8b47214a423446b8a81186e35fc77b48d7a5ce232645a93010dfa2b545948b73003e2a040758b031e622d1c03388f1101e30d44c08c9b224238043cf92d124411bf645a836916061a5619b832b20d2325400f4369916a2c0c16f858725890b7e7988dd319660b7a145c28b252908260d9820884a72e741f9415d8dfa0da201cc06f20760574173401b80721a5400d88b504a601c489b801e917702444888f6484a700e445a8e830f3e02b405388c90d2a02c425b88d708ee094c4bf8ef9017e45bc45a80b11d061e7c056869500f5006e34a801b11751a5601c847711761ee474180a70f3e0f4470380ac807311dc01c8bf70f4622d405881330037232400d403980aa11dc78a80388037006c84b4381870202b200dc4b70d2a428c3dc8e8300361a8c472487790ee15a2473c0c901a21c4a01cc7970071239654988bf151d23863cf805491af2d0445f8b2291931e6c3ca8e82917f173445dc0b1116b1e5c02a48b19a66355a21ac435188d200e6e7844f0be241e23f5c6a1165d1f7e41a86a124311f3e74889da8ac71a5c59f451d889a13e423944d38d2e2cba246ca91022301547468b36818b3ad402ac11115220314597877912c21a6459a805516622ce424683d115591236062811112c22cd421e8a91165e1f3c53991b9062a40c46308e130fa21de402a92d116122cb40e18af518761e6450f8d96887b044406281ff165a258410a8b3483ff2bd40518b09087a24f459a41138e3a15a2051c111018a1de40ff80c5022226fc0518b1b0c0e3a0c28992d102262b1c2468aad1dee29ca246c5130226044454880c5091a2cba051c0a315e912364e79080814703145979039166a1a540518b308227044c57a833718a110f6062811112c10f2e6af880f1005044e21e811283ff258402a41138a261e0c0ff80e10222031457a80b10fd2329c089826083ff29cc0588b1b0ac6181c74185131c26031459789b51a4a23c44078c3518e6242c4c08e9909a607fc59c92d11af2284c2d886bb0f5507fe58d877900aa147474d411195ea3e9c0ff811125a23b7457a411182222c240ffcaf506821de46938786822329cc2468aad022207fc59c4111891a2ab419f811118d22bd2088c48d155a30cc2c08b1b0b122cb408880c5165e3a0c1e58b3125da2cd4349c6e118961e9a1e5c0c5165e1a541e58b34891b123459c8fa715e9123624689a1163631441a08af4891b357c4b983cb018a2cbc8368b34818b19442468af50fa61f7c3f487eb01622ce459a8b2d11622c2496880c50d2632cc1a08e010ac22ab46288a7316363a0c4d084b30f7a30d43adc9090eb51a4e2468af511621fa43e9801e818b2bd4349833d18a2123457a87df0fd622c49688b390fa602c43f48e830226334c0ec83652076366472c80c48d2702b42468af50fbe1fac45892d116122cb459c87d301622ab46d2869312e625b4478897f1abe22d458d8e831c26158c4d08d25189220f46498a2b1f16130245acaf518a6123457a87d318f922c62468af50fbe1fa43e987eb026512362468af4837b06f42a1484b8f72379a246c8b1190230146308a731636319450f8aad158e12343c682b116121f4459c92d111d60dac42548b19902318c6108aad158e29cc7988b2d001202b43c98c0518c22c249688b1b1d063bda450c68b1b69226634d8b36812b025404885fc90d721ac21a808e912f0c745da48919a3e14da447c31d22fe35bc77c487b93364c422aacc8b1b9e303439a855490f339fc058487182f60fba42fc5c90b1e3a0a42dc0fb1fb1214e46484a890a3022c299484da5be42ba423c0630a6d210e66a8cdd1fa6007241fc4b90cce42ba416c0c51059072e0e582a5045d20de53c856d164120d653b856d163d17de0a585f6906700dc3d3482d9cfa2d8a414d14d182d209625387c090470ffc45b48218f4e376440fc6df0dba12a240ec9592135201e0aa8345055d20167438a9d246e2b4a401c90d04590b7e099801e846f0b8c16f8236802f0cf476e801704a91c4e2b884a886f7150c254407386f60fc201ac03500e5004e00987129003004c5ea47ff80263a8a259c0350965039601a801301c91ff601a80131a1d064e01a801303250a5e01a8013052d08d601a82348ff300d448247f5806a49123f3c013006a31623f0c0350026489a006c035002600323eec03500262ea23e4c03500263d9a3e3c0131e7d1ece00992a08983004c26045a5806a16923bfc0351d651d7e00980351b89168e00985a28e9f004c7f34741806a356a39fc013006a228239cc013006a239238bc013006a344236bc0351e351b4e01a801312f11ade01a80130d6d051e00981468d77004c80d4671802640621d6c01307591836009860c8cb300d47b0464f806a3bd2324c0351edd191e01a80131e8d18b600980351e95188601a80131f9d183e01a801311e5182600980351d8917de0098f528be700d40098dee8b9f00d444c44ed806a13b22d8c0351f8d004601a80108af700d43fc4577806a1ff22b8c0350fe915a601a80131731157601a80131059150e0098035105114be01a8013100d13c601a80131045))) (q (q (ReplayFast.packedGroup 6 0x1c1437a80590b7e14dc06d80d704d605543c684110e3a31041a487b122720ee41fa441188ba363c2c38cbb060e01642198d930b7e14dc06d88050e0a19b40dd8411154e1e4c52987468823036c13587b1100d0c1e6c7804f09aa161c83e84331b2619b465d841103a61d6c3ca86ab0d9a1fbc06d853700c605640a982e71ef21a2c1839073207e0fd41a344d5a0fa10cc65d92d9245e135487f475b886619b40e98d9319763f043c585371c2a48bc04544118866364c3368cbb1d8e3b9c2088fc10f162242208c41119750b7e5758aef154a2bb45738add14d62b844d282de8e8f030487682d70f9e2f1492b43cf879e41ec0be868b05263254219866d197641f436687c50e8e16ac38587550eb21d6c29b826b07f210323adc15f2462103238ec9c30866364c3368cbb03fa080c763804f17b6036c04592cf00dd1aee22780fd01f6109c8ae84128d471df44ae8c3503a619b433584150daa14944b780c106ca371a349c72d0ed1195e15584ab011d064615583f103e63ff40be8cdc82671a4c7d585b10322195c54386a303221d2c3d1800302662b0a0c8cad108ca2b54001819115851a8e3518aca8caf195c5688e4d1581195e2d8874b00062b0c3d18693192a30141a086568d273dcc0018ac31f862b02341cf93073d195e7d587f28b633d0456a44a1921625cc4c08df70c2a1e9c3d585b109421aea103cb6f255e2b5204ac7330d1641cc103809520b5162618a8fb30dc516064da8b090b3a12b20d4c59f0b3a0bdc61a852505ae0b5428f81a906e2377c262456b80aa2cdc5848573019e30d419385230b3e16745098c73136a247c69584ad12ca215c65a856b004a3bea2b5c055175d159e2b980cf064e0bdc61a85230b3a149416488dd0a3e107a2a5c02d06364a8a282c9b30e621d92216c57d085911ee22d872d0a5910b62278d59241a03ec2ad438192ba04fc556434394e62b7c190917f07460ae407387fc867f1f54151875903010a66216829886730ac430541d78866160c281832b08ea075c027432b8b06042a16fcfbd064e25744b2896f010e31cc71f890d06e21c943918715010a1d02147c965121a256c6148868846b0cbc28084fb147606da100c5731c8507fe865841682831fb41558ea51ff903e65ba872316ad03760eb86c081b302e406c80f915e60b0c0018af1028240c464a80b115ee0d0c06e87b48283000c57890310b0e2bdc1618c870012037405640858b32021207cc00315e22bec2c380f9190e2a2c6c7927081f302e40018af101b240c457d80b115ee325418a8ac1056222fc4d48a6d0ad603ac21d80f91302225440780e717de346c6ba850f08f503e60018af114da15ac56088bf13521c9c41e87bd1c6a150c9808af901f231cc71d91f10ff612a207cc0eb112623c45f786831ced03763cf81fe81b321e43d1800315e202e43dc81331b4d02e605c858517ca4c046d340b9a23a000e3d1851300061f44058858901b22f9400f82df190e02e402a879f015a037448b897f02822a9a06ec79b051d036600182150f46144c00187d10b1202e407c8aa70f46144c00187d10b1202e447080f9230a02b406c8a6d15fe0acc0678af9190e1b8406e899281f33cc400140d9815a01ec05840b998660952001c8b50005028e1008be0800702e406c832b0a26028c001879f026a02b48b780088173144c46480d90f46144c05880f9003e02e402a40f98f460ce40fe878320ce1fca06cc5131192144c05880d901f21e8c12a88e1070103e606c8513026a037e00488e101590366470832b0a2602b406c85670145036619580d901623e144b98d5f0a2605044bf82c30b2a006c5038dd12459036606c851301620cac02a80030f3e02b406f801b212603e47268135154d03e62ca82350a0e03e45348e6314ee0ae432b897e846b2c945628b1f140e1b8492740f98b2a03e45688693159503e65038bfb1d4d036628982351c9a036402a800301f22a9a06cc513067e036402a433f85860cac2ca833e846b1e8c1958595046a1fcc6308d61067f006c7eb4235865602c43d182df068215842c0801b0a261e8c25991ab046a0cfa259cc1f170a10c481d433f94ce2aac55181ed11e23a9a11ac6510b2a08d45348ac5096607b43ad8d4a846b19442ca8235019e034453884b303da352c71a883d12121c742e78616846b165419f8a710a0e08d46ae433f8562165477b831912be26c41cf890b130237dc1b8883d0fe90cae28987a306561fa419f8aaf116a29d45e088ef15920ac418c8af705be152c282856119ea006c6b2839700ae3a9a477c7e90656144c45a801f0f463fc447787f2867f22d43f4832b0a261e8c12a8d6103b20cfc60f87f3126640ea477d0690a951fa602a832b0f461e5c058851301710cae289832b0dfb01542b3c0df00050cae2a580550a26359400d8b1d0f2e1e7c09a80ad155e05044788af7212629d468d832b1591152e28988c8887b0dbc304439791c6221476a43698f2210f2130cb03116a09841cb86fd026a2aec58b836916a61fa45408c61019e2ca48858567042a42944778a9f223e0c8c2a582b31a91152e16b888500ae22dc2a59005247923be7268261872e015445a8b7306d202e63cf80b904aa09821e5c98107962612472c83d0ad11bf645a86fd072f0e5c49e8b028c471b4c2544245848a150c8ef40a5814a) (ReplayFast.packedGroup 6 0xc2c1ce8a3b19361f0458d85c920e102461718111065e39e40458425091a21340ed881b05e6092451d821b208a40fc0488d5106210926222847e84370cbc51d83ef25de05ec8ec4111865e39e4548821b05ca092442681108493160c2da8055166e08cc0e98e8c8437013c81d8583085e086a118c08f0b6a08d43f689c70c6208c41ec8d77046709744284231811e0aac1f88a3b07a646b2115cf110a861f1a114c055166e08a4548832914e508a602a8b370452089c5634229843e08a45978af503b245a402a8b3720d20a6c35e4229843e0c5402a8b370d2e2cc4114897d158d08a602a8b37044f0c84539421f80aa2cdc3868aac84271e7456f420d80aa2cdc548883114e5042e02a8b3716361df409d856113b6042c58441a980aa2cdc58d876f0eca06a43998b310d3e2a441558af483531dbc3b2828909ca00740bf818b0b921c4459d8d9906ca2bd402a8b3707e60c5409d8cbb16110686596815b80aa3eb459b415985661d2c02a8b370d361b4459880230bc505564ae8c7310b2144c16482d102aa16742c0881714e626d402a8b3712ba31cc42c84c5117a2bd416882c912ca32d461a81590a4a10042b34159805a2b7c3078a91009a3dec97c415592ba31cc42c82f7186a26d43d385230a523e3c28484a5098a22f420f415392ba0bdc61a851302a61e94210920705ad054e4ae82f70a26108416d41299662257417b8c730562046c094837117fe0b4a094caf5025207ac4da8055166e2cec4ad8c29174a196c158895d18e621644b28cb50a2619ec33b87bf116e0be4338864f084229cc08c8b751bad04a64da8055166e2cec34f8a9112b630a45d282b11f52196c4ae8c7310b2258c4938c3517de03cc3938b75099a1a5c34d8b2d195a2cbc59a87ed16660aac376868681e7144c2a1856909e212a42c08841136e1e9c7a284a51b7e03ca08dc055166e15cc53940db80aa4b4a04cc055113102563be895b192626dc1bd406585621df44ad8ba518523ea44ae82f718e623742e0885905fe0bf40328a71136e1504306808080cb1df44b28cb512ba0bdc15880cf18da346408d820d0351003e01180b116e22c6455e8d331676019450b800e80cb2b5c1588c8b089e1a3c0f182912276157c07082ff0f22224c6f4802d16e5003e56b8a83165603ac55e80cf01622dc42b982b11a6619cc1cb8ba500ae42f417f833924de05ac2a781770aba21b44628441001e0ff40f8821300c9008e65d84330daa117483e8d8f0ac2161c0118b852286026437a86f901b6056406b8fb9012a0e743ca8154812b056406d8cbb0046026437c80950dda1bd42198b851b1e161c2b0907d08ba19b436a81290fde054a0acccbb01321bb4219922f0d9e089a0a9d14301ae3ee40ac815502b61e744dc41298f2a026206dc099004632ec3668ca28133008c8a18433170a363c2c3856120fa117433681bb1b2632ec36a865102523f047dc80c11e9a026406d80d722a61e6470a927910be08cc0a9870302ae0d940d08b6f11622aea0d0c7a912da30a43de882d1a6625ba0abc24906c5054e6c785870866008c5c28d93197604a47e08fb92286036c06b9279013238543cf865120fa1e64119845d1e9a217c2b0839d0f8226046548157209a328c0a98b3682af11746c785870132036c3cc865120fa04a42198d93004632ec7e08fb92286035c93c82331c2a2e147a6885f073a1f044c088950fde01bc33686d50126113496a81a1171608ac1149113063e342c72740db8866008c094866d08921354110868e8133008c65d84331b2604a47e08fb92286036c0ab82311b1e10cc0118b851976364c0948fc11f723d3406085870ac21b5470a92790b1e1e843e283c91d1602641e0821f1605089e01184330cda112426a82210d21055e0118cbb0866364c0948fc11f72450c0ab80db80d61e2c06b879101b648ba0abcd8f0866008c5c28cbb1b2604a47e08fb91e9a03042c3856120fa117433686d51c2a49e460d839b0e06055c3cb8b39043f087c4b989de843f32a40da8d33166d06d63be92b282b70fcc11383f482af1e843f7858f140639bc7b2840d043e0fca0aac5910b663a0c6cd82070f4e25cc4b6889518521f0485e41539a661df2094ccbb00461c2c04a8d8f0b0e10cc5c286fb0b56450c2b0845d1b261b5412487cb020604a40a9844901ae049c67f8fb91ef2294c2c885b301c239940c387a10e661a2c7d5905b03c62dfc17f8893113631cc4b387ad040d054e01184330cda32ec344868f0eae392a094c79f01b648bc06b812d1ef2061c1b1410399ba026206dc0f1092102560ad80631f71008e6c785870ac241f422e84330cda06ec65d86d502aa1bec38586ed04d6008c0e981b50366040c1a28c7b202a02543cf83cf228a17ec094836302ae063204ac00921be45ac16f402384d6055422e907d1b1e161c2198ee719761c2c06d853700c60b9c1a3809502a6471c37686fb1b2609240118f790f4204141da838284d732ec0aa870b08661c74146826b0e66494c773868919ca007406d844919fd0a3665d81550dda1c2c37d84331b261c741358ee701b6471c29b87a102a609241c18305078a17aa124c28d049109ae65d81550e16363c2c384330cda074c1018d0306921a2c80a801d147606643aa875911fa211c1fa41559b1e013c2c384331b2619b465d84d5060e)) (q (ReplayFast.packedGroup 6 0xe8c77c8d350d360bac4c0897f06ca222445182d30d4209da0d3c12d0f1e2ce2096c12d013609ca096c055166e1d2c04d8aad136a2ccc36c813f037a1b2c4ae896312b631cc41589491852247c7168dad1ac6204c1b9818104f2069c2ce8b090b22160c09641a782ee12a425685431102130c35381a683031b14363864b09321324429847c827f03cc09f8b3a825b2ccc02a8b370302026c55681bd0d3625744ad8965166230a465a88130b9218cc0c7829b0d4204b214dca730452015459b8b09084215ac2b981191f9a4b5a0c0c181037909ce14d81bc844740cc2b441bd80aa2cdc114874b0d360c120c0c22303022cec02a8b37167213a43a5809b155a25744b1895b18e62524614891f01322cc416f8b330d961b646b188130ea61a9c2e4817704e6069c44181bd10fd0b7e1118b3901360a6e1c08212830303cc09fc7d90302015459b874b0d3604fc3538b3103f62a42111c78d01e62cec11182e900aa2cdc3f282df07ea0674317806f0f6e1c1c3f542238e96015459b829b0fca03cc17482df021a088c45042e989fa266a14dc09b050f1e4c67c410d8fca266c60083f1033a0432079c055166e026c556870d01e60ba40798055166e0a6c59c809b0e961a6c59882f307022b7c27b82d081e70bf4143829b1676015459b80f3166a1a6c17c830585e62cc217ec055166e0a1c59d829b16720e7404d8aad0c0e1fb459a869b16620bcc4ae895b070230a45d28adf0f7e1f0464f83b10e3e2b1c15881751a7a0bec2ae87fd10da151446e81ad144d0bce02a82f3166d0be602a8b3716720e7404d8aad0c0e256c1c08c29174a2b7c3df83b10e3e2b1c15881751a7a27ac3fe40f381e61db214dc0f30fca0a6c17c876d16690be61438b3b073a0a6602a8b370e961a6c598829912b60bce3be86d10ac2322c6c7915e85d7015459b806b0b761edc02c87ea85370a1c59d839d09ee28ec563829b05d3140c59a42df8b7612d43db429b80aa2cdc34d829b16610b461d990028537026c55682b11d361c544c78d34850f03cc1ce809b155a0ef41db83c1077e365c56f801d0f1a2b1c3ec809b155a2ce40ca889305f6078c27b876d027f015459b88a1166903ce14380f3027e0f0427b801c827f03cc1ce8055166e026c5568b3b0a062cd414d8f090f26358c34d8adf19f2260459882b3027d0a6e02a8b3701e6140c59a829b050e026c5568b390d362cc41358ca3158e13dc6458023003a2c6c58483b50a962b7a14dc0f30a06089602a8e6c81e7015459b822501e61b4214ccc291ac63a6a079c225166a0e7402a8b3701362ab40798b391e121e4c800871515be1a6c3df82b300f62cc44c0813f99461a2c44a8c77158d03ce1128b3507be0a1c1f0809b155a015459b80f3076e17a456f8639027e158462140f380aa2cdc1128b3507be0a1c1f0839d01362ab459d826b054a03cc0c583b50c722b7c2b083810ef903ce02a8b370d362cc46518ac7003a12fc0798981112a32a469e877d021603842b083090ab103ce1588055166e26d481987c10b9218e431b85611d1e1df4584895d12b630d46398ba5123e216469e817501e509ae02a8b37050a2cd2112c225050e17a41848b1b0b920aac1ce8b3b0f8230ac106422585562a441ef83dd07c2015459b809b155a18e431b85611a42164459c8eeb12ba31cc6f187a682372c6c5638055044a2cda04dc055166e046c548809b1de1089653982dd1c5e396a04dc11b01b62cd43f6809b16760a643998225054606041ee83d705ca2444345422581b62cd404d8b3b0e6609aa08dc0db166a1fb404d82251675026e04d8ac701b62cd411a832f0fda015459b811b15221a7c3528b31165e206c66b8103051b0eec0db411b81b62cd402a8b37055609ac2148b3105ea134a04dc0db166a08a402a8b3701362604654877d0ac2046c58481b3152216e4406870b011a09220d9c055166e1a7c3528b31025b008c597409b81b62cd43f68055166e026c38887bd0f7e2e842e4839d15be0de40ab8a910d3e04b459887591d8633720abc2ab06760fc2096c37901b62cd43f681b30f46015459b8a910d3e1a945988b2f0a0633743968cbb009e066c40d866b0bea4b6431b85c503a604b40ab409b85de036c59a87ed036608a402a8b3704d60aac1518a910d3e1a945988b2f0a06008c8e28c8b009e1d9440d8b090efa0b7470992d90e161bb481d895b01361a8c4c5812d1c7a0f741c1426b81b6381459a40db81b62cbc02a8b370d4e4ab454841b3967209ac0d98b2f07160b9419d8289818a2a42135cb3903662cbc02a8b371cce06cc5978055166e3a541c591e703aa0f6a0d9c7e50c0e015459b90010366076c0ec841715224c4c37d8eda83671e4c1c58055166e3f7c17582e507222b1c18a833b16122a4453981b312b6080212ec2f5152106ce56f8ba51852015459b834305723ea2088c055166e08a43be8ca90f4626d459692d1094102465398055166e08a40888b2d0aea1df44ae8c73065e024417282e9215e0d9421787a90f561b542c884790366022c33786d5165e00dc370848523c62cd20d9c32f0366119a124c4d3166106ce36a8055166e080c598866f09a5024602a8b370452044459685750efa257463980911ffe0d9481d87ab085e3f2a048c055166e08a40888b2d0aea1df44ad8c29065e02440d988e91676) (ReplayFast.packedGroup 6 0xe43db411b8216015459b80190206276c58d82c3165a2ce4114877d12b630a408d80a316763a0c64d8111073a4164048411b80aa2cdc00c810313b62ce4114877d12ba042c58d8b2d0236008c0f68b088237040c08580db166a0b7402a8b370032276c59c82290efa256c02b8ba51852257463986b116362cb459788330d4a35149688a9106ca0cec04681910fae2cec7418c9b010e32340f1811a82b71b7c1b6896e82631b4c5d0410382060bbc0d081bd026200645968055166e06a40ad8b3904521df44ae8c7303ba2a440d986a516122cbc6bc86d50d1e49246aa41dd837a040c35881310352056c59c805500322cdc11481a10efa2574639833b096620cc2aa92d0834300640d0415b83521e4c56f81dd0e662cec1d1815a83bb1a240d4415b80aa2cdc00c8b2d02b61c443df89811952089c3be41bd81b62cd2098c44f02172cc402a8131166d040e563810b020606f40d4832f08aa114c101820520ae01148ec41bd82162b1c02a8b37166a09ac0fe8db48207015459b8103166204c60d48db28207042c5638055166e35640fe80db040a2a4459a86a5165e040c35d8d6d189d042e563810b034e41bc59a8a3b0352115409841a980aa2cdc59886970d3e097459741a7865e0c2a0cac055166e08a43be4159850206f203ac22900aa2cdc3be85610d2e01d2062c01900aa2cdc6e789da80430ae41d1822900aa2cdc00c8b2d136a254c010877d0ba617444ad8c29174a3ea43f087168147212c00c878d1672015459b80c50146276c114877d12ba06545568af500aa1e3459c8229018a028c58d85c9166e0ef4627902b01c202440408b08818b08a43c6815903fa2a4400c8b2d00aa2cdc0d3895d1e7603120d3c019167205640fe879915be2cb46398195155a2bd41de80910f2a416c5848b33201a2cd20acc15918f62cd20acc79915be2bd43c688e916722ab41b581588283086433541198dfe1b02062c1b31611026e0ee885080eb363c59740598ece189c3b4401995ea006459a8055166e01d459d80c500b21724388809b155a046458d87bd130232a409f86a10efa04ec59785611b1e2c2208cc01900b203141848291166a042e02a8b370d362f8c598407580b2006459a80c500aa2cdc2f487451b69016600c8b3500aa2cdc6da805916761f6400c8b35018a015459b809b155a1d0c3a2873d003a40046f38b3303362ce4159802d06d61b64114899312ba25bc06086a10ac22cbc31a89010422135c085405980b201d459c405980b2006459a8055166e026c55687e514e60c9c08c87b710f60d941bf8adf056606c458484350449046602a8b3701362ab40a08a73064e063c2c885b70c562c24210903d0ae6259468c8cb51c263f3408c41418032026c14387e500aa2cdc062871101362ab40a085b7082e2c241c682a514e60fd481e839d185905063f2805910f613f431b405980aa2cdc04d8aad02821c3403a8b390032015459b877d0da2158467e8058828301d459c8019166a015459b895b18521a6c5988019018a1c4404d879315be33e45d09069158d01d600c8b3500aa2cdc04d8aad0d4e1a6c3688a91166241a444180231612384c563822900aa2cdc4da82dd2202019200cc0c50fda01d43ab81a91672069c2c88019028218da00cc0c500322cec39d85e88033031403a81a91672069c2c882290fda015459b8141003106a63ab87590fda1c044d3899b0b7a06741fa86370526062c272801c834f08a406280750eae1d6436a87ed00aa2cdc3d3897319521df42b081410c764b2c31c80631e5249fc1fa414180ea031402a8b37033a066c3858cdd049101d63f680c501362ab402a8b37101a2a4419281a70b221a7c0d98b31161233740cd81ff028201d42108d188283015459b8141167203144068a910d3e2cc43998b3b0d4a2cbc0d385910a061fb438885c91cd61ef461581a883ff3d2470941a78a061fb4539880d15220314388809b155a015459b869f03662cc4584873319ba15cc59d819b0c6e45f4695414180aa2cdc4068a910fda05048b187b7071e1a9493c8b2e8283140c3f68675082d04b63f68e4510f504361558cc881e70ac47d440c5821a2cd406280f316661bb409640f381e604b60868809166903ce079810d166a069c0628141152204b459c82290fda015459b809b155a26d436a870b026e06741fa833f16761a7c0d98b311612322c96b8b1b0aca08344db896f12ba256c1b88c73105630a402b884f095212b43d38a2b0da615a43de87bf037b09e40c040c5818a2cba0d3c10d166a140c0968b390452043459a87ed00aa2cdc04d8aad034e1b5403180c5165e1c2c0ce837d0c762b7c2b08fb4818b043459a80c503c22a420d3c10d166a1fb43b2412d821a2cd40968b2f0df626ea096c0f3021a2cd409687ed034e06f44dd86290ec60fd20dec1a7021a2cd43f680f300aa2cdc0ff87b7134e06741fa82ab1d29069e0868b351336140438083e8825b1fb4096899b0b761404380863707ce1daa096c7ed025a26ec4d387631c4104b63f681ff0f6e484c4d3410d825a2ce43c9810d0136087a09fc0550e1a2cda086c055166e0a140968b392456043419a8ac715be04b459c83a305310436105809b155a069c0968b390fca03cc086813f037a2b1c02a8b37194636d2112c74b044906f656f82b316661d2c02a8b370d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c05380b12302325418a8333026626e415c8afd0e4230f469a413580062bc203ec0190f2e1e440c48135014a01f412a41898312006405287970f221fcc6024129805a04a20c4c46507a209820bfc02d12fd03a657b80a59ee6000c578858517ca029483e80e9003102962c2878702fe238405687d101620ccc0998aff014a2bcc5458a6d111e24e205cc79b003102960bf8f27017202946d3417f8fa2177a05ccf73004602e20aac9810326352a0a9c8770481050e088807e827f16cc00c412984c2046e3c8801882231e5c00c410b89760f4a059c79f0031027e3ce91a4813302b4575407f81622dc203bc77d0aea2a0a03ac4ad202101566978e228033006457a401180222172010d2430839006602a8b3700422ab403a8b3100ee2ce4114809f01321df44ae802d1bce0084556805500322cdc11480751662027c04c877d12b62e9461487b901662cd403f883d01e63a0c56380db908603f4754407f80322cb402a807716722cdc11480751662027c04c877d12ba31cc0108aad01b638ec4da8b33010a025c03088db0f7202cc2568965121a256c614810b00fe174c0b48fc8821703142e8856881b7008455680771672015459b822900ea2cc404f80990efa25740168212816701dc59c805500322cdc11480751662027c04c877d12ba31cc5968e0f00ea2cc400c80b3165a2cec2e98077167200845568055166e08a404f80990efa2574639891f12b630a47df8e3b005a2b7c4da84ad0ad240cc06d8ac68167015400c8b37045201d4598809f01321df45968b3b12ca24344ad8c290f7a02cc0b487510c3502ce02a801900ee2ce459b822900ea2cc404f80990efa256c6148b3b107a0084556895d18e6247c5968e3b12ca24344da80b309da12b42cc86148167015400c8b37045201d4598809f01321df44ad8c29165a2cec7df88e4813f02cc59d8021155a01dc59c805500322cdc114809f0bf2276c3be895d005a379a059c0b3013e062c2e4801900ee2ce403a8b3100422ab43dc85fb02162b7c016800512fe354c742410b80321ee42fd8077013e06240b185c9167201d45988021155a2cb44da879d166603140948194818b25744ad8c73185212743de40b3965e027c0c4818b0b92015400c8077167201d45988021155a2cb459b89b50d4a1b445488703158e29cc7de895d12b632a40168c2915be1e6459d85fb0f7a3e640c98b32813f006404f860100ea4304598409f80ea2cc404f8be10e8a322a04fc019261617f427080750d122cc203bc075166203140858b1b0f1a2cec03b8055166e008455681110236062c0c4813f013e354c56380b302531584227855a813f1e340108019013d046e03a8b31018a1e3400c90c10c010446062878d00aa2cdc00c8b2f044a2cd43f181110c023a541558e5682231f8c062878d167601dc02a8b3700422ab400c8b2d031605fc09f828905563ca41fb8a7306fe0cd42ba8adf12a62b1a085c0c5003214ec3c685fa82070e7481540db80660a12062c0c500ea2cc43c6802100321e4c83490b0818b01d4598878d1676026403b8055166e00845568ac7063602ca03bc0770042087a03bc01900ea2cc42e4878d1d06373c01080751662172404c80190f1a3a0c5968b3b0ba2174c3c78b3300ee031459780db158e354c04fc009013d036e5848055166e008455680751662172404c877d12b62e94614895d05ee30d400c8b2d0ba2174c4da82b11f5215a406d87710c9a192c90f86470af6032438c825705a9036e0108aad05622c2417b85c9136a237432c8b0900ea2cc40108aad14e63aa463680e1034a2fba062cb0900aa2cdc0108aad0efa256c5d28c2912ba0bdc4da863f018a2b1c1588fa911ba15a432c84210061031602a8b3700ea2cc43528b8d152101de5998055166e00845568075166202643be895b174a30a44ae88a3167600641ce87bf0e221c942b4855d180e21b403b8455018a2b1c1d8821d216103164ad8ba51b8234f203bc39d00ea015459b8021155a006451d82d1158e294c56f8d3d05f6001403b820b0355026600c8b2d00aa2cdc2b780c5161101d603a8b390f26015459b84d3013201d47564099813201d459c802115be19cc02a8b37003200243c7869b166a1f8c37d82ab0b863ff48968ccd0526266c03788730f6d026603a8b3900aa2cdc34d8ccf166901d60108aad00322cb402a8b37045201d456f82b3005a0dac221895d1612065408185610d2e16443418b2e80eb015459b84d30f32036c58480750206256c6148099166a2cec00c8433018e11e45998e831c21040e02a8019166e06544ed86970a2e2cba03ac0db161201d42c880db1612015459b895d18e61e9c36a869719762cba071c1a50391036e02a8b3700322cb40108aad04523cec4ae859518e615bc33987a70f560dc43cc812901b6055456340db80aa2cdc1148019165a3cec2b7802102a62ab2010c0210215028e07186b681230ea46b5403984b622ac46a837500ba050c0b7402180722ccc3ca8039166619cc06d8b39012206845638b3b0042084a048c1bd0216028c59d80db167200e459982c3003201546c88091222204447cc8e8281b73a6c01cc055166e00640818b1b165a046c3c98adf00722b1c53982dd0642235c80040398216036c59a87e30716006402a8b37065e4c0c54881b30d4a170c59786fb1036) (q (ReplayFast.packedGroup 6 0x53c07e8346881b3354334818b178e244c22c91ce81c705fc2838d0701c6238a150c1bd0b2a10f2002c00505c9085e2e483c10536185466e84e9050d038e61488b70d661ef2002c005004f073c1fe80df033e06ac2208135026e069401380e302fe09dc849850701be1b546418133037a06cc3348415023606242ca84a724ca1acc6a540e3873a354c0ca83a305c9009e36a80df042e320c0998135037a10f42ca82a119aa038c00e819525b607f407e8026854306f40d9817f04ee2092071c1bd0b2a037c36a8c8302661aa436f820b03661efc6c1898106e622243d9886502520c6463680e31a69085e39b81fb05421a443b484590cd1067e05981ab01320ff406f8441042e06940748645000604d40de811b03120cac2ca82f50266084c782836b12ea142c2848d991b0624dc2e985d100270e942978013119a067a10bc2e503ba069407486450006110409a8137037a06cc23f8195074607a408d81890b2a43846c18ba11a6a0dbc4c38217103e1034327447f8f720ff406f86d5001206ac197847d8cd210c4213847ba076262c426447983d248d20a9c27902a5119600482e488ab0cac21e4137826e06aa229c09904c20acc198813288830ff466580de887b046c0c44137826e02cc1304435a3f2371a215c4ff09dd10a62b08fb1015910962108132826f046c0c4832b07fa037c2108133026e206c81d442185660b96059809885071cd43b2413787fa037c19782e503a63ffc08d8189065606940d986d50506026416082bf084204dc06a881f07f615c2210c81b10990a0e7ff832f194e0a0c8a9842b1099107e20080e8883b17247544417993e15a2208c6d30f7d103611f81eb104d101e191812888031a640ee43ff8b2e46fa1fec651023608e21f9cb2516461b64594432b834a1b640c941d79652062444e8b168233075c08c832a87df0cd41558beb09b20fda1f0d2cd15090f761618327060e00b454043db856628da1e9caf3129606aa1e8c57d0612351c00e41678b9a059a097c7730a3d00660978018879f122400c43c98b5e0062095c12b00310f162418018878317c400c43bf8bc200621dbc5dd00310ed62ed8018876716b400c439b8b5200621cbc5a700310e462458018871f17b400c438d8902006218dc487003103ce18d80f287171bb423d4383a3e21d7a1c0c36d087908c619d823086ff200c7774051856601421bdc57317990de61378e6881ef46c40c440e58b0603da015c02b11cd000600080e486eb276407443698676488a017c02f0fb90d26017877e868f0cbc8ec40bd8e6a02f2031c0630b190d1619d907686873c5c0c44341906a037a178c2f103650cfe41b80e8807f00fc0bf433d9dda065219cd12303250cde729813486673c1c0994325979206f218fd2a903550c2e9438098860f482404c4305a436062217ed20b02650bee787818885f339c403f42f393de037a175cb8102690ba65c1813285bf14f40d5417d82fa415216ecf5503b90b4667181b282e305c455342a58b1e006214fc55f053744ec00c429999ba328a144cb6b24520622143c7690eca0a8c0c542858efa1a5c4ec920a816f281c05b897e8007000c30942078006081a0dac00303690a060018f1284ef000c40e42738006208a135c003053d098600183fe8027000c009420f8006083a12ec00313fd073e00181ce84ab000c821425380064712124c0032565090600189f68473000c8de422980063caa113c003212108960018b7c843f000c862421d8006434210ac00322bd084e001910e841b000c811420580063eda0ffc003068d07760018a9c837b000c5a241b3800627320d5c003160106a6001858a834b000c5b141a180060d120cac00315a5064e0018b688323000c3f7418b80061fc20c4c00316dd05fe0018b26826b000c58a413380062ae2094c00314fd03a60018b5a81bf000c5a840d980062de2021c61f0772010a058c003139502b60019110807700ec56540a7800640d458040a598e620ca050c4fd08dd01f629789408097000c845401f929a028439d801c8037179419a82ab077a1e047f580a109b1005e12983f68007044403e804b11c202b405880171e6202940998003003e2fdc004400391c202b40258f3106823e9c62882610006006c537857f0dde12cc55440a580961a54464401780fa005c464804b066e3154052855326060952052c04b066e31541308003014a2c2c37e8b07016223840568aa9001200b40fe897f19323402052c2390095005e03e86fd0096238409988c906d209840018b0d014a3b7410a80172205029603e8003135a2c1c05888e1015a0e8c15c804b00362c2c624898112fe247444a880f18e6228c0168dd91fa247c455484c509520cf42a988bd212629bc2bf8b130aa2346c66886e1080e1dc42d2841d034a199203ec04b11c23cc46028c950fa60d0419e909880971de40a1807d00962bca03ec0df026603a403e88e1015a3124094897e8097029c0258c7504c1012e09a80d9014a0444053804b25d5037e06f88c90222029403e88e1015a02c48b7800480fb01f455340dfa06e029a06cc11111c202b403e80a500121194130800315e203648b780b111c2119413087b501bd0366232826100fa036455340df80fa029447080ad00362a9c0bf8a1a814f029408880df00fb01f457d8019017201f405288e1015a) (ReplayFast.packedGroup 6 0x66c0968cb68387070c15991ff110a35a409441c18ae6033c0e044d596462b3c2e6803489a72b3c4a98ae6891b173444e813b0872256c4bd868882e71234565416b82fe04a407582b1026a0854067850711ba1ddc805848711e220440b983a302d600c416a825102a512ce2598ab489a3066c1dd83f6899b339c7948ea8898704547cb44c19d3a185430b824500ba173a25bc327035d005651d8014896b00cc14044b3864e29ea258ca6f064e2aa2248c5c90aad040e08187c087af276c1eb448d93b6425c4a940358a0e30a471a803486af45ac1ab448192a61724240448b94fa15d45a143d795a212dc4a98ae885bb24fc16e4007800e0f5c7cb44899552141c555448789a21b12242cac30ade2b22023c593008d120e614883d00ae30d42b785071456349474988dd1d3215a414b82c1057e13043fc8245020e186a240c95b174a3b4c0708ea885e30bc44ce42d185a226c2166c91b186a2374166866488cf2ac422ac6a51509110638886e688533534558440da1f62bba1fecb0f156606c453c43f5a2321efc4c08ca907e71df4175857306721a6c53c424384862a6a18dc4fd08620c6a1f6c98119520f9e10a877c87cb1c6432443e3876a155a1efcca305010f5e0d681f086370c6c25e40ef8a0e00d203cc0790103175c077808080fb01f439543c78d2e2b921a0c3c70d420d043be43c7956e29f490c8d2a877b1f7c8f043ab8c0a1b22119c23300dd0dde57c83758d2e2bea1acc3c5011505ce0bb8172859f080c23342a1889e15f439b85031f4a013c2394145873604b481d82a90de605141fc4283a04e022a12dc02d19ed08e62cb859306ee138c4564113a06638d408987bc807314bc49d85430b2a35e412d80390dd637642e78d2e843f30a44278df50ad108263ce8098836b0ea41d585f282cb16546bc8973123a357c29085290ee20b3c332413782ca34cc09b8132830702e40d2417d805a0b920b2cd330329057e011832914f1057634e869b03b9050e34d84b682570c9c6d540af8236008c22e8e5f02563ee47a680c10222253c1358429086632ec8a483c7095e217c8d28289130225fc6548c73028602bc059821e828702cc0da412b8256363a09ecc7307ba1e9c55d40af85d234ac0578a788257164472f8111004611742b0858304d604f409581430ef904ae135895d12b604ac6398c2907e6469485285cd25ee47920a1c2e9015e0dd209ec1a50326062413b8e26825709ac4ae895b18e630a43d390a5234902be1938d308037006c22a409d8aee236200ad02f0029017e1df82a5025628cc0c18312803f0efc65b401b8356001600d8135000a0e5c1ac801b813a00143f6805f196e007c36a80050fda017c3db8239013a02bc0cd80b30132361c00d83bd07720f7c896401b8a261fb400d813302ae04f200dc1a501d2191409487ed0f6e06241b5880d03ba006c0bf85070541017e00f80050fda02bc36a805f02be361c51d819b07ea04e6154812d87360ecc037405f800a1fb436a85030dce1dbc151805f02221d2202fc6d507660a0a00dc7ed0a061dbc151880d009e1b9c00d857d0271007e00f8005171e08e436a815c803f02bc02f8005085a04b402f809d000a1fb405786d50036007c1dc83d72259007e057805f000a1fb436a801f0eca1d9c27d82a307c6005600a801c803f1b5400280af00be04b404e801b0fda42240a1809d015e001436a801d016605f200dc7ed077a007c7f5801b0cd608240b2413d8fda04cc197823518ce069c09e820882fb1fb427d92130c6e05f41f283e7061a42fc51984df05490a86067832307b504b604e80050fda1b5411c899b025a140415042838fda3954154839b00dd057e00284fb0fda1b54141405f813a00140d286d500be097432280e907da05760af866b02ba49aa1f6c7ed1b0e0d860cd8cb680bf05fc1b0850700bd0d8609a86d5000a0d642db8e8f182208e21acc135000a02743f68ef28633066c66e405f813a02bc00286d500be04cc11a903b07361fb431b82a187ce1dba02fc2e5000a1b5415991ff110a0d94406812900be07720b1c3bf076e007204ec6d5000a1fb404e83bf003a050e1518686813b13ec04e410d8fda043209ec2a305221daa057c0b3015d04c627d83b70c6d04861d48542815f044403f811b031208e422a81ab04c202642208195000a069436a81210286361c098864b0c9a1acc35c83a3174204d40d986d5130225fc6af88a306c20d6409e87a50cd2207c20a8571015e149a098c16303661ddc46f88a913020a841d1836106b204f4098881e8543237c4c086b51741050e0908099032a01fc1d181a504c2438407441218236062411c81ab000a11543f68261088204d40ca86d50a0e05fc1508211197a1b9c89980e9076a026403f83a30fda04d433583190252050c1cd8cc9054a0f9c1f680bb02420b9c0994143874601bc7f481dd0286225a18cc7ed096201bc154923b0ece0a4c89642a1800a110409a850702fe0ed40d584550766140c909419f82560a920a1c893005a17d40994137863204a2090c0990242300c45288890c3204a2071c0191ef1009e1da8558800b050c1fe80df0daa00140998d1d07fa001409986d501be4a9422a83fd026e06942208135033e001409982a10daa037c05680270f7219a420a811b081a09dc071440d99aa1034227847f9aaa))) (q (q (ReplayFast.packedGroup 6 0x6242ca801b034a20cc001816512ea296c44389370ba61744362866104f2014414b40d180ce04dc00680bd826641a420381dc80eb00340d54067801a00c409a8133084a04a408d8189037a165406782d5073d00a63b980288057046c5a38b73185238d44e890a501de2ca2006c00d02e204dc0158aa9161a13ac8348e50805700340158ab1064e29da015c00d006200ac0b8813709d60c9c83480358d2e29e2017c595058e0b14091875c805710a40888abd005604dc5c682dc8057046c557856f157616544ce8171026e01c455584a1101e1a946928a8501c241aa006c031015a003455480b9025d003608d8031017a00345a99095167a110c79d8ae312ba31cc3ce8832801b00c40568031001a1df44ae8c73005606bc847402b82362c0c006c031017a0034015856f0ac500ae3a5811102361df44ae895b12ca30d463982f7185224341bd87fb10b200ac6098697167e45445af8daf23e20a3c74e8f8f00ea033c3ff861c8057046c3be895d18e621643fd8c350eea0ad415b802f0d2e4544290400d806202b4088811b006202f43be895d186a31cc17b811f182600ac00684ed0ff600a446e80351f322e3441991b5242e146c0b540298ee2190c0144035823631cc7f2918b017220ca006c11b023e00ac018877d12ba0bdc6098965121a256c5d28c290ce602f45b98b47001a3e645c6923d15022b5466088dd036203cc07381bf038a1964240856904723a72006c11b168e2dcc3be895b00ae30a44ae90a522162ca403381d7107a1f3446e8035109e28ac2048001001900ae01880d080531904014802b0caa0b5a08fc0310efa257463980bd0ee61dd415982b1056a0adc068811f0ff6216401782cd035f02e401b411f82362bb40198ad481a3046c0688f9905f61a9401b8daf1525034608d877d05f61a9417c8a9302ce2a3a05ec11b15762abc6d78f3b02362aec0888abd006e059c5558f99085100c614c81ab0532037c05e841f0fda034409b83150062158440681e1055608540bb84d11c5609b43988d7713560e4c51d40d1853203440d5811b053202f407480df0d32077401881350266062440686d5042a04a4067811f0a2a06bc16ac36b05c906be16a8b950f5d047e34c81dd0c7a047a0bbc2ab03c21fb419a84d1045e07e44ab83091a8d034614c842480bb1fb41d8880d03c20aac19a8d0100c613441c989568063044405e829901d204d409980df00620c5409b842100ba141c0bf857d019a0f8c0138447089603ec00e8f51077206aa02ec137062a04d4099811b0c7a22dc44281890d3207740c78f8d0cc20b640d5836506d61fb415583f107620262018c11b017a0a6406f80e90c7a04d4099818900ba00c43748371038a0b4c445888511122ee445b89730cca14643d7403180ba0a6405e80df01d21a640ee807f026a04cc06881ab02360ed40c487ed101a07848ed86d50e2204a42c8812d019e1e9c44386f31b1a25cc4ba81a5111224dc52d8bcf1d6200c40bb84c902a5047e08d818903561fb440686d514960ed42c891da81a3046c0c484ed00fe03a431e81b302fe08a428388491302237445b884511e2248c4718a2b005212b401285690e5220f43df827d0d0a04a42a481ae80bb046c14c80df026a04cc0c4805d06e207143fd89731112063c16d405d82360a6409980bd01d2037c09a86990c7a06240d9805d023e06aa02ec2b50eea017442c859f01a21384274418f819e04a208fc11b056a0adc01782b1032a0acc04c877503ba1fb440682ab07620cd436a928107ee0b340948493031e21140678025023d13b61b9859f01a20e7a270c3730b3e138429144e999861ce2270c8ed1abe20444b982db0cc61eba14cc299017a49da14cc4e1053213962b98a76853302f414c84e1169649644ae811b16a600b427244e1853202f41bd869714f240f44ae84d7805a02cc572437b823644f214cc0bd0851070e2c8813083831df44ad8057185228ac04a418d82360bea05ec111017905ae1588c7305ee3fbc46e808900621424389412f8236070205ec211017a04dc097813300fe065405c82b1026a05fc283812901be085400d81a504ba05ac46e900b0f764022097c673017a02e408d8137042a063409781c1961a2c4458b86db1f6a382456d412f826e08540e1812f16aa2d9c50b8a8315ae18fc0e0412f806e04dc4b782f10efa0dc41b9895d18e620cc2ce84a9025e29dc58f8acb0a0e03ac032412f825e29ec538929314d104be3be895d05ee30d406780310c9e149409784d68387046c56a8b53247a2a0488581c1856207020c6c11b026e085455d899d19422ad45548a6715561224551803701d626dc1bd896f0efa3f942a0895d05720af415d882b0e9e094440586c8817b02f40d580b9154e2bc410a81710efa25746398af9186a3da43fd8a6d15e62bf470c85070c7e135a05ec7ed017a04cc14c81c30e5a063214cc7ed05560cd426882988387097409a817f0a0e04a406f81dd0646070c17240bd817a1cb43f6818d8a06337c3448ebb1fa61d9451d844904061f0c4d98127008a066c1df818c817b41a4233927520d20b7405e919b169902f608d9069042a02f42708b531f6a13960598ae289c3046c10a863f0d4a2a7c7be877d12de25741b882cd14ca135e0e0837b056a0adc01740bd8a061fb436a80bd224a1dbc00e82a9077e) (ReplayFast.packedGroup 6 0x1efc04280970ba60564670404b8d2e01c4025802101a625741424113866a0ec4248844713a5034e01084d71565012e01080d90d2e012c0108afa809702e4025807d8fda00341cb8077876a3bca025c69700960aac0388021001a144c4e08ab316ae01f403b895c80fb008419f877c80ef00dc3038c7310561fec41987a90bee381424c8711179d01c608d80212279017e2c181e122621cc2014c7ed0e621d943b384fb0051012e010901e8063160c281803101a23a3c13782690eda33740cd81848043044401092b100421d2c038800d009601dc03e89bd167a0dfc02f89db163e1df4043895d12b632a4388874d18e630a46fb83df0f4e247c19e8599095a044a03bc0b900ed01f6350802080ef00843a5821100ee2604654834080ef008403b86a10e9602cc57c90691e5901de120802080bf17246e790968097046c010874b0095008608d802100fa2d244ea8b5516da2dcc038800d00be082c67793070aaa01dc01b8b6715ae2cac102895d12b625947da896f0c7e0ac46398ba5196a0dc41b9850d11ba36f42878599004a12a454190bd115e15c40978f9f075e09f413c882e80fb046c006839700422db45b982111656017c6778123016600dc54191850d01017e738802180422bfc03e802101a60034038805f0aaa276c3be895d005a243a02fc0b3001a46142c1850300be26e407885c9077e0edc727801d0daa218401b40f1872e18cc0a682a5017203c4207853080bf0e5c0fe90150b063644651853119ba103c02f40d380423da203ec02115f200843528a8a804301c4006802101a62d3c2aa811b169e059459e906915962d4c4de8673163e425c4ed80870efa06bc4ae895b12ca32a44b78c7318522e9402b8a63121a05546fb83710f4e326c079807d0b3206d426785ca81a7008403880d3044606240ebc1d709161df20c4c00d0aaa034c4ed877d12ba31cc3fd818923e2276c3be895d18e600b40d787a906e641a417884a912ca243465a895b00ae2e94614820b004a08e471a80f30be6150c2e887bd099e172c0598adc847302fc53487c1107a3e7c1d6418981a6276c3be895d18e600b40d787a90f4e1fec4ad8ba5185220ac48d906905e200342898ac9163a17dc32d8499094641a456482b114ea2edc075818905fe3b2c5a04223823601c401080d3001a2dac2aa811b20d2276c85280f78efa256c6148ba500ae1ef4388811b16522b5454080f7176639da069c21102ca034c1a081d792ba00b41f541898c7e2f3c33286c90e4605ae0df815282cb00341cb812281a7046c006839702462daa010c11b001a01c4289802116a62d3c54a80ef035e155408d8b3d16a626f458f909713b6021c3be896f12ba256c4b2837106e631cc17b8c2900ae24343d3883d0b32059425484e30b4a143c41c8f7101a61d043c484cf020e15420b2c057185228ac6498ce080430a0401081258aaa0032010c12500e219cc0068513031a06bc4ed877d12ba31cc3d487a702961fec4b2890d12b6015c614891b0d4a26645478a93004247c425488c1025e19943b886411f0104be0df86550592169446e40218296128c2fb84c50b9a22f424f8020824b0a0400680ef872e00c2068c7ed0062140c33a8e8e80e32ac4350846701a22af4553811b15462aec53380ef00e21e9c4b98ca90efa176417e8211155501c608d8ab714ce2aec339800d0b22048c55782fd0b32166c3be896f12ba256c48d882b1852015c71a81250d623e6455580711cee021c41e84cf00f90496558899d001a144c55a8ca1024a1b4c45c84a904ae09441d58664824b2e8436282510e9d048e092831903c103be08d81af157503460688aa681db140c29640d1956241a422a40318b0644c40278cdd0a3a3814014c2a3003900360068029044a00a40068031035604dc83482808063044401481ab023600a403f80df031200340c986e1006204d40de85950f4e25dc486896d185225cc4448d5f026606cc1409069032a0ac471a903309da04a405680cf18da3a740e2862c806300c409b8029001a0a0483481aa80630444006802900fe04d409981ab01be064c14080d112fe00c44b98889112606cc108817f0a0e291c8348195056205d481988df0ad219541f24031823606240d98859227e00c40d58099042200cc0bf81951bea291c11140d1823606240d98c7305ee00b442c87fb02da02640d584a9042200cc0bf81950a0e0ac446e86d70caa1c62018c7fb02da12b2014c00d01b2003419b800d005200c45588af900ea046c5a98b3d088602cc10e4031801a0344018807502e100c608d8031001a00a4056877d0d4225748c48c7301664502068c6a1156d00a6014800d066d00a60148af9001a00a43508afe8063046c006804a8053044400680d9023600c4006807500522d4c5a78b5501da2b2c79b84ed01a240f453b40d182362d4c4de895d12b631cc614891f02da40cc256821f01a103b6272811b16a61df44ae802d096a2b8a068c211163d01d609b8067a0d213aa014c2110052003435080ec805300c4108800d0efa257417b8c73186a019c03a87fb067a1a84014928d164901d608d90b480cf00343be895d00ce00b414086a100662ba2033c11b001a42d2018c333001b01d408880d1001a00c403381bd026a02b409b82ef026604a405c80ee823f10fc34240ef8236037c074863d00fe)) (q (ReplayFast.packedGroup 6 0x25c1d9870a816b00b462140978fda0ed48ed81390d0d02160048119000100a60ca917f0251004e3f6813114760fda005c6ed0051002600481ab0012021409a80b9000a02cc099843d031e0922004c00b001202147b480ad0efa25740598c2480130024005c123155e0214056877d12ba00b44d740098026002c0428009015a1df4982805d03ce025c24680d2812f120483485b08013002402ec0b31b41004e059808500ba0024000800b21be303c1858adb1d8226943be8daf012e259405b86d50026243410b80da812f116c4b4883a80bb002c04280ad0efa2574639805d04da2af46d292dc80bb02b405c80b30efa25746398097154a3764834805c812f257417b8c1520d2004a042c0010046002a02ec77d12b630a44ae8c7305e2004c5528aa3156a38cc5d0815b010a188a009c95d005a2afc0618ae68017002c00482e501ba002e02e800b00fe04d405981bd087a165407481330002026410982b306d600b40f2897312ea0e7c4bf81bb126e03247198b751076069400186451ff63cbc009400b80ba002c58c930516922af42218de681231df44ad8057185228ac4ae8c7310b20bdc048928d0b820252005c0b300ba02d400590930efa02dc04b8aa902aa059c5554097a1261df44ad805718520acc04b812f01a608140f3867d1d2502de56d8da102ce2b7205acaaf0246025c570400b80ba000432880b900162674554815515662a9455a8f3b0b2a15bc6d7895d12b632a4250815b0dba31cc61485d11bb218247fd400b816a025c097818503ce15bc3be895d12b6259417b8c29196a2dd471992e51ff6020c278855d0322219c4208819001502d656d8ec11b420c2c4d28ae515ce3cec147864512ba258c4ad80c5186a31cc4938c290ba204043d58ffb1182150c165827d02f22372005c20b009a0acc29d820b05de09d40d884b71ad20d9c07a800b0391025e016895d015a1df202ec05d000204cc23281ab041603a40de807f036610f4328874b02d602d40bf879d034a3ddc4bf8c731c76021404b84ad125a1aba05ac16b069603a40de81b3087a144c29d80b7032a1e7415881a5000a000c3228153130225fc44a88df18e620ac71d8085012e040436286c300c221d420588d110ba02d417f41538c8a0ac45ba8e351ff6044c1d484f1020225cc4ba888911be24dc28886c502a6093c1b882d2820338ec0428100818725744ad8c73185238ec061416b81d206f421e8099005a25fc0b5817f03073ddc0c1416b813210f4016897f1c6603a45ba836b08a6144c29d80b9034a001400186451ff635f412d839d074a25cc0ca81290a5e222446f91f70a720fec42e405d80ba037600480dc824b1a7c3c240dd81663722061c097010a030c254405d80ba2af455780dd1556021c05c8d3880bb000402e9305025e037410289db0efa256c6148e11030a04863768cba81bb03740004101812e12a206ec51708a2030638580dd079201ba02ec0010166017205bc3b1066a274c1e18d770f3a36a471e870b06fa46cc705836280bb0174159836b005a25743be856112023ec40608591073d01765708aef0866031c8eb808708ba2b72000c11100ba012c03f81ab0002003405b80ee8023255c008405d809610f4099807f01d201740ca829905c90176000800d0096037c07485830d32077403f8133020202640d5858300b90406281843d005a25fc0d587ed03c2203419a87110f7a1efc2e4839d00c618c205bc04b000201f40bf813320d2065417282b1087a00b41d18893176e04a2008c2ab066a28ec117831107e213440808fe08003044402581ab00960044099800104ee02dc172400181be03a4172817f04ee01fc0de843d03660acc01688f112fe2dd43e0883d0f7a0e0c33c8129016225cc2a8843b111200040df8bde816f01fc099843d016e002483481948023012c006801106fe0892008c04b001a037c008812501d1044e3698e490a85030e71a849d0f7a1efc2e88120802301fc0de8133087a144c339863d0d3207742bc80b90036069400180110696030c4b9897512da247449b8c291d622f3c5ba8e111ff62f5c2e98665038a05aa061c34b0a7610f40d987fb23e238ec26d8061095a21f446380c3130225fc492882b1d622f3c4688cad098e101421f40c396ea38447fd85d3022615a41d48194802304a434c81dd055618f4099843d0366026412482b31afa030c4b9888911be2f7c0dd81bf0532065419a822f03f214ec289801105360fec14b4299805a224c12d867b1f2d0a5e8fb9071147504f697c8beb1761046e08d813c842f046c10b428982360f72143c11b05110a1608d828684f3046c1a142078236081a135c11b04d509be08d910a84db046c97142698236480a12bc11b2501094608d923c8483046c8fe423982361e2a113c11b2441088e08d8304840b046c85241b58236434a0d7c11b044d064608d91208317046c873418982361c3a0c2c11b16c9059608d819082b3046c0c5415582362aea097c11b16b9048e08d8b4681a7046c594407182362d4a02fc11b0e11012e025802116962dec088804b15f201c43f6804b16aa00845a5800d072e01dc58f901f00be3bcc53b8b4d0b9217646158e1080ef0e5c3f6807680e3012c0108b3d05e61df455880b902362d545a98b4b12b630a45ba895d18e638ec41589bd247e2d3441980370f7a) (ReplayFast.packedGroup 6 0x30d46398c29174a3efc8198aaf000238d453382fd156e267401180c115521dd415d82bd1af20ffc37287c8805f0034010800104d600bc064c77d004602b2017c00d0042256c6148ba5005e030e15880c197c6322c0f1871105fe1ef405bc0e1083900be4ae802d001a2e240598abe801b000400680b7005e2acc1938a78805f02cc0174051923e05b442c84ac805f0004174802f00a21a6c572833f016900be0288df10a76014401786070222030434d8b5f159a032457240c1816e2b9413482b302020ff205bc69b00a3000455b835b00022adc05b877b00a101ce2eb83a70f8101460258001008715846c78338805f00bc088800105d20004192800104d601cc699804300a21df44ae895b18e630a471d80c1123e3efc34d8acd206638d4707888c818300040398d3300a21df41788ad1018602f63ce8b60813f0dc43d48259105101ce088800105d20374000812b000209ac05e8073016200043be895b185202d434d90a3013e2b92039c0bd172202f4025869b14f215d405a807315c902f600081d6816f02d41f54073876204f40b491f680a3012c2b0856f1b1e3822021c00100a2010c006405180022e0a021c00104d6010c24a8ae104b62b22021c001026e010c05a9282808700041358137009615842b78d8f090a0c2c764825a805f00041434011a34a050c851400d825e002e34d8ebe8003000400581710355002e0068001001602f409b400d8002002c09b906905b9002e0888001026e0c54017800b026604a419181dd03560aac006810d101a1fb43858257033a28ec0a483f8801b00bc0058043001a04cc000812903561fb419181dd055607842c18011072e0e4a008c001062a1fb409b82ab09a20042005c02f000204dc18a8051157a2acc16e817105561fb4060800b021a12cc05b8001062a04dc0b882dd05561fb4086807312fe203436a870b04ae046c0ce81c3147503062148051805e00041938a791506000427581710fda0aac09b831500a2002c08684b300e60a244bf80b79ff60e7412b880c80e70ec4039405180020c9c028402f808600bc09980e9087a05f40bf81bd00fe25fc0c1402f8002010c0178ab3157a1a5c558817115562abc05b8433018e490400082dd0866031c2598f7712fe20ac4c0892501ae04fc06040d78c8a000418a8137055605347d88fb901ae10e42318e0d0d09035e2198cbb0daa1c2c361906501ad02de5558aaf1a9e05544ce89db091206a4258859509420f2c40783031a9500be02189db00020c9c07a8a7114ea2a0c53c8001005e12cc7bb897f01660a22017c5cd00020c9c4ca82750ca21d2c3768cbb096200bc2ca84a7107a1e7409c830680fb257401680b715c1010e0218153035604cc000813702520c8c03e81dc82a7010c000813702e20b7403ec07d0a0615f4406814102ee199c23540518d2e29da021c04302a6000418a8137026604a419181dd03560aac0a681bd087a02cc183845d026a165402881bb045e07e414d81410abe03f407d801d02d30f3c0424153808600340998001025206ac19181dd026e04060a085790aae2fac14d40438202000409b817105ba02cc18a82ab029a050402180fd017203ec2138085079e28ec00e862503f2492c334824b0eaa0a520a6c1f52531010e021829e8283111c2258a3b23ed04e6016897f1212233c0b484c0820310a407ac001064e00d601a8a76808705c409b861f008613ac552400182220002042c4471c8d00a655f80b5154500266dd813a800b066c3f685030bce3732000c0b3010a04cc0008005001200a421e809906d60acc108802302fe04d407a859111d604a207ac3bf03561fb41b04029810a04cc0028cdd087a0264016889300fe322c0bf9047005102160598084819f07ec5114085810a4c1455e8aef005a25740808b2b0bb22a0a042c0050012033c1088aa715562a940008085156a299c2b685d912ba256c61a8c730046015c614815502b62aac4ce8aa9091226dc42788c31456025430487250f7d033e0028009019e3da40808009000a033c000802301e9040600482110009033e00080918fda140c66f8cd7003a066c1df8637076604b43858674810b116c37681ef028100160598085001200040028b5f157a2bbc5828b19260a0dac04b80db142e2d9c32288b307b500160428091000a06aa005c7ed055613440054005826a04cc21e8129019e092405c8004819300b44bf889305660e8c12d81751c6e1ff2048c0c9010a00240488f69154e03d656c802d018902463038001012232740aa812f03ce09bc6d082b301b606d40c2864523fe234c4718885126e3c8c34f8785101a1b5436286c30476089c24c85a281b71fb428186ed00161a1c0cd83bf0552036a048c7ed0002140c0628c3518e602444ce8aa915662a94555848902761594461895b1852015c51592e5012a09340ad812d156a002c0cd83bf0c6d02460168090818b25741f340918fda42ac57289a515ba2b6c09d85650122256c55f8c2901ea475c06287bf021a0aac4068335073a095a07ac7ed0a061bb4005866b03360efc1dd923b01b704b431b40c981923da40648aa70192021407a80c501b62bea07ac0b9019200242be8503076a00041f1844b088e206c7f4848f07660a940a6863281b71a7c546903d14c903260048097000103164ae802d1b91025e3f683b523b6)))) (q (q (ReplayFast.packedGroup 6 0x12e000832f1cf21c2c65d40338a7600e4002805508ba014404186070066256c1f9403380663bf4025408380020bac19280ad1e7616544ae895b12ca345c1478c3518e630a4486836518fe3a74669822b04850146000800508ba0cbc02880ad198e05943be809f12b630a40424055800200e400286510e960bd404b80b508ba02b43be895d12b6259461a8c7318522e9465a890d01460a7401680bd01c2020c0d18e331b5e16543d58e9d01820224252805514f6041c29440c186da12a440083810821020e00086ed018e206c33584270106074c06a80e2817b3b4c907869f159902d604b808080db0004197809f109a01b40d38c4f01fa405c97781d925e1028e58787db2375027e000832f00d20e249028ed1055d0216000832f109a02e48e5839d061a03ec1e28084810700042fa806e8103000419782f5198e013c42d8427088e021440d866908de0f3c81d807b8ec6086a03ac86b000100e6002802180022b9434f869b15120bd45744005800a2be41ba80058042001401c807516aa2b8c58f8acb00ce29da03ad2fb0072001434b8ae5159a2c8453c80678bb22e9c8bf406580662b12031c0010b06026a026d0a3072900e6002803916962d545718b1f137a0134586813b0aca141c4ae895b18e630a401692e50382056c05c8b4c809b000401c8b4b009a1a6c5a7901f0b0608c2026c005163e2d5459e8087017242a201cc001065e00141e3869713822d7c5908039161e04ec4db81670aca141c4ae895b167e31cc6148c9323da00b40398609038208ac3e087bf0e4a2d642e48b570fda08d40a286372426066c282403980020cbc73c8b2101b2407c155808f09fe01b42498a79067e03942ec8b3f214625744ad8ca9010e37dc6398c290e2247b4039883d0ed2223437880f8805b167c5fe400580420014016853b0072181c0268b5515c62b2c58680630066256a031c4e50ef900ce1d182b918522e940198a06809b4bec01c8607000a00b429d8697009a1df4025895a809b2c3c2b98a7880972b9456683a3057230a45d2839500673ea464f80328073001c002802d015a1df44ae895b12ca31cc6148ba5121a012c5a58b55167a2b8c4de8acb22962c3484a92e51c6a1a6c5ba82b91f2e3b4c39087ab007219c4051404ba5f600b434b89c1009900160028af906ea001602580d9203e2fac00283d080bb000411a87ed065e134436a80370e621daa028c0010afa03348e183e28097008480f8377005a2fac06c82ab015a0504878877d12ca32d414e895d18e60364016804d167a2c3484a8daf10660a6c36a855f01fa012a026c77d12ca24344ad8c2912ba31cc61a89670d2e2b9459f8b0f23da36bc2ca8dd91c663a748f884ad0952197432f86530ad20e0c29087bf0eea193c13d827f104d012e398868c80870e44273403382ea1cfa017c00103aa07347478232805b407c1bb80298002023c012c3c90805008609780178d2e01c2003c2c30003005c0008007154d000600080071ed1000600382df000e05c4025802100022bfc0118af10d4e2a2c0128ca317162e3421c8af3063e29b42838541036203848c28df30e050096000800715fe00840b8804b0eea0acc1588ad915821a9c5458ca303fa2e2c0118b8d1be60c4c21c821515e603842a04021802e001c57d869b000e000457f4007800e005e00081ce801f0e6c37b831a801b018c1ce8886800f0444006800f02aa01d4000800f1d7e035c0068021001e4c140008ebf02aa19cc83485b10562030c06980170446079c3be8fe50102256c6148ba5109e40cc041886f000e017200bc0230019003e00781370002005c55b898320d2003200bc067001f003c00080c1001e000402d8001001e01ec0598bba801f030c0078abd1556299c2ec895b1852259465a895d18e630d42b6800d0042082c00b860720d22a8c0008ab72066291c6fa854310aa20540758023009a2aa408e88c3032d003e0068021018600945418b2b0bb225740168aef0066003a012c0c3001a005c01090690086082c3038023042a0bc43be895d12b625946398c29196a247c0148e0900a205b442c8857004a065c5058a69005e29c2014c215016a00a456d910521560192021c00d0042082c33980011392010c5928a7d0efa02d44ae895b15d231cc17b882b18522e9402b803315a20ac4075865b0fee03cc065809f17de078c64687bd0baa1574041856910da21f425681f111a206b424d80bc8187003410880178222003406e8137002e000413580c313b6081407b40c3802e0374006800104f2081c4ad8ba5185209ac09b8155018616c206ec1110002005c091815504ea3ef44ad8c29001a09ac06e8205020602cc0c540dd8002005c75f815504ea003419380211712035e3538784802f044400b407d98fe26b200bc00100fa2adc00b8137062a003435383e080fb005c033c13700ce003200bc01713b60004135800d00421df403e8aaf1556059c0118aa880fb0034000826b002e00844ed877d004602cc03e40c9958a059c561402fa066087a00bc02f05ba005a060c611156d005e00680210192256c614800d004200bc000816504d6322c22787110d1e1efc3de8291073a172406081a106a2005c754817b01fd03062278d590d76157a017c00d005e2e3409b402f801a00041358021171200bc5578ab715460bf43be895d12b6) (q (ReplayFast.packedGroup 6 0x1df4974895b15822e94180827f0e2e37d403c8b06818300040178031000a320c05c803704aa1df44ae8afd18e6446c05fc031000a00bc12a800904220252017c005001200c405a802f0002140c2c183970b72018c29880e503a207fc078842f041a3e841df82671a2900be0028009006200ba02cc031130232a41e9877c805f00042818583072e03c42dc8063077e00bc07281f719ba06e4153826300b102d600080310012140c00280a3009e02d41c585f510364b6408b8cdf00de123c09683bf033d02d60188005001202d412a877d12ba31cc21680b9006e446c57e8095960a25bc0a5877d12ba30d4041895b185220ac56c836d15e62bc40398507012a20f4392823d030102d60518583009e14742c18503072e03c403183bf228900c6000800500121fb401882550a061df44ae8c73016a4ab402792d9017e1b543d38591000217d440d806f033a1fb400f813119ba00741518e02817f00042fa881b00de40ec4c5819d1b0e19ac0e982e1024e04b40b040b5800a00243f6803104aa1df44ae8c73017200dc419896f0b220d94029804f003e015e66e8d871c0a062415182a900de007425c92d4803f1fb40cd801e80a700040f0831923cd012644182a1061100c60008031011a203201cc001065e045c40d828c8013044401c800900a6012401c8009000a113c645868f0e22078c12a8ac10efa256c6148ba525d205445774049807200240248053960a276c3be895b185211dc6f240498aaa0012004c0010072056400280090092276c3be895d12b630d46398c29211e1b540299215066219a42fa8415178e427422c8d412255014e3968d911e023f4c3b38765055a13fc12f92ba8093002401c8159000a113c7cc82550efa25746399215211e2e2c36a89132199002601c8159000a1d2c011855513b61df44ae895b12ca31cc6148cb5121a002414e8049223600dc3d48afd02962b641b68b0515ee11dc8958599107a1c8c3a0404980021cb46c88ebb1e023f4c101844920be022c22f84590a6900e60008005007202d4056877d12ba256c4b28c7318522e9402b8cb5053a02fc024804d00d24ab406280c100a6030c5a481ed1631014e15c8b2b163a4564591805301ce1b4c41040c181822b5a062c72d08b620ec37680c7051608643488459050901a63be895d00d2030c5a48b5515ae2c641368a172509030e03380c181922b2205fc0010072001405a80ad089e3e6405e8c8b255a335440d868f029e355481d92490eaa1d6426640bd8efa2574639800510661afc7608481236902d604380a920d20142054c001010e06a419789fb0146013c28e896b068d028e98180008143000419789fb1e02337c08b8449011301141a3408780020cbc042c9fb089e2e340008cd508fd00e60028023007215544ed877d12ba256c4b28c73105630a45d28057196a0a74024804d00d2021407582b900ce2edc3058b4916aa0e846ec88a7106600dc5b385990f5218fc0ad834f095a1b1436484cb0ad102160008005004600e42aa89db0efa259465a829d12b630a45d2805700920134486895d18e61d2c56b8ac9159602fc8f6805323e2376441e87410e46134c32b86a5150d01a64ed877d12b62e94614895d18e62cac58e8b1f158a25448f68e3323e237641d18fa9095a105a026ca8314ea29a46248a7080932bbc535916b157e2b743de8d1b1cee1c4421c8c970a8d00e600080230aaa276c0058365207625bc27f86d5006e1cb41f4400b80020cbc4fd8023260642b466f81df04ca086a004c0050aaa276c3be8965196a0a744ad8c2912ba31cc0118a8314d629dc53a8a7100e647b48f88dd90172021c25486d314f500160888009160a002400289b9001602e486e895b00121df429f8af0800b002457d8009000a1a7c0008331151500ce641800080230cc4000400b800a41f40048b0500122bec004800b13b61df44ad8c2922561c8449c400b88ba0012004c009025e002c0028009000204bc17a8124801300245af846d000200245af800505ea11a2004c0110c0e01340198039000a002483e8049011202e40348365086208547f180848113000481d80b900d1012601e895d12b630d46398c29174a019404180a300e6213c1158b5915a2012454d4069800a00e40268011001241f40008cd307ea090c1d18b8680130004008804d0066001483e8009033a0e24768803d12b630a405c800100d20cbc8e5839d073240fc0d3400980020014019804d002221341cd907d001e446404486d5095e02842e487bd13020bac654800924da2c92050c001054a02ec10a8d9d1ffd022627e8431073612f41c683c508ae3c7c042d28f0001004601989db0efa256c614804d01720042041c2d113590136000800505ea00cc01c804d0c0e1fb408c80db0a060314639807b042a1df44ad896518522e940328cb5014626dc14e802d109e020c22091a70e161a7c1d992130b920e5203dc06b00f50136000800505ea276c3be895b18522e94042805100a6013434f867b1f2e2a1a042c00105ea012c2198053009a031c34f91a681071efc5d0860902b62b3a035c0010fda0cbc035819d076606dc0988a3a80f7000417a804f017208d43f6870b109a1a1c373839b08620a8c05084bd09ba1d2202ac4bd06b214da028c1a9009e10ac000804f065e40ec426898b084e11d4054807b0cd1) (ReplayFast.packedGroup 6 0xe43448ebb08c208843b482ed01aa26ca02bc001055612ac81d802f18ae033c912851d048e0074037819903e6015c22492bb086e401a02bc47108e61d841af4055800200e4046808f000213fc21783c900a9014600b80051cea00242aa8001000a113c18a80390556015c66f8051030e34240bd8d0d17c60da47ea907f0442453a02bc0571d51016e2d8832104e9015e227838f0782014666e8954807300040fb8d2c802f00240028315002e4b3437140178012005c01c8009000a0c5400b8045810a41a4167804f0002028402b809307760d1c0db8045084611241ae40178012005c834805b00a2016c054800880b700242e3800a802f00240028315010900360538004801300241bb80010b120012004c001000a0024097827506521e1417a8016801300340028e75001a002403d901e804300041cb858300c614c4299842f21750036000800d00410166000903b23e6479c1ea829309b1004e0008583101a042c047400d8002002400682f521e100360008005062a0bd4155805d00b21fb40f0880d0e22004c2c8800c802700040f087110fda004c0ab8a3b076e00ea009c2ab00261fb41b283d90f5225b461487bd0b9200ec1f74059800a0c5401a404395860c84537403b800201ac155801300760e3415280bb14663ffc1ec8c4e807748040004009801200ec00080210013010c00480590096014202cd01f0087000417a928900020bd4878800100120bd40028315006a06a430180b90b9a010c4b9896d12ee357c4078c29121a352c5d685950459010e01b88331af2394484a40358002023c1e482ab085e14dc298803505c608dc117846303ea022c1e28412806b000404783c9085e14dc14183c517d6104c2228347147621c400e4009806a002401dce75000900d600080090043001417a802080572b241908a74804300d4190803a80130024040901e80130084002802b001101060008bb1068d00ae000814105ea2fac18a81010536157c07e801d097e13e4012803700821c4426f802b12da20cc3d4859106ca0a9405d82e680574a246148d43005625cc6af90f100fa00044988921185214ec71987bf073a0e9431089d3034e157446583fb03c6231421f868516ae2c3c69d8355047e196445b404180020094155876909ce062425783cf068a47e48a9403f8eea0b0415f875d1d32148408a8419013a05ba015c0371bb220cc3d4826d0b2a46742cc836d1c6626b402040258e5e010a010c005004239d401480ac8043001418a8001015a009473c903b215e01bc132821b071e41c2004c021070900160888009000a00fc01181e700563afc98280590322016c4c083ed1952084479d812280b7358c05c818480b3000401f800900563afc19880d6807f00240158ebf0d4201c2015c0091ed2002401580050046079c6d0802f0f0a09d4100895b18524c140488123007e16c46248ba10d52034a01fc091005e008c0438050805700247b48009007e368400281e7005602e4108825101a63f9415c85b120d20632015c1e700e24c14056877d12ba256c4b2890d00b216c4240802a80b330a409180710e964c1464e82ef0142094404380d3040a326c4278482808312a43048410807f0004002803f011a002403886a50f09002e000832f0aaa002c167804f2076045c66f92cf011100fe0048da1000a00fc40680d0807f4c1401f85b104f2254c2e48dcf040900fe000832f0aaa01a400582cf009e435c81d92cf011500f66698000805f4ab4000401980020cbc1878c4f0abe0eec4eb40098222002400c802f00634a2c57f402f800202e401780090032001419889b904a61df44ad8afd18522c146b18afe805f04440048019012a02e401783bd12b630a45828f3325d100be05c809500120014108826b017a02e400c8095001200146e78c0d0b9203848d789811582225476990ce8033044400080190daa0024002802f0172017c11c92ad007a09544b78365007e0d44018403f886a000201ec00100be4ab411c86d5065e20fc4fd884d048209c4682803f007a257463987a906ca3ffc8a9804f25aa0d1a01fc44f1e3d00c602d800504aa1df44b28cb5053a256c614895d18e6002401f804100e6019c3538a4704562a32017c001003200240028023011a0a0200cc001005e02e40048005016a00c495686690cd610c421381db03a601bc06a80191ef20d4445d81048063001412a80090efa256c6148f2d017a00c4303805900ca2cac5b38b1915ae18fc206406580ca1a8403340bd800a095410880bc816b0004197847d012b001400480a3050100be00080050046002404a802f016a160c1cb85b900c603941408001067607dc0e540b584d60f5c350817315c500be0008023004a00ba04ac0050046002403cc28100d3000470e808f071a10bc27983c90979019e53e806715a1016600490ce8063001412a877d12ca32d414e895b18520874034804c805f023c1404009822200c4002802f00b200040188005005e09543be895b185202d403c81ff009e002405f850304220254582881b01824b646638de500de04b400c85c91bba0a92060c5f50001025601b877d12ba2bf463980950f4d02fe281872d0d263c0407691390cfd01e60178031000a030402cc6d500b209543be895d15fa31cc05f87a680b300bc01880b513721d2c00286730d623e64677825500b2))) (q (q (ReplayFast.packedGroup 6 0x1e00281ab022200040028003001603a403f822520fa04d4004817f0a0e00340d28007032a003c04c803f02b9003e03280030c8a1c6c1a98f02801b0004001800501d20894007800a801341f42be8013001a0024027802680270574001400f801e015c01e815c801700140de80e900fe002c009800300020194002871b0656069401082e48027000c0328005037a002c09a8595000e0654074807f0e36004c44383a30411004e00180050002089407486d500660572005c003000a00040038195037a03a403f871b044a04a4005817f04ee02c46a580eb13022254407854d0eea11e40ee8075015d002e000800508ba0892003c0050002000c11280e900220572001c001000a064a000c00503560004005809100050006088800500ce01940008135037a1654005874b00fe004c0bf82772126141c0f68007204a23c44848d5f107a28ac2ff80470489004e00281bd000a0194001807f000204d42ca80b30172021c04c801b032a0e8c3548886801700140d580050252000409a801d02fe141c0058195022201fc05c825d0026077418e80b3013209841d1900a8027004c00180b900a60784406801719ba26ac00f401d802601240014013800a01940338001026a06f42ca81110016065403f8129015a004c0bf82771d4e203c003401380ca001400581290006000409a81bd0b2a04440ca807f1f3220cc4b9896d112a30a400981dd063a0b940018a07016e3b4a009c065000a0444005807f000204d40de859500063e64419896d1852065471a81a5015a25dc4868e9d022624ac339874b04161ab2005c003006e011400080a9000500060018023022202cc00281ab0016000407780028017001400081ab00060aac2e3805d0fda34a43b7850100b1000600281ab000a004c0ee81bd013201fc094800b032a0c7400090c702fd0006002812903ba065418e80990746098400180b9000a01940ca8579062e000462d85910149002e009800b0005004e00281ab0006002402a4003822202cc00281ab000a00740bf8025026a141c07480b9034a01fc001801b013200840de8013032a09848c7401380f6004a012c00500fe02e4001801300c6077404c80e90096065413083a303d234d4002831d0251007600281ab0166001400e801300fe03a404c80b9034a006c0018021012e06f2010c00500ce019432281350b2a35e4443897512da24dc61486c516ea08fc1aa86210cb2292a00ec0050252004c02580b3000a004c03181dd032a0c7407481e900fe026413083a31a6a04840014013800a06ac059800501d2037c200800500fe026400e819507460984009813501d2037c31e820b0172069400d8003004205fc1148507126a2604139848714be1b0c48c823b047e08f42ea87e710c6232c01584970cc9008600e8025076a1fb40f091db0736016200ec0050026009407480df080200845f587ed006e0aac268816300760072010c80d006e016c096401381660014012807702fe04a41cb87ed00fe03a404c8021032a098405c81a5005214ac4c0889508f2004c0ee40298b923bca012c0b3000a03a403f874b013200940ca8261005200140328067037a04d42ca80df0c7a04a40568035130225fc4c28d5f112a237c639890d005a35e48f891ed0062018432e864f11b614a40f584c302dd00d600280650b2a0e8c06f8e3316ea1efc394867b0a5e150c46d803112e625dc6af8895121a3e5c6688109021e14a420d816e8063001403280df23e20014032806701be00b48f684a88053001406f80e9080201940338005004a09840ca8099037a037c03f80e9041600a40bf80b104ee312421d820f130225fc287889518e647c48f68dd90952136c2b8889f03d63e5c66880eb0061009600280e901be10040028035013200140338065037a04d42ca80e901be18f403f80ad025200940bf82770a0e051c00388df0f8223dc1a68d88804b00140328037037a03a406f863d00fe14ec0a08beb0536010425f84f9004a069400d80031066296c44389730ba60e741d2892513a6340429783fb03c6231c08f4035800a037c0748401006e00d2033c00503650196002843c8003026c0004007800e1282031c2f500010176046800080b70de40004057a0760002028cdcb0001013e80b8000809b331c000403f9c02000201bc32f000100c6003832c8057001c0e34017870e0002006c1d90001002619d8000800b02cc088800d000a002401840058002001400680a70662001400680a70012028c6d3400d800200240028315001a00ac00b8e751b9600fc01b8039800202e41208271008600e451d8347205e17ba021c47b000100fe00080050012003473a804f002e00ac0b2809f109a00dc01f81a9086223ea01fc3cd00d900de0028009001a37c401b403989ea11342188f1e806f29f41948a9a805700040028009001a005c0118e6102be2a5a00bc00d00120a02006c009000a003477f802f0d4243e2006c0a300120014006802f125e0c845ec400d80020cc406c8009802e003400b80051cea0024015800100a620340f0903b0976007c66e402b801200bc0288005062a01540d4802b0e5a00e2015c005002e00ac02d80430b2a43e478689db0e9600dc419897312da25dc6af880f18522434041835709aa013431f8321007e293c562403980ae00e42248f008073000415584ab2076) (ReplayFast.packedGroup 3 0x1c000825d01be00340ca807f105a3be41d1897f06a6221c8108c731056126486491ed17a20dbc03084a9047e23fc2d2864f0b4205fc09a860706fd00360598005035600140058099001a003c09a80150026192c3268007000202e4002803700221944026824104e200e402180ab035e124c1a44015800e00dc00a838f0032014435d400f8046001a006c0b9000a026412e800d026a003c009c00101720014001806500ce002c004807f105a05fc2838353148e01cc6b1822b12e625d446f893706aa1b12007c00700022e34140400d800a06ac05c80070002017c03c400b817200140d240098172019400080050655)) (q (ReplayFast.packedGroup 1 0x1c007800d00fe20b40ca80990746221c008802f03ba04d42ca81bd042205fc44781288023001c011800f800a0b9405c806500ce002400180050016) (ReplayFast.packedGroup 0 0x888005035602cc03280090016000c00280b90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h64 h76 h100 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z3963,Z937,Z937⟩,(R u1 Z1649 1),Z2432⟩,⟨⟨(R u7 Z297 7),Z3546,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1130 7),(R Z4030 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,Z2610⟩,⟨⟨(R Z522 u76 76),Z3750,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1347 u59 59),(R Z4099 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2051,Z2793⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,(R u100 Z2257 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z3979 u76 76),Z980,Z980⟩,(R Z1717 u36 36),Z2465⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3589,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1196,Z4047,Z1196,Z1196⟩,(R u6 Z1921 6),(R u52 Z2658 52)⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,⟨Z1385,Z4126,Z1385,Z1385⟩,(R Z2138 u58 58),Z2817⟩,⟨⟨(R Z787 u76 76),Z3909,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1546,(R Z2351 u45 45),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3427,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),(R Z3997 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1769 u36 36),(R u57 Z2496 57)⟩,⟨⟨Z421,Z3642,Z421,Z421⟩,⟨(R u57 Z1235 57),(R Z4064 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),Z2719⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1419,Z4142,Z1419,Z1419⟩,Z2177,Z2845⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,Z1570,Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4013,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),(R u52 Z2557 52)⟩,⟨⟨Z474,Z3706,Z474,Z474⟩,⟨Z1309,Z4082,Z1309,Z1309⟩,(R u71 Z2002 71),Z2764⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,⟨(R Z1454 u61 61),Z4158,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2223,Z2899⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1622,Z2412,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,Z3967,Z947,Z947⟩,(R u1 Z1656 1),Z2436⟩,⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z530,Z3759,Z530,Z530⟩,⟨Z1365,(R Z4114 u45 45),Z1365,Z1365⟩,(R u57 Z2072 57),Z2800⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,(R u100 Z2266 100),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z989,Z3983,Z989,Z989⟩,Z1724,Z2470⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3596,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1204,Z4052,Z1204,Z1204⟩,Z1926,(R u52 (R Z2668 u36 36) 52)⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨Z1395,Z4130,Z1395,Z1395⟩,(R Z2143 u58 58),Z2824⟩,⟨⟨(R u1 Z802 1),(R Z3913 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1552,Z2357,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1775 100),(R u57 Z2503 57)⟩,⟨⟨Z431,Z3661,Z431,Z431⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3829,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1427 u76 76),Z4146,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2188,Z2858⟩,⟨⟨Z868,Z3931,Z868,Z868⟩,Z1578,Z2382,Z3291⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),(R Z4017 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1843 100),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z481,Z3712,Z481,Z481⟩,⟨(R (R Z1319 u89 89) u122 122),Z4086,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2011,Z2771⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,Z2229,(R Z2908 u116 116)⟩,⟨⟨Z907,Z3949,Z907,Z907⟩,Z1628,Z2416,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z960 52),Z3971,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u65 Z1679 65),Z2446⟩,⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),(R Z4039 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z534,Z3765,Z534,Z534⟩,⟨(R Z1373 u123 123),Z4118,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2086 u45 45),Z2806⟩,⟨⟨Z746,Z3900,Z746,Z746⟩,Z1525,Z2329,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1000 u116 116),Z3987,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u100 Z1731 100),Z2482⟩,⟨⟨(R u1 Z377 1),Z3608,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,⟨Z1403,(R Z4134 u45 45),Z1403,Z1403⟩,(R (R Z2164 u105 105) u122 122),Z2836⟩,⟨⟨Z814,Z3919,Z814,Z814⟩,Z1561,Z2361,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,Z2541⟩,⟨⟨Z440,Z3684,Z440,Z440⟩,⟨Z1286,Z4073,Z1286,Z1286⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,Z4150,Z1431,Z1431⟩,(R Z2195 u59 59),(R u52 Z2865 52)⟩,⟨⟨Z876,Z3935,Z876,Z876⟩,Z1584,Z2390,Z3296⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,(R Z4022 u76 76),Z1110,Z1110⟩,(R (R u100 Z1849 100) u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z495,Z3718,Z495,Z495⟩,⟨Z1328,(R Z4091 u32 32),Z1328,Z1328⟩,(R Z2034 u36 36),Z2782⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1499,Z4166,Z1499,Z1499⟩,Z2236,(R u57 Z2926 57)⟩,⟨⟨Z921,(R Z3953 u32 32),Z921,Z921⟩,Z1635,Z2421,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z967 52),Z3975,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1701,(R Z2459 u64 64)⟩,⟨⟨Z315,Z3578,Z315,Z315⟩,⟨Z1176,Z4043,Z1176,Z1176⟩,(R u6 Z1914 6),(R u52 Z2651 52)⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,⟨Z1378,Z4122,Z1378,Z1378⟩,Z2122,Z2810⟩,⟨⟨Z768,Z3905,Z768,Z768⟩,Z1531,Z2343,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z1009,Z3993,Z1009,Z1009⟩,Z1746,Z2486⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1229 57),Z4060,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1410,(R Z4138 u45 45),Z1410,Z1410⟩,(R Z2169 u122 122),Z2840⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2368,Z3211⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3472,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1826 100),Z2548⟩,⟨⟨Z457,Z3691,Z457,Z457⟩,⟨(R Z1294 u58 58),(R Z4077 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1450 u61 61),Z4154,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2219 u105 105) u123 123),Z2889⟩,⟨⟨Z886,Z3940,Z886,Z886⟩,Z1616,(R Z2404 u45 45),Z3300⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1124 7),(R Z4026 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1858,(R u52 Z2600 52)⟩,⟨⟨Z513,Z3724,Z513,Z513⟩,⟨Z1339,(R Z4095 u32 32),Z1339,Z1339⟩,(R u100 Z2043 100),Z2786⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,(R u100 Z2251 100),Z3052⟩,⟨⟨Z929,Z3959,Z929,Z929⟩,Z1639,Z2427,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z939,Z3964,Z939,Z939⟩,(R u1 Z1650 1),Z2433⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),(R Z4031 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2613⟩,⟨⟨(R Z524 u76 76),Z3754,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1348 u59 59),(R Z4100 u32 32),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u100 Z2054 100),Z2794⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R u100 Z2260 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z3980 u76 76),Z982,Z982⟩,(R u100 Z1720 100),Z2466⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3591,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1198,Z4048,Z1198,Z1198⟩,(R u6 Z1923 6),(R u52 Z2660 52)⟩,⟨⟨(R Z601 u5 5),Z3786,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4127,Z1389,Z1389⟩,(R Z2140 u58 58),Z2820⟩,⟨⟨(R Z791 u76 76),Z3910,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1547,(R Z2353 u45 45),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3432,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),(R Z3998 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1770 u36 36),(R u57 Z2497 57)⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,⟨Z1269,Z4066,Z1269,Z1269⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3826,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1422 u76 76),Z4143,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2181,Z2849⟩,⟨⟨Z860,Z3928,Z860,Z860⟩,Z1571,Z2377,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1834 100),Z2560⟩,⟨⟨Z477,Z3707,Z477,Z477⟩,⟨Z1312,Z4083,Z1312,Z1312⟩,(R u71 Z2003 71),Z2767⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,⟨(R Z1475 u89 89),Z4159,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2224,Z2901⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1624,Z2413,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3968,Z951,Z951⟩,(R u1 Z1658 1),Z2437⟩,⟨⟨(R u71 Z308 71),Z3568,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),(R Z4035 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z531,Z3760,Z531,Z531⟩,⟨(R (R Z1370 u89 89) u123 123),Z4115,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2074 57),Z2801⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,(R Z2272 u76 76),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,Z3984,Z991,Z991⟩,Z1725,Z2474⟩,⟨⟨Z368,Z3598,Z368,Z368⟩,⟨Z1207,Z4053,Z1207,Z1207⟩,(R u70 Z1935 70),(R u52 (R Z2671 u36 36) 52)⟩,⟨⟨Z610,Z3793,Z610,Z610⟩,⟨(R Z1400 u32 32),Z4131,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2154,Z2829⟩,⟨⟨(R u1 Z804 1),(R Z3914 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1553,Z2358,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3439,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1055 u69 69),Z4002,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1777 100),(R u57 Z2505 57)⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,⟨Z1275,Z4070,Z1275,Z1275⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,(R Z2191 u59 59),Z2859⟩,⟨⟨Z872,Z3932,Z872,Z872⟩,Z1579,Z2387,Z3292⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),(R Z4018 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1846 100) u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨(R (R Z1320 u89 89) u122 122),Z4087,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2013,Z2776⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,Z2230,Z2909⟩,⟨⟨Z913,Z3950,Z913,Z913⟩,Z1629,Z2418,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z961 52),Z3972,(R u52 Z961 52),(R u52 Z961 52)⟩,(R (R Z1687 u105 105) u113 113),Z2450⟩,⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z537,Z3767,Z537,Z537⟩,⟨(R (R Z1374 u89 89) u123 123),Z4119,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2117,Z2807⟩,⟨⟨Z752,Z3901,Z752,Z752⟩,Z1526,Z2340,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1001 u116 116),Z3988,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u100 Z1733 100),Z2483⟩,⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1223 57),Z4057,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2701⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1405,(R Z4135 u45 45),Z1405,Z1405⟩,(R (R Z2166 u105 105) u122 122),Z2837⟩,⟨⟨(R u65 Z821 65),Z3920,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2362,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),Z4006,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R u52 Z2542 52)⟩,⟨⟨Z443,Z3686,Z443,Z443⟩,⟨(R Z1291 u58 58),Z4074,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3839,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1433,Z4151,Z1433,Z1433⟩,Z2203,(R Z2883 u64 64)⟩,⟨⟨Z880,Z3936,Z880,Z880⟩,Z1585,Z2392,Z3297⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1118 7),(R (R Z4023 u45 45) u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 Z1850 100) u116 116),Z2594⟩,⟨⟨Z496,Z3719,Z496,Z496⟩,⟨Z1330,(R Z4092 u32 32),Z1330,Z1330⟩,(R u100 Z2038 100),Z2783⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1500,Z4167,Z1500,Z1500⟩,Z2239,(R u57 Z2927 57)⟩,⟨⟨Z924,(R Z3954 u32 32),Z924,Z924⟩,Z1636,Z2422,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z3976,Z972,Z972⟩,Z1710,(R Z2460 u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3579,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1184 u32 32),Z4044,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1915 6),(R u52 Z2652 52)⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,⟨Z1379,(R Z4123 u45 45),Z1379,Z1379⟩,Z2124,Z2811⟩,⟨⟨Z775,Z3906,Z775,Z775⟩,Z1532,Z2345,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1760,Z2487⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1231 57),Z4061,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),Z2710⟩,⟨⟨(R u6 Z638 6),Z3817,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1412,(R Z4139 u45 45),Z1412,Z1412⟩,Z2170,Z2841⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1566,Z2369,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3479,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1827 100),Z2551⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨(R Z1295 u58 58),Z4079,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1451 u61 61),Z4155,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2220 u105 105) u123 123),Z2893⟩,⟨⟨Z889,Z3941,Z889,Z889⟩,Z1617,Z2409,Z3301⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3522,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1126 7),(R Z4027 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1864,(R u52 Z2601 52)⟩,⟨⟨Z516,Z3742,Z516,Z516⟩,⟨(R Z1344 u59 59),(R Z4096 u32 32),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2045,Z2790⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2252,(R u52 Z3072 52)⟩,⟨⟨Z931,Z3960,Z931,Z931⟩,Z1640,Z2429,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z3965,Z942,Z942⟩,(R u1 Z1653 1),Z2434⟩,⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,(R Z2620 u59 59)⟩,⟨⟨(R Z525 u76 76),Z3756,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1353,(R Z4101 u32 32),Z1353,Z1353⟩,Z2061,Z2796⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2261,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z3981,Z985,Z985⟩,(R u100 Z1721 100),Z2468⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3593,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1200,Z4049,Z1200,Z1200⟩,(R u6 Z1924 6),(R u52 Z2662 52)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3787,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1390,Z4128,Z1390,Z1390⟩,(R Z2141 u58 58),Z2821⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2354 u45 45),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3433,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,(R u100 Z1773 100),(R u57 Z2499 57)⟩,⟨⟨Z425,Z3645,Z425,Z425⟩,⟨Z1270,Z4067,Z1270,Z1270⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3827,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1425 u76 76),Z4144,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2183,Z2850⟩,⟨⟨Z863,Z3929,Z863,Z863⟩,Z1572,Z2380,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),(R Z4015 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1836 100),(R Z2566 u58 58)⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨(R (R Z1317 u89 89) u122 122),Z4084,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2004 71),Z2768⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,Z2226,(R Z2906 u116 116)⟩,⟨⟨Z900,Z3947,Z900,Z900⟩,Z1625,Z2414,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z3969,Z954,Z954⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨(R u71 Z309 71),Z3569,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,⟨(R (R Z1371 u89 89) u123 123),Z4116,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2078 57),Z2803⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1522,(R u125 Z2305 125),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z994,Z3985,Z994,Z994⟩,Z1727,Z2475⟩,⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1210,(R Z4054 u45 45),Z1210,Z1210⟩,(R u70 Z1938 70),(R u52 (R Z2672 u36 36) 52)⟩,⟨⟨Z612,Z3794,Z612,Z612⟩,⟨(R Z1401 u32 32),(R Z4132 u45 45),(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2158,Z2833⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1555 u32 32),Z2359,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3441,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,(R u100 Z1778 100),(R u57 Z2506 57)⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,⟨Z1277,Z4071,Z1277,Z1277⟩,(R u7 Z1976 7),(R u125 Z2728 125)⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,(R Z2193 u59 59),(R u52 Z2860 52)⟩,⟨⟨Z873,Z3933,Z873,Z873⟩,Z1582,Z2388,Z3294⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),(R (R Z4019 u32 32) u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1847 100),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z490,Z3715,Z490,Z490⟩,⟨(R Z1321 u122 122),Z4088,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2019,Z2780⟩,⟨⟨(R u7 Z697 7),Z3873,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1490,Z4164,Z1490,Z1490⟩,Z2233,(R Z2910 u116 116)⟩,⟨⟨Z916,Z3951,Z916,Z916⟩,Z1630,Z2419,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z964 52),Z3973,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1693,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,(R u6 Z1909 6),(R u52 Z2648 52)⟩,⟨⟨Z539,Z3771,Z539,Z539⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,Z2118,Z2808⟩,⟨⟨(R Z760 u32 32),(R Z3903 u76 76),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1529,Z2341,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1002 u116 116),(R Z3989 u32 32),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1736,Z2484⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1225 57),Z4058,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2704⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1406,(R Z4136 u45 45),Z1406,Z1406⟩,(R (R Z2167 u105 105) u122 122),Z2838⟩,⟨⟨(R u65 Z824 65),(R Z3921 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2366,Z3198⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1073 6),Z4007,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R u52 Z2545 52)⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,⟨(R Z1292 u58 58),Z4075,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1439,Z4152,Z1439,Z1439⟩,Z2214,Z2887⟩,⟨⟨Z882,Z3937,Z882,Z882⟩,Z1586,Z2399,Z3298⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),(R Z4024 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R u100 Z1851 100) u116 116),(R u52 Z2595 52)⟩,⟨⟨Z500,Z3721,Z500,Z500⟩,⟨Z1334,(R (R Z4093 u32 32) u45 45),Z1334,Z1334⟩,Z2039,Z2784⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1502 u32 32),Z2242,(R u57 Z2928 57)⟩,⟨⟨Z926,Z3957,Z926,Z926⟩,Z1637,Z2424,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z3977,Z978,Z978⟩,(R Z1715 u36 36),(R Z2461 u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3581,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1187 u32 32),Z4045,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1918 6),(R u52 Z2654 52)⟩,⟨⟨Z552,Z3778,Z552,Z552⟩,⟨Z1383,Z4124,Z1383,Z1383⟩,Z2130,Z2814⟩,⟨⟨Z781,Z3907,Z781,Z781⟩,Z1534,Z2346,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3635,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1232 57),Z4062,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,Z2712⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1414,Z4140,Z1414,Z1414⟩,Z2171,Z2843⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,Z1567,Z2371,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3483,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1084,Z4011,Z1084,Z1084⟩,(R u100 Z1829 100),(R u52 Z2553 52)⟩,⟨⟨(R Z468 u76 76),Z3701,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1306,Z4080,Z1306,Z1306⟩,(R u71 Z1997 71),Z2761⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1452 u61 61),Z4156,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2221 u123 123),Z2894⟩,⟨⟨Z892,(R Z3943 u76 76),Z892,Z892⟩,Z1618,Z2410,Z3302⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1127 7),(R Z4028 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1874 u5 5) u45 45),Z2606⟩,⟨⟨Z519,Z3746,Z519,Z519⟩,⟨(R Z1345 u59 59),(R Z4097 u32 32),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u100 Z2048 100),Z2791⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R u100 Z2254 100),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z933,(R Z3961 u45 45),Z933,Z933⟩,(R u1 Z1644 1),Z2430,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z3966,Z945,Z945⟩,(R u1 Z1655 1),Z2435⟩,⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,Z2639⟩,⟨⟨Z528,Z3758,Z528,Z528⟩,⟨Z1356,Z4113,Z1356,Z1356⟩,(R u57 Z2067 57),Z2797⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R u100 Z2263 100),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z988,Z3982,Z988,Z988⟩,(R u100 Z1722 100),Z2469⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3595,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1202,(R Z4050 u32 32),Z1202,Z1202⟩,(R u6 Z1925 6),(R u52 Z2665 52)⟩,⟨⟨Z607,Z3789,Z607,Z607⟩,⟨Z1391,Z4129,Z1391,Z1391⟩,(R Z2142 u58 58),Z2823⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2356,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1774 100),(R u57 Z2502 57)⟩,⟨⟨Z427,Z3651,Z427,Z427⟩,⟨Z1272,(R Z4068 u45 45),Z1272,Z1272⟩,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3828,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1426 u76 76),Z4145,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2185,Z2856⟩,⟨⟨Z866,Z3930,Z866,Z866⟩,Z1573,Z2381,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),(R Z4016 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1840 100),Z2586⟩,⟨⟨Z480,Z3710,Z480,Z480⟩,⟨(R (R Z1318 u89 89) u122 122),Z4085,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2005,Z2770⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,Z2227,(R Z2907 u116 116)⟩,⟨⟨Z903,Z3948,Z903,Z903⟩,Z1627,Z2415,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z955 52),Z3970,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u65 Z1673 65),Z2440⟩,⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,⟨(R (R Z1372 u89 89) u123 123),Z4117,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2080 57),Z2804⟩,⟨⟨Z739,Z3899,Z739,Z739⟩,Z1523,(R Z2324 u105 105),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z999 u116 116),Z3986,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u100 Z1730 100),Z2476⟩,⟨⟨(R u1 Z373 1),Z3606,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1212,Z4055,Z1212,Z1212⟩,(R u70 Z1941 70),(R u52 (R Z2673 u36 36) 52)⟩,⟨⟨Z613,Z3799,Z613,Z613⟩,⟨Z1402,(R Z4133 u45 45),Z1402,Z1402⟩,Z2161,Z2835⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1558 u32 32),Z2360,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3443,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1780 100),Z2511⟩,⟨⟨Z437,Z3675,Z437,Z437⟩,⟨Z1283,Z4072,Z1283,Z1283⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1430,Z4149,Z1430,Z1430⟩,(R Z2194 u59 59),Z2862⟩,⟨⟨Z875,Z3934,Z875,Z875⟩,Z1583,Z2389,Z3295⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),(R Z4021 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1848 100) u116 116),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z493,Z3716,Z493,Z493⟩,⟨Z1322,Z4089,Z1322,Z1322⟩,Z2025,Z2781⟩,⟨⟨(R u7 Z700 7),Z3874,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,Z2235,(R Z2911 u116 116)⟩,⟨⟨Z919,Z3952,Z919,Z919⟩,Z1634,Z2420,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z966 52),Z3974,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1698,(R Z2458 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3577,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1163,Z4042,Z1163,Z1163⟩,(R u6 Z1912 6),(R u52 Z2649 52)⟩,⟨⟨Z549,Z3773,Z549,Z549⟩,⟨Z1377,Z4121,Z1377,Z1377⟩,Z2121,Z2809⟩,⟨⟨(R Z763 u32 32),(R Z3904 u76 76),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1530,Z2342,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1003 u116 116),(R Z3990 u32 32),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1744,Z2485⟩,⟨⟨(R u1 Z386 1),Z3620,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1226 57),Z4059,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2706⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,⟨Z1408,(R Z4137 u45 45),Z1408,Z1408⟩,(R (R Z2168 u105 105) u122 122),Z2839⟩,⟨⟨(R u65 Z830 65),(R Z3922 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,Z2367,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3470,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1074 6),Z4008,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2547⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,⟨(R Z1293 u58 58),Z4076,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1440,Z4153,Z1440,Z1440⟩,(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨⟨Z884,Z3938,Z884,Z884⟩,Z1615,Z2401,Z3299⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3519,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1122 7),(R Z4025 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,(R u52 Z2598 52)⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,⟨Z1336,(R Z4094 u32 32),Z1336,Z1336⟩,(R u100 Z2042 100),Z2785⟩,⟨⟨(R u7 Z706 7),Z3878,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1505 u32 32),Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z928,Z3958,Z928,Z928⟩,Z1638,Z2425,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z3978,Z979,Z979⟩,(R Z1716 u36 36),Z2464⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3586,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,(R u6 Z1920 6),(R u52 Z2656 52)⟩,⟨⟨Z553,Z3780,Z553,Z553⟩,⟨Z1384,Z4125,Z1384,Z1384⟩,Z2135,Z2815⟩,⟨⟨(R Z786 u76 76),Z3908,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1545,Z2348,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3425,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,(R Z1768 u36 36),(R u57 Z2493 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3641,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1234 57),Z4063,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1958,Z2713⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,Z2174,Z2844⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1569,Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3486,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4012,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1830 100),(R u52 Z2554 52)⟩,⟨⟨(R Z469 u76 76),Z3703,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1307,(R Z4081 u45 45),Z1307,Z1307⟩,(R u71 Z2000 71),Z2762⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1453 u61 61),Z4157,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2222 u105 105) u123 123),Z2895⟩,⟨⟨Z894,(R Z3944 u76 76),Z894,Z894⟩,Z1621,Z2411,Z3303⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3545,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1129 7),(R Z4029 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,Z2607⟩,⟨⟨(R Z521 u76 76),Z3749,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1346 u59 59),(R Z4098 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u100 Z2049 100),Z2792⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2255,Z3097⟩,⟨⟨Z935,(R Z3962 u45 45),Z935,Z935⟩,(R u1 Z1647 1),Z2431,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
