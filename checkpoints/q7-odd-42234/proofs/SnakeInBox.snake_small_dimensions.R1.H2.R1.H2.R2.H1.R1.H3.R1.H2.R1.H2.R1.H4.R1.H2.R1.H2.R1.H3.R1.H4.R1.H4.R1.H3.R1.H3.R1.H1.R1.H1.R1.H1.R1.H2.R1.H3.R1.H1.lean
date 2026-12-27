import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2313018 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203773386943) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 15301640288) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 3984965149814424109092)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 1450033) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 101715631349911) (lf 1015815) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 1728659) (lf 132507192090831)) (node (node (lf 88521357631641) (lf 139649252048936) (lf 88521357631641) (lf 88521357631641)) (lf 105565801365676) (lf 999920078253867162) (lf 1859763))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 10994736874783114616866) (lf 15436054630) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369543875) (lf 1892455)) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 7315628109) (lf 131407411962027)) (node (node (lf 87421711769747) (lf 14362001425) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 118761350267028) (lf 8855513644349823500462)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (lf 69823216672815) (lf 69825498701915) (lf 7986798679))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 1015813) (lf 30238650343447) (lf 30238650343447)) (lf 837769598262853778) (lf 6375989319) (lf 62129722662957)) (node (node (lf 10805813403) (lf 1015825) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 999917878962176198) (lf 132507192074417)) (node (node (lf 1026915284114751620) (lf 128655343566906) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866527) (lf 1144036915530088654) (lf 140754200363192))) (node (node (node (lf 385041) (lf 3260721) (lf 385041) (lf 385041)) (lf 4228243499) (lf 15638143173) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 62128917192781) (lf 1080994217999302828)) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 2040025) (lf 974965)) (node (node (lf 127005875298467) (lf 14362083414) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744829) (lf 6913024067) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 1153061708313116862) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 16643981408) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 130307766132963)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 91882494649641645491191824) (lf 120410416439491) (lf 1925227)) (node (node (lf 101715631349909) (lf 10200743953) (lf 101715631349909) (lf 101715631349909)) (lf 31339772715033) (lf 14698569923) (lf 132507192058031)) (node (node (lf 864779649745649808) (lf 14362001460) (lf 864779649745649808) (lf 864779649745649808)) (lf 105565801250972) (lf 1810525) (lf 8121131109))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 15704490090) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 4353900032388126785574)) (node (node (lf 14161240211) (lf 786437) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 120407060603027) (lf 786449) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 52232775721031) (lf 1974385)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 69825498701903) (lf 66527500640313))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 14027382981) (lf 1908841)) (node (node (lf 47832447049751) (lf 1187975) (lf 47832447049751) (lf 47832447049751)) (lf 4279914871868140961812) (lf 14027448519) (lf 68726792429613)) (node (node (lf 10805813397) (lf 92369177608216) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 999917328870719638) (lf 132507057856689)) (node (node (lf 56628540153895) (lf 139650460008506) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548590) (lf 1144036915261587614) (lf 1153058409375531192))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 14564335753) (lf 16175145191)) (node (node (lf 7896026205551489900678) (lf 786439) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 16174948559) (lf 69826572574823)) (node (node (lf 14966595743) (lf 100066832859176) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 1794139) (lf 958515)) (node (node (lf 8486322021408760414342) (lf 131955757547606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744817) (lf 15369789635) (lf 563017030879117372)))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 128658162139236) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 130307766132933)) (node (node (lf 1543675923) (lf 425989) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 981897982156300482) (lf 4501492001575335968810)) (node (node (lf 6789122479188201341064) (lf 426001) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 14832787605) (lf 131407411994831)) (node (node (lf 3615787041520735256611) (lf 15435874356) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356211759) (lf 68725987057741) (lf 7852564533))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 139654083887216) (lf 102816082649251) (lf 102816082649251)) (lf 12027664488512300269574) (lf 128108608643239)) (node (node (lf 29139004497941) (lf 15435874309) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14832738501) (lf 1941613)) (node (node (lf 120409073901723) (lf 15435874321) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 4353854988144777773078) (lf 508967238280806448)) (node (node (lf 55528894341157) (lf 12214829110) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 69825364418591) (lf 4464643554372395663416))) (node (node (node (lf 1286277) (lf 3277089) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 14564335815) (lf 66528037642343)) (node (node (lf 100615582834835) (lf 11275395112) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 14966972619) (lf 130307900350669)) (node (node (lf 14832345237) (lf 105563317338136) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 66526426882073) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 125357211287616) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 436900847076180000) (lf 8389615675))) (node (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 1044949476048404616) (lf 15638257833)) (node (node (lf 3246879176145877778452) (lf 15435874311) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 855785096552530070) (lf 6107619411) (lf 69826438324327)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 122610379350219) (lf 974899)) (node (node (lf 2066251531580122365960) (lf 14630518874) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197728417) (lf 15504007331) (lf 572024230805094494)))) (node (node (node (node (lf 873787397950718084) (lf 141304291786944) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 139653278580836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1614019) (lf 1062977070778040484)) (node (node (lf 5570224147) (lf 12482723845) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 5436448837) (lf 130307900334283)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 14832672917) (lf 140203773452495)) (node (node (lf 15235063971) (lf 1015860) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 14832853149) (lf 8121147447))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 14430101703) (lf 131407143526567)) (node (node (lf 10537312403) (lf 16107044869) (lf 10537312403) (lf 10537312403)) (lf 12282388643) (lf 1695823) (lf 59930565189677)) (node (node (lf 1286173) (lf 16107044881) (lf 1286173) (lf 1286173)) (lf 1116998273120780456) (lf 122610110881991) (lf 141303419363565)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 140202699612367) (lf 141303956185273))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 15637995657) (lf 62129454227497)) (node (node (lf 118209782161559) (lf 12214919222) (lf 118209782161559) (lf 118209782161559)) (lf 4353710855362368028694) (lf 16040845519) (lf 1080994218402152652)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 14564384921) (lf 8892402629997261095088)) (node (node (lf 127005338443943) (lf 136352327729216) (lf 127005338443943) (lf 127005338443943)) (lf 292768064666533920) (lf 1859683) (lf 8255266907))) (node (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 1663051) (lf 16712016101)) (node (node (lf 84122774184073) (lf 16107044871) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 6107586579) (lf 69826438291503)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 122610245066955) (lf 811059)) (node (node (lf 3837174995301750325256) (lf 131956025983066) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933595480224) (lf 1876069) (lf 4686022498755334094910))))) (node (node (node (node (node (lf 155655) (lf 140754603065566) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 15435874400) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 4280113054993776934948)) (node (node (lf 401425) (lf 1106053) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 120410282221763) (lf 16175145129)) (node (node (lf 119307817394327) (lf 1106044) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 14698602707) (lf 132507192090799)) (node (node (lf 106113677910169) (lf 12214255668) (lf 106113677910169) (lf 106113677910169)) (lf 105565801365660) (lf 999920078253801626) (lf 1728691))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 10994736881380318609451) (lf 139653412798566) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1679557) (lf 61029808136231)) (node (node (lf 12013723795) (lf 14362386518) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 14027432139) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 14362484822) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 120960373522580) (lf 9372026984762365821102)) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (lf 69823216672799) (lf 53332690001999) (lf 7986798647))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (lf 4094009387) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 47830836387863) (lf 1089660) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286643) (lf 7449731143) (lf 68727060930637)) (node (node (lf 10537361557) (lf 1187964) (lf 10537361557) (lf 10537361557)) (lf 4501284810151336230954) (lf 999917878962176150) (lf 141303419363537)) (node (node (lf 1026915284316102788) (lf 131953878499386) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551833775) (lf 1004422578034032798) (lf 140754200232120))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (lf 7449468971) (lf 14564237449) (lf 15638257893)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 12396644407632502292496) (lf 1957999)) (node (node (lf 10805829787) (lf 10201563160) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 1777817) (lf 1007733)) (node (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 6913024035) (lf 563017031416119388)))) (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1015904) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 128108474425541)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 97318524526761) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 101715094446217) (lf 10201735192) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136297) (lf 14698569875) (lf 140203907735759)) (node (node (lf 864779649745617040) (lf 14630469684) (lf 864779649745617040) (lf 864779649745617040)) (lf 1564735) (lf 68725987057755) (lf 8121131061))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 139653681234026) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 4353927054535982366758)) (node (node (lf 7748434236364146507923) (lf 1089632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 1187936) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 48934106488855) (lf 508967238281003088)) (node (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 69825498701855) (lf 545000433883349080))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 14564253893) (lf 62129454243941)) (node (node (lf 84022336846697872777953286) (lf 10200743943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4279896855820162596884) (lf 14966989007) (lf 132507057873125)) (node (node (lf 12684894365) (lf 10200973336) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 1777753) (lf 141303419347153)) (node (node (lf 56628540137507) (lf 117660629778496) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548574) (lf 53332690051161) (lf 8523849851))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 15638143113) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 1106016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 16174948557) (lf 62129856897103)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 52233044189259) (lf 1007735)) (node (node (lf 8486322024707362447494) (lf 136353804124246) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197744801) (lf 15369789603) (lf 4612235521360850026556)))) (node (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 131956697071716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 128108474179749)) (node (node (lf 1812111379) (lf 1089588) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 1053955576194228418) (lf 131407546245347)) (node (node (lf 7969714099905612644488) (lf 1187892) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 14832836805) (lf 131407411994799)) (node (node (lf 11208532131) (lf 15704342580) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 68725987057693) (lf 8523817079))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 16644014200) (lf 129204361715875) (lf 129204361715875)) (lf 13893165251) (lf 131407277777095)) (node (node (lf 10182728842672787832836) (lf 15436128358) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405347) (lf 15906480325) (lf 62129722712165)) (node (node (lf 120409073868947) (lf 15436226662) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 4353827965996922093590) (lf 508967238012370992)) (node (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117047) (lf 122610245099727) (lf 545000433077911608))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (lf 15906250925) (lf 14027382921) (lf 62129454243881)) (node (node (lf 118207768879251) (lf 425991) (lf 118207768879251) (lf 118207768879251)) (lf 4353710855362368127014) (lf 16040714443) (lf 130307900350637)) (node (node (lf 14832607389) (lf 117657945423896) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 66526963769369) (lf 141303419314353)) (node (node (lf 100616656707747) (lf 126456722931776) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 436900847076114464) (lf 8523833451))) (node (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 1044953874094915720) (lf 136905372803301)) (node (node (lf 3246879176145877778440) (lf 15436144742) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 828762948696850582) (lf 5839151171) (lf 69826438324303)) (node (node (lf 14966579351) (lf 11275075624) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 122610379350171) (lf 1007715)) (node (node (lf 3837174995301750325284) (lf 125358956118106) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 7121298999747529801888) (lf 15772442819) (lf 572024230805094462)))) (node (node (node (node (lf 73733) (lf 1157564758855909568) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 128658296356966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369543875) (lf 1044961022799544484)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 6241787981) (lf 130307900334251)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 120960776290500) (lf 140203773452463)) (node (node (lf 11476983971) (lf 17046683700) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 121510666272924) (lf 8523800679))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 15503843527) (lf 127008828350631)) (node (node (lf 10537345173) (lf 16107217008) (lf 10537345173) (lf 10537345173)) (lf 12282388627) (lf 5436465223) (lf 68726792478797)) (node (node (lf 6241361947) (lf 16107315312) (lf 6241361947) (lf 6241361947)) (lf 1116998273120780440) (lf 122610110881943) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 12483035194) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 140202699612319) (lf 141303956054201))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 14564335813) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 12483354682) (lf 100615985488019) (lf 100615985488019)) (lf 4353710854812276670486) (lf 8781650092566125297862) (lf 1080994218402152620)) (node (node (lf 6375612447) (lf 126454038577176) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 16711885015) (lf 9445818464107209818288)) (node (node (lf 127005875314855) (lf 12885917760) (lf 127005875314855) (lf 127005875314855)) (lf 292768064398032928) (lf 6913040483) (lf 8255266875))) (node (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 101715094462613) (lf 16107233392) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 1761491) (lf 110620845065368920025317422)) (node (node (lf 53328528793625) (lf 131952670539816) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 122610245001371) (lf 679987)) (node (node (lf 3837174995301750308872) (lf 136354072559706) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602264933327044768) (lf 59930430971941) (lf 141304358887647))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754603065534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 15704342624) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 4280131069392286416932)) (node (node (lf 663569) (lf 1187845) (lf 663569) (lf 663569)) (lf 91880723694654925561987088) (lf 129206375243971) (lf 16712016041)) (node (node (lf 101715094462601) (lf 17046683655) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 14430134467) (lf 140203907735783)) (node (node (lf 106113677893785) (lf 12482723892) (lf 106113677893785) (lf 106113677893785)) (lf 864795044787617948) (lf 990912328639266970) (lf 15168323762))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 96218878664867) (lf 131957099724906) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 4353927054535982596166)) (node (node (lf 14161207443) (lf 14630469637) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497287824) (lf 13758980293) (lf 129207851638955)) (node (node (lf 120407194837147) (lf 14630469649) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 120960776175764) (lf 9372026984762097385646)) (node (node (lf 8338730055520019054755) (lf 12214599734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96111964126363120197550110) (lf 69825498701911) (lf 7986667575))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (lf 7315365933) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 17046683653) (lf 47832447000599) (lf 47832447000599)) (lf 2213861519564692815892) (lf 7449862223) (lf 68727060930605)) (node (node (lf 12684861595) (lf 17046683665) (lf 12684861595) (lf 12684861595)) (lf 4501284810151336230938) (lf 972895731106496662) (lf 141303419363505)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 1144036915530088606) (lf 136904768684216))) (node (node (node (lf 385055) (lf 3277119) (lf 385055) (lf 385055)) (lf 4228243495) (lf 15637979273) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 14630469639) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 12396716465226540220432) (lf 62129856929895)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 16711884953) (lf 958563)) (node (node (lf 6715398561535624495238) (lf 126458199326806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744825) (lf 15504023779) (lf 563017031416119356)))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 17046683744) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 128108474425509)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 106114751783085) (lf 129207314800843) (lf 4501501009324950700106)) (node (node (lf 119309428007061) (lf 11274616849) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 14564352197) (lf 140203907735727)) (node (node (lf 864779649611399312) (lf 786484) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738356244535) (lf 68725718605901) (lf 8389566565))) (node (node (node (lf 188423) (lf 3260681) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 136355548954736) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 4353927053985891008550)) (node (node (lf 1220629) (lf 15301640197) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 102815008776339) (lf 15301640209) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 4353854988144777773126) (lf 508967238281003056)) (node (node (lf 29140078370853) (lf 131953610063926) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 69825364451415) (lf 545000433883349048))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 15637995717) (lf 66527500755045)) (node (node (lf 84023517438318590189256710) (lf 10201653272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4279914870218672078868) (lf 16040730831) (lf 132507057873101)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 66526963769431) (lf 141303419347121)) (node (node (lf 56628540203047) (lf 119859653066816) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 53332690051105) (lf 8389615723))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1044953874766020804) (lf 16712016103)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 1080978823360118928) (lf 69826572574799)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 52233044189211) (lf 974947)) (node (node (lf 8486322024707295297670) (lf 14362312790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728441) (lf 15772475619) (lf 563013732344234044)))) (node (node (node (node (lf 1597587) (lf 141304291852528) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 130307497435301)) (node (node (lf 3422724115) (lf 12214255621) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 1053962173398221003) (lf 131407546245323)) (node (node (lf 7969822190145161576596) (lf 12214255633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 14832836757) (lf 140203773485263)) (node (node (lf 11476967587) (lf 16107044916) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 12839366271999406604316) (lf 8121147495))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (lf 14430036163) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 15704342533) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 15906611405) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 15704342545) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 4353854988144777674774) (lf 508966138500743216)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 140202699612375) (lf 544999333566283832))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 15638143175) (lf 66527500754985)) (node (node (lf 100615985504407) (lf 1105972) (lf 100615985504407) (lf 100615985504407)) (lf 4353710855362368126998) (lf 14966972615) (lf 132507057823949)) (node (node (lf 8117414157133615939732) (lf 119856968712216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 1777879) (lf 9445818464107210014928)) (node (node (lf 127004935774371) (lf 128655746220096) (lf 127004935774371) (lf 127004935774371)) (lf 35738356228129) (lf 436900846807679008) (lf 8523833435))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1044953874766020744) (lf 16175145189)) (node (node (lf 3246879176145877762056) (lf 15704342535) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 855785096552431766) (lf 5839151123) (lf 69826438324271)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 121510733439131) (lf 1007699)) (node (node (lf 3837138962656239321096) (lf 126458467762266) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9445602264933595545776) (lf 15772442787) (lf 572024230804963390)))) (node (node (node (node (lf 172037) (lf 141303889133760) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 131956831289446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 12885426181) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 7315529805) (lf 130307900137643)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 990910679371776148) (lf 9372026984762366017742)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 1826911) (lf 8523800663))) (node (node (node (lf 9739988966106397196292) (lf 3244303) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944578930204834) (lf 15503909063) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 16643981317) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824099) (lf 6376005711) (lf 68726792478765)) (node (node (lf 4093878293) (lf 16643981329) (lf 4093878293) (lf 4093878293)) (lf 1116994424628641944) (lf 122609976631447) (lf 132507192107185)) (node (node (lf 774711505958748292) (lf 125356808634426) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866551) (lf 140202699579599) (lf 136904835801273))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 15638077637) (lf 66528037642281)) (node (node (lf 118208171532435) (lf 12885426183) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091763) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 14564384921) (lf 9445818464106941382832)) (node (node (lf 100617059360931) (lf 139650862661696) (lf 100617059360931) (lf 100617059360931)) (lf 292766964886405152) (lf 7181475939) (lf 8255135803))) (node (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 113813212455107) (lf 15638241449)) (node (node (lf 119307280507029) (lf 16643981319) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 1794259) (lf 132507192090855)) (node (node (lf 53330676293657) (lf 136350717116456) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 120410684874907) (lf 4501537042519412064306)) (node (node (lf 97318121824421) (lf 14630748250) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 4280131071041755430980) (lf 141304358887615))))) (node (node (node (node (node (lf 1204357) (lf 140754602934462) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 16107044960) (lf 101716168335497) (lf 101716168335497)) (lf 14161584323) (lf 4280131071041755185188)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 9150666052579048063144)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023607) (lf 14430134419) (lf 132507192058063)) (node (node (lf 725166411895472272) (lf 12885426228) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916332482716) (lf 999919527894007962) (lf 8389599349))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (lf 1876165) (lf 4353927054535982596134)) (node (node (lf 12013756563) (lf 14630821978) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 102814874558611) (lf 14630920282) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 53332690001951) (lf 2039929))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (lf 11879686315) (lf 8486466157489704943750) (lf 1071983720075411622)) (node (node (lf 47832446984211) (lf 17046741118) (lf 47832446984211) (lf 47832446984211)) (lf 4279914871868140961828) (lf 14027448523) (lf 68726792429645)) (node (node (lf 14832345243) (lf 17046839422) (lf 14832345243) (lf 14832345243)) (lf 4501275802401721630746) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 56628003282983) (lf 12483264570) (lf 56628003282983) (lf 56628003282983)) (lf 7084410014100092207262) (lf 1144036915530023070) (lf 1153058409375531192))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 15638143185) (lf 136905372803303)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642841255) (lf 14027448525) (lf 69826572574827)) (node (node (lf 12819112095) (lf 11274715176) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 16711884953) (lf 958547)) (node (node (lf 8486285992611741450374) (lf 128657222615126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691323553) (lf 15772459235) (lf 563017031415988284)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 126459138850916) (lf 101716168319113) (lf 101716168319113)) (lf 15235342531) (lf 130307497681093)) (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 129207314768067) (lf 4501501009324950700074)) (node (node (lf 119309428072601) (lf 11275477032) (lf 119309428072601) (lf 119309428072601)) (lf 35737953542185) (lf 14564352149) (lf 140203773485287)) (node (node (lf 1335331) (lf 15301640244) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 68725718605853) (lf 8389566517))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 16107143280) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 29138736029715) (lf 15301910628) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 3468384250458863616022) (lf 4169459615997977296944)) (node (node (lf 55528894308389) (lf 136351656640566) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 69825364451407) (lf 545000433883217976))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 13356277897) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 11274616839) (lf 87421443301523) (lf 87421443301523)) (lf 4279914871868140847124) (lf 13893198023) (lf 132507057873069)) (node (node (lf 12684861589) (lf 102264782405656) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 53332287348761) (lf 132507057660081)) (node (node (lf 88859811084653856798556166) (lf 12885688384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 436900847076180048) (lf 8389615707))) (node (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 972891882010476680) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530086) (lf 1728595) (lf 69826572574767)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 122610379350227) (lf 974931)) (node (node (lf 1384489) (lf 139652339056726) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 15504007363) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 141304291852480) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 15301836900) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1459208065340948484) (lf 1062977070778040516)) (node (node (lf 5570207763) (lf 12214902838) (lf 5570207763) (lf 5570207763)) (lf 106114751766697) (lf 6241755211) (lf 131407546245291)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 14564237461) (lf 140203773485231)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (lf 69823350956079) (lf 14832853197) (lf 8121147479))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 17046683772) (lf 129205167022243) (lf 129205167022243)) (lf 15503777987) (lf 131407143526599)) (node (node (lf 10268876947) (lf 15704563818) (lf 10268876947) (lf 10268876947)) (lf 12550856883) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 15704662122) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495894168) (lf 4353854987594686316566) (lf 132507192107241)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 122610245099679) (lf 141303956185305))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 14564253833) (lf 66528037642341)) (node (node (lf 118208171548823) (lf 12214255623) (lf 118208171548823) (lf 118208171548823)) (lf 4353683833214512447510) (lf 16040714439) (lf 132507057823917)) (node (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 16711885015) (lf 9445818464107210014896)) (node (node (lf 100617059377319) (lf 131954281152576) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666533936) (lf 436899747296051232) (lf 8523833403))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 1044953874766004360) (lf 132506789388457)) (node (node (lf 88520954929301) (lf 15704580202) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 6107586627) (lf 69826438291535)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 121510733373595) (lf 1007667)) (node (node (lf 3837174991453258285064) (lf 128657491050586) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602264933595545760) (lf 8634112179769926238370) (lf 572022031244836926)))) (node (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 1062977070777794724)) (node (node (lf 12013707411) (lf 12885991488) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 7315497029) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 12886089792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023577) (lf 120960776290452) (lf 9372026984762366017710)) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 53332690034775) (lf 8523800631))) (node (node (node (lf 11342651529) (lf 3260687) (lf 11342651529) (lf 11342651529)) (lf 1053944579064422562) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 1237015) (lf 16644087928) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 7449747535) (lf 68727060930661)) (node (node (lf 6241624093) (lf 16644186232) (lf 6241624093) (lf 6241624093)) (lf 1116998273120665752) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 1026913085091496068) (lf 126456320278586) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551866543) (lf 140202699579551) (lf 140754200363224))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (lf 4228259887) (lf 14027366537) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 12886007872) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 62128917192783) (lf 1067481769849749676)) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 136903762043033) (lf 9445818463007429755056)) (node (node (lf 127005338427555) (lf 119861129461846) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 7181492323) (lf 68727329366109))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 120410416455883) (lf 16712081641)) (node (node (lf 88520954929289) (lf 16644104312) (lf 88520954929289) (lf 88520954929289)) (lf 31339772813337) (lf 1728707) (lf 140203907735787)) (node (node (lf 87045020344130017658339344) (lf 11275305000) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 999920078253867210) (lf 1859795)) (node (node (lf 101716168335525) (lf 139652607492186) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 4280131071041755430948) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2313018 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f563e587e697a7028c0714bd186462f3e0ed821a979b12bc255861697971c245e4c1df0c812f1e19182ee978b200c40383b715992e6e2228b9a978714142218bc10c7e1524384870701c201ea5e0c017088618fc321870903c92efe026804f011a1b7c3af4bbd916622bc5ddc5e50c352ee62a184510a912ede1da870d10112ed638584e90eb92ece1d98806976310ec31f4baf8efe14825d6c31d0f652c462ac8b1097570c743d64ba98cd219025d3c78b06262c925d2c54d0f5d2e8e0e982f297431e0c1784b9f8fae1fd25cec6490f552e6e383863e97331e2c4204b978f161eb25cac6490f592e4e37187f09723152c3d94b8f83c20bca5c6c7990f592e2e0e282d297130e6c5984b878a961eba5c2c65b0f592e0e1ca87f2970319743d64b7f8ace1f0a5bec55f0f892dee1ca82d296f31bfc5654b778cf21f1241fc79f107d21961ca8b30907f0e543fa43a580ce0e9441f887b10c92dd61c787f496e7179c3c24b7186322cca25fc4bd097d2dbe18688418f321eba414c067105221025b6c38b16612b963c78ae496d71e043544b6987161fd25b3c1330b0d2d7e3cd8b5e96cb04cc1b24b638daa01725b0c6550f592d7e37b87f096bb1ba43f84b5b8b4a1fda5acc4270c2d2d5e3748b558bb61892303c5db0c51180630087650c0d2d4e34287c0964f0e9c5934b5183b619025a7c2b7077a0d7a5a6c5bd16971c644014b49887a18fa5a3c6f90fe52d1613c807a9687199c3df4b418856189225fc4bf0fe12cfe1b383d8967b19fc3df462d8de218b259dc2b105a52ce62ce87f481eb007400d80f4966f1e645964b358fea13143f9484991022122599c78b0f5d2cc62d28b2f8f3a1fd2596c7870f5d2cae15b82f116530fb41af4b27856e0bc2592c7970f5d2c8e2d687f496430dac3f34b1f8b662c762468586963719bc19887c096331c144024b178886152258ac5570f892c4e2ab87c2962313ec2a24b0f8ab61efa586c59d0a852c2e2db854896131b8c3204b078f160b2a582c48f0b0d2c0e1988b01853a086a57fc01f003a0b2a57ec5b50a912bee2c587e695f30aec15c801890ab21f442a4af7864e1f02162c2c50ed20b3a57ac3270f852bce21e8ae895e3109c23b4aef8cc21efa576c5610f7d2bae21e864295d313ec2aa854495cf1e2c3d84ae585560dc41634ae38bb617fa570c1530b36129c25a86ac95bf13ec2ab854295bb186c30c84b30dae0172566c4d715992b6e38d84d700f52b6611b86ae95af0754337864295ab1bf43574ad38f261fca568c5dd0d6e1a32567c6b714dd2b3613e807a959720344014ac98be20062537c78f14dd2a365468a050f9a282a55ec5e915792b1e3728a02958b0b240568522958707243134ac18f060d442c04abf89fa160255ec5eb00312aee2f88784957317ac3c24ab78d6617f2532ca6500092ad60518784954b0f042df880a952314043c24a8f815a0b2a546ca0b151a2a3c11a8237045e24ac47588ab0f961f3c50689f1091e12342438a91003201ec02e8aa502660afc1e08ab382a60d7a558c35f02ea1602552ca8d151e08d411b892b11d622ac3e587cf141a27c42478aa500322abe0998580955b0eac1af4a8d951e08dc47588ab151a13fc28080189557031416a4a9783920b4a54ac0c50a612a3654b8a95151e08d4117892b11d622ac50587cf13e204c4099812b154a2a34541805d0afe2a9e25a86a6952b2a9c2c38a94954f2a3c11a8aa715292aa61aa8784954f24ac4758a97154b16ec2dc807a954717b43c24aa18c3a185c33d81bc9523142c2848018951f2a5c5488a8f15421e041b2877f125623ac1e083bf00f6282c3e789f10b72161a548ca8f15421e041b2892b11d62a4450683c1077e01ec2468a94954323ac4958a91141a2a8c54686af151e22ac5508a0b0f9e27c4246807b077e2a641b24aa39522283454788eb11560f041b28783057a0afc00c8aa114161f3c4f885bb0b0d2a862478a9495330af415f8018951f24ac47588ab1532051454a813102662a0c5478a9f8d521abc12c84a900b92a6654c813315292a6e2ae8544953322ac4758a8315320af400c8a95125623ac098848f0d5e2a3e50587cb151d2a6645588eb150624ac1ae816d15321aa435784a91536006454a812b091a017403d8257153b09e40d24a9b925623ac247848b13e201ec3ea83bf14192a660b6892b11d609f403d8715152f2a445064a9593e22a4e3e78a0a95231f2c5054a8f941a2a3638b871500f52a2e41d88238092208c4184a898dca189a543c31314a12a162f9848f0d592a0e2f985f500312a060028049103e21fc4174a7f8cae17fa53ec30714a129ee24685b90afd29e63c582c694ef19443d54a758f02294a539c79f07361fca538c6bf14df0ddc3f24a6d887a1502535c7a10c4929a62198a678912104a532c0671042220441d4a639076019a530c3070f59297e158877c94bb102420286a68f6b0ca408c47b38f6a1d843d94a5b885618a252cc1d50c85295e06c854494ab19443ca87ac94a7076c3214a518f12195c3d64a4f884e186a526c9910ca22652525c313133d292618e8968948f152c522c4270a35290e51f899f14830c4c4c14a3f86020c1c4c34a3d947a285450f864b145928f651e8a0f0ca2284a51ec64d0cae287251dc9e30a9a280251cc025013a050c09a806900b9) (ReplayFast.packedGroup 6 0x8dc33e81bc994b0c1c59b4b218fa22c8263dcc7918f6203449f88111256314c48f89230a9a2e9c4894c7b928631e462989230b3a162465c891f18f624fc6618673125e1e34652894319570ddc4894c7b928602340458787198a1bfc49b87cd19561e1c63d4cc58f0e0234045875d18f719243cb8c7a99871efc2a58cc18aca242c622892a997f1a0c4874cb99286023404589130f1e32e440083ad0eb6246c3588cbd8fa232ee1b887ea9973244c4a1878f011602241fc8367194b023404587e70fda1f343588c95926e1bfc3ad4c938f0e32462a88b24991706bc0fb4c7998a601b403485c898a731e46528c53162624fa629cca518f2314c48b8c93192a250c4a3859d0b121e1c6518cb91922156448f8c8b1255329663c8c53192632544a189470b3a162417c8ca5127e155465cccbb1276294465c892e99771e1c5ca87cb011a022c6554cb98f0e32de04680870f5a32be3248af0994b245c3e585570f7e32bc652892e996b1afc3f14cb380d2232407d809b01c532be3c687cb011602243fa883f0716247c5f383f898f3314c64a8943192616742c4806d00d2171c2b88c79127e155c6578cb18f1e244a652c6730cc2329449d4caf928e250c3e58caf102624ec65887b90662245c03588c90fe21fd461586e30dd20e6c49b8933123617b43208ad903c932c64a389430f961f143f1893b00da01ac35886bf0d6a24bc49b86610bce1c943534c618c9231843e24caf922e251c3e5883f123d318640983311276243c3298c6098f332544958c53122e324c4a187a70f0e205c6518c79165a1eb42a5855312160cbc4878cad811a021c324865b08ee109c4974c7998a6245c651894319262cb42a98c791215328e180891298a732544a389430f9616240458089194624fc3c38c5305f2320448f87e706ce0fcc1d3891b06e2244a648c7cb011602245b483fa98a7324449d8c951286328c49f8787128e1f2c6498589011a022c59687ad0c92314c655c75f19531ac43f14c538a96328c49f8c95102e24ac62985531215329e3248476992332544a189470f96324c2ce8c91194b2d744994ca3992a251c64984fb0b3a01b4034855719461f143e185c70ae219fc49d881912861f2c0458089009a012c3f887f518561b8c374838b126e24cc1f985ed0d5e0e1c1a78784994732544a389430f961624193891f1943244c64fc377193b1e3c3f34c93992a251c3c9879b1925326e3e2832710313266044808701b2325e1968118992b013c02585b50b35324e630893e98f315540468089010e31e2648c55509f6023404388c9110e10f4579846f01be106400c8ac9191f0ae43c24c8d8dca177c3124c8b97ba242a644c685121d321e15482c6990b0e2c4024c73815a31ca641c79112253206044808705f20c1c18f89171216036463fc559023131f606c8b1098f71a0c5d5890e98f3046408d853f0a3211ba5eec55317b931de32687ac98eb155c59e4c73882a1482638cc470f0931be3c881af15c531b60d7860298d71a841b24c698cce1d72615c7d31855319e3e987f098cb1ac42fe4c63887a24ca630c93318bf0234043843d0cda156c23a4c5d85521df262dc1af058d316614183d698af06bc3004c558bb61df2629c089010e314606c83250231312e044808705f20c646254c4f8dd21b9c4998937189b17b43534c4b9216312606c8118988f004c00a85f6988b05f42e84ac99192221c2f78ac89887022404382f9063e04644854c418c9a24ba61fc1af05952a563d28a94987b0a0c0fc4c3b885611ba61cc069009602a409b4c3785061cb261ac9370fa60234045804f009a1fc436f86e30eb130ce35b85fe986319fc49d4c2f83321e12616c08b010e0cac5e74c2b8dce1fc260fc5dd0d6617fa608c6e310052ff65fe856312152ff65fd854b183e2ff46084c298f1a1f8a5fec9430f1a24dc2ee8bfd128e17fc3c9878d0c92196c326890f12661ebc5f0c08b010e0be41868be097fb24dc2ee85f90bfe192432b864d17f9309e32b87b2984b07843234c2383c2190a610c64908e129fe3c48a7e983f24dc35b8942983b124c2c34c1b8116021c324865b043a243a60cc5f70f09305e32485fe982b1bc43124c138b4a1fc25ffc78d17fd2fee5fd8c118ac224fa607c2b105a930362ad8922980f1e24602c79518192fee2a58c07123e1e240d38bfb180a24cc606c64d0f5530163c48c050f620be4183831d181a245a602c7890116021c324865b180a243a5fdc5f90f261e544a38933181e1ecc324865717f5303e3cc89170f2a24cc17c831d181b243c045808703b6084a605c6f10c4d301e0d38c07121e30260d78912980f022c0438c070f2a1e64499891703b60c8c1094c078f12022c04387ab0c92301610e82f90f5d300e3c48bff8f9a2ffa600c6b70fd52ffe35b87e497fb24cc5fdcbf512752fe63c485dd0d66195c2fe4821910220825fbc43d08e12a2e545806697eb0234045804f009a1c1436f875897e70aa416a4bf18fa61bc41ca8ad297b7022c044831306022f6c48f4bef81620b225f6c36907b12fae3ca87b0905f20bc0244be9860221025f3c3670fcd2f961b887e697c70eb41fc4be18436076c48b4bdf8ce20c844874bdd863e1eba5edc91707660fea5ecc3770fcd2f5e35a87e2963f140c58f4a9b81b22a6a1c1c6b70bf90e061c180570701)) (q (ReplayFast.packedGroup 6 0x2d0a690c91712260aa42818543017e022c043806b00d2013444388c900da013c48580e305fe028404d85211a5a251c3cf82d500da013c6904d2d8a06150c05080130a821e1469285870bce17b434f81c103da200c2268217101e34ae19b87c49a532af41e34d2187160e6c48d8c3906ca1e1435285869a3f1f2c64f4b579286248c173893f19e2140c629804b110e23242c4855715be150464c80df16ae247c05e852108062be43c28a83126e1f346504d098f861f1433f881896af155c6578327128e1f0c3e287cb102624ec5ab87610f3634244994b578aae2d5c630c78d1a3d2d5e2ab83270f86204c49d8c61195e251c3e587c51a1224ec215893316ae347e674892e9a13198465a892e85cf248c62982e7128e1e4c4a187871a1234843d58d1f126631062aa8c409a4333c42818c530a96150c06c890b0aa624aa684c9171286328c68482e7128e1e1c3c98c531a421eba693c54b166d3426499891705ce251c4a187870f26328c68f87ac9903301c49942e792861e1c6788d091276140c629892b05ce3202692c01501423072173cd091276192468f89330e0a0b9c691c5ed16910b9e5fa85e505cd347e326892f0aaa33ba173c2e717e9320668f87990f2a245c499870510160ecc48f8c810f6634862a58c409a3f1eac3d6854b0aa6328c2a18d1d9216036448b42e799e2140c3c28c5300d601a4382865f1016200c3208811157a0b9c1e34d098aaa3422686c7871a19346e3e987f29a331a941b14d178d4a0d92564cc5315913456034804b1a27029c09a4af9910e232457c4d1180d2012c15b82bb0269343e38788029a1b152c685c7950f553426678850318a6318c4a18d090a8603644858d0b12661e543c3892b0aa61eaa685cc5319e2140c5364d09922e1e644a1878718c6328c3d64d07865e0fca682c7971a0715343d54d01811a021c464806d08ea11dc20c844699ff0b043c24cfd8c9a1e243d64cfb89e2315267cc28307b933de33687be989f1b8c6274cf58fc633ce046808b0d621adc3ac86fd126d33c6025804f0b3533be3248af09897328c625891699db1b8c3f94ceb8cc21902674c67915e1339e374893a98c7023404386490ca2318c23a4ce589e2167c2a6852c95e302340438af099c7198c30b4ce18f161eaa66fc5a10fe1337627d854099b70e3c3f94cd98bba17fa41ec83d00cd335e32f861699ab1ef41fd4cd389e214c2668c6f10fe1333e1cd87f499971e242ff4be186422f844874ac99592201a63dc4f10b3e14c255ec04f00962af42cd4c4189f629b255ec94315920eb448f8c530b12232444384fd157a1e1454c83571226161c1bb878f091e31ea55ec4fd1256250c56483bd122e0eb448f87fd18a602340438abd159624fc3cc83070f0e1ebc3d6854b0a9a19244918541087a11dc499842718812af63c084fd1286314c2c488c9110e24ec55e8a830bce04cc49785870f1a1afc352836319570d9c3f64abd89fa314c2c4806d009e2af461cc0150266307255ec8c9110e30e455e892e987324dc35a87cd18512b26629804f009632ac564880d101e250c49d880b123e166c61c89370d6a16246608912987313f44a18c530b1223244438c3906ba2a64662891319871ac4660c3770f1e1fb261cc8c9110e1a8434b8785198a2a62564cc53127e2b244088943187231e637f880a98731e1c48f8589126e1f346614bd78f9a2f5a564ccab18a601ac034804d0096202c660835d06be2b2409b8c39002631e43c24ac98aea04cc5648784998324fc629880b19563302662c783091e2a141ad85869983244c3c582b7122e0c0449d804f0096166c660870f14aa24ca660c913056e245c1808799057a23244438a990f061e0449d806d00d6013c02687210dba08ec1b08a510aee24bc21086170c66104a655cc5300da01ac464804f009a012c4438cab0f021e0c15b8a99057a0d44405891712260e24408880f127624fc2cd87990602161c24784050e421b74528892f0c3a185c33281bc9957314c036804f009a012c1c488110b3613f46554cb186022952655c80b0f0a2b2400a81330b0e0d943518492959301b403588c9110e2b24541872098f724dc3e687e698f31a8411d4c53998a31e4629858900da01a463d87ff0ff6170c2b88573123e250c026804b12260e243c7837716421f9c3f6891b0f9a1ac41af89370f021a9a63dccc5123e32ac49f859d0b12333c63d8cc10f7d31ee2c48943195624fc662891f196231ec665893a999f16244a18cab127e331448f8cb118f624ec2a587bf1997244c1bb8cca999b1f3c3f34ccb8cf224bc35f87ec99931f3c3f14cc78cf21efa662c943196231e44a18589198a0eb448d8be51225331663c8cab127e203c0458089009a012c1fc838706ce31ec49d89430b121f9c3f687cd0f9e1ac435f8937124e24bc2f3857119720d3c3564caf901e022c04483b3064e0fea655ccab12252f963e88be4995732ac48f89430f0e314c491879718f624ec0458087195e0c0418b8917121e24ac2a687ab0c9219445e88932995f1e5c0468087164a29443d6854b195e24ba655c9430f0e16246558cc397b2244a65cc4fd0f0932ae2c489430f0e2c8448d8c5312461e5c63d893b0f9a1f3c49b89270ae224ac5ee890b197232ac3f64cb98ac60234043804d110e1ac435f892f0bce109c356861d08ee) (ReplayFast.packedGroup 6 0x2f961928d7a97b71e3c5f24bcb8c9e31ba5dbc811176d2e9e2f88bca97330be45ed4adb86022e6256ac54d174d10c601c8ada819b00b4066428981060a22143c5ed15a905fe0418286816702040bf401d803a02ca142c0830509032e01680ca839f00bc0e74417806210c2010c021082d138e04284e295af17c456b403d803600f2272c08509c932663e58a6e95a31f345684c2d8492375a5e9c55f19312b363378c2c90a700d45e944478072111a276c08d09d902f601280bc8543022c150429f81160a7a152c08b0549062e044818a808300cc020418d811206320c3c089030d207e01c8acc81c700d407140e5806a0392074c03501d1039e01a80e683d700dc0f541e5806e0792075c03501d50a8e04582a28387009c0e14189811206220f4c03703d107b601b81ec83cf00dc0f341c1804e07020dfc027037d06f601381bc8bc702246d545e1894a352a0d9c5db0bc2178c00281b3103e21fc4294e27856e3652712c17d06220f62711c05b0711388601f81189c3f12342bf4e1d8cae1eaa70dc48d0d5938661c587f29c2f11143234da9866236a270ac48d0d4d384e26c84cb0eb938463c58a549c1f12342f687110d4d383601f84749c17123426d4e098f962b4a703c7cb0fe5381610084709c0700fc08d4e018d2e18626f7c5ad0fe120ee1988da69063154c5b840678f9637cc3798067107622044188def0d7a1aec0244dff8836104a6fec6d10d4e129430b4dfb82de0d7a6fcc6cd0d9e017241cc83900cd37de126823a9beb13742ea4df38b2637c61bd87e69bdf1f943f1837b06f21644024426784d2099c1694ded874621de2d587f4816302c41bd82c8906f012443b88369bd713c42964de98f9a379e35a87e49bcb1d5c257875c9b9f0aa43d280c51b9d378e14087349bc319ec3e24ddf8f961f92410c821000937762c58bd696d72dac1ae4ddb846a0d726ecc0ad05911f1e34285670f8d375e0ca81c09bab00fc0884dd389ba10ac23a4dd1833a066c1ae4dcf85fe0b5a6e6c5670231372e3e78dc98b161f8a01dc03b01e5371e1b387e49b8b159c3e24dc384e60d926e0c7a30396178c3134dbf89521b726dec6850ab61f1a6ddc5a119a136e611b835c9b6f10d42a24db58d0a1f126d9c41b0c2d36c620a86029b5f0c045284dad8b6a202a6d5c1630282061a6d4c6810f81369e33d87c09b4b1afc3f24da38d0a2c526d0c6850f8d367e24584129b3b10cc6cdc41b08e53666212861696c70d941ae8145153d1b6e36b8b628db31b6402d86da98e302a46384d978bb61e6c37486269b2b076c1774d938cb230da539ca730fe636461c7899e9b1f363c3cf87a513dd363e4d0879d136536363cb87991341362e511879d13c936260f082f69b0f17946c2c43b0c850f2e0b8817515bd0f261e58075079116c61d185b10fe9308e2f88c229b070eec5664d8184ee08ea107c211041e11da6bfc5a30baa12ec2964d7d87da0f841774cfd8f2a33f26bdc3b101aa0bc26bcc7a31aef177c3be4d7593820dac4ea4d738052186a6b8c5df0c4d35be1588d6d871a0b4a6b5c1b70c3135a63d18a96968b00dc5a24d678e1a0efc4024d6585261c343ae4d63804a00a42904d618ce6187a6afc5030b01357615582a91339356e27d85570a3d35661e285bf100d355e47f807a9aab05c42a44d5389e21df26a8c5db0bba286a6a7c1af0bfd20e643f88389a9b0aac3be4d4b880a124a6a4c56113f534a601280290a4533d667a8a6b127e24bc3c482e7127e1e5c6944d479016200c6a2c3ad103934a6681892a99eb24cc67a8947125e29ac49f8c53011a022c03580690c92195c32d893b121e1c145fa875d101617b4408864103b634a267accf51255350e3c487aa99eb29ac49f8933125e1e2417387970b1215343d589430f9624fc3c486490cae33d449d4d4185560b1a69fc3bd05ed34f63d0852c94d715845354d3b85522aaa54cc80d0f7d29ae535893b05ce2a642938d398cfe3402650c7cd1a5d31863e58c12986b1f2c3f14a6b9286314c54c893314d630d43748947157a246c3e8880f123e16246504a6b85ce2a6449989430ac231842938d1519d224bc2ed86bf14d630ec69bc4150bf929ae54c89330bb60b9c2b0852714d634563248d00987702340438c3a99e3192c2fe4c358dc61ba44018946953333a4495866d186a17b467882e718a6221c464894309fa1e1468a8a9915f2246c48b87d10ac21f1469b8b89128d34562f6804d009e123c2c38d1506b6331456a86e09a6f33c461a85ed09fa1e14629806b00d21c3c401880b157a203c16e83c699d315846744d2186b61e1261ac66d0ac224dc1738cf112861f343df8d2109fa30d269ac54f188930d6495880d128e16943ce8813123e2cc44328c35071e245c2f2891b1a670adc3c24d21926e250c49d86b50f9a0b9c2c48d21157a203c48d891f1a630dac3f44d219256251c49d8c0d8b4a1b9c3e9879d0fe12d5e372868c959305f41ec4a838fae29ca173ca8305ce303449f4a8396ae250c2c489130f1e2a0c5648be5123532ce40787c2959316246788c531246140c2a185410116022444388c91532102c20185870a420d441ab8cb315920fcc4a38d1f123d2a0e2c48cf105ce24fc4a18b5718a6248c281854312261e3c44388c91a42034c3c28a83126e33a43e6892f1a5f1adc3f14d2d9026))) (q (q (ReplayFast.packedGroup 6 0x31045798b4909b205cc2e34f2b8c36185c12b81bc9e5303641784f279e422e92792c28312053c8e0e48c0a9e43155c6634f1f8fea3a141c789b115ee276a78ec4dd0b9d3c6e3fa8e85071e260c57b89869d9f1fd4742838f134a2bdc4e74ba59d9e2e9478cc67915d93c5e339861887af0a0c18783d69e2b0e6c16a4f138bca198431f4ba59416266451989ed12fe0c5c5d24dff89fe37fa788c5e50c2d3c0e2f28b589d9f285c781899914663b3c4bf4f0f873e0e745454f0d8f020bc2767c3171d9d3c0e4f68f0313f93c2e33387c09e133a144d84f078f860c9c19689509e07282c78189989e0b02fc1784f0392fe3bc47818b31146d3bb62b28eec9e070aac2788ef10efa176c51b8a211bda0e6c4ed8f0193623bfe1938e289dfb158467b4efb810a02042ea4ef9865a2dfa77bca0113c6167c4f94927924e0044006800f10c13bd650c879d13c53bce336832d0f813bc63eb87dd13fd211e423883c9ddf0ae40f34eed86661f0a428c0b3104e2142775c98b0b3e2622774c9e70e1e2792773cee7063a0c4c4b34ee792da0c5c4c34ee59dca0c2c18b89829dcb259c18089689dc70c5c3d74ded86d237b2770c7d70faa26e276fc7d71b213a2e7458edf13e216b44f04edf8b4216944ef4e8b941a27bc2cf89fe9b2336447454edd84521aaa76dc5210806151276cca090b1627ea76bc5bd0b7e004276ac4cb09aa11d2769c96d0cb2275a768c23716c53b3e3d787ad1476196c766c97309c315344b744df89c2137c5454ecb88b611843ac4ec991a2237c65288d89d8f031429a4ec59d8a25a4190894c9d8b0c3418589489d8726ac35b89a69d831eac3c9879913653afe0b781369d7b28342c589fe9d7701b403485c69d73286432d89809d6f05a40c34eb58db60174214861c9d6709dc13d81a49d63077c3234eaf942a2ffc5134ead846e37e43544eab9bf21a9a754c07909a23a9e3578a9704713a96334863e9d471f443e689c09d4336343d54e9f89aa13442094e9d807200d42a24e9b82e603a274cc4d5088d3a5e3e787cd13ed302e2ef879b18153a56502858b13ed3a4e7458d911d0a1e6c4d44e91871e0e6c4cf4d918fea3a146c84e8d9d1a3a3e51586b714313a365158e8714312ff65fe892e870735441c14e8b936a20fc4ce4e89919221f4743c5dd0bf9399e7338a250d6e284a6b9c0271ae53a163cf8cce9d07136439285c580ea17222e0c5c500ee1702740c07300de172273fc73f0e8e1a9a73ec7d10f96272273dc4ff0be61e1273cc17301c939de3ba85309ceb108c2374e73883211ba71fce4d1c7d39c60b980ea9cdf17bc31f4ac7958e2812736c6590cba2852735c5210a3e12c42cd814d08ca046a734ce6912d20c144a44e6986360c0c4a64e678d6a1afc5084e6589fa179c210848f0a461a9c54b85850da228e2731c00700120b02730ca010aa6256272fca010b1627ca72ec955018a268a726ce4d13c215444ab4e538be617d400c48f79ca223dc72987e29cb7395c2cd851a9cb300a42108e3a9caf14840a8851a9993314c2cb8cc89cab037c1784e538fca0dc44c6858b131539463e787d11371393e12386a89c9b15342a989529c9723542a688e29c9321842c588d49c8f101420e8e349c8b1f445ed8e438fc61afc4c74e418c8211543234e3f941227ac2a789609c7b26344c4854d132d38ee1608035006e0bd271cc5851c6a016409a4e37807200dc3234e358d4e2a5c37048ff832a23fa719c94b065a260a718c5e70d5218640d088fe9c5f06bc5724e2d8c9625da715c9a7065a2562664c5710b322a5c02e48f791ee33244dc4e298ac237f633687c49bdb0aac6ebc30f18b534961c6830307ad30b62f384fd08422f0e2478412978315845bb4a978d4e093435749078f4623ea481c17d06360f7247fc249037923ee158838d06062a5a47bc9bb0b1626e2479c54f152923be2f78bc291d717bc5e0462d8f3618b2473c7871b0d006645d801891c7228c47148df913e237a46cc89711b1236e46188e691ab22ac46d48d1917e2352466c8c711a1232645b88cc914f224c46448819116220243fc8b310fd21f6457887c90f7223c43d48679136219a430c8a710c101ee443807a90b3221c42c4033804600ca441c027185901060118040807b01fc015803c80f7220c03d4011802201ea007c00f00f50036006807a803323ec00c48e391c6006246fc8df0031236646c801891cf240c00c48db91d6006246ac8ff003123464838018919b23dc00c48c991aa0062440c8cd003121fe479801890fb23bc00c487b91a20062433c8db00312186473801890b3232400c407180e20062037c06f003100e601c8018806f00dc00c403380660062039c073003100d601a8018800b219c002482790f6209a42bc87b10c120b643d882c904b21f4412484790fa211a41ac88110b120ce43f8856809320cc0244827906a0122002c82700092096412800495b317d456c4bc380222f0a5e0c011178131c60538c709873142c6924bc58a1630e2567c039178929c63c68a7083671f34567401f803e06ca058c78f016136ae3cf8dec8b631e7c2d84d978f1e37ca6c4c5e71bf931863ce8c609a73158469c4bbf81162efa5c4c7d717112cae1de8b2a8c5b177c3164d878f261eb23e3c3350f8d360e3258d969af700e46c14d4b8cc6361a637c2b91b11) (ReplayFast.packedGroup 6 0x212c08f8344908b3ee45ed85891f561fd45ed88450b9622f456d88949f732f6c2c48fab0fea2f6c2ce85a50b961734422888d81ea228479e8888908b2f6c2e582630f5e23f2166cd970fea098e2d485ab17b616447b3882304c6298a04bc341109239f41cf839b073a0e3c04b896912da0b344be832715ee1f0c2ab896f1b2e233c486884514c62234486837117b61f942c88fb9104521162d288450fe13ee636286c912f619cc4ba48458dda1bdc4bd866712ed0b361cd8969111e0e2c1a08f0705f20c644a482cd07360e741cf838b019725a44a48fc106e22f6c3f2859101961fc2261c5591f75032e3588d9712d225247e088cf111e2234487890d0dc6019c4bc8fb912de026441186c50d9225ec4ba85e70d5223fc33a86188133211453184c30a6a14b404c80ca9f8316742d28f3d12dd3c1e1cd8969071e0e2c7838fbf8aa62cb2783c96d111e0d044a48325165a0b362a6896f04cf0364588826705e1025e1a088491cfa025c166839b062a3c1c7488eed12993c1e1c785611e0d3ef635f8ae290a3208c4288a6289eb19cc57b42cd90920d0473e8097062a0c5c27a82cc9aff179c30e484f8de2287a27ac54b073626bc4b08fb709fa0e3c4ec893d11fa22f41ce839f06e20d045ed8d970fca16242c886b1148a285475786c90d7e208c5168a630fe22d7c3718a1f0cd217b43ab86410d5209b414d81e104710b3642483411cfa025c059c3411cfa0c5c1cd89af071e0e741cf838b05560dc45ed8d970fca16242c88315062e25842b180b2835b06b416640b3862e13f418a8961127a23f445f88bd05f23eec4f58fbd035e1b241668823104e213c53188430166007427a8d7e9f7b0c5c27e8a4514293eee06c82f116220bd415c82bb0a36100c01b4fb99e7a03642db85b305e20bd43c082b90d5209cc7984fb78b3a169479e89ea812f3ebc04b854b05560dc416480ad09fa3ec628f88338b122f6a04bc38f0736025c48e8915064e1f0c2ab892103f3169477d4097871e0e6c1c58569012e0884016802b005e237446b80f3064e05e41fd87c1050219240fc422186e20aac0588f671a822bfc1ce839f17b61644049834715fe02c42c8882f107216a441981a91f62088204bc569012d3ed62ab856512a521462d48f73097e164442885d4812f0dc46a081a905560b247b38aff073a0e7c5ed8d970fca1644049882f104e20cc421801d012e1df41a3868b8d1608827d9c4270c3d3ebe155837117b6162416480ad1f5e152c27e851e9f63019c3f84faf85560dc416480ad1c5e2cb450a84fd1f5b109c2914fab86e224f47ab84fd125a291c5964fa98a9a2c92540cd411ece06a45404fa78842146a049c2ab1ece0b2441380931096047a131c7f305560dc413183429f4b140c2af8f389f4738bc5004fa1898614b27b9c5a91ee5212642489989f3f265437489909f3b264c37389949f3719a45a448499092282a7ccc5e50bce280c7cbc6f114093e5650386e714093e4e4ed8f91871e3e127c7c5e70c313e360cd82389f170b543fa80bf16193e2605f85309f0f07140f94f8586d23892663c567198d3e0e4ee838d13653e0615c82bb11993dfe06c8f7a9efb140c7bb81e10a9216cc7984f7b8aba3de621e85449eef07842228f30908f01fc04181fa84cf0ae415d84351c75033616a8267108e033279dc5031e753dd62ae85429ee712fc2e74f7182f217427b7c6e913a53c9e4e88f270ce61ba44eb4f6d94261b9c5084f6b93aa1b9c4eb4f6986660c9c4a64f6786da06b46a04f658ace33da7b1c55b08ed3d8633987c09e1317d411686a8909321245d2c7d7146d21265d28f0910913cc6008800d006d21264bf8a3309fa0c5c7984835909220d411083470126047a7adc5e50d963d6a7afc5e70da618727aec5e51eb7197c30c4f318f5a1ebc324865b0caa152c2a68553142e28844f68f3112c53d66615893a9eaf06bc6a04f1f85921ebc056854b0a3d3c264bf8a371e1216742d289ed0aae2c3c56f87c3017e3c7c50b86730cc228bc51086e90fe62a0c1c789b1064e276a78fc7c31eae0aac6f689db064e3c544d84f099e123c7c50b4f5785fa0c3c7ab4f1f8fe23c7c3398661145e1ba45104f57862a26c44b185651e0d3c264bf8ded13b63c244f68b8913620c9c7aac5610f853c266f68f089ea713442f04f518ac2147a7a7c6fd0c7d3d364e7890713493b3e76787f11e9719843398a030dd2281a7a4c2bb0f093d1e2a28543088610fc2e3807503cd3c9e4e8866113a52e965d28a0a9de3167405f8ade974b2e944cc482589f220925d2ca371e4e2e94778897e9e8b16844fe4f099e12276a7a1c55719ed3d0606c8af29e7f3b943d64ef19de227f450b85a11e7e192432d8b0f14653cfe6f689db1e5e28cc784c5570f860c9c7844f37926223c45454f3582fa03ca797c3170f593c9e5d28f271e5e167479b89731412263418b8c411e693cf627d8f3b8ab23ce606c85429e6f3cbc2ce8f27174a3cdc2d08971131627ec18b8c4116c227d279bcf2f0b3a3c9c5d28a351302266c18b8c411e71175e05985d69e5f3c9c5d28f2f146a26044cd83171e6e3ce65b08a229e6f26042f28f2d062e2e5279acb6114053cbe7938ba5133225fc51983171e5e3cce5b08a209e5f3bc45ca8f2e9e63109c579843d0a4203e42394f2f8bca1fc43718b489e5b)) (q (ReplayFast.packedGroup 6 0x2f6a057c2451f5e02ba7a3c8ff0c313cce2ec86269e3f142c7a44245848a282a78dc0bf05a93c5615c88758bea1e12122c245146513ce3c2851b05760ae420c88d0848b1f5c43a8e8500ca25fc40b8815136220c44b18325048a3cf478a89ec848b258c3eb8e85136225fc46187f507160d0427989630fae3a144d8894311861fc437187f507160d0427e8f1513da0364261824505e216642b88a210f023aac3788a289e2b0c5c7d44ecf82de02aa279c4f30b8138c60b7858489e71564279449b8baa126c2e84d4183c6191a5f7cf3912b52e860ee82ee95b7050c04e80bc90eb21d45194ac98286148a43ac5a50b3a25fc4f6831718823cca428c99f12a23cf44e54849935a3cf44f448278cc62d222cac38b07360e3c4d289cf064a03645d08f3889430da41a2436f85560dbc5f742458a06036417882f518de0aec0f18e3b1efa110c58540998a063ce2032c341109239f4032899b013209144c6898b0b42162c1a08e850fea1fc478d8983073e0e741c78987104e263c47b87e709420dd443a4245848a259a24ec4d50bad09164c6898b0b421fd41c7839d073e0e2c7428983132e162c1a088f70fce1ac4122837510a2127419088e6893b261c48888d3112226344a5849d064a057225cc39f073a298a04cc06510920d0473e899b013224444698891131a16542c485910b262b2474287f50fe23c6c4c1838b073e0e741c78ef9130e0c9c41387c3131e155c25c87e510eb244446988910d921afc43a44b986ce0dcc1fb88230bc6298c55f84b902d21722564c5890b3a16942e685cb1312155c56f8d5b0f8602fc05682f901f603c44a54a8185623c52462c38f0d15165648888d311221f9c3f18b2106e60dd44c385951d0a1fd43f88f1b13060e7c1ce88270942391443ac823132a298c3338b5f132116565908987131a16942ca89891506155c57a8982813301944cb8849068239f44cd898d12ce02641908fbe909b02e40aa42678ac629120aec89304ce38f204cc94b132e13f448888d31122224c4c6815d0b1216442c9884d1d0a1fd43f8898307160e7c1ce838f0dc6261c19284c31c7a262404c882306e61f9435886c90d7a263c4c985e70d5223fc213861c909b16742d285cb13123cf477287ae82bb252c4cb891111a6244c4488893131a1f9c3f18b2106ce0dcc1ba8987109a3a143fa898307160e7c1ce8325093a38f406c815d05720bc2428c6490cb619544c78f03132121364a589670b3a16944c48f3d1dca31044c8865511cd16563f387e306e60dd42ca482795ee19cc3308f9e8d170dac56445d792260034008800f114d16564c685a51312140c2d485ab0d62244446988910dc6165453188230d8e1b0c35d898f132a264c33985e71c621e122cac6e30df21bd43778991132626542f686671691128636386c3131e13d44ca449d9ee620e4428884d093a175a0aec0d9064a0fdc1fa82f5030609b47be81e680cb2124032815d1d7a2f6a1a3c54d13dd05760328849068e057418a831705fa12844d28a091df2255a250c15d062a0bf403288490942024c4d18ef912a912860ae83171092019425044f389f6036417a82f105720aec7a38e3a89433b645ed415d80ca21240ae834792e60b36049897082bb0194424815d059a025c1558371059202b41a08e7d17b616246ad8e8b0fe9025e1b88a091eae025c50042cd868239f41cd838f134a273c16683270f86155c7458ecf1f450d0e2138bba859b0dc46a081a71ece28247ab8a0113e20e741cf8929115223a41a088f717b61ac4250858f1046298c2d788e70fe21924110cf990c3105760328341109239f40ae8093124a239445282cc82bb02bc049839b11ca24944d18ef904422552057c093015d04ee27d8520815f27ec1b88f5713e6025e1a088f70d622f6c2c482ab06e235040d38f1f11ce1dfc32486188127162c5ed4065812e260403282fd062e0c544d98a351df22592032c09709fa26045068569109205744228a3506e20aac16480ad068239f46cb8945120a23145ed87e50b1216446ad851f13de15944b280af150213cc7b3883710b635040d482ab068a0d0c04980650275057604b8a0d1092260427e8845146a15a41b883411cfa2f6c6cb87e50b220572130c5db0c9e180a0aec589128a241446282ab1a823d9c16481a9106e02b442d8d5b0a3e27bc2b28965015e2a042798261068e0574049426184c204ee345877c812f15a41a088491cfa025c4b984fd104e04ec18b830f062a282443a89ce827724a445482ab06e22f6c3f284a11ece165409d8344904f0e3c4e78827062e0c5450488759dda255a413c38f139e24a4454884514123bb44ab80b185560dc45ed87e509423d9c05885958b2a209c43a484586e20aac5ed85891e3d025e42483411cfa025c4228adb1f6e1fd27ddc011001a3ee6007887a9f6f0be42d2896f1f562c4c4be4fab9dca0c647e0894895b71fd42d2896f05560dc45ed85890b961ebc4be8dd91ab521161a08e7d108a0be417e8317062a2b6c3fa4aff801e234256dc5a5111a3ed43e1488d935e3edc4b0484589fa15a46cb884510971fd4001c2ab0b4a000c57f811f122a24842ab8f8a823f365c1558263005a0b5446b400397b617342e585a50b3a2234001807f12423cf456f8909017e03ca001cbdb0b560dc47b385911b2e0aac13188270006) (ReplayFast.packedGroup 6 0x13ec2aa851a812f069c547400380ca025c0018973141602bc40989cf0fae0e3c3f9830f06e21f943588ded15ca28040d38673044102be001809714161f5c50380af0fe61b9c50286e9140617b437183710fae1f9435886bf14021aa47a58f468163159c5bb40af80ca025c0018819073626941938a07141625cc0578bdb0b3a0e6c4d2838b06e21f5c1a085890162255c2b285951d161f9435a86bf140a063c50040b1925222a44748315016216bc2c7858d1cca12e2058c315125222a43eb80b0815f025c032800310320e6c4d28327015e281a0c7c5e709fa147c28d8785016e0ae472c40af8fae1fc43748e291405000e00180af012e1f5c1558065035a063c4bd881312da1fd4598859d12de2b7c05f81cf12923f044b482fb05a9073e188868a831f1f5c049897109fa233c48682ab0fea2cc459a87f30b3a16ac4b786ef0dce1ba42ab8cdd15be20f44bc8977088602fc42a85ed0f0a028c43d818f0572073c16d8968835b025c00180af00ca0e6c1c7896912da0c9c409836f12923f040d6436f8006025c032838f12da204c05780ed06de16742d085a512e222544b7436f871e25b41cd8969064e06b65ed839b12d20e2c3eb83410b12162c0d68970848b192479541ad89fa25ec44787f118561b8c374897912ee17b43c282bb0572091471d40f58cf21862001c0af012e1f5c0328003103203d42ce85a10b4a06b4131836f10960c3c17e885086df16843eb83151095098e27d84fd1d1506b61c78e91139a272c79e889481eb1f5c07a87f50fae0e7c1ce838f1d22227448e88dd12a2159419687c50ce6199c4e88faf13a503d63eb87f5071e03d404989cc823f109c29040f5862a1f5c07a87f10fae365c08f81a98ac21f1208fc38f11ba247444e86671e4e274c5e586c90dee1b1c78740f589fa0dc415587bb059202b47d84003812e02bc1b882ab00ca204c0d4859d0b42000c74589f909f6155c07a88a112aa1f1479e8e6b134602b417e82c881eb168449288e5114a16a43eb83151b2e23dc13140038b42204c3eb84fd01ea06b408f836f05fa000a1b7cf6917b616947da859d1f6e3d9c2d485ab0fae16442c987f306e21f5c37786e914c61f143f286c50d7e3efc411411f8b4a16743eb88b91272257c4f4836f1e7a0bf408f41ad8b4a3ed427e859d07363da47db81ad17b53ede46588d71e7a23820d6c39b071616942c9859d1ece16a40d684b89ecf242448a88499e7a24821b7c84912bd03d627e85a10fae0c540018bdb062a03b42d285a90b3a16242c885cb0b9a03d47b3836f118623821b7c36f09713d9e4618920912b20cc46141a9815e06a444a809311c9225644a87d70fe21bb43fa80af035223de3eb834117b6365c47b85910b161b1445289251e1d2286199809312a922560328097015e06a4409809313f106a604b8065015e06a444a44df810a137a44ac8130fae3a143f88f691ece232c47c86e91bfa23c20d6cd630b12164428f8895015a06b44114895912a228426188889ecf1f5c7428f6910263edc3fa87f10dda1ba47b34fbf915a19844584f67873a0e7c3eb85611c5222c4498883916ee3d9c5074fb792be1f5c2b2893911721fd41ce839f1bfa2ddc50e8a131f5f2d7c41c8f6786e22f6c6cb87e50b221b2441741a9812e02bc03288130ad206a241ac6610f8906a63eb87f11d0a1fd441a89ad122a235c61586ed035120d619383150fae365c3fa8faf0fe106a618a8ae503523d9c1b882ab05920e741cf87d71b2e20d425c4faf8ac238a45bb8fb711f23eba7dbce2f0dd2283a7d7c7d7117224e450e8a1316be2f2c25c86c70d92208a057c0af12fd3eae08b8119029206227ccc38f173d3e4e3368b489efb3cc415d80db05e13c1e1968dfc90d721ac20b4dfd8ace37f264bc0d90abe325a5bac2bb0572237a536c55b14d90db62ec877c815f1f5c1b689fd0b4202bc5ba89da815f025c1b6806513fa204c51785a10fae3a143f880af0dd238a4510436f862a0dbc732cf6710450f5e1b483d69c731324276436d812e01941b687d705561fd4598859d13da2b7c05f8e3912c63cf44d882fd05a938e63eb8b3113da1fd42ce87f31c7228bc4098f929c731ba46208a20908b2b6c6ad436d812e211403241ad85560db40d64e318ac22912422c38f07361f5c1a08e31108a16742d289b112c63e944f64e31871e0e6c3eb8341108a16742d289db01da13f405789b113da155c56f8cdd0f8a037c4618599017a113429048c39ab62b6c55f484589fa1fc437188450b2e29ac2cc88c313b626c402e8813145e30ac3748a29144217b43c28a9705760ae424788da908b1fc44ed86e309fa204c51789b118561ba45148a210bda1e1415d82b911b60916732848f1c7202ce718857e815f0c9c4d84097812e091450480b3015d13ce2138675059b1b2c30b40b3848a2f6c04b897d048a0b3417e8a09062a22343eb87f5135e0dc42c485910b2602cc2a584fd148a285449e88fd117a1f5c3f28eaf0d92208c25c8b5f143e17b427940b3812e09144be82cd05fa0c5450487d7111a02cc3fa42cd941225f47d780af812627ea04bc245015e25cc18b8097062e032e27e8844815f02bc18b8245059a0c5c7d5831906023b9417c8bdb0fae1fd41ce839f071613f44a4888f0b12130c4b7854d019502be12280af0fae3c1c3fa8b2d0b96)))) (q (q (q (ReplayFast.packedGroup 6 0x1c17480191fa623443c086490cae33825c3c029004e3f1a573c00b0012001c7e988d10626224a174cb8705d22b9c7fd800b0012001c7e988d1102e3fd47f787ab05f23fb27fac783005200947fa4d29846a1aa263bc5891a512e1e5738811113e001c004800b05d23fec7e988d10f06229c1898b871ac50ba6573800b0012001c7e988d10ed61e4c3ca8797118e22cc47188110e0a236c44f88a705d2202c2da8e49193d0ba6003800b00123f4c468879711c61e54459879911b21e4c46387830ffe0f0c1e282e90a92111403d4ae7801600240038fd311a22b9c63b8ffd0f261e6446388d905ba20127fecae705f235ce3c18029004a35ca63bcae705f2002c00480071fa623443c18029004a31dc46387931ae73fd47f74cdb8fae336a63bcae705f23fec0058009000e3f4c46887810052009c382887f0f2a35cc30e8c77115d35ce005800700121c1443f8fd311a21e547fd87810e6e1cec6b988af0c9a1ec401480230a9611da7fdc00b0012001c7e988d10f0e236a7fac54b0a413fce37e8f9a9fdf002c00480071fa623443c087af0f661e243248ce19ae622ba573c0090016001c4538ae7118e3fbc46f8fed1fa623443c987831ac6152c6704fef801600240038fd311a21e4c3c18d630a963fba573cae71fe63fd45738e63113e001c00580091fa62344453870b100616f44558ad511452b9e0128783000e002c0048d630a963f4c46888a70f16008c40288070e0a1c3438588ab10fe01ec3ca816902e60444440831917ba237c7f68ae69cc70eb41d98e629fd7008c0138fea9fdb002c00480071fa623443c08023004e19246b988af0cb63fb27fcc78b17093fde0ba816f06c13fd603d8d670786398a7f9c3c1078a398a7f8cb2511a13fbe1898b3290830c1c4204fed911e3fae14e821c9fd31c34385807a9fcf18fc321870903c93e2e3cf8f8a87b70a0c1ed4fe580a6008c0138219043a09b41514fe383921e8c3134fe1866a1f0a7efc37705913f761bb8c5a9a4b0a0c6924fdb8ac214827ecc11b022e05940c44fd788e638e423b4fd58f020b7c3de86429fa71e0c2b08d629fa3203c46f4fcf875a203c4034fcd8dc631827e5c6bf00313f261bb87ec9f8f1ac435f861d115d3f163c1818902c63ed42c04fc389a216127e0c0250046060c06a81109f7f0c147dbc7a515553ed60b481889f631e1c1908b2499b306c466c4faf8da61b4402e4f7d80b2015c36f4f698f4214ca532c67f08ed103620684c9088d10b6216842f14c93d9e09585849eaf100c22345a38a9e168c7634f4f86ee0b1a7a5c35f04960d927a3c78d06ee0c3c0d78e6a9e4f17643bf8ba1974217f2781c785013e0af401c4ea78f222272735c5ff11ab1de41634891877a0d72436c7d1151a26ea271c92b001e003446a44998bda3d3a20bc78d06f21b243f244018bb6192c3cd86e90c4a1f2c374879b0fe2130401887f31cd6058432585db0d7e1e34448872b107220a4438886d0bfa13042008499082e16942714e6b84ca360a732cacf0a8139662de8719101537660b580e29b4b204c27a4d97807e11ca544c5df1511335e3c08ea698b3003c0088034983f0c5c7ab4c158dfa19025d7c025005214925d0c4150a352cd62148cd6951f026c05e4a399bb2147a47bc29b0eb523be32b8974914b094415048a18cb222760d78c1e912b00ac0178c8b11d9224604280830e65215642381af125921462ef8c14905700c4016853283f720e4415803c83ef07ec0fb825d0511209e2f288268b5f0c5c18789d884430da462c415d89f62912032c0650196266c4c685af02ba0884428859d0b4216ac2d485a5131626242818813130e0e3c3eb891111a6156c3f98541087a264437886f91326298c281891111220d0459083750b1216442bf85811046121c1208a391ab5214640985948d87199c3e2439d86362312110c5af0196266c3eb891111a622444c68995044216ac2d4839d0d86212e37787f2873b16a42d587d71222234c448839d0d8720e43628375105e164436187e286eb164c1ba87e6907b0ae45d042218196266c0ae8065103208844ca46c586e61b143f242218fae1fd43eb838b0736260c19387f11226224c37186e70dd2264c4c885ed0cda190431f81e103c610dc21d8f7d006d05762d780cb133626340328817102a057441e85a51312265c1a0822112ce196c32a898f1322179441386e31c1120f60ae8b9e8443265c4b3822111cd05764cb898d12ce0d041c5839b130620f42ce85a10b4a262c4c4850302ba244c4b386490caa264421e88ef1846152406f88a6907b0e6c4c1838b12ce0d0441e815d932e239c3d582f9064205744a5483d8fae2e4c1cd898312ce265c32a89910cb6263c2f286490716224c5a486411d4a38f40f081e3086e10ec71b85d70576036c17882f9165916be06589988b2b3e644c3449d8cc218621edc31b02fa0f6a1b7c1c9167508863d582f91dca0c84110894a85b73b9c3d642219c7a057479e80d907620ebc24e8b10835b198c78140cb80ca0d040018981035a39f41b880cb146a088418789dd102628c416d8da514310b6e4c080cb146a088418a896505f202c2110c981044238bc50c42219302032c51a8ae5034e0dc415582c9015a073e2b08679084e2ebc30d40cb97b60c5c0658ebc835b000c51b418f8c9219547818a22815f) (ReplayFast.packedGroup 6 0xbdc19687b9100e14f473c474f8016002402a81e700f209ec139880b0e9e1aba63bc05300520154013861f0c36179c36e4bf786da0cac6d3867b101e3f925f5c0070012002c46d8b8706da0ecc1de889f11361f4453788a68e9f15e42484025838a0bda011c00b0012001c011887b0e9e31dc012413b8fa21f92012c029004a002c00480070f66152c09d8e4a977b0db41748009100a201c7f4870d02e6079c17b48a39022228a3a7c3171125008e0058009000e2fdc43f8795114e1e2c01188df0e9e2fac00c8bbd0f552fae1b683230cee3faa451c3b310091d3e2a58beb001600240038e4a80470024003800b114e1e2c5fb887f0f2a0db418987af0a96008c19488810aa2228a011c009000e002c453878b17ee21fc3ca83130f5e152c0148023004e40447e98677043a1d3c23b50118012001c00588a70f162fdc43f90018626295400c4bf78052009c5fb436d86da224a5c3c00b0012001c5c34b8b8b3a20fa5c3c6b50d7e2e1c46485e7115d228e5f588e2912f0aa417d8b8a86db225c80a88a30f4a4004445836d113e0bec0058009000e2ebc2a58565202140568009015111540763ea85a1107d406e2ac813aa03319ac3205017846a0d9280ac55917d5404e2608624a0232ccc468500f84e61aa2806c2a905f63c6a805c27d079d402611a83bf06c92fb617d838d17d9401e3738d1aa00b19bc3e25001a00222aa801c7cf193d40060058009000e3fd446888970f3220c27ffc27706c93ff6340833686db0db445f8ff58ac22ebe0288029004a01542908baf09fa166a7f6c1c91b9d3f1e409867f0f91221e3c787e486db0db444943a383ca191a1b6c89706da231c44383a28de71bcc41c4c778052009c7e343a380160024003887b18ee22bc014802707463f1e32486551fd931de32d83a386021e2c3cf87ac82bf1e7c1d182d502be1fd2443cfc7110e31da060c79f0746030416a4fef8a962cb2443c00b0012001c4438e4898ef3f1c1b688c7112e22ac7f78ff50aa6222c3418c769feb0c043cf8b2c9fdf1f2c180878b0f3e002c0048007003229444578029004e19f4654861e9fa700a401386770c3d3f1e0058009000e236a6b9c4fd0a4531de1978fea97ef19945dd4beb89f6358a443c4fd18ed0db644b800b0012001c4438bf711b62fac1c587ff075a0ed41db807b1126001c00580090b7221842de88a309e21e9426a889b0fa20ac43c78d731f8e23241b68ea89f8f0ac43be82d30bb2177c0e2864711652fae00380090016236c44388971fa623443cc8fc70f0e3fbc4088beb00313fbe44388049fa7203c4024bf7910e2fdc44b4d7386020bfc45f8eed11152fde4018009000e002c453880f1022236c46880190f1e1e647e38beb977a1eb2064c0c90a61221e449889700160024003888717d635cc4688799076e01dc02a83010f163f4c47185bf100e204400c84ed0f5a00a401186490ca22fdc4594fd3801600240038897110e2fac6b988d100ea008c0138fd30c922ef445d870510fe07b432a888f053a085a5dec6490052009c32b865117793fb65dd88b29fa7002400580071ae623442938e4b0f160c043cc87b09d4f16ec2bf4d73876e002c0048007101e201c2ce85bf02e605a445588a31ae623cc4404d778cb23a9a6b9c02500460ccc0884beb912e221c6b984ef0ece1dd41db807500ee0ba40058009000e201c40888db003235dc3908beb16e622ba6bbc00b00aa1c3c45b84930d6a3f4a6b9c00b0012001c2dd85bf1fd92fae3b7800b0012001c40788d11b5e229a443c897110e1c3438b871b1ae635dc0058007001221fc00c88971fde23447e3865109de1d9c5f58d629fdf009401381ce9aef22dc7f7800b000e002443f8d7711b535ce44b88870e2e22dc005800700121c6c43f88af0bee3ff47ff8ff51ae623427ffc8870e36002c38b8079001217dc7ff84fd09f6170a7ffc2e90f093ff617484ef0f0939963d1830b1701221e44b807b0e16136426b84d3099a1c6438a88871cca002c004800710fe400445b8ffd1fde3ffc45350018052008c6104fff8016001c004887f0bbe201c3d186e300160024003838b1ffe223c41d88d11f8e1e2c16a86250f6202fc295854b0a8e238a7ffc7a303920b4c17e88929aef1e8c3e68d770f1e224a7fec7a3116e177c0058009000e203c46d88d11fde1e1c3e6877c9ccb22dc0058009000e00643b384ef11b639945eb4ffb875a201a7f6c86109e2228a443c07b0e2a22dc00487190016001c43f84d309ae136444b8051115e3fb445f880f1fea201c44383ad02693fd64078807075a226c15887db1af21e444494fed80f61c5445b800b0012001c3858019115e1acc38c887f09a613647f68d73912e002c004800711b61f346b98fef8552224a7f6c78900160024003877509de236c7e9c7e31ccb002c00480070b1215fc724488789de221c0058009000e161c43084f111c639942a4855901c535ce3c48d7897d7152c5f542e99fea0ba2573c27105410e7e3eb839f10ed0ba60058009000e3f4c4688d7311b2229c3c582e90f662b9c3d54d73801600240038fd311a21e646b9800b0012001c7e988d11f8f0c044494e63852209fa573c009000e002c4538fd311a20c5c447831911162b9c46f82f90f261e543cb88c71166238c73181db01b20bd2670c1d7075e0bd2174c00b0012)) (q (ReplayFast.packedGroup 6 0x18ec49f8923186224bc83d893b19e619a4499892b0a9a301a83dc63b127e10543c385d90cae41e2618c60b19e624ec2f2893312461dfc5238c3099e7023404587590ff61d7a618c63b127e1e5c3c38a768c77158431d48a18f761edc10e463b811a022c043806b00d201340368c31127633cc497907b0bda17c4336893708ea175c0e0863b0f22085c450890ea0f71dfc535851b19e624bc618893b082a1764035806900da24cc32585d70f22250c83cc6bf0bf941de3c6838299e71dfc5358e3098631dfc535851b18620234045806b00da2034679892f0bca179c305860f0e4d33ce618880d128e250c409867f20ee33cc83c50778efe29ac28d84090cfe30c440689471286204c28f8d3920ee41e2393c7270eb141e64a187cb20de247a83bc77f011a022c034806d0d621adc3ac89370d3e17d442c809d013616142e38542a0eb0e543fb4c8982661612618c7bf191230c264ac08d01161ac435b8c9499131efc33c8913125e250c3df864919121afc3c685d91a9d2f8e045808917c541ce1fd83ad070d02960528ab497a334545e850718116021c0ed8329043541be035806900da29bc2eb506d865e046261dc11b0232026c0754bd1987624cc3cb906d125e1e24837864917a141be61d906d125e1e2449987970a4e0234043847508ee100c3d7808b0112021c035806900da0be45f0890b0232046c04d80eb10b207842eb821b062e243a836cc3b126641ae3318af0987730ec68ac54d125530ee83585271a2a1e5c60387ab125e1d9c69e8427187541ae2d2892a9a2b188468a4bd18a4e022c044808700d601a403687ad0f560be42a8890b0236046405b85d701d60c4c18b891f121e19c45e8506988ea3d5c23b50678da2107c35384d70825419614e8756a05b199481650638d02418619587c0a0bf1acc346505d933a272479189c0a0b70bcc01482f0a0b31e6c68d5057846e1ab282ac6571d812a762fa869504ae2a745b15053857a0afc46c5051877e1c5c405504f808211c2826c78106ba3afe1b281451d7d412e27d85570a35412625a815300b9209627b8824a08f10f45798f9b0c8a39bc06985f1006d235646a8602a08b19ac821c1d90c81410621b8642a07f16fc81ec3b7100d40ee38d9039876a201258dc80f163540de48b800f001a004446c50358bd217ac46c503398822bcc0b980e2a0630a743af502f8f0e1f9c2e6c5cd07b135b64ed89c71ada26c2816c66b0dc140ae320863f086e078401c4fc389fa3f0c55f5029814a39e2813c90b001e00440068880a04b0aa417d82d2881b11dc2068472a047053c05e48d58eca2352810c6e5132531664b389911306261c4838984800f001c62c4faf800e3eba781c0071e05130e00384c29eef001c7bb4f31800e3cc275ac0071d693ab60038eac9da3001c7684071800e01c2740c0071d013aae0038eaa9993001c664406f800e01ba01ac007006938ee0038e3a80e7001c0394037800e00da74ec0071d3900e600380389c6f001c71b46db800e1b6a5b1c00716c537e60038df895bb001c56e4aa1800e2a8202ec00700b92a7e0038a9e98a71e0c2c28c530b0d407e0a9814706c137be3ea8deea02b146c29190118ac602f2807c56302253f9600387831fc93fd62a785d09fd712942484fe984a20a8a7e0c0070f0200dc01c86490ca23f027f2c5571d393f4e12482389f83190c43f4f3382920fe2713c14d030d358e1808b8c98ef17b4387864697ef0be43d94baf8bda191a591c323074e389a457c3b311270c8c17a40cb8d021f22003c0070a962eba028c5ed0e2634a2003c0071125008e3878804801705ac072400982d604da003c023115e1e44028800b0012001c7fa88d1164a032a463c66b16a122de32d87b29167162464f48ab804a189a44fc7911bd9226e07082f6911f100400c488b83ce09ec807453189e216b4298436d877a2012174c7d51645032e47184fb0aaa358a028c00b0012001c7fa88d1114e0144189889e80a3002c00480071fea234401188af00a2301c43f405185f2002c00480071fea23444538317111e22cc18c888b004622bc3c4836d05d236541d988c706da0e9c44d87d711560024003800b114e0144065407b901e1f02028c36d1f820ba4028800b0012001c1c583b3074e0ebc463813500f61fd459887f30b42238c43080d9163e0bcc45b81db0de221fa459c36d05d21e543c988b3118e0ecc6ca4beb8afe2ef626c86a682b71c542dc880a82b305640ad87f4970f09bc15148bf86e21f9245dc3130f5913d6405873f100d015619280d9164d014e3cd8064805309e40f340278506194c39640238012001c0058023117e229c1b682e900a600a402a802711b61e3c27a88c71176006463b8b870c9219ec330887b10fe1e6c3748065186e219c46f8327074e0bbc0e281e700f209ec1398f330c3a1b745b986af06ca15f424848bb89ea231c00380090016236c01188bf114e0db401480271b4a358444f874f8d62326227ac36d004622fc0298029004e1d3c45d880d09ea19cc3e08bbb06562ef41e183c5053e01ec7f48e1315951d3e5f5800b000e002401188bf0e5231dc330887f0c922fdc43d88db170e0db41748029004e1d3c30e85e7116e1b9461b88df064e203c17788051b4f09ec0f3474f98ee19845fb836d05d2014c02a80070c121b743c2874f05de) (ReplayFast.packedGroup 6 0x306a62fc7cb1b8d313e77680bc97a7005405e4a91812e247c548893317a624ec200894297a7204c63a8d389523158404b891f125602340438c5f1c5219b44918327066611d42d2879d122e242c215854f1d8d025e65180971522248c5e98a6b0096356c05e84fb05ce3d225adc2e70f092a463ce852719462d6c37180970fde339c5668c4f05ce19b4548902aa13715943614ce7926634e46734ca3927e1e243c98ca3126619346214ca3927e1e4c3c48b5b0dc6025c6518c429e8324ac2a98f411215328e17386490cb6328a849d0930381426662f893e96b72d6c3c9879b0f3a24fc4998c5f124542562ed862696b72d6c1c7891b012e0adc1738785125601ac034806d2136248c84a85032131426e4958c611285426666f8926a12f13f44934b5b92562d6c84b8096a12b0b9c035806900da1f5c84a509785ce01ac034806d0fe6336c84ac7d51236249c847c5031a65357e49f8789188724ac3d687ab0a9615346214ced863a29f2627c06b00d201b415b891b0bae2f863c88064970b1e7c2ed864f158529f63c48b84812f245c1ca83d30fde023404589430f962f8404b86bf14fa24ea04bcbe112861f2c04b890f122e1e7c1ca83d3189e24dc676893b0fe61fbc046808b0dc61bc43ac875b1266199c40b4ced8dce364a627c06900d601b44958917128640744938be10f96025c48785f905ce33b449d840119ea364c3718c4f0d52123c8478865107e248c2ce8d5e99db245c4a18be10f960e541e987ef011a022c53eca7d0eb21d6c33f881697c3250c3588c99122529f63cf8cec812f245c53e893b17c224fc34089130f3e0e5404b50938116021c10e81930435424610e821b032607025f0cbe10dc629f449d89170f3e4236183908ca11f01a4025908f002608dc09a508f80d6013442c8133047142363c4892b05ce1eb43d7864d0a9a24cc7cd892297c3245c3cf83950fe61f2c4a1409794d6022c043879105f60aa48128be1038a248c10b80971ab52f86045808705f60aa48128aab038a242c19a821a96b72d6c4914a7d922e1e7c5f08a7d127d422e33781ed04252f865358917072a0b9c0358069009601b42b086850bae1f1417d82a9066a242c5f0892309f6356c05e9089813e1e125f0c79f15552f7e5ef8be0a10f02b41648912a10b1e1c3d550838f1e41fa840c6b5186d41fe1bb82a9059141f6036804f09fa140427f849115b22162723c4211c8d41ee11c8fb18e4a1aa27d0c31f16493d663e587f49ddf0bc477782f498d30234045870518d13aee0cd83649a3b14243c24d01860a0aa46804d198646365268ac4c51f412abe2858aae9a1b1f441b587e4897b12f4262872a9a030e545554cf3891e15fa529c66514a533be20387848c0b17743024ca396a2243a621c30718860c7c68e892299031e243d74bfd82f6174231dc40f088d14e617b820905e10e0e0468087084e11c2173c94307060b9c31085e519e90b9e1c182e70a4e01b44998bfd125e17a4223863b127e14e43cb8787011a021c2138b9d08e12ff631d893f070614e4603463782660d8a29ccd1505cd0e0e31d893f0efe0e0c29c892b0c6e15342a98923121629146208f3d125e24cc48b8ca319f918de29c863b127e1e1c677892f1902193432b893312762ff431b4c818efe14e428d863b127e1e1c1c18cef125e102420a8c810bb201ac034806d0c0617f435f86b7127624dc2f685f510b2026c2a185d71a0232fe0d78cbe99df18ec49f85e512661e5467787aa990314e45fdc77f0a3d14e63bf85390bd217ac42c8bfb121602dc7d64c638112021c17c811101a2328c48b4bfb8c7624fc5fd85390c7624fc2f289330f2a3fba5fdc31912252f4633e821c8a73152c31d893f125e14e42f68c8095e31afc49d45398a7224bc31d893f0f0e176449b8bfb186514e6497863b127e02340458087009a192432b864d0cb624ec499890f0be22ff43ac86390382085a1c1c06900da0e0c29c85550b911c9e3c0832305e114e631d893f0706251c3c9859d15e224dc7ac8af107060234045806b00da2f4449785e50cea14e43934bd195e224dc31d893f0f0e013402785f90d6e1b7c79386378c7624fc046808b010e1924326875908ea18dc4994af18bda24cc1c189470bce24bc200893b0be617d442c863b127e2f44491877f011a022c75d851b0a3e027404d858515d21a6434f844d0eb10e0e026804f07061ac45fe8c630a721b7c2fa85f30d3221646798d0d1a322bc2686c77f00d201b42e18585013a147a679c38317fa318c49985390c7624fc497864d1a1914e604680870bd219d4307847108ee14e474c4c63809a013c36e85e70dc12ff6026804f0bda179436f43838c7624fc1c18c63127633cc33489330f2a19d43c3877f011a022c495851b0ac62ff448586ff17ba1d6c408891e9c3b3ec4485487390e61392631c77f18c6146a68cc06b00d201b42da89270b1624aa631c54b0c7624fc3c380af12461e5c631892f0bca29dc4994c638c7624fc05789230f2e152c618c7871c392bc62f985f510b218ec49f87870f021dfc035806900da1f8c3f687cf0fa20d9c493891b026634642c2438398620e0c49d8555082a18ec49f87870bb2318c83c892f0c162bc21c1cc310812105431d893f0f0e1dfc67986490c1624bc2aa844d0cd2147c2a2809b10b217d41c189369863))) (q (q (ReplayFast.packedGroup 6 0x244e489891b8b121e1c61a8fc917b61fb44a3891f12360d9c55e8be2917f1e3c45f49378aca248e19a87c487071e1c3f14097809a01f44978665125601ac034806d19d241ac1c1843d127e158c491890b0bae1e5c418404d80fa24bc487804d0c9224dc4998097127e32b41c1843d0a96158c70e8922926f01f44978655009f33a449f404d921e025c49f804d009e24ca12fc06b00d201b427e825f0f9e249a027c79512261e1c797404d812e24fc03e892f05ce01340278af1126e097c5668b5b15f20ae4688842118a606f4795848f0c3a197c36e425f8f0e097c3f14acd92561e1c035806900da2b3249bc07d125e01ac034806d0f9a1f3c3e88937124e246c27e8b53856e2dca578c097127e1e1c48789170f320c2c3d64a6b833a0792442c19d0f090f663748c60812f01f4674892e811b203c776407d80da01ac034808d0bae025c4a3807d101e247c4a183d9110a320c1738fc904be1e1203ec06d00d601a42eb8943011a29ac641807d12162e3477c8eed0f86245c5a9891f05f20aa41bb908687b32bc41ec894295e3023404b8947101a2bc44a14b8d80fa242c2b3808c910b023404b894712862e34406880f1276247c35f8884971b250c046807d1216025c4a383d9110a247c1998b8c910b01b403580690bae221448b82a7190617e402682fb06ee2fd448d82bd03822fdc62d890e97ef023403e890b0116021c0358335211608725facc831a1922160468c8300fa242c04b89470bf2022c043804d195e0cb415c891f0382221417582131a72243a442c08d00fa242c04480871b99023649f808d0f32245c3cb89230f2a24cc7a0888517ee01f4485893f011a1e6448b879712460364044808718fd2d4e044808700d2147c5a98112811b01b403580690bae0234442893f190624ac3d58c1b14a12e662b1851e811b24ec04b8947011a204448f8c83127e22145cc8c42975b08dc3544b99975a025c4a3808d1022247c442893f0f321e543cb89171266248c7a0866b17312eb604b8947011a204448f8885127e01f44858bad0f321e543cb89171266248c8388f4117312eb604b8947011a204448f8d5f110b023449f807d1216025c4a385f90c92193432b865b126624ec487907117ea204437f8917123e1e64846408d927e2214324865701192216442893e97332eb44874afd8a062bf2442c94307b2221448f8c8318861dac8374885812e251c036806b00d2175c5cc8c8300fa242c5c6832511092e360458089009a012c83983fc96a7140427d80ea9143074c1774885971a245a302c38d181d0236046893a87b3025c4a386bf192a24ea12fc92b00d601a4036858b212d01f630289330bb6025c4a3892b114224ec4a1878d00fa31a44a1878d012e251c64a8c17011901f6450893b012e251c035806900da01f448f8811011a32fc2eb407d9142250c3c6892b02fa01f40358069110a01b412f85d7035e06c418883771f9216442c9882310be05fa12fc6051266228449d8097128e250c64a880d127e1e5449585530bf62d4a0bfc3d907ba097c0bf4cf58dfe339e4088c81875a2012634c80d127e30262a98c04977f19fc54c408d812e251c2fc808d01161d7437f8bbe959b372449348a18c0a24cc2ed89430d7e192c3c685fd082a3ef40d38729011a021c5668c69103a302448788a10d0a11da450c08b010e2282634cacd0c0a24cc4a1864b0f1a24ac04b8947101e31a2566c6051266250c325878d12562b34634c93f0aa6342a5a9c78d0f552b3630289330bb6250c35f864b0f1a17f47de81a700d601a403685d71796243c5a98c6906562b32634c08b010e1a1410b4acd882a1814046808700d601b40f68209002e1efc2ad844708e122762a98c068c0b01ac034806d18d224fc3c48605126e320456681db121e196c2eb81af0bba025c4a3808d011622742ff893b0d621c143348758990331a449f8917012e251c7a48ce71256154c6404c4b85520b5a302c5f90c4233d4076804b0c0a005427f8419017a148a302c097128e1c3c30285f905ce01b40278c4b154613f4280849110b21abc0cd8ba91c69312e1538af9122e339c7a48c4b05ad31a62fc862119ea025c4a382e7011a021c035804d009e19b4634856108ee11d420c86e11bda1c3c35486411f1a41f4781851e9bdb250c49b87cd012e251c33685610f7e203c48f894318d224ec035806900da29c42eb4c69901a31a269cc06b00d201b415b85d71bda246a5efc3b3178d18160e28605122e2b36566893f17be24ac1738097128e2ea449d8d39159b0b9c04b8947175224ec6578acd0cda247c487864105061964371870f126e1acc3964605812e251c3028f49860a0c24186891f121e2c6c49f4605838a1812673c7a50f324264491460585ce025c4a38ba9127624ac30281a719ce34e6613893e99cf0b9c04b8947175224ec046808b010e158433684770c82085c20a870f121e250c49b865919471e3435f8e868c0b0b9c04b8947175224ec0468087194624fc2b0866d08ee190420a870f128624dc3c686bf0c09328e1738097128e2ea449d892b184f154c6134ba98e0a2ea2625c0bf018a2bcc4914a918f261be470482652129025e036806b00d2175c548893f0f2624ac3c488311216025c3d587ad1837152c2a68c4b1245025e548893f012e247c2fc804d0c92196c487832f2126) (ReplayFast.packedGroup 6 0x12c56e40418096010240fc04b103d0176025805c953f012c54f4b618f2a2d82884c6690e0e441e21d8644a20b012c034800d0022003c01c8644a207176c32685fc98930ca462451018f46363c2218a22a1ff012c2cc859700b943f63c5831314a930ce2ee8c32a1f709540e050f986523ca287bc5e90bd6234257fc04b00222bfa6abc04b0b7216ec6ab50f5900a357c17b50f38efe12cc25a8522a1e328c41ca89d6a1df1e3c00150ed8a0e038a7ddc5ef0be221ea7dcc04b100a200c5a6817507863eea6ecc04b00223ee259bc04b05e6190c6ec8640964b152c3c38a7713a62cdc4f28b25063e158c4ad4b378a961e1c53b89d30e521e9c8778a2321da207459b50ef8a9629dc3c987af063e15744ad4b378a961e1c53b89d3194a26a459b8807078a0f0c4a150ed966e152c3c38a7713a632944d487290f4e16fc2da894313ea280c40e858b1d0a43b259bc5bd0a961e1c53b89d3194a26a479e8b36a1db2f5c50d4b378b7a152c3c38a7713a61ca43d3895b063e207459b8806a1d7134c281858715fa15fc874c1471fdd29de3ca8a76966f1e1c1c5854b166e29544ad89a913a60ef44df868b1405439e87284fb0a85439604d80e2a1c70efc1ae8277101537ee0ba8dfa98db193c2ed879118d9438613d81e4a1bf1e5c6a150dd8b2e161286dd0d90a16142446d87cb11992a563ba85a51529436686b8a370f9e27fa86bc7cb0faa27f286aca2f0f9628c2869c7751529434635686a704ee08e2867c04b001e00340088866a19b1a9c35585f5219709d411c50c98096109c52286170c36395c25a825700b9431e2d28b5c81970cc440980ca9d9f1e043bf81731d9d4316267840b0921430e00b848b04754306337864095d719c457550bf81be0bda85ec1b71d6542ee15f82bd114d42e600a80e4a16f1c6c4054fef82d63fba85ac65f0c8142ce3318640a16310e42a050af8de2264a6e6c6831b9942b601f8c3aa1570c344c14a618f322982854c3c50786175a853ca3f166d42963858802a1470edc1da85d6a1430374037509f9e3a1d7284ec58918694266067806ea12f01944c2509388022652846c1d7178d422e2c48c16a10f078c3204ad188f22b4283ec1931cc6070a83bc25506b92a76025848f090e04ac099805d153a01c2839c7cb0fe141c63e687e2a0df2f5c4c9506b930a0ac44c15067894e124a82fcdcb131541664e189bd12d634444df5057937a06bc4b5504582e20f1a810c5870afe051c09a4ff993861afc4de4fef814204d27e9c04b100e37644014fc9930e260c4a589851f7b0c141c6868a9f1b012c006800699e3176c6784f49932a40844c84f4184620d7279bc4c7094613b2798c0d70a853c0e0eb82ee9dc706240c58149007e045a76fc14f07113b6e19583650336079a763ca9512c53ac60b98d5e9d53071484a4e858786395273bc5bd1cd71c544014e558e2e2012723cbcb12fd387613e87209bff227c4bf4ded8096003c008800d11b537660b8881e9baf00fc10e4dcd807e086a6afc27b00d134e6070854280d3012c0344d27809616fc76b800f001a40dc01b803505ed344635f8bca99d307bc6744cbf8f3632fa23ec5f308f931a6344907698b70bfc6344c538c96316a35cc6b918a521463cd88509a170aec72a471f8096050c02e471d8e3a01e438f4ce98fde0192670c6bf0e5933663c6907899a31e5c596442d806210b2001c7ef000532fe3e98cd0988b154c622447d88fa419a65bc7911cd5307e3c48c1e995f0c5c7fc4cad8812391a650c7a51ced325627f8eda916322c479b4c8786823b7a539c7d714e5320e3c987f098ff177482f4b7b8f3e2dea634c7a51a75318e3c58d6298b71e347de43758fa20dd259ac6d51669168e3d285a28d8b1f443624c538f223362261c4fb0985310e26c8ea898371e947634c178f1a3282607c6f120b12fde384904485d31e7417445318f3a14c25fac5f11d612f8e3eb8e8497a317d482b4bb186463382448c2b711212e762f48dfe971b09cc7c64b5b832a3f4a5a2c0a11bb12be623984c908ed250e025800f001a004443f493b861e38ba499c3770ee21d846eb492f8096003c006801111bd243e5d882e68017028400542e780960034008800f1c6d01f64be81db143d01b605b80aa80d7012c5a24069801e3cc2027c32d0161012e03e892f009e01f44978069121e19f40254069809601b403580690bae0c5c3c5807d125e19d4331893b12661e545c0404b9286012c358807d125e0b9c5ac4af18f1e0ddc566c2fb190d2af61ca89478392409249fc2bd0f0924ae56a85d6923f13ec3c2491b8b42162c2e749178f163b8a489c2b7077a0bba485c5a50a6922fe00980bc90b3064c30d425f8f96219204bc5d701171f4445f408986d63492025c07d125e012c02740878cf624da025c097126624ac035806900da1e542eb804b1062242a026c5a916bd012e025804d00fa24bc04581b710b2140405b8c63010e0ca448d8916810f01f4497804b009a022c0db8859012e02dc63189330f2a02240438fef0235022e04b8933009a01f4497808b010e097c5e887950f0e01f449782f9021a32da12fc04d12260be4194891704be246e036806b00d2175c48d8d270a3d244e04b89330f2a1e1c026808b0112021c08d821d0a962e72025c07d125e108427f89130a46146c00a804b2021)) (q (ReplayFast.packedGroup 6 0x42fc8b1916b235200d244dc3c511350bae3c9879713de13ec3c9899b0f2a288c3cb89ef1622277418991911ef2036407080df12ca0bac0f181e11eee01a44668541184e2832175cf790f261e54511879713de037c8b580d923222c443d3843d15d615043218647067e19a48cb82eb05dd3de63c9879514461e5c4f78f7923231e4c3cb89ef233214ec8c851998f261e548cc5197a326465a529c5e514a5461e332864296231e4c3ca8a230f2e27bc588918703c6466c8cf8b9b00d20384579519f8f261e5451186691621466e3c9899b0f2a288c8c381db13020c5c0f091ab0f2e27bc2f785e5119a3ae406f918ca30f2c448d5879313361e54511879713de461c3c082b90c86191c324866b0e0e1c244c09195062e03848c6cb910a89461e8d587930f2a288c3cb89ef231246348cd9195075e1c248d3918705ed466e3c987952212288a8c6c5f10c8e1c1c384800ea31303841d882f69f0311141d883af23112c463c9879514461e5c4f7919b16210bae3cb879313de1e545118f8108861e044cd896506320bac321918d0c9246c28c6c7930f2a288c3cb89ef088614ec575804123652c463c9879713de1e545118af323561e4c3cb89ef0f2a288c58880e1235e23348c681e303b601a4020919ea31b45ac588918d008215548d9c4191ce63cdc20951af8f261e54511916b0f2e27bc07091ab03c2308c57587930f2a288c8b58647230a46bc51551b1972215028d7c7931302266c51887951446198c6bb8a18a3571e4c3cb89ef0f2a10f45114b1181b22c4419291aaa35b076c57551ab88863e045c788cca353110c32351a78576078c1d790bea34b0e9c1af51a395e6037c8b551a1966e34628cfcc410aaa132c739519d84de1d6a8cdc0df15e5309e3c98795144617bc3cb89ef09b23e6c4138a31184e28628ccca230f2e2bcc4f7519782ea136413e9195801a0044466519389b205d413e800ea3231e4c3cb89ef0f2a3104511518f81be141c2a4518da2d62baa8c5c4cd08dd4626007917aa30f45ac32351858e261c447c651838e0e1c247c651818eba1d54129829ea2ff16fc07083c500ea31bc31e915d0a92141c037517d8e0a204440450d1891e43428bdc443088a003401c4e1783c217c400787191c2d45e6008800d001e238a317d10505ce18bc3bf8548a2ef162c62251758cba1eca8b9c81d100d45c6386870b000d379e6f38a1aa2df3e341e18d5f10150a8e10d8219049e0a8a8b6c715101545ae2f885ef006945a632081e3121d459e3388644a2cb078c1e182eea2c71c6438d8f8ca2c300243c2515f903a200a8aeced70a0a15228adc3bd101545661498758a2af06740cb8216a2ab178c1b046f38dea1bca8a9c325164d45461db8804a29f359c402870b1f1945360ed82f2a29701e403b805d026e12348a482a50db2096a8a4c7530e8e096a8a3cd5b2096053c259805ca28b13f48a1cabf0afe04ac243805ca2831dfc357913f952e2e3289ec54d001144ee4098c74a2730cb41958040a26f155c66e51358d0a1584899c32b0f8944c63ca8799135144be8978951060e2532897c31f061a267a5dfc561177d44b61e190b6a2571dfc27f8501084e238c894c1b70c35449e36886611e261904862819b0d5d44964f1889f12dd002627d89ed09fa277c00489b713c2162c5ed8988a23f08cc0074ebf8e362012004c4fb00121e2c4c44d7b86fe0df402e4a4f8cc6243a004d11f0f4e13ec28084ff11c61e0c3bf8ebf0c9244a44f28009134236343d7854b149e19043218d7b09ae44944f18a5114fa27a44b78bf70dfa003c4f39127034a08ac895835f0246017421184eb08ee00fc71f512b89f60d9c5ff89eca24f069c0ca835d13120d9c1548a78a24b3afc32484fb225227943bf8a4f09fe35ec0048d8d223e14044718783084e06b430d8195036e0d741b2896f028a2e0436d89e8949f13ec89489e50c92140427f88e30efe064c0ea896f0cb6293c4f14d7b871613ec0048d8d1d7e44a44f2864909fa277c3bf86410c861b8c40f83c113de1f543f9400989f63afc89489e50c92140427f88e30efe078461186411af63afc32484fb0a0213fc471912913ca308c3bf81e10c82135c88f87a709fa1e0c637912713de1e4c3d79125032a0d741b281450011449627d87830efe3acc89251298c9213ec28084ff11c61dfc32a864d12de278c0db8a4ea24f192427d850109fe238c3c1877f18de078461186410e0a10c44f4816b0cae0d944f18195149d3afe88f87a709f6140427f88e309fa1e0c3d687b30f261e546c689ef13ca0ef463781e11d7e448c892cf8d01aa38fa891c77f0e32202c26a86469d7f0ef411890b71d7e2242890c3771bcd447e27d911f13420c044c4511f85f213ec28084ff11c61e0c4c48317062625bc4e581d3223b0e9c177511b84560d7288cc2f90f59445e3c6878f131d44561ac90caa227444c2f985f510f5444e35386ad04ee1c046ec51118ad2394457d510f816e2e62886d10b12ea1954507510b8c9a196c4bb5049942e196c4bf404b80964122827c04b209d001e02580069f5f012c7d74f7780963dda75ac04b1d693ab60258eac9da3012c7684eab80963aaa007c04b001d0036025800c8023012c0084ed780963b5a36dc04b0db535ee0258d7a96c7012c5b14df9809637e2567c04b159d10c6025843095bb) (ReplayFast.packedGroup 6 0x9e41da899f147225a421e86470efe2e443cb89a4947309e43c9879905d626cc898871b10c23632499c5e50cca1902430c43d22cd1e5e1ed894d01a63dea3cac7930f320bac4d98d8d22621c143ca899f10222d344029151076a40da3cac7930f320bac4d991310e0a36343b0879514721e5c2da8861134a268c13989b11dae24cc6e54ed78b160bac3cc89a7226217b476b479794721e4c3cc82eb136644c4382879722e217c48bb518f84f207928bbc1e504f2202a8b8c79905d636343c989b322621c147cd49338d621aa476147978f320bac8988793136645c451c89331b1a1c1433581d522ee1e5c5c88f790c7d45de51c82eb226207540ec866b22e224cc6c6806922f62e6c3bf91b0a2e328e417587990f2a269c8988d8d0f2626cc32d896903b2411a430c5bf10c1411e6208af30b7e16f47c64ee98cd2411a76bcc1713552e462f885ef11b128e63cc82eb22621e4c4d987051472293e33486449483034c0554a3985d6363421e913092671e641758a4090c316f403447978a0e03745c885428f2b0bac6c691310f261e644d9862f8e0a209a175c7970ed60bac51c862f13121e543828a4f1146272c76b89ed13c221844f1865f0c8218fc0f184d522f216ec4ef858b193d21863cb862f13120bac3ca8a390e0a228c4e5886112de24cc4f64ed78f2e18bc4c4886112de28e42f289e3035e196c2f689e70eda1d842ff86b713d9293e1758a390f2a1c143cb862f10c225bc4c48803102227b44e58a4f0bda17944f389e30cb61adc7a34a4f8f2e18bc1758a390f2a1c148ad89b713da21844b78989062e293c71789e2949f28e417587950e0a202c1e183c5149d353e2f28a4e8f2b18bc3cb89e91a9e1e544f186bf13d91e5651c85e50f2a198c32081e11dad353e3cb88610c5e25bc4f4865d1472262418b876d0ec21ecc2a58009227a353c4f147958c5e1e5c4f482eb14721e54774886112de19744c483170f66152c004913d1aee278a89ec5e50cc6432276bca390bca198c76b4fb982de0adc1b28dfb049608ea76bc861084e3caa317ca3910c20bac3cc862e9c2f25cc32e8a068c5f18bc2df85bd1c2e1ffc3fd8b111a4e1e041734b118b7e16f476b81e316221e0415c8f790c8d2c460f182f7162214fc5fa4ed7857600340f190be9c2f18bc2de85bf1c2e037c15d800d078643d270bc62f0b7a16fc76b88051f720ef41e183b3215246e48678e1705ce24bc2f2889f10f93b5e31785bd0b7e1c6c38288011dae349c70b85d71bb200643c18fc1062e2e4474e462fa2e218bc4018705227945c6009918f22e20f0c1e2917aa2e3463c15d880b0c7a42fa317c62f101642dc7bb8c6f1ef215248ae8783006e0bda317c3c3078a1ff470b917b0c5e01cc2f791ab05da191a317c0070c5d44f65a68bb3100e46e4773838b077a0f0c1e290a9219e385c006892f10f6088400c4a398f2a44f450e8a390f2e279443082eb0f4e45c440588070e1a1c2c408894301c23cf419f8eeea2e328e48bb516f857201ba89ec795132221844bb865d14720c5c3cb89e514062fbc3d9504d8aaa43225f7c54b0aa644f45f74a398f2a26444308977062e1e5c4f282eb0ed616742df85bd0b6a280c4a189f51442162c51c895b209a327c4e9504d81b2162c4c89153235d28e62a985d10b9e1ecc0be84dd0c9219744e98a1d0e1a204414a875c90c30bac3ca87970ee21d84430899113ca00248b8916f0b3a16fc2de85b51406250c1e181d7233e21fc15c90f917be0bbc17b895b13a60be429d8785034641344df8369188a162451c51b78ec21dac1bb8afaa2df45c43cb879510c200244f282eb1e7a46dc2aa90b10a82150c07080df128645bc43f82b90f0a202c8da819904e2113c2268216a36f21848bbc7950f2e279479e895b05d60ecc4e983bd137e0e2c8bb8990a163155485851718f2a21843cb89e513220bac8b8838b077a0f0c1d989bf1dae274c79e895b22ef3e1450151718f2a2184175879713ca45c44e991b3002a00248bb8ed7176214ec20c91b4a2ef1e54430879713ca46dc2aa8cdca2e30f4c430879505d61e5c4f291b312b646dc00a80090f4e28848b8859d0b6a280c8bb89f4a2e31524405880701c245c440e51bb83ae0bda8dcc3c3078a00428dbc79510c21e5c21a89e4a36b148472b80bca367036479e83291dae22be0eb82f490c30bac3cb91b310c222bc15d82b9184e238a07ec52301fa146a613c671086e29d2457c79705d646cc43081db17be272c45785ed0bca279c61389e2a2c319c48834c278f2e06cc4f648af8f2e4582430c1db10c2226c45785f11c2e0f0c38d8c6f0c8e14fc85b48af83b6218444d8b1107860ecc8bd8c27115e191c322877f0bde45ac324854511be152c18987b2915f0f0c8bd8f77100213ec2a4486183b61e0415d82b91ef2191c38d82b905761e0c3c081db0c8e1c647bb88af15fa45742a4854511be2184037859d0ab2409c27191771bd946ce0ed82eb0f2e26248d9878105760ae445384430c8e1c6c7bb915ca3670bac3cb898903b6247c44d85f10bde2c4445383c322f6463c2df8c26a35f2f6c4df51ab802210fc8ae51a79f0a256a8cfc2bb0786075c85f51078e32441a8cdc3c52333035417a50198e0a40628cbc48f0d4d464635a808a9ef3110c01c4f7781c2458a613d18f0b7a0032588c89b05ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c3418811037e4a061c0825aa4ff06fc12d527d9d3a3a0293dc00d003149e646888c910fa2fe400c52779bda49d6464887d0d6e3a22544c1c91511292e52589af05f62762525ca3f149549ce2dc857f24e314242858072a437486c932c2eb24ca28d2937c2eb143e1e6c51a526d942e28a4935ca2f12fe49a66bb8998a4cf069c1094daf946a36bc4cd5223813a488a932c79d13d5498e20487848fb73a8c4e387db1451498673387e4a4bf01d403c92510a761722925d119042549262008a2ca48f48c48fc51c985d60b6a1f1c3e324a6003c924924724964722923c5eb0c26491a8e4d24907c6494c00783bf09fa17842bf859d057a0ee41c584151576496c902864924b21fd48e4525d93a20ddc4c7525ba45a26cc3d18a22a4b31fd451b524987c6494c924800ea4ab495492bc7870f1e265a92aca330f162662929c17502da2afa928c3af05c620643e14daf85d628645188daf1365493e3c88602a47f399c91f8a16a49b0bac3cf89aea4934924925c5f5245d492603a84fd00261e649119218a48f0af413c924584620692921c3bf0782003a920d2050fea3a3291fca290d6628ba91ed12f0f5948ee5078c0f14213a367468a36a40b4714902523992de33b44e5523780ca3cfc4e25235a46248ce73e87d7138d48c63fa87f307ce1ba48f5522f84fa09d43545205a40a28da916c79b0f3e26a28fdd1fb14692ade50b8a2f156e28a2915c17502da160a914c3c50786003a1f1c3e308c201dc27e80131f86488c28f5227800625ac65789bc97c348944e38a1717c22662912d11700ca27244de89bf0802270a911c1430269323e2f58c8ea44328cc4e3899905d6487e3c58064a43b0bac3d5521b8fea47e290cc4610a3d22164428646a42f25dc4df89d307ae264290ac2830dca484e35a872ca34f280c4df89d3234e264255cc2eb157227aa8afc3b322bd48462818540a41f140c906c461185f11342a04ab985d61e8450f43e3857a13f455c83e30cfe30ba905ca2b146e31a450c5201a3b2445c3018c69132606bc4bc51c9a22e3a326a2cd4523c227ba617c3e3071619248e492010b3a16cc2688bd123f24814617866b23c21fd2904c7ab240f1e1c9034c2f9f860d3490084d117a219241f191c90b6647e490284cb09b216741ac84fd071630bc1d38d8f0fe9481e3c48a16a40b1f2c3e98a28985f01e43248b2f0cd230ba619c78d186548061f18fc3069a4724095835909fa19242bf847f091a19a43419200a40728d44c08a19195e266a900c05d216230be15e838b24020a6c617825aa40347e48f091fb1dce47fc71e8a3b0f221eb28ffd1f323f547f65148c0f144147ee5138c0f143d47e651a8a37068e42161759084a3ef180c50a484f909e289a8faca110de2283a8e4cfc3025613f403b85b92392133c23084650d0615041de83ad0312147c19c8c3b15b547ce77387b29d831e1c76051c98b7247228f8ca3514320bac6a14b2f853e205c3ad43e3857a2cbc27e8fc3069a04ac1ac801323e216cc23084650d0a108c28f83e300b947c615e8b2f09fa3f0c1a6812b06b2004c2bf847f099e017489b846108ca1a1428f83e3985e0f8a636ca17144225fc6368998a3db0f9c8f691ef946e27b42d28a0aa3db47a48f5840123a7474c4f151eb940616944f251e99302286451191e79a22266a1f3ca3113d2169450343e380f201dc12d82a507c60f9c1d38c3b017947965188a1d181628928f1c1eb034947863cd8d8aa3b3354450885df141d475e51b8a29181628828e2c7cb0f9a28aa597c2bd165e17ac65c4d458f42362a597cd4509fa3f0c1ac834d23b2133c2bd847f025601742308541091a0af41c5864915761a1c0da825b05020a5c8e28b2f150e2662597c2eb222e475c51889e9140e169459751df942e26644bf91dd85d632ba8edc9eb0b4a28228eccfc3069a04ac1ac84fd1a8a10545e8857f0b66108c02e914b07160af42ce8649165e2aec34381b504b60a0414b9117238a0bac8ebc7ab0f5a38f41a38a3b062610044e951d5947628521a3ca0d068e28d28e9c5a5140147460cf8784965f28c486a8b2f13d1473e2f8893ea29728bc5198a2917f2285a6a2cd450cf216e46a283ad057a004c7e184fd06b20d34095857f0f0a11fc269819910061a148a551cda39a1e943d189e4a39b26843d089a89a8b35142dc84fd0afe134c40151cb85d626bc3d289eaa38f471c4cb51c989fa15fa543c2eb145e276c5438a16a38f0bac4c18995131e28fc52851c5943e289c50a8a2d14661b9467051c3801229128e0c2f906020bcc81b488f911e21f28dfc05d090e3aaa8dec17102d60d928dcc16b014203aa8d8c05900b60e1a8d7c78f00c946ae175864d2129467e33a8b5899e7142467951958ca218928c3c00f232944c635f8cca958b0a74335821a8f3313f47e185e10b091e4e3c58ac485d70bac3cc87929b1b1c043818f8c8f2b1c3c40547939b1a1e4c4d991310f2a31042de85bf206d45de2f281d5230d45c62f2863f0c8e19940f251679dca1eca76bc5ed0e1e2d223cbc5410a86111406b8f8c8f2b1e4c3cc82eb136644c438d8795135a36344d887970d7e3b5a3cbc2eb0f321e4c4d98d8d22621c6c3cb8dad134626944d887611b953b5e41389a697232f5c4d54a398d7e372a3cbc7930f320bac4d991310e361e544d68d8d0716) (ReplayFast.packedGroup 6 0x1f6c2c484151d424bee978923f0fc6452a750c649082a0e2c1d18bf90b3a4bc43348ea0a5e70f3440b919d84fa46725fcc3a307c6144c27e844d0b1215045fc92818d0a19b46a28d2fa53e1f6c03289c1137a34bc4e34bf987c6113427e8513074615043ed838b082a192497892652502491c5fc867100c94a061d183e3089a13f428985410c921a0c665d26525e201944e089bd138e271482b86b70bba332a920ce3f1a850e8e1f190ff0a2614642cc84fd0b12105432483a302ea1ffc40085b50b721134035845d24824a049798011001a37b4007887d0cfe4be666c8018a5e71f0c13a826f07860ed43ad8189083248fc3ed84650d0a19b497985f70332096c1b387e925ef271c4d889db1442241c4bf52f38f0a4bdc05192f2a5ef03ac979c113066d4a062dc85b510021ffc0ba92f125024ba66f692758022003c0069274a50309bc1e1875b239628ea920c5d90c8e47621d1c4fd07c60e8c00a840515510e8e27e92e307c643fc28985190b321054232844d08ba490497483a30cfe1a143369281101e200c269858718e204d2940c3c7054a4bbc3c285f70346066494052ef85720aec03943a3a422192497783b323964bcc51d85d923b21c6433883a2947748fc978921b0f5617f451d52f5941615344f643a3910a0e8a979c8110e1623da977c3c703124b6c94592ef22be1c642698c4715514bbe97886490cd24bba978d207142a1e3451952ef957238fc3d592ed942a4bae5138c6914654ba697185e125cf003455452e380ee05b42f08586a5b70f141d981890f0a4a2c15c82bb16ea220471f88e311b6234488b8fa0a4830f8c2cc84fd00f201d413e83b50bc2161c09a880318e219b4334881ca43728545198cd914593a8693792409553161c301c14702da04d21f1c38b07c6486c75086030c1648bc21084fd24a62aa497192cb00e6236c46687cb25a619cc330872525b61aa2554c4fd25c6200455486a8a5c713f455f835716e54b6e1aa8b72a3d30c1c5b04603a5b6494c750860323d24b2c27e83e30716118420c92e311c623343ce88db16731f2c59c52e3a5963a7296dd2531d42180c8f492cb24360f8c20a83bd100216d42dc903714ba11340358c77128621f42ed86491bda1e3496d88d10cfe4ba296dc8e30f4a192494a51e98c06494c27e8ea124360f8c03c83bf07724b8c230844d221e147c8728ae90b913c9e8f48a308c07494c750921b07c633cc557914500e221f40398035007208bc2308ded0a8e238c30188cd0f3a3c9c35485ed1286100400c867f25b62bfa793c8cd00e201cc6f6838b0dc64b9a301c3e324363a845578cf300e201cc9298abf069a37b401c8461228a08bc01b84fd0afe10543248c771286176c975869f10061e343248f270c061afc0d3914900314bae679807124a601cc01b803918ee250c2ed878d082a1aa437f92e9a0f20062973d2e51c122bfa972c67f0cda1c92971c27d14ba01c2750c4271d414b4e0068aff05d64b4a970c50325354b762858e1f00194a260b6806f0a161602750cea124a613f496c92dd001a4a247e152dd9d420f8c92992dd09fa118420c929b1d014b76750921b24a613f453d92dd1bd94b7e72587aaa5bb0f8c90d92531d4213f453d8011001a21f4035803918ee250c7c68afd22f21e8486792d90ffe118496d88d10d0a1f0c43d82f91c5e175a96dc011001a19247258d42a5b313f494485809d430f8c90d925309fa105403c827d245e4b5c52e85d9090e01c4230844d0a3e488c04d8abf15d23a842e452b9942a28d4924ca332492287a8fbc9a7061a2562750c4fd221e09bc13a864907860ed495c81a7037e1a1492a8e3f1d4247da96bc27d1dba433296ac42500b94b4e59c88cca5a31e8c54452cf8fea2332966caaf255e15fa965c00d09a232262858c88a437109c90d5191938a289c8c88a32a5934b0451a92a70f594b1e9379230a58b28a44d88a211e4625fa961cf3f23f541764df905d12d54b06175924d146933a64e28a3519d225f27cecf9d133546465169191132d4afe4e38a37146625fc1758ce8a57b281c5018a05134a2a244b952bb938a265c1558344a57302e41c0825b00b94ade4cc8f8512c54ad617587ac87b70f6c51752b394561ad451844a185561282958cd4524614a2e08982e302354a0e51b879b1441498e03c83c6a4370f8c1c584fd24a64a0c3cc813306ae4abc2bf921b07520e9c1d6928b24c63a02945d2050b3a16cc8c390370f3e1fd290dc4fd25060f8c3cc8133255e15fc1ab9253082a192490d928b079e01c42048cb8a51719241df927300224a2a94ace4b2411486e1dc83bd09fa486c3c284091d02155c74e521ba40a16741c58415243616741c585b315fe0bac94a52af8bc2101403952ad80ca4a7e88b929ea0af415c4c252479a8a491a5fcc9c1137a27145fc89c2a557495403250afa15e2642954c9b1133227b462d8962a54f26cc180899aa54b3edc4f652a38d6e022a950c3151c5d4a7e50b879113312cb61758b2ca53b204c57a529b8b6600440068e9ca533113420c8ae901be01c294bc9c30116265294ad20724814a4e05080e4a52327140458996a51f25ac6578984a51b28a43788a20a51737b4464887d0d6e1e347435289a4464862943c9c71bff285c4ed8dff13314a164de89c514a2270a941c79902da488c27e92188ea7)) (q (ReplayFast.packedGroup 6 0x9f476e857119b9471e9789205247e47ec8e387e3150d3e8693792f10b3213f41dd83b9253606249458e3f1f421eac924d24914293e8671f8a3513ba27bc7d08964a48f48149234029884e3fc41b792c3074e4b041f190ff07560ea40148589082a1a1c99392fb1c1e386c982532798822bcc992c5b31f194b0e21392c2a5c705d497153238f0a0afc15e8e9ca5870f8c1b78ff10b12118401492c309fa105434392fb0bda01441e78785057e0af403752fba40a4bea961c4fd056e4b0c990c60b0f094b0e15b83b9082a19242268687263649943c285d90bda28ea014c427005147e660791ea80530f8c7f890ff06de0e2c324866900520ea41d583a706fa0a6c8fc4d4390fa350c46851f9a3f208bc70d927ea3f349bc97892c280530f8c334845d08ca11347f890ff0a32166427e846106de192440b919d263600a41e78171026205d497191ff0f0a47e498fc2bd037d47fe3c085f525cd47e611787850d521d041a4402987160eec15b818925160cfc71f91f9045e386c01482f31f1a363424686aaa3f347fc8fc531ba5360f3c0b881750a8d4a6e1dd92110b66003c94d4ff1884e3fc298cca27145a2f5c51953158b6a4c4440f8802a5af192479f4ff187c60dbc1d68599078206241de83bf21fe146427e84610b121054324844d25e2119422e931125ae4c5498c8671036a084498d811b263a38fc813800d22f2175c81b82ff1fe14c6698c893f037d4b5e1de931123964bc41e083ad077e192496b9315263219c498d8e1b263a00347c68113247a234298ec5b90e2a382a98cc7810bb2472c3248687154628ea98ad2f10c9219a43418c6d0672046c7348e3f262a08bc70d86ff0d56123400689431bb24c5e5b088d0a5af4bc41e083ad077a0efc3249317263219c498d822f1c361aa438a800d22f224bc2718f8d11a2153408992d6a637472c8ec8a3aa6330eb41df82a506921e1298bc6490cd21a0c6368339023638fc98a822f0dfe1aa298ad1cb2412289c4ec9313932e1f3464f53118b6a4842987d22f045e1aa4356848d0e494c3690a8a32a6170d642c35309a4de289c4be8a1f145a2a244d7530793561ad44d65215944e25f450f8a2d242a2762980c6e5186d0d261aa834904b54bfe2b886a709b21c9297ccc61136d4bce4e28bdb132d4b6e1608d13163a003296bcfa1204d2aa62848aa8a4a30c2c5b04aa9802a123c554436f884e0dba920cbdb20df41bc4ca4ec197ae27025fcc9b7018a253a5d7c27d100522060d2807087a3276c5108a2f074743f44cc436f87c60e8c1b781750ae24b5c1e88a5d09b200421e8c3a307c60dbc2b892d702ea43fc70d85130a3216642b9856f17f2162420a864908ca11744408baf0b920f447408e0f09b24bbc6a286ab01562d6c12382e305da084c5f04baf82ea20042dc8cc9001a37b42ec92f910f922060ba8e1b0c9219fc334868325e22ae444085c907a23a0497780ab00ca03444de9241138922060ba87ff100216e447b8881078d0dbe5fc83a307c6113420a846108ca117427e85990a3243fc20c836f25e62ebc6c78ec10d0a19b45f050df80ca48944e34ec19b1e19249788ec102e2059c0898e3f24a219c486f5251a5e2363c3d59235942a287c2ed921a9d830e2c32483d1245e17642f6921b1b1e3b048f8ca17141627b42a68d429d83363c73e8ec124620d1a5d7d2db175e1a143368d4523e209f497283cd1c36123497783270052161c7f782f2a3e3382c78491f1244a37b28f8d22f25ae01c49289300975f4bc493288150c922ebc13e83cd1c3647c40068e0f091a1a1c2c3829706463fbc08b85e31c7e0ff412586ad0bb21eac90d51f1a4ca234443e92ff11b5386e116800f0bea386a5d7d26507161924705930700d60ebc5d78189251638fc91a91f0a5e743fc27e86490cfe1a0c97892f324ca48da86fc065137a26dc86f89c4a5e74bc4932930b0e061c0497983b126114bce97992db9e2a4b6a985ce0b1e124b6c97983af2613019486752db82e205b4037925f857602aa1b7c3e30746106487f851908ba11942308bf9089a1054324836f24be0edc1d983b5261219b496d8715001e4a02984d1cb260e1c540079304a60f382c78493059bda0034468930390fa4bfe00c8e4b1861497e87f859909fa497c97f86850cda162497b8c5917b64162980c7810aee02aa97fc58925e22074401827d078e41140b381131c7e4bfc4f689db14663e844b152ff9c7e4bfc4db89b5129e3e844e252ff8fa21f9c97ec37106d6261a973c0ab00dd497e32483c50786497c33692db0e2a48a494052db9c163c24940cded001a250c00c887d0bb6336292fc3c3078a457c96d87150d3e4b9a1b7c3e307461174232846117f211342c486ff14ba166428c90ff1c160dbc907c81111ed0dbe37f8acb25e219a4341838b0c92220490783c7208a059c089836f1cd33b9c73489d886df2ae41b7520f8dfe09d4137922f0eb617d43a94ea196c225aa697ca2114662d844bf4c45937a2c844e8436f8f5a27144be8a1f06de26ba440c38b078a0f0c91481891bda003486784e315fe3764497928b0fa222041b5831d205e31125fcc3a307c6113490781750ae216cc96b8f8d15d10e8e1f1858907463a849408ea117f205d41f183a30a2613f422685890b6615147c692fd24be1a14336925b1a5d4bf633f8ea187c6) (ReplayFast.packedGroup 6 0x483c94a507b801e41ea94ac07125f609c41fc923ca46b328c30086710ea6113483585bb08ba4c7497884150c9248d49a28781252a43fc99b906ca52b192420a875319461804338846120d6113422e931d262248d49a2878108462ae42dd851f265e027c02e9337001e4a5283cc5db20f14d1665186010ce21924230906b089a117498e9311157216ec9a290ff197215c42fa9347001a4a529a3c7171db94d163248ca30c0219c4230844d08ba4c74988906b0b76108c55c92f10a3e4cbc02e87ab1c7e443c72585f5223e06d4007934383a20692836c00d20d94cbe55c923181764922836cded1286003c43e80190d7e440a835c75319461804338906d0846113423284610052192483585990a3243fc66e926f2572431c73e881525e248241a38e3f1c7a1eb491882f906020c4c08b8e03265e3fbc0b282970b0e0fd424682551f1a084c0eb9341934a15344d050c7938e28bc4f68a21141628dc3eb90c6a67f06d40d2533da01e045c1978188a0d715fc246851f25b241ac95fc0750e4941b63a98ca30c0219c422e844d08ca118401484150c924c448368599257e43fa99dc7ed0fce1f447fc533993862f6c4ca53378e2e08a435452bfa63a202c38b92bf0bea1a7c2c391fb025e01ba95fc807103a202c38b923515724c743c29335257e01bc05180a702ee060c9245335852e06840da819d04b60fb4109516f857645ba95fcf8d1abe003c44992daa30b1afc045506d8b0218043a9846108ca00a428f92d902d6058c4038adb20da2072300cca30ea600a420a868708c211348c2860125274a4c3ca46018c9249949788601257d4a4e2f68e0f004616ec3fd8c770d5209cc173460180ca26f482b8ff90c0146162f68e0f0a822bcc2db8f8d230a1aa432382291719328e27e8ca2800f001c0eb82ef05ee0ca49494e1b90164c942bf4ca38ea61f6c97884150c92328c70d84611d1a3fc422682eb0ce247641a48a3b0fe2167490853338c924822998c9a7080226b2997c9d32536276c996c40113ad4cae14883f4a6530be475b912f05220fea993c08b131944661a487f09c371054324844d08c219c498891d9157228ea651d2f10ea610543248e1b1fe20bac03292bf137a270465189c2a0df41bc3cc91190a3d4c9626985e09c371d4c2268461082a19249888ff105d628ec2ec87851c364bc479f531b936a0e544ce475389fa19a434187530c9249bc9788065138a25ac4e3898513924c5e18b88e6a60b151404d8e9ca5f717d488f86a8a5cf17d411686ac9cd302cc243807525022afc0b980ab1cd22cba940c125025e39a402e4c1393ba272c4e79233182548de9408deca41f15143c280df0bea00d2665c57f223216123a9cccb0dfe1d4c87f845d241e332c3a9844d08ba4c7401486690dfe43fc784868325e248dc69792e70b7615c476e9280a5cf00a427a5281801a37648678aff0bae21f497e8c1ea46f1bfc91b84f50b7615c476e80068ea7332c37f80290ea647a64088804a0d7160496c871f013a39a6784806e8ea711848358683199619a437f92f10ea61e0435481a10a3e027c43f88df10f623448f488d88ea700a466584f50b761bfc40286830cd24bc483584610f0a17d43a9851f017602e4734887f262e21ea835cccb0d061bfc451906b246f0ae415d8b75114e236c43d887d10ce0dac60f88d0a0d700a466584f50b761bfc40288a308c21a0c53d87850bea41ac3a9c4230a3e017491185850d4a1d4a835c51f017602e419f92369abb35748354ccb89fa332a91bc2f105de00d40ee8f8ca23305bc9114d7583c60bda003c00d000e01a417b4ccba5024bc46ba80290c92118422686690d0649bc91b8ccb24de4bc488c8ce89997332c961c5b30b6e15146858f8d107a3a7288cd26f25e24462951ca3f1496260a94dc9bd071e2742940c683089a11846ba86492422332a93bc9c7071e276a924ce3f2411491e4e0838f13a9486e0d78998a4030a543ad51fd8b7216ec97892e8a3f7003409a4d2f946625fc4d8830b1a5d41be2bf92d900ee17826bac66908c211349888ab90c9235d433486490d0611842269311082a2ae4837920123a941be90092091429386e97892ef05720aec038806f24ed35d68f88a3296cf4a8c4cb43e3988a1f9c60b8d7486df1fcc1a4c3490dd21b9c50d4349943a1bc45124029883200a207ad31f069100a601480f520de0f8c014867f06de0e2c20a8649089a13f487f845d0d0a19b41178e1b261e17d45b38571226e35146368f270f9648c25b3c6ab04fa4b9426c8b6700e5386e1df83c1263a386c940506f805241bc07ac60b0c2603d28e3c4fd226e4c942a2506f87c600a433f836f0b121054342866d247e4a7c8e383ad18da1f8c83787cd198227528e3d23f253e48143f18c6c805310640144ff1942a289c2ee921a9f43269c180898e9b5f08bc3564029884e0f8c7f880290d06205487f851908c20dbc1c58649089a11943388fa107560e9c1be82971b5e491c117930f04b61e04108836307fa46e408b8e269b5f43fc1be83a709fa16241c58daf045e4c3c2fa87810c6e3a726d7d2f1240a48fc6d787e323f93e8687f859909fa16241c58fa1238e4c3c2fa878123f649241e7817102624b9a924c38b0b12471c93792f100ea09f476e8071031215dc05580e91c060be496487ad249147ee87f84fd2636))) (q (q (ReplayFast.packedGroup 6 0x4d2c937929f082a4f2c5d593c925d54f2e7a9858502560df49e553cda296383c8e8926f0c022e5415e93c509fa00a432493c30d0608ac1ae837d253e0b6c92553c9a53e0b6a925c997144e28cc4ec81b31429452e30084fd0052383c9e28b9523a2492c7a9858502560af420a929f240a452c930836726970d7411593caa4970af49e1822b06ba094495c8687036a11949378649253e1e140cf924aa3a34f2430084fd172a4f14014864908ba4f349a5812b057a10548fe870d04620d749008389051e474413f52018e1a204490053cd89fa00a470d53c98c0213f45ca93c51c1e00a4324868708c21194226931127914f2e211805ca7934d2c0988ab91c3616e400781d10256105494f842300ba06d4145821305f21eb497653c7a4f21eb29e2c4fd0c02182c49f8b94a78715fc2c084a5025601729dfc9ab072a2752986c2db26192e5630084fd259a3d4c64488d105d600a445392790f162e5293cc035006e0be418082f511b1383e300802924f2383c02893bf057a08dc00793c182620d929dfd279252617b427e86010c9219c49de88d1114e233443d878b062e361a9dec2bf0f094eee1758f2ea52700a42269292a4f319a433184fd0c021e6409991cf24f14ee626a84d90c8d49e620a9278a76f0af49dac5f1248a077c00753b3845606929d8cf3f11a14ebe1548d78a38323444538037006a01c443e807300de00648e08a50a437486c4bf53ad995e2662878d0f113594eae4e9839513514ea63e689d3224228729d3c23706c948ee4d389d1072a48ea9d2c9d10d6e27525d5ca1512ea2eac4e853a391a201c4039806f20d94916922800ea7432f44039937d8d4e328c39251e791a221ec43f80191cca23627a6cf4d13751806300866d0c0219fc8f345c580f21712961c4fd1996147a8f3c4fd26fa41bc300802908c2113434291e7253e437c6a2925b241a0c9c961539580e201cc037888ea3cf1804342846120de4df440c929f21be479c941879b0f8626fc5078977272a26425c2ca21142e28bc4bf89b10dd22e129cfc40113794e760f182eea7373a0c82d51e7943228dc5118a3123ce26029ccc6e90c554e4e9c98a369587259c5618982a72727248d7899aa58b4b1451b538789fa332c3cc85e100ee488a943c59d1d2541be300866d005218049be867f08c211343429287262232cc407808d05f20c9c94f906f0b124e1c510897f13da26644d88fed12c54e1e9cb8e45142625ec7178994a0df201c2dc85bb100a13f4837851f270e332c9c0c69f0f094a1e9be86010d0a4a1c300868500524df433f93930b124e5c94f9380a7271a14230867f09fa1054837851f19964e4c9cbc9bd20ae26fc62989c2a7274e4c507897713a624ec4c85393a726284c4bd89d7113e26529c9d29f0c924e4c83c938aa7274e4c04f82b910fa38ec43d88a7272b0be471753938f0a1a7c2fa88051d061ee482d53918d7e4e3e3c68d0ca71b25ec4eb88fb13594e2e4ba89d1120e269a9c4c907206d4e1e27e851f1996027c86382c10e2e003a9c2c2a504b54e0e4e9838d13514e063e89378a6ff227c4cc537d8cf218027a6cf4d12e5344e3c185850166344a9bdce7d0fce4bf44e489851a3e26d29bcc7e725fa261464f89b4a6ef4bf497f8984a6eb03547c6537385f2046290fc9c9243e266a7b7c7d71f323dbc3f8537192d63cbc4c2536f85de03ec17b536b946a26044cd8317172d491e3fa936b248d4db60348f8d05e94dae3789362a6d328c451a8a23130239944d953679386000c4ca5365814200d27c1cf8313912c2e2818b0aa6c726fc1c789d2a6c30e544da535fa3b628d29aed16f0f094be651a8787146d304e6098cdb138e4be44dd535b872a40ba5f5c48d17d54d66146825aa6af21fc468887b24a223629aad11f11014d4e01a803711252ef62468bbca6a3266c18989dc9edf3dbc4eb534f84a20e1a440c6a91abe2204392534d9abe0bd29a5c5810b0a16e42f052498f060bdc0349249006d33e64e98cf912ed4d26092805ca68700340949329a66e017297fc37713694a6637f88088c03109c300529586262cce1758b32a4931e0c0ee82f69e67053c7995235830a044a918c3f507f20cbc2f150c78bc24c942dc8808a0f7344c3c2506b938a25f450f89d9120e26ba5fac2e717ea38da741c09b0069180627e860099471a9c13b86ac8ea70c0418c894c8c03328c3a986490c0219c4230906b246a49bc95c8e8300ee01d42db817302de1c9483d8e81218e1e040369248a18f49bc95c92ff0a3e02dc924507b884617d478492ff00ba49bc95c92310a3d3a0e3a98ca30c0219c4230906b246a1054324907b1d06172424686a70bb21e042fa8e81218e146466550c7a4de4ae4863859d0a3e15cc90480ab068e38fc8ea80d119b24a5283dc75319461804338906b246a4ae4937881525e241ea94ac9ad17c6270a83dc6710b66223c230844d08461194014864920f6147c2cc90ff0ae215cc11492e70d5a01c494c87810156034c994507b8b66223c94a907b00ae0a2c11486a904f64d0c04f8545260a02f407d9345836a084a9a1d295241e4d0a447c00d111d4d0e02b82290d5209ec99f8071016e4ca699487ac911f37b44a1800f111e461a997c229268601c283dd29500ba02ec0a780b9029241ea94ac5f5260941ee83d8071252a0ae48728544a52b) (ReplayFast.packedGroup 6 0x182c2b9856f0052144c87f84190c023d2c9e282bf24f94f26517878d14254a864bd8a2f1426270c4ca92a112bd4f1e6bd8360a3fb47f433693c727924f2c30590ff23fa00a42b993cf20df106483753cf9e964f1415f84190d0a42ec43d801911b621f4688887ea79b0fe43dc83f2a793182c87f84190c1615cc01493c8a79719e48fe53c98c024f147a582bf1d014f1e33f91fca76328cc5138c17142947f620c860b005218049d892550ae611842b790ff278a3d2c15f84150c924b7c8fe53c5857a08ac1b251fd80e247f493e52df8c924c8415e82b711a23a748e592dea763182c01486010ae24ec43c093b5a74e1ab29d8c57306ca4e9e11790fea6b3271c51b89ed0f3a01928e3c557238d4d5626c8722a4d349a450b534b9a8a446283ccd7b20f20172972c9c725060192627cf33189d4b2e4e28a33144e28544ec86b71a194a4e14e832307e5491e7578a3296cf27145198a2716ce2852905c33f05e1479e14883f3041209fa8f1d2470fe1446e1be9078a2271fd45608c2b21e141e61139358a00326bc1ca89d89fa3274441f89a69f8b06bc6194e8983ae09fa707c1e52771182e20c860a986f132c26c875a972b4f249764ac193aa20fc4d547b78a1202cc5f58ca30021184e148914a8c17184c27e8601005210543db8e8906ce2e542bf8581259a4f0c56085e106a62aec12a867f00f2182c94f868518da386c90292608c17182c33d8e0e972b180474484fd0f6e3d4c2c2835101660d9c3098029186e2aec5ca85b9001e3d049908fc5082a1a1463687cd1326286c50889791a2228927e2cf41253e0d9c20a868524c231b27a0c80d1acd2e5630084fd0c263a243db8f530b0a0d440148367186e2aec2ce84150c922e54990920524160d243f892830f36286c6348a0e9c1f34cc8f14c379ea6322446488a700e6236c3e6878f1c1e19fc61b92609c1f3d4c7e28e0e9d131edc30984fd0c0200a474492cd27860af488d4e89882a3d4c64480b3200216e474482bd1e82003a744c6491192229c46d878f0cfe006435a8e89186f232400c86b500e21924330867b10fe1c8443d86e5100a30dc7e850019ea61614095867f1c1e0af49a54e0f9ea6322420a86491192229c46d80190f1e1ad47448c89119a192430586610cf6383a7e2c6670d0219cc64486490bee23244668e0f90fe21ec6998f2311b11ede30984fd0c0200a43db8e0f155e15fc2c09143158204c41a982551f8a4e044054fc58cfe12343008fc50bea4ed49aa4fc58cfe123403892e50d52182c8004e0f805218048898b950f6e184c20a86491c1e4a4c440887f0032229c46d86790f1e41e443e4e0f8052180488984fd1c1e3f1464491e7200317b49ca4fc580521804889861309fa134468b866d069e1e12707c0290c02444c30984fd0c1619845f5834f16e51ede30984fd0c0200a46dc8e0f155e16048a1803500e201bc0198073007204ac117835d16d60adc2a492e51f9e201c7e287b70f7230ec05e851e9c1f2e5401486011b72184c7079293110221fc00c88a711b619e480051e986b61ab2800c87d0d0a39a6688887a9c1f2e5401486011b72184c27e8e0f1cd232242c293950bda348669086ac9cd315ec1af866d057e4e52707c6790c252e5633f8613972a383c27e8601005219243098427222639a480091e91a2e322446888a710fe006493c8e10a3d310548f384a5222649547d888812745400670784271cd200a43008b950c26444c20a900119122344453878b274540065ca8e0f084e39a401486010c26444c20a857b06be495415f93a29cd31a0c80080290c022e5430991131c1e13f4324845d1cd1444e5e8857b20d939a673487811a2e322446888a7006e00d417b8c6311b1345e3c0857b1a2d39a68f384a524aa39a437f85b511021aa455c92eb045e0dfc02e4e69a4aa479c2bd926f25460d9411782350d4601741bf814f25d639a49655001972a18040148db90d0640026dcc2bd1b714006707844d08c2184c5ca84fd0c0200a4324925520021bfc2da8881157247a49755001a4de444c2bd835f0a3e0afc9828e809f63479c2bd906d17d60d3c1b2822f046a01740a78fb120024b2a7d8d26f24aa23449e388a6869f0afc1a780711f614cbe92a926f26fa15ec1af82bf21764f1c4685113a4aa3224059911311a23cbc45352a3a4aa0afc15b93b0a3cf16141a986aca0db0af49d3500182e602aa440c5bb057e04cc80492ca8c272e5470784fd0c0200a420a8aaf0afe16048a1848d026208bc92a861320021a0c440835d057a2344038906c910308bc0988aaf158209548f388810bea4e528f3d255026241448368afea003184c5ca92550c0213f48a1822f0b0204c42bf848d1c1e00a4324868718f249bc800835d16d64c7c3a0825aa0032abc560837d04aa4bac2fa8ed11d66003a309cb9524aa180427e9143045e2abc70780290c16184c8f3867720020d7412d82bd056e0a5c468887f00324a8c52a50018afe12342c08131228608bc3548d5f155e2b041be932f267e237c57f89432002175a8f3c601172a13f48a1822f0c161aa43099255155e383c01493c506ba096c15e82b70e82479a9e2cb950c0213f45608b72a5d70b6c46851d1a6a21eb28a5c1d104fd2eae4bb86f112f12e568a5868323a24f1430084fd279a3d4c2c2812b1c1e2e5415e80290c92)) (q (ReplayFast.packedGroup 6 0x27148778996a58f034401a525192f6494450e51d187a249bc92a867d00ca192433e9370a2e7152422a8542a11f263418089a48e3b0c2416b4609862e0c844a545798c220d3a1e8c6490af2182433a871d0da23ebc8b9812b21b6423c15b86b10b320f4451a8a33259e265a1e8d26f24aa0f448e850db9af646921e8d25507a204ac358926f0f964b1c2ce8dc706c61a7486d52c78256160c34a869d16c60e2c96351738af21c747d7812b0da61b4435892550cfa45cc51a8a33132e4b7c84e9142a2e749548b95143a4aa49bc6bd91430b3a436c34e848f06c618dc15e9356a5bf28d4967cc9913b1436e64485850f0614241b1835f046e0e2c86d92cea287450c2c187830d3a0d8a969c999060226c238ec5790c224b4c32486090cea19f438e82b7074e43dc36e8059096a12a46449014a1ef0df4126835c8e3b495438e920524de4da496f834925d21b7425484b5261e43dc2bf530fa4aa13bc79f8a1f144e265c9d789aea5d3495402d837d04a6093431b835d278e1e0c15e813114d207a4974827f25454c362c48bd6a5a719d433e925524de192498651a5856e4692800d001146949ce87f8abe95ff0f041de83bf001a2bfa8f6c12b07112bfe1df83c115fd42ee85d927295ff495481b894315fe49446ec50358b7242927d8c3bb0772003a6bfc2bd06ca09fc5dec131001d18de15f86368af300a43248675206a179c9698fb11afe4c3c466850b23da2ef42bc922f02ea461a987c50927293ec67d88bbd0af248bc0ba92a2a5a7179c15e8bd1046e4e14243848d0d5206e402e8725025648bc8364fb19f62142428588d09f634e548f688d09aff40d42f386750c9235fc5de937d091e15e41c5922f02ea003c6f687cb25a515e65de937d091e15ec2bc8571090e41b47d8932e9aff495481a85e70cea49bc32487ad1afe142428593a1091a15f498793a29aff495433a926f0c921eb481a85e700524e548f68d7f274606e487f9142a747229c18b867d10f54c3e11b906d0d5248bc39251ed857e04cc9758aaf0b0e4c3c9178487091a01748f6800ca72b123c20986a709ae4df29c2cbd1046e069424686a904f61c9281ad26f206a28d497c899b0c921eb418b867d13014c862c487e2a63f10d420950358cfa40d2984ce830a41485628485810afe04ac241805ca06b495433a920524de4b7c90a8781206a4bac87bc59d223140d681a90f6a5d704cc42e8aaea06b17ac2f487810ade006443f803710f60bdc7329034a42b19d496f8029242a04c430e88ff0c020af41b252df869248149378e18a42b4b7c32480290cea48540de82bd002623fc1ae8365028a405627e90ff20294b5e4bf8f2f1331485647f92550692481438e926f00b6093c12a81b925d228cc90a92d7278e0d740998783056e234453481e904fe0042974ce1906ba0adc79f4a6994d201ca96fc0290c394b5e1d393088c0323fc30081bca3db05c48f652a3801a2bfa8f6c1510155414e15b90529a531c0c6944ddba45e376a83bd0770379470624687010d4d1ece3d587b30f0e25fc1908962a2e749bc96b485d9e9643fa144c83910ba0a2285dc48900e541be2448010a0a328cc7f8c9d9193e265a748ca2112fe28cc4ed8e69863a2d82305c2550711180612a83608adf17a42f5803480530d3c3368029069e15bc305879510164c9438c90b71cd2180497884150c9213f42c3813125d13a3628480110262161a305c6010c1611341a7856f0052192427e851321fe15049328e91080a15dc7a592eb0ce21e047464e9189fa0d3c2b7860b1cd21134289854124ca43fc20a858702663a447f88781081217c48e04ff1a4ca4bc43248d331b5e3fc43388f3e9d2319a41a74e8d845e4a8a734c663069d34864ec8377132d30be7488f82947725bc4f289e7134207246b8445d85d6287c3d189ae869f0d3c8378a3b0ade182c8b9844d069e00a4403880f09ea43fc27e8589082a117420c8685185e04cc2bb8d21247e39a43c285f704560d741b3929f0fda31b2734d31f057a0d441ad807127093486098813320a24c7469092e71bb237b44a185d71ca6344443e4c2fa78a3d2c85d82bf18da21f400c8e6910fd0d3e1a78601883218021a7ca3b0ade182c8b9844d226e30bc01484150c924a7c1a792051d1a1a148f6934a869f43fc1a7822f150945ce33c8a3a985f19fc51dc60b21fe13f42b784b10052105451d842725e230bc20c860125be4bac09993a3057a08ac1ae8d7b22e54b7e97890ff25be1e042fa8f4b02664e8a96fd0ff045e36bc2bb93c722e530be0148a3b0ade13d25cac5df0c5128ee305851309fa15bc01484150c9249bc5ca8427089a1064300834f23b2150451d434fa1fe0d3c3c085f51e9604cc9ca434f9b5e08bc2bb848d278a3d2c1a78360972b182c28984fd0ade30bc5ca51fd8d6e27426a1c039006a151a5cac4191a86182c8fe926f0052105432486010d064b7c5ca52eb8b0e4f147a582bf255d4b7e978926f21fe08bc95187810bea3d2c09992ea9a8710648fe926f0c1643fc2cc84b10052105432486010d0635ec93e92df06be0d74099822b1a86392c46852dfa5e24c7c15e82bf20f201cc636806f24e949f66bd822f1b7206fc93e51fd8c16144c27e84210c0249548fe52a3a1fe1ab42bb93c525463d2a93ec29b1af6096a8fed2df057e4c822b7d1fd0b6a) (ReplayFast.packedGroup 6 0x237c46d53eb8b6a200a9f4c3b70b7620225e1c5091785237e4338b2111bd4f9e0698034a22b1ffc88a8586a7cb02ec5cc53d1845e4f4454288cca7c7332c6b953e18a3e4f748ed53df95b6147a9eecadb0f314f6e4c6855312954f664c28319129d4f46117863698ff15fc23c8c7ea79f09cc0cd81eca5bf04cc0394bef89fa158c28d4b9989fa2e6245dc25504a2084a1e8c8bb13a50e8e276846e81eb0f4407a926f25720e8c506899b17de20c44b24bef8746192493783d125e203d495c868717de13f42b1920925920d1c79c80d90b6616dc5d8918699072a5c6574a4189fa04cc15f8a4097df0e8c07a8a3107a2288c95c92df13b90e8e07a83d125722fbc5098a0f142e1ba43e583a323a6320a1d1c3d117de0e8c07a92b925e21a1c93786490a0648243d6854b1cc23e8401f93ce97df03d41e892b924de19245f793d124124f5c20093ad0a9a282a9ebca030a9a27929e8ca0713d24f2e2a6920897df03d41d183d125724bc4343926f0c924f445f793caa7ab282c2a98962a7a7280c2a9895a97df49bc1e880f50d0e4bc495c83a327a219242ae8bef13321eb418089b1013203642d985b7176237b25f7c4011406264490487ad060226a45f780d90b6616dc5d88942a7a3281c4ca93d11062257a9e8c5030c92157401f87ad060226b49e7c09901b231440b485b30a8a2ec40068435001e00e29e5d3cb08024ef650193bd12b54f2e5058963277b154c90453b38802281a9d7c8830425069611b81a4874703d41e892b925e249bc1d18a13141e4ebc4e843a38c920e8c4e987ad11770c4c4c843a391760e8c51748bb8c92100445d89d687470e8c4ed53afa1fa263a45dc8bb13294eb64f4840113d9480e5e5898081eb03d41e8926f0d06480a9d1c31912c94e8615e93b2a72b37e47055385857a0d8a9becbcb143d4dc613a835ea6a72b6c6b944e38022138a76ecdf90e063b72997cc4727794c7e19188a11a164d4a985c9b7055626228cbc9bb05562632450c2b911413d9e76884fd232e23443678df9091e43fc7b345958b2a2612975c2b7074e0dd66bd936886e70dcc1ba40f58d0603d2967c08b13894a3e358808a948302dc520527f8b221b1c61a42658df2425413287f29d033a042c351db89fa146a1b9c6c906e6377a8e0c0730925450e28e90d18a964822705c5f52382382c0075097802e17cc8684e0b8e064bea6fdc1b5045a096a6c6c5f3091e2a5a597c48717a10d3e2f9848f238234a474640f5869e03d4358897d07a228545978a1e81eb0d3c9378a3301ea19246c68a27143e1f2c99791da9b1b287c51386f120e52cbe5e5899681eb0d3c1e892f124de33a4597926f07a20d3c978897d142a265c0d78e0b14661f2c01480f4965f0f441a792f112fa28544cb81af146600a44ec8d21113e450c4e282b71b1a425c2e28b2f0b9205d40988dfb1e9643fc9678388965f205c246870109d230dc3558247165d425e15b84fd212e45148cb87010e064a8c93ec13124233d2c93951979da223442f99196a12f0eec1dc92a3091a1c0498586aa9b1b13f42aa8d8d0b6e16cc9518703046a34a41dc8d170d55382e3a084fd146600a42ce806526be27142aa8e0b1b1a48446bd90971b7249f2908c9971a42450a6c6d17301c23634908527d8a0614a44688133057e4bac58f83650b6e08d40064ed18bea0af47685145857e4baa8a1c9d9159a26ba84bc3a907564a8a705c70109d210e47054f3b87760ee49514e8197a204cc468434f87a20d3c4ba926f0c924bc4797898e995f43fc8a245298be6123c98f434f8a521d041a786cf1bf21e24937806521fe192494782db02560dfc8d29142869f49bc1a787cb275a25fa1a7c64924de0f44294834f00523cec3c48caf00ca25ac07ac7f10fea1b8c1c580f4995f19249378f3b0f1201943d587ad1e7e0c5c3048e3d181301544c240f58e8235ec9b480f524fa36e43c082bf015e4514353848f1d0121c62a98908869f192493787890a521d041a78cae8e831b3424384eb0846165c25b434f8a5216743c487410d9e43fc939871f0bb60d3c6b9474187a214a42ce926f0e8248cc3e5897f19da276c43887010e0637b41d5813124fa49ca3a0c59d0f1249bc324874112e616944b78c0912923cf479f4f3b8f120b6a3a0c3d10a521e24937864919da1eb417c830b062e0c8479d90971af621c4371873f0e821fcc1c583f490e335ec2ce80f5228a0a6c1178f0924fd03d66bd90ff10e249f414d80f490e343fc11788710d554dae0068dd8897712ec31248718aee0d8a1bac3751e1d139643884e4a6d30d7c1ae812b262d32be65789769e7716744e7899f12a2169479d89ca978717cc5e152118a0648442a18439086a037c97d8d42838f071c37c9094a62f08bc02e4629806200bc31452d7890e12da1a7c649082a31941a74caf8b3a1eac3d6854b06160c844d4895b013247aa569c38b15a521a66b9856315b514a61e8926f0c924bc496b83d10c9214a49b5402190d20082294d26f26d2481493786f1262e4cbc42892090fe214a44b78caf13114cbe37888510fe210ac2ce932ea62f25d498b898ea6d725e498b8992a6d325dc4c88caf141d4cbe2aa9210a61f037c21a8038a5d3192416d52dfa1fa266a967c14f1ae50f4633e83d124de19249b551d18b0e051c7d743d18cfa474451983d124de)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c175800d1bb23cbc2eb515f89fa15548b9891f0a42395c7c680d7014602f28a7c48f19e6474484b50eb89fa43ac87f92731ae615fc243871ea1d706ec7af446784160bac04b80f50c9223dc87589b1145e28842338a290cfa2a244bf4467841615e42f38fcb08ce4fd28a1c67d041544c697d934300e143ae105878701ea025c47b907b8c9219f46164b578bbe2d5a79fc5891d8130b61758f3e88cf13f47e58a45157e119c22a8c2c9f97166487f8faf1ebe09243544c2d824a3ebc61692d725013b069208ec126713a9e2468a969d433a844df48f7a2be202a3d6c8f7100d082e753820b25e20bac07a86491f9641ec84589b10f5a43461808998a117201c13e9314a0f713f450582eb21624f2a7e5cea71416082c17580f50c924fac9e54ea781ea025c1058807100623dc13e92f10c923f2c84583c51d4d3f2e27e871509a61f6c91f93210afd23de13e850311ee45cc40f90eb1f190e164de836b13a1092e54f824b070931fe0b3817102312a9e006800f1f9621f2109c487154d082e04b820b0fb613f410980f520f628bc5108a1714521b9463f8a0b05d619249e58c1d8b2e166427e8555183941ee04b820b0db200a427e821325e20bac324907b0e4201d48688abf2446450a868d23f0fb64c8260ed17326223fbc21a8c1ca0f7025c40e80f520f60edc4054ea7a5e20bac9048ea70f5941ee04b820b247e4b643ed92f126413a9e71e852986024d02105c213012e1a1c17580f50c922074294820b23e111ae1da83b71bd9082e07a80970d0e084c40e864920f614a427e82eb0c92202c38b908b226233cc55f8ea7088e04bc0928f37090e1a54351806f00ba00a40da829704b60fb4235820b21a211ba235c8bb08d6146a898c80b0e2e422c87f8597052e13b4898854b1c9a0cbc01f818302360fcc28c8259049611bc5428446a2630bac999508b85d60044006800f260541ee40e83b5076e0fa41f28011001a250c034800f10fa00cc00c85db24ce44c2294c4fd0c9215548b9920d262214a4215845920f636b437187171f1a035c06e816b1a86161c939822d036a1a5414b825b07da22ec0e282eb0c564ef283dc3b511ee3e32109c09704261b6401480770d0e03d432484fd103a422c8a7880b09a615fc2c3859920f5453e03b881d09fa0bac3fe915f07ca0fac8589209215b152c8568e4ca11713f403c8077188e422c405914989a64082845cc4709fa0fa41f082db0c0643fc2c3906f0bee068c0cc825a8427025c24680f50e2a01e403b868709fa29ec2c3859921fe488c09a881d00260a5c405915f07ca07b48458257042611ac2328520a11713f401486ab0a42220c2358212812f19d404b4f67878245140374e818dae1b6c09592729a53058c0a091fa9a07129c2c3434f8bae0dc486742db957e35cc0b69222812f0b6c04b80f5069e355c68188111acd340e04b80f505b60d3c6ab924b1a061d1c6b34d03846a1c341df8d2927da1aaa440cd570e1a0efc7b3888119070afc42e434f81ea13d404b80f505b60efc1e092a3069e40d263cc7cd132e23ee690888688ff1234641434f81ea025c16d8a33142a287c1df83c125461d1c27e834f144e1adc8458aaf157e15fc85d812b069a0d6423f805d229206d44cb8bcb12f90d3e246834f1d010b6e04b80f505b6204447d84f51aae297e386880491f7025c16d80f5076e0ed4951881120691eae52f89ae8ea305b49fa42db812e03d416d845d157216d427a83c507864a8c28190b085b7025c4e28a3313b20dac50a8bff012e271407a8a270dfe0b6c9748805012e03d46ab89d9143e0f0c4d788fb0d0625f216dc0f5012e289c16d8d570d061d1c2dd8e0b00521bfc1c081bf246e1edc9f842db81ea025c5138c79012e2764513874701ea00a43a886ff138a287c16d90ff15523c24468868312fa4c7447d89af078a0f0c95142db8f6e4b5c55f9281244635ca04bc0f505b6204490c92f1012e0bac32491d50f551d2615b914e812f03d416d881125e20bac3248683012e1eb47728bb3056e40d42dd914e812f1a0c3a480f505b62044978921905d6192490487ad1c7a025c18b86b712fd025e40882eb1e7e2ecc45190350b761c3404b47498e9203d416d88112432279c97882eb0c92340c502514f877a453c87a5401801e004443e53ff85521e4a42ec57310b94fe68fd801118394fbe1e18804a7974f2c4f65315878a37b290cc4fd0b6a13d447b8555262923de2da817122e50b6e97882da8e9303d437f88f70e8e1d246fc93ef19ea03d49f486b127f216e42cc8097076a486204bc0971bd9486627e8f33243235ca9fec32f07f5025e04b90cea7f316649fc53fb877e3b4403842db85d6192416d413ba5fa04ea9fcc4fd0b02049496cd2d927e94fde00690cf0bae376443e8371183d4fd627e85812446148a9f9d0cf1bda2f6c2eb48df801a004446f53f18e8213f403893f100ba04a405c851d02aa158c0c553f18452452291bc5bb0b7243fc2b88cc9268e17cc91b53ef8c920bac90382db8d060b6a98ec4fd00524c7424684550b0e027429052e98dfe200a3dbc5f3091e1eda47bc683240e03d497493f10dfe20449f48e0b11ee425c4519035100a0ed49f748f78dfe20449f48e0b11ee13a44518805076a00449f753f199ea03d2974d20705d64ba29f7c00d26ad4fb668b84f491bf) (ReplayFast.packedGroup 6 0x1e6c1cb4aa780222a9a7e5c5e71f9529a69388a68838f193c0e353878a324e1a944c175251147fe3bf91fea8470bac9045245857a4912895c4fb22552a562a78a9498630bac6184b8185d62e025eec2eb17b950862cc93e49dbb015c76e53fb8e2e4fea9a0c62126812aa65548cf299cb0bac672514784b2451a887c501221d30962f88c24a83f13ec85850b38bca42caa0ec4b50db942f62f590bc80db140403650dd89fa4372881c789220544063cf910095031e7c5404a7d85d629f2676c2eb19d920c61758830922f0bac48b4ead8bea3ab25b8c2eb16e11ec617587b08f5f0bac3d74a5185d62942617c341185d4cee1e9933aa18701e48614b358bca2cd2919c7ef246547863f791e0a05314f48144feb880a3faa025c2590095375e1978dd6a837020404183dc854722840e983c30545506653b89d6a82f29dc4ca4397872e1be43fb541590160bc4386870b26e9504e2678474a61f156c2a1930f0a8150461968dc4a81f496c0324d8b9b162622a06c6530c55500609d89b5133a25ac3d189469b7f185c6df8412a7e30e54607471d83921c729f6c1c918954ece2d28cbea67748dc182894aa623069c56652db99464b665ad86aca54b47c4405526392ae3efe1c68fbea46f0bec17f89509f7f0ac47df520d860a0e3415892a4a3170c44164517386ee4cea8afc9cf14e226328a7ccc1130930064da89d113aa4bf460050df9416280450193b3141942066228a169fa72e244e54de784be26d23afc4b5095a1d7a6c5c9b713c2272c7c289529a4b48dc4e14c7198e211aa5bacf85204d11ae00a850b2482161a16dc065137d082e105926308d626fc50e8a210fa2362c7e985790cf626443c783711bce25dc4c889bf06e213f42f3878516ea26a416d8d2513a52dd69748b749b17082c27e846b144226fc5118fd30af219ec4c8878f0006362c92d8fa50aae2b7c06f91b49fa7498c2358a21137e283c4c89185143911ae105867908d50b6e27e880f100e200c16d83b5076e1c542cc800f25b52dd627e85e7229e1e1415c82bb22de2dd443d8867114e4fd418790ff15ca069c7af4a3ba39a28ea60ec2fd062a2532567c98512ce260c8518907130d2b0e84089e695132614029899a88d7498c10584fd08d6155c56f9137151245cc7e98685241a42c421a880f0a36148460e8e8318b243fc2fa92f722be4e5c94793369513082c2358adf0aae13f494f92630d0a483429090df0136496c7d291b488d7082c93186490d0a503c56189c7145e25fc4f689990f422b3c4d892f708d62a245144acf942e4ba4a004ac3a4c6082c342940f0ac24a7c561898f25b24d0c4079311159e023440388030db23874020802923154b662b092e928192b0e931820b0d0a503c2b0929f27da1afc9f8939702761f442ed820b0c92203c403880325b21b8c2c48cbb239a2b0a9f8c20b24c61584342940f27da1afc94f864925d24fc410592e927954fb64e189e912f6265415593ed101e4ba40468cb3100e26b44af82f907163edaa07d29f1a8a437aa06c9bd09fa311404585890d62502e014851aa5b3494c96c540998b6255aa03c51b0b124de2a02c08b1335500e006887ca2e7082c28191730ab6037c0708541087210d47e98f8d1a861ee41e1883ca803227c4ed53f192d626d47a38984a7db24ec4eb53cb8d7e04ea901ca190d7e480a9dec2fd1c5d4e7e877898ea71b09e40f6538b945e1ba451b52bf80ee4afa93bc9c7146e282c4b189db133249dc7c2535d80de01cc03893f8a6874e2c4de43a3807201cc1d1534186921b94515533387e6206293dc00f24f54c7607480aaa59f4b3c4e453159a1a2772235c80f100e200c38a846aa623203c4038803076a0edc38a9303801a5002974c80f17654b3e9cf89c2a4c719fc105439d873a254a8fac193006d44c6857899aa1d747d450c4e3585fa265a105c097041638d48c850e98afe43a42c34e3589fa082c931857901ea4b3c6798a7b0b0215fc2438e350e2e4a8c0978125226138d607a92cf0afe121c2c08a7b19e643ac10592630bce38d47d7812525d24a8a967d0eb0416498c2bc80f526064b3c4e28a330e2a1c5c95183b712fa43fc7af81a704aa093c4cb8ae505f20c541f9818312c14c0e93185e70af23f2a974c3b510154b5e9798a32a59f19f4931513191a201740dc8f5ea1d703d410592630af244c438a87172546179c875914f26ba41aa898d2630af243ac105809701ea23dc835486990d21602568c58915a215fa71ad28122624a8a109c2131c69499e1da83b72545498e10589970416285404b8a2d14661afc967524189a6124a91bd38d1439486602c8492a3e301dc93151db8786202a8e8c077002a122409a8586a2cf192495a486990d2476a8a1c0dd1f193cfe4c785db1321385626b84d3082601ca6ecc07700ea1c82682c7151c2930e6324921c88cf028461c8587094e1602105c467012e37648a1872100ea082c2bc80f50c924fd460e8f3f141627b492a8d049e7f1e1c79f5143a286119c105807709a615e4175864909fa161c91185210a96158c3d948bb91760fca6ecc20b0cfa119c07a87170e2a179c2bc864909fa457c8a78dd913da282c6f6854d0f0a45bc8b34dd981ea082c2bc84670cfa192438a87171bb21e1c8a784fd0bce1e148b78c2ca29f13f48a786d31ebe3cbe1248a849bb3)) (q (ReplayFast.packedGroup 6 0x14242479020aa2b1c4c3575513807200dc03894e70c8a17b439155118e0a4412a87c71b00e210dc737550d877e42daa85c4ad09d9542638c84410c7d541e4098af6aa0b078c3225503820a0102a80c3cf28bd53fe03a806f057e517a5d3cba7001d15ee2bd8483278d53f64ed8395136153ee26a84d90c7d517ea2f8364a9f309cc13b8640a9ef08bc36786a89edb3db450c4bc582662f1455754f58c7a1d62711c0591c4553ce1998dfca9e312343888ad89a07134c2678c24978b340c5e254ef88ae085aa76d4dd00d6207c32054eb84fa1c8a346c7d30d1953a6073818d02ed539e01b80390c85299e2208a66a4d749ac50b54e580f201dc284906f0afd538e50394e1931a53845024f959f2a2832a70c9731aee2802a6fcaaf0afe4b3401c80331e6e11c2a6ec6431abe18faa6dc4d3099e18faa6ccbcb26d5535e1e083bf2486513c0089303001a37b49b580190d7e364aa6ac58702660d5ca6487849c2b134ca4e85870266532470a54d387820efc1c585d7289e34fc4a1894726d547b6267846c9aff0af46bf835d06ca09448f654d1a96a258aa57d47d06b94cb6a57932c8d1f177c3475271a4e23d62a67cabd146d53369b88637057a01c2996d32d13a5391e5108a171c8e2662a65c5e90bd601c29d4c9912752286aa64c5e90bd601caa63d46728f95316534841b00e52d9615f8b64a9870bdc0058364a3fb3b0c9df839523f9530614f824704a20d72a5fc257038152f6126947d06c552e64f789b32972266a995c331265552ee2f3822f1f5e1ab2a5ccc5b12c952dea588617095201729d6d3ad13c952d64ad895f08022562938d3ab21e20e54938543da87a274a938c40113a149262849271006a4922a59c04b06c552c630d82570c2d52be1a48b82a95b26cc99889a8a95752a4098914520da01baa54c07500ee512a980d23f2602284aa29c077154a0f04a298dd89c8b391499c50939322266c4cc9093131d529e02c80570dc1014e867918700a6250a49ac8b511ea24d454548ad915a23b44968a8aa94b0cc46d1547b81b20cb4a3d8f28a9470f349b654a18526527e0eb821a96fb1a045be549d8bd624fa9b8d37106c52af6510899913b625fc55e89b0a937150c2a080d3086a15bc49f8e9c96f707245bd54998d6e264aa4bc0e11f19525674e80e31b6d4fc651089db13624fc45144875857a21d2a46d49327561fd2a42c5030a82150ca4284392919524e65f8ac0a9231b6c30b548f993e260a255c47508e612ac276536185aa2a049b04b7d866a2df2a45c55b291552365a290678b0e419c2c04dbd865636f2a45c32b1b694b862d985b7001e4b82781c2b707723c0aa44c2fb17e5346e1ca8d1a9e47274c4b68f2313a9521e3dc80b0a90b140c2a0854308162d142c3548384aa070aa40c55b286151fe1dc83bb00d20bcaa3ec25907112e8e06c8ba29bb709546ed547b80d60bcaa3cc035006e0bcaa3bc3350abe36d2a3ac3951c0d36a64098da8a8e712349388584a8e30ccc058546f93b628a44bf86e51b254c0650789d112ea28443299300a8db48ec50c50758fe21f2c4ed9075136151ae9fd800f2486514aa34c5bb1ecd366636a8d98a8cf016402b86dca8cb322446651158c3a00a430c4d058bce4feca3283c122f216e4682848d0e2a200c3699114a8cb4fec0ad945322f1518e9fd815b28a6250a69fc06900223e3481b90531a7d445656c86af24e24452a30d3fb02b6514c497545f9e9608eaa2ec3771e4941d651b91ef20e9516e33982cca8b316ec1e08806a8af311c78f54558782514aa01d40328a64c0c9fdd3fb057e04cc8045453826241b4a285403877e490c1e080112805514603a85bb28963d9aa27c3bf078224baa26c56712471a14491544b891e3a329fdc717046a4fec2f99449891e1aba76dc2b705e23b6c17b54478fea1fc41c586e31da134762f98d1ca88b0cb4a21c5670cfe1f12a20ccbf145150fe65f8a10a75b4eb44f15331a66226c25d2c7d1174950f699689d0a4cf2044a1e90351aae499c52f543d9022201c81a9266a8773cdca0954399f7e25823d5c7ab13890b362f382cca86f204c33f8af6a41b48344b154359f7a254aa19c595133550ae1e1942a915f0ca44574da186623682a18c6850f7d50be51b938b0fe150b65e5897a9cab0ed472a4fc78666159c7e3542b901a297aa14c38b1c494fae33f85671531489e25784ec95c70a5c0dd8dd68deb095430f46c18d8206c457143738f1a0dca033c6f500cd3a8e903922698033a8c600533d807e4cf2958c7ef256141f683e81c0a5c316dc9704b1187862c427dcc1751f71071e3cd81c6a5a3194c96851ff8be647fa895c67d22554d063949340a28f012c8a350bf857642fa880c2d1220109d638793eb0bda008c5a688030b7e01ac32382e704ea1abc91784a92189489e17592269b7f17a46df52758f0e49d2600d1171801444e3f79112a67b158c99e4c138fde304a893c5f1224d509e32d8f46a84b1e745ae43a380660e8a9a5c7ef26954ea63c793a887c73a8c1f1507d910641f2144c08305111ece17587b2a2431f34890523d85d648f291cc2eb24712e5e1758b96a43f0bac90f488f8022223a588c71b162122162f888849f7301d47dc4a9d8d3a2a72693c5bd1a4d2a463268a9091ab1e4446a50558f124152680c7a51a01391688b8e44872f) (ReplayFast.packedGroup 6 0x9c427e85790aae2b7c3e280bf168a521417c85810b12452409d89c71442276c4d887a30c0945262f390c8827704ec4eb89d10f1a1afc1a64c45988a25dc507865919b131169a18aab8c9633622bcc2710af20b744068271206a2aac4e889d7188a26d2555caab206b1584244820b05ba203413884fd1c62109c7aa90c90b2e148403b91f10bce5324911846b10152aae16e880d188e122410585610f8a0be4854929f238e016c555838b101631c48a4815b088e13b423684151a1a26fc67889bc98e3471c02d84fd1bb231c4810932523692aae8e690351aba2aaa8e3c4fd24e643fc9ef514f8da618628a4c015002e0b0473d4aab936e2674555894e89130b7440682710b6a16e42448565238e453c4da899f130e248c4b682fd1c5e45244e851c78aca248c97b514f8aca47344918c5920b2452633c8f54a0b334949cb87d120b20e3490b8a71268541664d489a71a2225a266ac0b70a41122616e87fb0b6a1674406827109fa335424485e7199238c2244c48913ae26d44ed8c4513a1122682c8489138d416662390a920b240d44db899d129e26f42a7898521a629c281ad059206a3ef49c789a6a153311c7fc86bf140225647de89a6a0b327844d29263137540d69c789589a0b1e344f14cd58b7216d416e880d1a0a335433d8f5589fa158471884272192165c31d84ed08d9341613882dd101a1f6c91f8d05136a276c4c392fd110d341694f923f0fb63414712c9c713620e345ba4d059a1a29bc4c24cd5808213f42b086791c6241a42cb84ec988f257c4d68a071f7a270a464d23f11922882622c78d27950b7656782dc82774a7c62293390d7e04ea5bac9c713b64adc50547c789fa15cc66485150f0217cc05580708af3271c4ed8489a41a26c21a6c13b136a022c4c342dd869a12241688e8505ba51641de815b1a7d0b7627e834d09123a1477c8bbf04e20b74403815b0b76433c6f6892f001a4dac0089027001e138c97e8f2500310b7674283c50af2200c10587150f82003416e9381204115e61e2838b0b72433c49784e316ea175a244cbbf069a13f4244945927f621d42bc815b28c637b4006936b0022175c00c8d111e32500a2bcc34d09124feca2c8bbf04e21f1c4018715103e15e4a698943238e1e8468247c78b6a16e48e694d28af31b8c38a94d689130d34138848904e22efc62c92f70af247341c58f1920b2349490b918526851eb62b283368af32c3c2da87ad10051226403880502b616ec38b892f12864dac9c490ce827704ec8a7434d84e213f42bc80790b7240d4403880309a615fc2c390ff091253541ab834d06b21e1466a87c715b6311a66ac6d9054a096c0cc81be919328bca378a16891315e42dc84888af315e45df8721100620142dd8011001a003c27188c919aa250c008800d001e006437282710ac23c643df868529ad3356138892f07160f1c8678ded1df20dac8138e252151238e1e3880102da161c8338015002e104467f4579977e15e243fc959134e26f47df89e29077256c4f289bf1f7e26a21c2c3e30fd21e341c240bd89fa148c66580bd082248622bcc27109fa20ec40283bf07861f6c43f85651fc215e462c938725ee146c2c488e290ff0f0c138887e989f1efc3e18685066d311e2b08578907709f413b88070b6a20ec2b28579017602dc3e1810b1df21efc7f084fd188e1e14663923f0db24a7c72380290a3616242cb857309da11bc74c8017058232ac1b04c478c76532c36c8029202a11bc02d84ec8af31efc27e85210af2335241dc4fd1076158478c87bf0db200a48da4b1da0460d8241dc27110763c7c43fc87f159f1584a1848e38f1e4de243fc3371ea915e627e87bf0af21482138c80f2a3609c481d88e300220034034800f10fe00e463b48e38b722d2a43fc80f04e240ec58d8bbf2a364dac006800f00220064464887f0cda539a43fc00f001a00442f293031aee229a138c80f04e216e47e7848984162bb2138c2710912546c407800d1caa20ee78c8c4684e3546c40784fd04e216e47e7914884e321fc2448bbf2a36023440792e910760ed49958807100a01042da82710c7615842558c4f163920ee007880f002217dc41d951e90ff1224a8d808d101e179c2fa85f31caa236c43e807310fe4ba44718805075a219c2b08cb305f236849b58e2f159d238e2f985f500e61a4c01c8033177e13f42b084ab005202348da4489aa36203c27e87850912004c15e88e3001e16e48a4d1491005238e407951b0912238c0098bbf011a0ed44028271269a39ae79980bc91c7395400785b91cd5122627e87852a36203c24480a711c654842dc8fc31006165c235552189fa203ca8d84890f0a029c471809f177e023400683b5100a09c49a6caed163b13f458e857919ab1b640144b1d8a4614847138cd491c73954006871d8b722c72244d51b09fa1c742dc807309123f3c810471d89fa1e14a8d808d101e4ba4a908e550022250c38e952510f51c7681b808d204e00447f288e3018a1e8c153871ca5d3546c40792e907660c9c2da88051cf24d32a90d5212a4b0cc42b08cb2a6570cc440783b526560a4440383fb02963adaa90c4fd177e546ca8f952100e1548e50d8d771321548604684190ac246d2a8fd36b0022250c81b801925a22322a8ec3b3064e3bbaa8dc80f0b7640f2821c7132085546659b8d94aa2f))) (q (q (ReplayFast.packedGroup 6 0x60c6834c79a0e228ca623ca27142a1adc5194c0194861eba55dca2718f228ca1c2c1d912650b7e7648dec854b28b4509899523ba25ea138ca09131a47744b9411b823609c42da8c4084e3158408d866d09fa44f47148bbf04e2471c15285ed0e1e2a8c31f8641086e10ec16f819d006e027c05185210a3e4a7c227858919921e541c5806b02ce044c6238b75069a1afc85489d0854b471c08d8e290cda09c415283850e323e9488382e110150e16152811b09fa158489e866d177e48fc8e38e2904e2485c20c938720ce3fbc28f8589070a04bc006871d0e3642dc0358645089e044c1c5929f1d822dd21c2c56109fa19b4714913d247e485c9c3851f0b1210648338fef0bc2486481085f115760e140ce81630c864a7c22781131c4a30044ed4e259d823892152c11b09fa158489e866d0f7e2efc91f91c71c5209c42dc85bb0ff6441490b8419054a01c42f88abb033a1902152c56109fa19b4714913d247e485c9c3851f0ae6162420a871d254a3c7c89a832d0bb24a8415289db13a23b4c66c42a5a53e3b0415252a58ac2147c2c4913d0cda38a417c92a50f0202ac74d8923253e3b0451789db1362271c1c68220a54b44143c294dd0c82028c22781d9201e0cda90bc56109fa146c29085890b2e13b423b913902164a7c1a68e2513b5471e2b0811b0cda2efc71484fd239e471c90b950d24c601dc38c843b220e243c8ad8e6f03ca1e04a6f80731246081c09980e908e61464055526389fa2f1490cd219083200cc01c84aaa43313f428d8597074613b421b846ca42f471c27e811b239e158433687bf0b7216ec3ff87fb220a543c15f813310ba48363cc851a9fdf43a4249906700b23fba8e3c11b09fa2a8c38785ed10ea4fec15f847f1c6e1814a255173813e0b02890c1d90c8940d6405816d20ce161c2058e6e9f4b1c649524f67901a3c2a623ca2f188e275a7abc70515953cfe27e8015057e04cc7b380e9155e14540554e47878204c4a744cc3a06a275a655c71d187531c61e18d74948313f428d91b510ba4512244c3c31d7d0e1615c8aba82b7056c81042dd8016517a152c97f142e4dfc4e3413ba25a04ec40583c520424fe40add06f1a06470209dd12d0e3218d48cd93f8823713f416e880d0276046c2da8fa50aae2b7c07090b1261e44d49148f8d191e3c546d68277247e31c494f88c31122391c2c48caa823704ec16e880d04e213f42b091351e7e0e14244929f02360be419687b922720a9420a8ab714f6056c2c4838b25422904110c9db12fe271c1108998948329048b989b513a238bc4b64a419322263c3258a40956f3d5c25542a58276046c89c82dd0f720cb44068f3f226a13f41c28f15037e15848da82a508e6005474c411b85ba203409d8f3f09fa44d41c28f150912158413887c5156e16e42dd87ff0ff61c749b6811b2242106401480710d623c7c2ec8699258616249508e47082a19245208cc319b22742661ccc30051448629091b50576026c178411b9eaa10642328071016e046a7aac4fd0a3614842cb8cc9016e17cc1d14f3f8ac22ddc33c842722722be47aa4385827644d42b082dd101a13f491f8385065a3cfc20c9121270e147c2c48e47253e3b02890c3bd1a660adc2fb81a3033e530a82cc00b05ed0e1616e880d0db248fc09d91350ac209c427e87c50052146c55b87ff1a4a0e147234f3f8276515c2b084fd23690e1691f85610f8a13f436c80290a3616243ed83849a4b0adc42e4ab78416456c6998913033e369a520cf3f19b2263a152d1c704e213f416e813b09120e044068521236a2b6c78f85870d3e1a64352880b04b60f0c152448985a20ef49fd887502b61222453c30f129118162dc85bb002104ee16e880d04e213f409d88a70c0a29042da8557290a248ca4d88c894830b7409d88a70c0a203413884fd0ac234942b08a2f144228a42ef932f142e23243258923253e46d420a8ab68c0b13f49fd88750c0a11fc6f648a782760b74406827109fa229c2da855715be44dca299059290a42c4a4d843514823e3494f923f1a860efc11882bd06ba0d9c71184930afe16243f65035944a40d44ca505989fa4fec43a847f1f1940d63e68bd8914f04ec16e880d09fa229c2b08d258cf2109c8648f550b72532409985871e6e47b2622c78f2241229e09d82dd101a09c427e88a713ae311443a946108fe513a622c9d113a6192c2b089d5265e261c688896d124646d420a8c68914f158409d82dd101a09c427e88a727f621d4302857908fe500c4a1800d154e00443b6803909561a14a6c447f89fa11fa453c561247e229c49193012752311469289791a22264a692c7cd0dca364c5378966988b284ca168994914f13f49978561275248fc94f91b5082a229c6788a1124ba37a2453ca25132a1f34537447f8b721c54246847f0b0e17cc96f45798c0a4fec27e85790bae17cc2dc871508fd1db6006801100651c760c48149029a147a302c07728a115e69fd9469114e175c099871c8913514469f413b85ba203413884fd0912082c09d85650f8a0cd462c92f70f1e181456f913701ae034c07d90e9081642c47c6803520361294249871725f61054213880b0d6215e41c5876d2802311450e46058276122410585650f8a0cd416e8271101a316497b91cd206a15e6692905913a62744688896c8277122410582dd101a) (ReplayFast.packedGroup 6 0x5494249457b884e0efc138827710091476331930089bf26544eb9343138512264c889d3268626fa138cb65091105ee0bd84de843f3efc4d740078236001c5138a15145a1acc4cb8791043e162463c421f8236001c513821f082a10642118f530f32464450a85bb0b72322409588d100ba4e3c12a8a33276e28f4634421f8236001c50a8a27043e1624838421f8236001c8c8811b000e289c50a8a2d0d66355c1df8a330a3a087c13b8488843f046c50a8a2d0d66355c1df8a330a3a09c408d8a1f142a355c1df86e50d6614743e68489043e1a3a138c11b1aae0efc2dd85b9100a09c42bd881c8a3b1f342ee8b651912087c23c869084e32344a87938f29064eda003c5bb0b7216d4a90811b04e21c6c51e91d90db216ec2dc8d5f10021b8c2da80070b2e13b428e84150a2600a455b88bb279514a62b990ff278a320a28ec571147a476497882eb09fa4f2c2a58e3f27ae14a480a92b505f20bbc3c08a86800f09c438d85b50236001c9e5910f1c7d001e08d82710e3628f497888010b7616e42da851d0832108c7a9879900e2001c9e5854b2585001e15e938f1af64ad48e4800714851476138871b0b6a046c27e8b1d2796152c71f851d19963cdc74c8686963b09c413b880109112a1e5a08412891313f428d8d730ac62b6c58e427189121b642dc859709da15cc87f85890b7616d408d84fd04e2004c00a800d190653a420a93870a2600a45e48b331c7e475471e8a8724be54da543c2eb0516076401f821b042e0be419781a7250a2b945434b3396660f0c15d81e305de0be42704b33a5e254cc14581d90c8a113ca11821b2a4e0be459954e9a9d2152c71f80b70a52497e068925ea6574cac17754e98fb64bc491f94230fc64ba2138c5bb0b7216d4138860529d109c624486d90b72165c276857121fe16d408d84fd04e2105420c8513005201c44578bc9a3b228f49e59069117738fc8ea803f054a33648ef48afa0fa2f2241ec54d12e509c697882711c7e46d49e5907d2a1e39040f1953284e34bc42b185210a520f0c402881d064a20f40389535147a48748ea8e3d23ba09c41468325007e22bc0eb80f7117554d683e952c8a534bc4a9a91d51c7a54dc01f84770c9214a495a55379dca29441525535aa6600fc61c8476aa673b943d744898b7616e42da84892a4154c60d187849d33102c74c550f8ce20764a8785f10c8154be17c8ee71dca0ed417844e1a40e1eba138c4e104e154b621b8412a65f00fc61650159d321a1e236846f007e1a1a244d01505d616d408d84fd265e443c71f8489270e147c230844b241228f4a828d75aa4e1d4c5994489823616d48878e3f002a004c27e8d73013e026c60c8489076a35d4a95d2072a53508ca9387530f5d549e4ca8657131d1226903881d091244ba997d01505d616d408d84fd265e10649c380711732147c71f844b110a28f4904532f8b7254949039015023613f428d8d730a96158c66580bd0926102c00b8cff265d413e343904e99ff350467f552580b2108c80850158b7616e42da90152a43181400694e9801e4c0c00c8e4b0f12195c90e532f947a487283ec5ef0be201c280ad4e920fa13f480a932f0b7216ec6bd938f00e2106408d8a3d25e213f4a4dd49b0a35405683e9014aa3f38fc90e551b816e158c28e50158846016c02c84fd265e4052a74c11b077e536640e8804a02313f428d90111ae541f61df85bb0b72046c402881d0af641f42498d7b29b141f640e84fd00b6108c83e93b700e20afc0998b6526e209cc13583ed1afa537c77291df0a36152c596457b89fa106421b85ef0c8e104c139857aa9bf19c410a54d999124e3c03854d782da202aa6ad4f7195d534e2eb94c396e2409aa4dc54b24394a06679857f0b02121c0928df92501168e6d68803076e2072217c42f0b4551be0978586a8d3179ca58447f8e2a123456c847ea6a713f49a98580a8c71aac12387589257138c8bc892b125d51864a18ded0032514e3c38a76a8a3194463152678236499a989c9d9144e4c4c519534f877a4d3aa27c133178a11ac2c384c70eb2091c1288636a69f0b4415b915b1e961c3438581311a7d1d463a8881109fa1604404870b1a524fd46b9851b024a2b6c086934ea897276c4d88999138e0e34250543193b626649a189c6a85b20447fd54038bd606e430c42df801e0b7aa00c2b71afa22429efc70d077e202a9e5ca3d28454ef656a89daa75319341898b96a72f0a6410e82570eb14e3e15e800f0462490c1ae53899442301c50b5381a4aa30029b6c99106e228829a7c3f7269e0fea9a6c3130f5d4d0e155836906261e4a99cc12f20cd4cae17c87aea64f152ca1142e78e1e200c3ca85ed023643fc75390b7103a0edc17353018bca536c2f0861728ce52da897d12f0f5d4bf677387aea06b01dc81a52e9945e195c50b52df852e0fcc0ff825aa56f17bc2f8806e8c23184401450b78e3642dc952c803076a2072950c3e3146540ee408903aa4fb2854519897d138a26bc9de8996a42f4c9c4dd44a1938e12844ed51e7900a479c40e51c78b7216ec1734a678bde299c0084c83877e320c03850bb86fa0a341f94ec98bca1084a4e8ec90f0942a63d793b0a0e3305c5194fa5aa1a0b448ad83bd056e1c6493e8d3e9da713f42f2949d0c2e52c43c2941d242a3b2615f94e69c4b536c2f890ba9a0f)) (q (ReplayFast.packedGroup 6 0x166427e85e926ba1e0408d82c10b0e09c48338f3708da01dc85885630a2a4c72160d4b10bd608fc92a809d0a42152c2b185e32a6606ec30f804b04a60b043d782f914860ff43fe83f28583200c405881d07ca0ed40f68214847f198c2f294b0827702f408d9191023611bc05e800709fa04ec51e820b047e3cdc2bb8271264e11b2138c4cf0816419a11fc13b000e046c27e8587047e027451e93270a4108fe27e80bd000e43a42c3811b027628f423790210c0637642d1816311ee2024294881d264e061c8da413b800e13f413885871e6e310408d846f216e02f436c859721fe0b0411f813b002a11ac249880311ee202c267881d0a520fa41f091610ce2381412d42c1802e124c92084cf110904ee00384fd04e2161c79b80bd08de165c2cc91c123a217bc21b87850582309c37a85211ce646d490c810b02751bd62a585632846010461042718236001c85b92f109fa1bd4097800d013a1c6429088f704e11bd62378577000e310405e86d921fe046c27e9021256e180c3c2952d100e45bc160881d032e06742948671052e4cd43218dd708ae46d2294d2f12a6654dc8ea446f800e0522146cdd929ad09c62a585632a51061e1978e20829313f443440bd800e046c05e842704e2162492a8149030e4c620a4c149084e046c27e88f7056e0ef43c28e150e424514a654187800e02f421384fd030e1484294828d026602dc2c38f37099e11b4237867d00810e8e00883a28a5313f40038bc5030e02f42138271023649542cb90ff293a0e8c2f4907b2961061e00380bd099a0a340c344cd8aaa158c0098f3e851b109c27e94c9127e29a20c3c5630a96001c05e842704e2046c0a490ff0b3213f45e28d471bb21c8470e828d030e201ca58881d0cfa0cf485d4149884e198c76940bd800e046c27e80bd144e28b450a89970f2228cc0a48a1f0dca2b445eb427189fa1604557812b2021052608d8a33145a13f4a868d470e324a8c098930d0b0102f60a4923f0db2165c87f8599240e001c08d84fd04e2105420c8513005213348ec8a3d0dea1a1c05e85290f6642c4a8f47b3823628f427e9067026249d237ac2b7077a1e1440385f7033e20741159400817b046c003814904e2144c36c8029099a28f48ec8519247e165c2cc84fd0a521bd403b90b1017a00fc99e91b92876161a343ca2f142e26644d8857b86022942266c11b09fa54346a393250e32161c5de926284e305242cb90ff000e046c27e8271099a15ec47b82b7077a515c4038dd90f0a290440e85551af60394871889105ee1c9c11581e68af7046c13884cd147a481c00384fd264e46d48a283ad24791336003811b1f4a310471f952a84e3052400384fd0ac61484138857b0236001c2b186f51a8e135c26686868deb046c00387211a8d1a462bb81311d1a003c725457b800e0524138811b077e15ec47b82b704f64dba2bdc1490b32165c08d8a3d23b248fc36c8529a40e4ad47d08a430bfe069c83c42718ac6165c87f811b09fa351c38c84ed04e20f0409894590b0e419c40e840b1ce64f1c6bd81830216091c1f9451d9332318c4d84271aa1a10c4007876d08dd052627e80070b0204ac2bf8f37155e046c80892cd0bc24c9485884cf22b6221451e86d9005202f4a11854b1c1a38fa05ed2071859001e05e800702364642003c11b017a355c1df8007084e13f40a490ff0b2e15cc400885d044e0afc9e385290d2246d20a4c11b017a355c5168a27000e109c27e8a451ae6158c56d8149057e4dc41b38a3324aa37a20a4c4fd148a158c2138d7315b6161408d8d57077e09c411888d1081605242bd428d8bd217ac2f294cb28c102f605e90ff000e109c2dd85b90b6a046c92a87b3148e38fc713851d001a0ed4146921d0f5e192417c83f300961bd228ec5bb0b72534c21394cb0a3a52c2523c11b017a49542cb8007084e16d427e85630a4202dc54394cb2192192433e921d256a38f418b8ecc8f671ecc08d80bd24aa43fc2c480070b7616e42da8b1d1c7e4fcc523912f27e6207492a83c3057620146af932a948f109ca658a4729612c7608d80bd24aa165c003842709fa158c29080b7150e532c86486490cfa4722543c5bb0b72181400783a2948f192433e91f28f6702f42b9859721fe001c21387b3075a4f1c42e8249049a1e0430e47b3817a200408d92550b6a1ecc45dce3f225d14a62b890ff084e0efca658529296211545ce47b3817a200400385bb0b7216d434887b309c615348bc4801877a34923d9c11b27011a4621384fd0ac6148405b85710b7616d408d83bf299614a48648b9d0cfa116419c8caa8a3b192433e87b289bf17943c240bd800e109c6b984fd148a158c52385b902362b6c2c292550a3a1a4445d84df017a027c04d88008f270c643c9480190022ec4a9787ae900320045438a77145e26541b889c2950f4db44df40bd89fa109c6b98a450ac62b6c2c290112a4a02f402b946709262d6430e80170cfa06f226fd431164a137a45dc00709fa109c6b98a450ac62b6c2c286910b6a147474c811b24aa291c2dd85b9077e15ec0a482bf01364dc41b38801165643d2400c801132a26b43a993fe9003487453b87af149a0c044d44149884e09c41358231044e35cc27e8a450ac62b6c8089525204601c40a490db07e636fc33e833c8af7046c40e857a8d2316ec2dc8605001a) (q (ReplayFast.packedGroup 6 0x1c08d84fd10fe0b9c47b8f1f0e2a1a7ca37800c85cf21fc08d834d08c20b9c20a8427000e1ecc22688fb04164bc451e84fd0c061c54006812f0b02144c55b8c2d007e547a301c87f02360d34213846105ce28f43d9893f1c7e180a49fc007089a046c27e8563016e202c401881d076e0f941f5800d022a1234874487f82360d3420a842708c20b9c47d92f1147a547c1a68427000e1c5c211811b08c223dc03c84ed082a0b9c3d9844d11f6082c9788a3d0ac64cbc834444da7f615e2173c00709fa0b9c3ca85ed0e1e29ec929844c90d300fc834483b8cb625ea226c06b29da11343234461800e1ecc2da834d084e105408d92f1107638fc2308a3d243a23ea230c5b90b76003438b84fd0bda2a8c664809f08c2147a41dc11b069a109c97880070b721ecc2dd800d0e2e108c20a9421221e01742b9857119924d1c2ec87810bda1ac40368a3d11f6034495a85fd1f411ff614083dc88c3112c230863e8f67001c3d987fd09fa11fc43447fd82360d3421387b310fe28f42118419082a001c27e92f110765154037820b0bea3c5449f88fb0ffa291c2aa8541123e113c0ce8a4118591ff627e8007069a106441d806f1e2a51543d9887f0236158c79887fc91f728b450a8a330d7e23ea523ce3f084e4f2a520c1b5042e086414b833a927f4d2493947fd8416109c9788a3d0ac62adc01f87fc90771ecc1a68419000e13f441d893f0aaa350c2a18f1501c524fe41d811b069a109c3d9887f147a106420a80071c7e24fc2fa800f223e1c5c35486b1284623ea49fca3d2846234241dc7b3069a1064003811b0ac620ec6a186f5001d20ee1a685630236109c97887b310fe28f420c800709fa20ec105893e907728f49fd946b10764a8a43fc419000e13f417387950bda1c3c53d925329da11345fa47b390fe1eca442c5bb0b7217d4007871719911ece08d8007069a1054213841907464bc451e85bb0b7216d471f87b30e2e01c497d86b1243a23ea43fc11b000e0d342138419074621fc9788a3d0b7216d427e8563110a24fe55b8033007e3c543fe4885869a046c0038415084e10641d185b500521ac444288fba5e228b450a8cf1143d22169788a3d243a475488193d690ff28f42dc85b527f651ac6ab883b9c96508a3c9c83b13a50e8e2dd85b90bda1c3c5fa91c71c6e1134457434f942e2d54510434d869a0d3c3c9800705ce43fc27e83a30af2082ca34887f216215548a1854290ff046c003834d069e0b9c51e84fd07460f8471f87930c05200692a921c8c07001c2bc811b24aa4874301457988fe515400643e18ac633521d1c007069a0d3c17390ff09fa0e8c8da854b07c2082ca3484fd074646d42a5811b069e16241a683e1000e0b9c51e9255243a4b5a1f0c11b000e0d343c9847f28d65154813857916e24a8a1d1c34d069e1e4c00382e70b2e046c27e85630a420e8c105914910d213b44008f3107c121a603b848d2041200651e820b24aa13b4834846d01f200fc0858447002e2aa40f382f50ffb30b493e43a3800e11fca35945507451e4e003811b0deb1c5c952880a88d70cec10a43e1841613f42b1852108da11dc05b80f92a2e150c223434f82920d3600383e1069e15c41a690ff0b32179c7e58faf1ebe1c5c96c434d869e1bd408d92550b720d3c2cb84ed0ae243fc2c483e10b7616d40038e271c7e1ecc38b8229268e3324358804b0f0217b431d904f08d63a6c3c9846d23ce0e2c1da834d16e91f1e5258a43132d1ece2dd85b929a6355a3c9c7170f8e17d466446f58b2e001c27e85630a4202dc5438717199217d47aa446b83ae3a145ef881c869f0f842dd85b9023613f428d856308d6355c6f690cf0bae409c1a782ab0f251a1e33e912888d7001c38b83e109fa35cc665848f023649542dd85b908d6179c3c2809f00e24bec0cb86b10c361924a4d84a088d711ac1f084fd0236495451e949b0c0728b44cb89c5142a461451945a3878646ea294c7532156252a235c0070bda1c3c8e383e108d512864cb89c5011628ca235c0070e1e17b427e851b1ae62a8c665809f091e01c40ce8e4087c316ec2dc85b5000e046c9fd946b1aae18140348ded001a392c01c80190f0e31dc53b8942878f508c160c9c513b226bca1c89ea8277265c47d8a32817b21fc4e84007817a046c8c8813b084e02f4003811b09fa0f842c482c1078e23dca2b8dd9264a40821e3d2071d821a1a160c3e10b3204ec2118419017a001c08d84fd216e0b0447b871927f2419c7f792e3025e31bc9ae42c1800e310408d90b702760f8487f8599084e1b6401480bd0846106427e852905821c649fc906725c604bc40392b726ba20743c281d5266a113c32142c1823604ec21383e1017a001c6208529216e144c36c802905d64e1c27e90351016200c1e383e507d642b470182c087c302f43ed813b084e48fc90382eb000e046c27e857f264a178447b90b10d0e0f8451e920924c2485c71e854d06e226da1f0c4fd000e15fc09d85e12162046c99288f7084e1b6401482eb1c4a443c71f82c19aea482209dc0bd02364644003813b0292165c87f80bd047e082ca5885eb0b3213f42f4935d0f02046c92a8589058223dc920846b21d2047425082f707c2369a250c7db07160ecc760846f894226621f0c8070e4e2072160c007027605242cb90ff017a08fc10594b10bd6) (ReplayFast.packedGroup 6 0x13f42668466806f38fc19d90ff0b32025c27e883d09d2043c01b91b4821f0104238843b0912043a01bc4e905324e5c3ac845728fa095c12684db042a15dc8379385006d21fe11d889085cf028408d8007012e13f42b1846705ce04c41e088f70b0e201c138874308d9119e5e281330672161a173c0a1000e046c04b81350ac6119c87f934f0b12495427e887f0d2213a4858847708da38f401f843b1496029c173469180224a8c00790671a861a4247bc3c1101521fe92a8c0105cd20f600882de88cf13f42bf8581155e04c48378339001e124c01c876d09d639d219cc4e923d904d608d800724aa028404b84fd00f201d43868bb703ba16242cc90ff06721f6c8ed8135002a119c83392230c261bd471f87cd0db608fc30f81bb26f234ba37ac5552909184e0c485630de904d619c81dd0b2e166403a80790142046c003809709fa40842498411296e046c00380970e1a01e40ee859700ea028427e83392042124c2cc813504e239bc8ed8589176e045422680e315fa21fa226c5631b2d0ce600380a127bd0b9e4cb8a33188e33044ec41dd8142052208ad255089a043e623893e8143001c2dc85bb021e003438682e70236001c04b810f0b7216ec00681dd01420ce400980151906162421385b5022a21fa19cc00721fe0a3c213870d0786515c0f1864504fe11241268758822b02842cc8fb5000e043c00985b90b76003400a8c8321fe077428c8513084e1c342da811b012e13f419c85f7156a0452232d2b50f5e475432693d686730ce4232897d132e271450a8a3312762762232d2f11dce1ebc23291d486730a3c0ec83390c8a095c224875888cb29f441e923886730764112c03f042d02860ee8f530846001c2dc85bb021e0034386811b012e1e6447b812900ba0a3c05088110eba116c96140978cd2025a08ac42300ba0a3c21392f1201e045499e8465089e117c17c83391a821d64358893f014f443495a40a1800e16e42dd810f001a077421187990252017414780a1014e23dc08d842725e23d4c38685b5221e4b0c71f8ecb0d62180c89784a083bb046c2da84fd021e07741f08e3f000e19d42dc85bb001a1c3400a801324aa08942c4859921fe320c36d828f0c3e1d5c0dd92d710224bf2112c0070cea1c3400a801309fa23dc6b980b919961b6c249861f00b613ac8ac81bc83bb001c2dc85bb021e0034386811b09fa07742cc90ff051e089481d8811076a025c3ab804b07f20f8475b4225800e16e42dd810f001a077487f828f0026005464185890e1a16d408d84fd07c238fc112945705760f0c301866922ca078c3098e83067e09fc290888329dd077600385b90b76043c006870d002a046c27e88f703ba40ec4088295012e379424993e283bb16e408785bb001a23dc0ee46038786180a0eec11b0b6a13f4087951b1c7e16e42dd800d1ae6026c04f81dd18e2515a47bc015000e04cc64482bf077e0d7c24984eb09524804711487f9c7e0892309c705149d08f636d919e844b4bc489792a083bb4bc447b413b84e60d72087c5bb0b72001c08d810f082a109c09d8d571bda49d498186490c9a54444a1413b821e1064213811b000e49542da870d00e204ec2cc90ff0ae61464147822503ba21fc11e903b10220ed430980970eae1ac447d893f932e28549be897c91f74434616423da4aa3ed411e8e3f11ef44bc160487f877e4f120eec3c303ba09fa09dc0070e1a04ec173c811207104ee087841900e2109c08d92550b6a04ec73c8e3f05ce11843e6d12f259511861e181dd05720bda173c799023616d4003870d084e10542dd85b9077e4e3c095823106ce182c6bf93b703ba07446368eaf1c7e122209dc10f0f3210640388f530ac604ec961423d8ac639c40efc115201e00fc19c413b8ac6001c38685bb0b7216d408d83bf271e04ac118947d07123ed46bf8029051e07740e887590672117c61d410f8b7616e42da80070236043c6ab8605001e175c72580390eda077c98186750275077e007876d0072175c8ee887b0d0604ee23985632985043e2dc800709fa043c33a94cb21922d6430d8d992962152c2b186b121fe35cc56d90230b0a124c00b81bd052604ec40883b51cd504ee2dc90ff09fa35cc56d85850926005c08d800724aa077c3ed823d05ce44bc09d42e78e1a0f0c1e341df95b6046c92a8b4f225e2aea087c0070e1a046c27e82e70b3243fc2b8828f03be025c2308811076a1d5c02583f507f23adc08781090a41118627e800705ce15c40ef811b012e16d487f85892762077c147870d24aa113423083c30f66075c1e38e791106089412685a3042e01c43ac878108a6104a3d9c329007e5282230c58908c11bd699e8339022911865218461142e497437a41dfa0fa077a37aca11131e285c3e68c9c88c333f423046038b46482a234c70d0526086c30184690ffe3592301c215110609fa244d255225d118651093d71659077ea968ba903be01c2173c0070e1a16e42da811b09fa146c80895251ae6158c02b90230286161424980170822102c173823d19fe11844088295076a3cca230cb670e1a49541a683c3078e113688691c8878f0a4c744434d8912146c2a583c70c9a02f2173c4fd0a36158c2a580070e1a046c92a83bf169e2014408912f2495001e23087b3000e046c27e82e7216215542a180dd0dea0032173c4610f66))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e43ca85ed29d9026e08d8007012e00dc2da85b90b76026c0508d570c0a00340078e4b02b5062e14d875682b7001c08d809701421bfc2eb80071bda1e1c4518be9206d028600388110e821bfc27e8295076a07743ae85991e6635cc22d851e813700dc00380a1013604d687f81098ae23b72050c11b0b7616e42da81348137001c08d8097006e1d0437f809b03ba508400380370dfe1d0408d80970136077474280a10702042420c84270b7616d471f818b0676056c1d180711c161ac410f8d650526074422f821a843f4954897893e83bb37e402e828f0ead02f66fc932881371ffc00380a10702042420c84270b7616e42da80370dfe046c16082df031602f44e289eb0136056c46883a31c16447c8a586b1127d026e003841905be046c4b089d90e821bfc27e8df900ba382c765933700e2147c3c0809b0c06087a05ec5bb000e00dc084841905be062c05083810582109c2da811b017a056c1d181dc817b046c2da8007006e16ec084841905be38fc05084270e821bfc27e8df900ba382c765933700e2147c3c085ed0136180c05e8c070f250b7e8879421272a01c2160c7410e9a0a3c705805d00e250840c5815a821316ec2dc811b000e025c01b86ff014204242cc90ff110a3f2c2b88df91b1a3b743558d5700d237b43b68b5b048e085c9fb4109823616ec2dc85b5021204d64958d56822b2b5449741098212001c05085b50236025c01b86ff09fa2fbc742813504f209bc3ae87570d621b2c19d851b08d2114463b8114826b008c16682c08213046c2dd85b90b6a1ffc0848d570c0a175c0068ded001e392c93c8b2c82131ffc00380a1070216ec2da80370e821bfc08d84fd02122fbc09a8df900ba382c114933704b617b42f381bf078e0b061a682c0826b16ec01b80070e8204243ff813483bb38fc92a83e282b704a44264135806e2fbc05085bb0b7216d408d8007012e1bfc27e82cd0a46332c05c848f00e2382c88f8f15115e452c3588115869a24fa084c4fd0e9a0a3c70587b700ba01c405c8522814316ec2dc85b50236001c01b888127f651ac2bc86051a7e37b472590a680db0fe408483f4806f028408d8007012e13f401b8427084601b45db8811022a04d42bf85870b3243fc14d8bb523f64b8c403413590224c942f084e9176a1d5414d86de822b001c4088bb70846109c20a84fd1af6499c1d6917d1012431c385857f0b0e43fc098829b260637b493a9231221501b601b84230832109c0508007023613f409a938700da1c14992870d0e1615fc2c390e91a5216648fd8115099a4b8c9ae810f067245bc0e982f6821f00fc807406d826a00dc21184270236001c92a80a1012e13f408785890b3201b419c91db10164b8c244406d806e043c2898599026a4e1c2118419084e028408d8007012e13f440592e3031207741e1928b27f2113c22f803f25de136c08a8577220e056c176806c83bb13f48f88fef0c25043e01b8135000e1f6c213811b24aa028404b84fd0afe16042f0811d2162077471f810f1c360e2c23784670371043e08d80a109fa00dc2bf85e1216238fc09a8427021d077601b8135270e2e6209ac03708320284003811b09fa04d4992870d0e1615fc2c38bc521fe144c098934f0d220b7a09ac0370846046c00392550142025c8ad81350b12166487f851911ee077430986f51c7e44bc98941dda2b6001c27e81dd077e3e3485891b901d60afca5e944e83bb456c8a28dad01d504d6050915b006e109c08d800724aa025c27e857f0b022abc2f084cf1c4a13a4858845d026a38fc56d81dd071644bc4cb89eb12c226bc5258d3a83bb13f49e192cd04560af4003835d04b20944765851e826b49542b18475007e492c52180a6806f028408d8007012e13f409a803703ba2044173870b0ea216642cb903d27f11d4600384fd0ea21602173c007102213f49f493f50b3243fc2cb829b176a4fe20eec037026a028408d8007012e13f40ee859921fe165c17386db280652c430f85e9049e4d74266870b09d21d62266d33927f10b9e17381dd0b2e16642c48037026a0284003811b09fa0ce4266880b0e0a1c2c9fc87cd0aaa34e23e6d2551c7e4b5c1f1c3e30f5d133601b81dd0b120b9c19c85970b3204d408d800724aa028404b84fd078a12269fc90b11c7e4b5c233c7af25fa0f841f1c3d10292301c4c743e183b6441a19cc11b24aa028437a8e3f0f990b9e0ee859721fe166401b80a10236001c04b84fd05ce1b6ca0194b107c217a49ae42e78ac607742cb8599006e04d4050811b000e025c27e82e71e7a0ce49fc83c51016201c382874310d2045219cc4e908ee11b401f843b02290b9e2b18037026a028408d8007012e13f417387050e16045401f84770e86238c40342e783ba165c2cc8037026a028408d8007012e13f41738077206a0454226833902da09c613885868673077408d8589006e1f6c92a80a109fa36b4223840b0b0e04741f1944a85cf158c00384fd27f20ce41f090208373348495d4149980e2dc44ac410fa4aa1f3201bc0a1000e043ca168036821f046c0039255012e13f47408149035a187c5ac90ff0b2e06ec0dc85e9269e513c9ab4037826a028408d8007012e0b9c0ee859921fe4d3c37a8e3f021e00dc3858e47107900de08d8007012e02840ee90ff269e043c17386f5026a23dc01b410f800e) (ReplayFast.packedGroup 6 0x2cfc706c3351fc22f263e2868110312cfe31089b113b6282c51b896318da05f493b8bc927e226c44cc89db05f60e5470a8b3f1c1938561e585b72955383627d8e0d087221d46f682350c6e5252706c5410a8a16dc2d98b451f1a214c9b84de9936228dc3cf8abc990b14842588d5a9717199c4d88da913b637a427d8557190a2a6428f8a3724ee369c5c58c409bd326c46d4896313da282c6368007149227f2642c667190a13ec3c2809f206532166df89991b5217bc2f88e8315e6321454c8dd598da282a642c9ed12c626c43dd8a0b18da316c3828c849b7f0cdc4098aec9b5b31b44f6944d13621e94a674da7a1b2481487f85ed0dfa53da636cc6d13d935b66b689c7056226c26ccc0d701a62e9c01a4d978a7e05cca6e4d7fa1c2190a6bac04108ed35967bd8f9b01ae460a6abca530886076c33285e51b0a0ce485f94e7057231bc85e94969a8f002428f4d43865637826a0c4cb29c934fe3db94649a77249400389449a531f3c6944d398b4a167c694c9b3000e268a67fc5ad2849338e02b859a99ab3d1451b4caba2123e32636cc6d12c532263c68dca98db276c63689b099073af451b4c7993c227b42c589de98e313444954c6d946e47bc634ca95107d30ee4b18c2f941626c44fe8c21949227b25f4c5ef17d130062c589ff16663d625fac9cf134a28345058bef872a3d625f4c4031fcd2f2651b901d13f92ef67c18c2f26352dd676189b096cf2cec5fc82d896cb3a3c51b4b5b93e627f435b89f6968339744ef4b3393460e544e64b2588961efa58ec79f0fe52bfe86c942e95fb075c5ef4ad181164bfc4434aa99e963b7c1af4a87950e167456f80bf15512aee4ee899b136641fc51b4a87a4662a1c3cf8d9095532aa43cf8a87950e2692554cd5d15512ad69b883ce94e729cc98d87f2955329a49b08a879306253453dc99f1f222672534c98d139e293c4d24a5fa1e2275c4ca94891359293e1ca9488949303143d2854f18f50ad64b282ff05520b443c88981066e0cf40d782c705960d9c056893f146219646bb8a2b14920f9451b8e2f0d7e272462b8db9082a0ad42904a49948233dc5114a478a4211dc3bf84fb0a021d0c815840c948702fc16b4a41835e314c51b493f90262cf249dc40b29b6124a495c1730b85243e57192d491f7086c10c829703811fde2f28b5114a60ec440f44258fee28d495387ae819f10dc20d8470816b00fc19788df053a2b146eb8069030602d412b824904aa4b7c2b18c7e816b00fc14e832f158a375c0ea8425030601740e080b523ea10dc20d8471019e18141fe8171029e0442067c74b0ef502d619780b5019d109602c805b09d6070421286db29ea11c247bc7810f06104a1f1c32f007e0f8c10d4433886a10cc2e1c5c3000e1722477c1851c0503d600380f491c70a44a4f48df83b20a4410d48d18876139c23848cd942e28bc5198657284522ee9d689ee915f10ac30340cf819e060c6ea488594de27723bdc5e519c50ad627f850111990ace895914881931dec15a82b30a66032421648819372022c4c54869933a022c4c1484d833a1e0c3c08d850c821c4c34a80b3001d21067979096907b0714322483b94ee288a404c34724391f363678e4f0ead1e4e008927a8edb1c5c8ed475183762b7237ac3bd100d1a4638d88028c2719543d8460583064ff2301c3b514bd16ee38693ee8137026c4f445b9a2fe226a2dac13120cd169e385881c8af3179432f863e899b075480c448981ae3dd223fcf4d140511be24685ed050e3a9c73f8b8d0c8111a642089b088cf204494c44658336079222dc22f0d5511461758a29145e19446b843e39bae064c0f643a3935a0c044ca434d8e0a2044401433b849208ea19cc1db12650b9e16f8a2d1076284a16fce6d11de25f2160c64d14c1096e2f290b4843f26ec4d2838d139d077e56e81bb00b903262d380c883bb17b45d4418b860e292208ec5ed0cde410a08dc3f507f635ec12c814b070d04564d08ca513d903764ed8307136102f61b48c1e81371e944d640378ce24482003c007006e1bfc08d8097022a166487f8df9013620440c5409b822a43fc00380370dfe16646fc8f091b1a162405e809b0236025c27e811d03ba01bc96b81df0aaa03742a141dfa4aa202c0b383c5208a22ec2b180b703bd077601b811b000e025c04d80bd022a047492a86ff21fe16646fc81dd1e12162446f41dd89d21234a31415b8bda243a08ed0ff000e1bfc2cc8df91e12046c23f94d528aa08bc882878100d21db4355880b0aee2bfc1b182990c16085a08ac4fd006e29ec08d80bd0136001c37f9281254637b43c3800f012e441496e8cf30bae045440888a310120eb49ab90cf251e419208ac4fd006e29ec05e809b000e1bfc94085d71f1a4b74679800f00722bf48bc84e30236045495140bd8136046c0038097006e1d0437f84fd00ea4fec5db91db014204742c4859921fe37e40c480bd1b1a08a41478e0b0bce1d6403881dd0702096c0d3815b037d07762aa85410a861124984415ba5e2056c2b180b71c060be42328997138a2b94519415b91764b5a08ec03727f601d427e809b0b02488c08e815b0373155428f411d89fa026c2c0811d006e001c37f91db176e4fec08d89c5146627644d787d1071a06e20adc11b000e026c01b8cf30dfe476c5db925500ea0b7c45d40a180ea)) (q (ReplayFast.packedGroup 6 0x1bf436587030e0200343f68bf488af085c22b846311ed2fd637187cb24b638623f6c7390e6e1fb49378b0f1a891fb61c586e307761fb45fa83bb1cfa1b8c1c587f313912fd61dd838b0d621b8c1d887ed253e4c541dd8e7d0dc638623f6ca37250648cc3f643df8e721cdc358804b24560f7c1d883bb07011fb63f98a3687bf0d9c5fa87ed07be3efa600d0d9146e27f450585a10ff12fd686c836725e21f945198a17144226c44cc8301157b193495a47eda4b64a7c1e58e8b17ea2af460087ec957b2af44d850198efe1aa426986aca02f1dfc2828503202b1aa435784a90921397620a82608a0f141c282806e8a67200c4028d6702ea0032296c52d0a66167c72e501186462c9a807c4b10a41400e1dc90169fdf0a0c32c81f29fdb1114a7d91369fcf159419987c49f8329244ff4fbf8ac21f2253aca7522993ed63c989989f4b0d8c1ae816d079d3e36a8590689d7f0f041df800c969b2d344038ebf0b7e00327c1c35f21ee051c02e4f75817201ba679c51b0a3e108c56d8d7b06bd2abe6798aaf00dd2bfe57f8a209ebf03441784b058a122c127aac23727090ed61db83b500193d3628084ff00de1dfc7a2c4270d0d138e0da84e3267d3cfe21b8f33883211b2798c95f0aa227a2797c5451b2e1502771c9650dce2572707ce0f00193b862f286631da753eca6e4e8f9d1e27ca740c5ed095243147404ecd943228042d089f29d871f3c3f24ec187560d7275ec71300193abe31f82030c8d3a8e1d5800c9d3b3de43238d5500d51c8e3208d850e453a6e285850900dd01ce73080729d333b843f84e8f8cae27e26aac1751aa901ce8fb87ae80e31b9c516406f80de01cc038800c9d1328d44fd89af138a27ac2d68be29d031a5431f4e7f9cfe1b2c9788e710dfa17b451a92a7146a1ebc7cd83469cff1bf43358e7f146e39c44d98a3520ca27742f68f9b068e329273fca37102e19ac37e85ed1ce226cc51a8e4f016a3e6c4b289ef061a324a724c6fd00b21b343ac84a31c9139e609285849ce7220c10b43f99af60eac1fc4e7183b619ac60a4e6d8e121c1c0064e6b8bda1c1c4088d0f19ea13449dc913f050d393e21d8ea49c970bac7519392982b17b460a4e498bda3aaa57bc80f15ed391e4f9865912e139064fc8995140e28bc71bc58b2005389e4bf8dcb12e111ae2de85bf087a00dc0064225844a11aa150c247054138963c392b49c43154c3d74e1d802a46d270dc9cb0aa21ec270ac19303c937b62588de982a6166a6dfc9dd000e27321f0c3c3078a0f840064dad807e3ce406c8c4902d23b8a529c3391aae076c529881f02e20bcc221916e9b4b035c5794cff800e33fc35486a72196016c8624cff800e1b4436990c521961aba677c5bf0b7a0032636d0ff27c530a6016802f1896235a134c7f104d21fd25e4c67d16b12db64bc832b13552c0e1e2800c960327344b8889f13e52a9e8f8880509b2201a51cc4b30a35250e03c83ce924f146c28f84b30e3d236e677861691b3155c21e866d1882223e76a84aa90fb203c72a8e77207e00623c9c78d147118ae2d08f988ae3196c7e244c18d7a0de46ef406996be1bdc260862a801f0e9c034400d801e0044006803911b5014e332805289c7091c10b4069a0a60bda029c5e50c8500e600c92a30f2615c200cc01909c500ce3ea8cfe8033014c0078011001a00e401980190ac212aa00cc011001e003433c8019000e014c46d8011001e003443e89271c921f3c5538c288033003c006801100a600648c3888f12861ba4034488f8cda544a034c06922f223648c345d78b3a2f8a034c011001a003c44740538022003c006888f09c601a44978053206e45e45df8c6d230d01a65df80690022003c006803316062c042eb4b038d022c0a580d18709c6204c7769027001a003c008888f22f24dac0299037007201a47f689430cce191437188d998c237b2433c561127d014e008800f001a175c43388131b4a21f43c88af71b52199c7c68069064e0bd41d98b2700a5219e5df84e3001a003c008888f22f23e3403485d7230e2f24195886711b5223e2ab88d890cf1e3c3e582d10f3a000c433905316da0bda3c9cf8d0022003c034800d10f6223c3c98b01204e36b477c832d28f20bd44068813056e0f326d6c88f0f2621ec6df8dad177e461a6dfcb01204e223c3c98fc710f536b6006800f0022152c46c9179206e24bc2718c6d84be37b25e4c011001e0034a3c82b729452b163c782fb20fd223e394887b0a96003c008800d007200cc4478ac50f7212aa562c87b1e3237b42a58cf712862b3c9b58011001e003443e8d110bad223e394887b0a9638a45e08ac5125e32cc4474ac5958a409c580c00f0022003401c8f8d15d2138c2a79178958b0f4c2a58011001e00340198f8d1f55236627d8e9c90f74a8c0078011001a00e47c68ae91c9515c63c38b2d10f615c4497487ba43a192417c8011001e0034019806911b2250c53b86550f262c0443d48d985f20044007800d00663e340348bc910f62b1400c8fc10bae0c048a688d89793245c2eb4571965a0c4c2eb44138a3615c42094b8b97921f0a55ec2d114162e2c1ed8a370f3e36b45be8abc967f20647a143db93622cfc6f483db0cce36fc36143db92fe276c4b18a37072a0f6c5054b8b8aae15946364b3f967e2884802866f066a1efc5c58818967f) (ReplayFast.packedGroup 6 0x372c4fc471f89fa43fc28d851f0f32108c38f50b18ac23422856d07d10d13e5e5018f9714193266003812f21d64a3435b86f1211236a44e98c99215d42ae946878d21d5341668289eca1131a148444bc594321e3451b4851997e2f144285089800e06a41988f3f90322bb2767c5e1098e00fca094e738aae2c3c6fec7c51a730cc440c4bc58b3a10ac89b412f8ac204ba5b3ce6d0c891d16767894d13060c444cf4637930e0e544cd4207934a34e44d0412f8cde001c80287bf253e0cc431b820710321c24383812e8a1713f42858587255e46d2103c6370cde1efc0039005066220643a18745040e18f423a47458cde18dc3df8007200a0cc440c87431e7e1d147368b490c862d9c27e87850a1601bc8da844f22ad2d9e33786370f7e001c802833110321d0c79f8e6d06562d241ed929f09fa05d40b78b670b124dec8e794fe96cf13f4906486993ba266c41ecb6514dd18de802832b06620be494f866f0f7e2d2427e8007107a2f14097829b0c8218fc0e281d5040a10dc03780071b1e1efc1ed88191bfa11243ac86b11efa51f46fb8637177a2d9c4344dfd80de13f4844852087930f240bb4bc588761914103847509d22062097c12f001920f633787bf200a0cac1988b4909fa001c03c81d9006e21848608781214a0f6c40c85c505262f141e4883d04fe113c739483da53e146c290858915b62aa49bd412fa14a17c43c08007200a0cc41958b4907b613f483e812f0a1605d441e945f270e501a5a4c3351bf90a6e14d8b488a17142c00a80772671429e1959004a14b17bc2f8806ea12f110c737507f89fa4f8283ed017000e481283dc9d50fa62772348c80716961a4483cc3c10019405e74b9017145141c61b19371047535e64c382a91af109e613c81ea9af335e44ea4b838f4618844c3899b1f3e2e0a837d43d13b5418ea688964914f418c4a888a71295418e8318315062225b2831c9870636259a7fec7bf1ffa1f0a829c5bd2149405e3ec89fc9b931ad46e44fbb8a0e447c80b4f838e2a1c5c0064f71a45211146124f5f9ca24de2282c505002e00546d1855b086a0cac2a0854502e65252767d33b246e261a73bc9dd0f3a272a553c5ed00461c3c68781750b862a9c62184d5184935363c88d4c9c77003406a83b11ddd35062c485d096f7227c4e64907934225bc4f28907136d2a6e15482fd16f502ae055806e907b3b3c95b40db885620f201ac0db0069172613d826d0ead0a6e2ad866d087a29b426c8f2e848b203c640402992ce00a44b8824512d625cc049897e848b25cc7728ee7074e0be44b3831912920adc794896f0a9a00a44b882eb1cee454a014c967063225243c58ee71dca0be4175800700ca25ac15b83a71ebe25cc00389811dca3b9c17589670f1601944b583a705f20c644a482b71e5225bc2d2854d048a38ec2e491a506ba04ac0988f83153625e47dd939d1ee20a6c115800d1cda49e49248a67005235043ac4fbb800e260465f89769f070e9c15b90f71bf21b6c4ba8f71180e25da7b8d39d05de078411d45c99c76001c4c08ee51dce0bac4b3878b00ca25ac1d382f90632252415b8f29048a1e9c1b38d7b12fe17246ef43ef8eb20fbc3aa45c98d62172424384a5090625e403786b712ea2cd42f580f50c2d172635884fd000e15fc2c280b30b92132c26c8353096e1aac2148f0592f21adc4ba4e3b800e26044b3878b0b1225fc3e58be70b2e3b9c77282eb12ce1e2c003806512d60e9c15b91a5025609142c4897313020be418c89491e5225bc2d2854d00ba0a6c7b883f2986312d40258f82848b09144bf4a9b9b721edc93c424592e60be47728ee712ce0c644a48245000e0bac3c5905300ca25ac15b8f2912de15344bd8a7712ee4e745f2915305de003406881e11f7630c4a628974848b0bac4b3878b20a6091406c8f291a16454c3c182b91c7610d454d424585d6259c3c5905312f625cc4b7854d1e0a1e0415b82bb057238ec4bf8c3112ea487420d82449e0b25cc4b8896f05d6259c3c590530a9a0bac7828c7aa0a70ecc1d38981000625aa6bfcd7f0c7d39de05f8c7a82f717440bd85ce9ab339dc7428d5900193bae4c48eeb0b4a001c4cd48db911e12ac2a0854700ee43b220fc41f00b915be068856f11b601ba827ca4912c540fe6108962a07717ac0de5039853e1d62445c88b05ed40de7dc85c28a6302fc2985035900e20146ec903389b2170a3fcce8b0ff140ae2d08cbe9e2f179c3658f16a04f53349b881a1057f0afc037502389aa05cc006502183b619ac6ca914d02e22cdc8c185f103b619ac3229109001a0a4ca5094df08a652fc3ac4fbf8652466270cc31905fe0c4451a89b313ba204c8314c018ac245225e5cfeb09a61aa24a1c2370bce185c80c8feb17a122162f3887516e63cac15f842100dd1cae7648f2a8dd71c04381800c82cf059c0b282f68977192c37584bb0e551fb603b894288c71a0c11243df8d9637e4358838b0dc61c0c34b87010dfa1ce439e86950dfe00340b6817507be1fb492d8463110a0f241b187830b0e3002442c9991442285c0b383fd179625fc4428331146522161c58a17144226645e5897f065e4aa4881841509f6155472b44638dfe1ac4231888517eb50144e448858d961c0c34b86fd0dfe1c04006816d0d2a0f7c0ba86b107560d8c3c1858721b222144cd44638dfe))) (q (q (ReplayFast.packedGroup 6 0x1e4c4e3519987660c8c1fa5183862629428bccff90fc52ff62d58bfca2e31fdc68c516f865215746d6516b8bde17c4741516580ba500c05b5161826e1e127a7c78f1e9d3f7e3c78fde884b4b0421240c98ee203228acc7cb2659019e3c78066a0eb1fbc83a4e91a4aa3a428a2c79117b1450e3c782c6a27f153c2ea44bb8bb612ea69fc0071a7d104e284841288df1bf4237512ba45a5232894c00727a13f06093920e98db13f46364da784be3f0252fc09b14bd2fa600b8be8851b05bc1464d319b4e2e92260c78f09812e8e3e88d30801f0b44007415b8e1e056a15cc2b91745448609694fe8d83192c360510f8a0e4c12801ce9b25990a2627e82889bdf1e746f74a678a12299a7d3c507261d331666282be989b0adc8014c278e1e3132280c4ff1f4d0aee6138126826f13fc15d4127857204da037c12700dd0486090806e825b04b403740df81be01ba05bc0b700dd04ce099806e813f027c03740a9815201ba051c0a300dd0aee280806e813b02740374137857601ba047c08f00dd005600a81368027004c09b40e38026038a072c01301c903ae00980ea8a8f10e42ae8546a2173ebc80c50eda1da2872883c5470a8a16fc2de8fbaa1e32954876d2b50caa25ea57fcaff1415200687686cb217628bc5108faf09f620042138e569003152c4008a32a1db42ec3658a3325ea28bc5198a2110031944400476d80f201d42e1876c8f6b00fc3da50e993fa282c2cf89ec95ff4a0c66a8afea177039c600c67b1e9a30020a0c14b02823d52073d0d50d96039c85d50e380d2257a86ac6790ac2109c600947109f6010420650c7a9fa28da013c02712d142ee40c8f18a05b327c4c64fe593ca194c4b74f6599822732762c80f1caa200c4038715076e0062720ca0b13b605f44b146d38cf23caa073cfaf0bce039c369891f09f6155c15c82bb1cae10847f246d38da6039a57ac80f15e929ce091906c909b39044eb46d3809e19e42b084270082103460040e781723ebc36886cb0bce3c644078679178215842138c01066e3cac30d84fb09fe02ec0ca85250096051c7aa86d308da431422384d70d5d029605280e68da713b426591f122d916b62d689a1072a272a1ecc6e914e502e605c84fd0da643fc71840b98da643fc7d793e5000e179c27e86d3216a42ec78f92c124aa1b2c05c939319d24aac9b38ec5170225aa05cc6d321fe13f41ec86d1205a02e442684de81731b4c85a90bb21fe13f47d7806f01723eb278fcf1f1e2a01ba577d0051a722bba250cf6529e620621ecc6cb216a1b4c7d786b109421e9c92a90ff218e0f6450593e50f4e288492a89630aa629da1ecd0d5137e26144dd83d921c320c44a743d989fa001c144855907b1435627e808b132229dc2a5828927b5433e501883112b5431e94b8a2e9a17342c450806ea18313f471844a18da642d487f84fd1c6212821ecc9c913760f644db44a18d621282094c12900dd2e965d28e7d138d42fe7738b2ca17b0be464950bb89fa123c2108c6ca16f41b48c98ad8a16b3ebc09586d309fa43fc2c2848f1fdb2dcc15fc2bd057d3de625a83f707ea0534729c25300b9057e293859f02be0f9a645d17722e1290e3c082f3033e416a3e4ca43022d0a2605d85990a3d07ee51787cf21aa057e00389f881a3162c61a40698f92159c04d8ad706660a244fc800709fa2f0403489ad226a1f145f08649074e0adc1778d3301a2071472991e480d30a244fc89950552001c86a8ad706661f2414489f91782284c0038a3101362874076893911f201a4a26897a80d3072417e864f1916071c034815f03f50a2656b833305122f04509428995ae28bc4ca878f0666159c3e48a1d1ef226b46598a310faa0aa41e9809b11f23fb44bd82fd035e0b1c1bc81f38c9e07240f9815f038e01a41444fed8f9228742ed8ad7145e0ccc2b38f79135a26546598a310f1e1f54154809b1b46354c4f44c8b83920bf43278c8a9ef32b5c2b38f79066632ca7bcc04f14261f2450e944d12f6193c56b8333145e1f3c04d8a311ef227a42d69225074e0adc17780d1038a479473d944700dd35362ed8d4c9ef30ccc06c8b2717c12b5ea2689d7145e2b5c4bd87c9143a3de44d681c913ae026c878902513293f7618182a91fb93de64ca8a2f065a275c5038e3713f2001c85840d18026034482d4ef3a8e220623e4d4f30f923de440c47c99de61f246638a1316fe0be419a89ad13ae2654154879112f606bc7a78a2e8f930ccc3e44f799ef23d923e4c5670cda1f227bcca2f101e3cbe4eb8ad7800e27e4503858b0f9e2b5a5c7c66d1ef60a6c069c0d322d5207e7f6932308863cba2afc32d01b2157c3c18b8f0a0d157e196855f1e72295c2228e9d02ea207c3c0947a9d3b342c7bc481f8abe295c2228f3902ea51ec40f82b905763a7279ac31b1e693de67bc853f18dd42960ba94ec81370bac516809b14621e6c3ce879f143a27a44d6866d087a2ba427d80df214a0a6a04dc09b143a1e844f482eb145a1e8c4d6855b000e27e450390b515ea26544eb91b7145d42d6503800713f20bac5168a2f0b16203c4eb876b15af327c4ca409b85d628b433690b70136156c21e8ed715ae281c51789950a0e42d489e923ea16f0bac5168e2901362364a818af281370bac516866d01362bdc4eb80071c8131a651883e718d227a285ac78f000e) (ReplayFast.packedGroup 6 0x1e745878ff8a3c70dc43c7834123c644445ad51e3a266399c0038b65255a1e6c8f1866723f7283c35b8a1aa3c72d9489992ad0f3e2dd43ce8ff90aae1f141968f911eb944ce73383410d0247ec5b291e31ff2155c899828ea3f70dc41a0800716b647de3c79110a3c741743ce91f70b162d6c0978e6706821f6c6d491e2a3ef399c340878f0d6241cc59086e3274a204c83251f59faa443471251eda0ae162c733834110ce445c3ed9378a0631e749564e2b8c9240c48864b7f8f4e38ac5bf833523d947ce80e8b5a9c570cb48f64b7f9e0a311c5bf8a0f1cce2dd48f981c90666404c71593eb16c938ae4e88b7523fa40925bfca0f01da1e8c3cd8e2b16ca2dfc73351f3988e399c8f98b6516ff20345bf51f3988e399c7e3923aa3e3318482b51eda886399a8bec3b722f9479e736909701bd47967368039052a1d5a8edca590a89472619491c881a729642a2854101ae034c7694a598efe29642834d99888611146cc51d19cda1d628e4c0d914ea45348dac443024d415e82b8a00a2f31af435b88aca0bb149c2d291d320af1adc5024ff993ce1adc4f14fd5a0ba3f547fc923f1e0a415c80950d590263c2a82ecff91faa48fc4bf899920af0c5c7e38c4687630ebc1d8800ca07702fc4f68a0b25ea31ea7fccfd505f248fc81d897f1ff2276a81dcfd505f248fc782903b1ff2274281dcf051faa0be491f86b713aa3fe618e9443188d3f567fc8f051eba0c6c9d28fd516ea3fe47ae8f050642311ca1b923ea02752644c74ff992fe258c18a89989fab3f544bf830912c53f5678283091ebb257435b89589e7f2044382875509960d32749c66909d21d52640c8110e0a32022e4c7050cbe3d74408825b0b9238526f3c7af1465344e689816b0025344e9b2816b002933de36b919e8def2d7c37b901299372cdc1774c738ce203d2636c66501e9304e3368c9b19ed2df60d3914291b7156c21e88db00820cc4802496b9e9a4322064c0c912d526d62ce8c40836717b478f40c981922ef443380c9036626d402089c38cc21584213847308ee10ec16241b38366219c4e141b3937a26144e386bf0f1e471c0d987e2839f069c0e749b5819215940d9896b1dda0ccc4098835138e471c94f917892d726140d989b5138e471c64f41b38ac206cc4ce89bb12d6270c4e3858b137213f406489850cce16243df851f102602b456289b4836726ec4b589c3138e162c4dc80c90cce16240d985571ab6412c2af88c325c2078c60a9386836725ac4e180c90cce541c4da89bb138e162c4dc8007139216244db879d16fa271c06489850bca17b44de81b313812df627e86670f0a049c636805716fa1014205851b1faa18fc78586e31026304a636c4fd1a2610146b9851b18af15945e94b7d89fa02cc636857f08063b4a4b5cb7d12d627225bec9bb000e26e42c589c692d7271c5be89bb0b1626e427e896b0e5216242b08e310a3626f47fc8415130a196462b4b7d96fa26d40648bbd866238a25bec7ef0e5203241e98a958cda3cfa0e3c193037904d633685030535032606481c7026a2a1e1938bc0937f19e45ac4135936a26ec0e381350192013c2b08f19084e19e44a7804108ee11cc0be84dd09920b143a58b590efe17ac31d8e311f4e162444cc59d0ba50b16213922709da2d6430f805b2075071e4df813512d6071c4e18653133a03244c282c513922a6c4da90d520b90b164c2800713720b1440789c713761e3c1ecd37722210b1678c80c8838f2efc4c280c9137e04d44b5899d03921e8c0e388131e31071e4ce89b5177a409209ac0c90cf644d416289b70aae04d44e18a99051e272209ac135130a271c3c7833126ee471c89a89bf038e001c4dc91111375071e4ce87a3038d0b1689a8135066a253c19889b5133a26ec43289c9000e29244dc41c787b2272209acbc1019326ec0648bbf138626f40648007236a26e2064c9bb058a04d44db89bd152a471c4df89c90b4a2df44b580c90a9e253c8ed8a86819326fc4ce89b7139216948e3879b038e03247e38a86819307244db88991232253c5fc830901920b5a5bec561133a26dc4e380cb1bcd0b1654a88670ac247241628e9313710b164df89c709fa26d44de864f03de261482b9377061e235463982c4826b2a542ab813513722df494e8e92a39325ac76ec32b17153a4e4e389bb0b1626f43c691c726f12df64de8a95139226fc147896b0c9e3a4a147cb7d051d3a4e4ce89bf13921e6c4de81c91d26167445791369d2726fc4ce81c90aae13ec4e4879b137a3a4c05f88af0a893a4e54a89bf1392471c4ce81c90aae1e6c54388130f86357417c82d6950f3a4c4e44135937a2a548e389c9137e04d44ce8a8712d6193c0e4867f0aae1e6c3df88130c0e10ac9439136950f27248e4828f9b521d1454341358aae2a5409a8681226504d64de89c70f1a26fc4e485db12d6193c09a89c10d6e0a3c69b904a851f1adc3c6909c826b155c54a81350be6123c961859921fe3aac76e86eb25c2038456f413589f6261478a8557152a471c4e38fc1024e037c56f905b0b6e4b8419386eb136a29bc3a086b1026a19fc8258d5b08923dd43ac828f00b92a568e889be90cb2a5443251db9f8e474696789c6a3930cd44df80070aca2e2c2b280070196271c04392cea38f271c5d280071ca1470618f8a50a36f076c15d82f6a36b)) (q (ReplayFast.packedGroup 6 0x3247fc9109056e41f438f852f25c20ee411383651a4a211212fc0ed1cce1c34623907d052a4e945df8b6520ae05f412f82810b3a16845ad90130a5f22cc46142818e1a311c82b85d10b12162c6ad904b27ba2d6a12fc295274a1c346238b3d20ae05f47fc852f1bea1c346238e67177e415c14a93a516ca3fe412f8b75226a19fc2b0901306ee03b40208f0500721ac423a906909ae1d641408902967b1c346238e670ac22cf243bccef283e1224006470d852a4e943868b65000e2d6c82b858b202e327c8094399873221da43dc55d0a0e36b2386c295274a21ec3868b2c90f70b8443d864d0f4e2fc427d91d497e3152c01c82e10c9a284488687a7052a39848ea8bf1065236b25f8c295274a0b845f88b74968710d4799487b852a4e94473870d8626404a297ce67101a41745b24295a0260a546238e6710260b8401c867f1f8e2efc2b08c752a0e3d746a280cb1ff22dd47828fd507df03149f641f38f360aa40d781f2852b0a5401c82e10e1a19348758e67221a0a7432483ef1ff247145b2878710f62dd403983e30aba375c01f832f00f201d4441821b00d6357c8a590fb163a0e6c297836113824d9459dc0b7022d270621a8419089921ee01c870d221a19241f78ff905c2399c43d891b0292404a48dc3230aba00fc15c87b318a2141c0c18f391daa003243dc2e10e1a193401c910d0c920fbc7fc87a71cce152c730803f1e7a1ecc6288ed502d221ea386c3ef1ff20a545b290570f0e399c473921d1faa152c2a986831eba00fc809830116ea3cf462887b31daa173e0b4800c87df415c2a69423052a2d9482e82e10c9a50fa14ad0570f0e00e473386b1000e20445ad858b052a3fe42a6859f243a3c7471542959cce0a545db881120ae1e1c01c86b107de38ac90e92b50aa63f547ae829d0d063cf41f143ef9cce0a5440884e9076a201a14ad057000e2d6c2c58e67102200e435883ef09ba173c7fc8cef052a1c343ab868323e9173e2ce854d0b9d0fbe82b8e67102200e43588e2b240233bc7fc854d28450fa62c78df085c347ec01cc2e116ea399c1f4870516ca1e7c3718039188e199c83e87f10fe647f44098b0f20ba3fe21f4c039188e0b845ba8e6707d22d941f78813274a415c8f98e670072311c33383ef20ae204c9d283e916ca0b845ba891b04be3fe42ab87c5025e0cda4dec1330155246e01c8c471cce0fbc82b83e916ca0b8440991fd274a2dd43cf866720fa2d2495680c904be40743fa8ff916b616741319097226e473c09982708fb715945a14755866e3c2a1f7c0391dfa311a1f4ce670072311c33386b1101a1d5482b830d019244cc809430d901a1a4426585328073415c01c93a505c22dd46528e670aa615344de8f5d1ff2369473640398072415c18685530a9a3d746d28ff8861b399c01c80770fb60b845ba8b2d1faa0c3405a8f5c80730b8401c8ff91382404a01ccb3b0072399c73686b10fb6415c4de83ef16ca0fa45ad82e1088a2e6c32285f103ca246c8f64b3b9cce39b435887db20ae26f41f78b6507d22d6c14a87591237137448d49bd9cce154c2a68f5d1dd23fe21f7c8111e7e47921f4c2e10d62399c3ed800707d214bc1f78ff916ea2d941cd8e6d05d610f432281c5137a3f5459d49bd9cda0a7401b875909d200e21f7cb6520ae2e245ba43e98d62399c3ed8e6d07de0ea401c84e907d23a4a1f7c6b11cce1f6c73682e1202627047fc9097137a0afc1af8d7b09d60fba4e0cb750602392a4dece6d212e04cc2f88b9b174d1f6e733866b1faa1924712452f93821adc4de45138b16347a238c5891a3d0f1661280df05da17bc32342e19aaa42f47fc82e1188e3f5472542e19cce0b84274843b1aaa19a478380410ac211d2170c2e11cce10dc3348e6f0e0a2d9437190bd23e23fe2170ce670cd2144c1708e6d2a0a0032170c2e11eba404c1e28471188e20c482b4471819244cc82b43c59cce19a461183bb22410b86733847105c2049c85e8ff920260f141788325065a311c9d28ad520ad0f163ed90bd1ff2399c334838b20ae14bc1e28b3116c914be736806b0c890b8609382e128fe0bc2170c6691846049c17082f703c6448401c42e185c20eec5b345138a5e42f47fc8d551faa3c1c82b8513188d14be21590bd1ff235547ea8f5d0a5e324c623452fa17a3fe482b854f1cce404c89980c9177e2d943ce905d1bd62d6c27e91cf026640dc8334471a17a399c3348471085610ec21b912d1eba002c05f8ff920ae24ac2a791e716b6167c278852ea3cf13f4833512d81aa2e9c9634e4ba0ae144e2a68b2c88e342f47fc8d551faa399c3348c2308e2035401a8f5d0bde190c17290570a9e2cb47148c4688e3399c3348c231aaa39b475286451cde1e040f182ed258e4d9401c804128be404c27487db08e211d472593a50a26415c7e19109993e162c5ad4e4baa0e228c7258c46a17b399c334843d18462bcc07091e687d30fa43ac4d559cce1ac40ed82bb221242f47fc80e1235a10f417b877f1aa942f673386b124120cac6238329217a3d72884d20906460cac0ed91090cd2003473682930eae218440b85c3225948260ed9109057619a46ca914d02e20034736826f294200dc2298758a3db399c14e86b10d061d628f1c5b70b660032899ce670cfe44cc00391ed16b544ce89991e3274a399c4098b65255a) (ReplayFast.packedGroup 6 0x3db415a8f9c991322e4536834901363ccc6448cf393fe32dc4e64c898dc63bf452f8cf3101e32244e84cf3978a372a661c98112da32de4078efc94db22e406d83491e661b8c83e8a6d131a29c452f8a0094db29b400388b901b60d2479986e320fa297c91f9117196e29c482f4cb7a22e372c4f94bd7800e29245eb89f6988b1ad46e5895496db01e403a85c32a1929b61e98a95069122e61a480db013629b445c8a291c5244d489c897f13321d0c6bb8a1694db001c51b48b9917213c44fe48b98dc63ccc1a488b914bf42cc512c561227a109c09b8193177522e651480ef21d2282c2b088b90a9e258c491926a917326c4935944d1d8d22d683e817a8ddf27844d2940913191b9e30d837b83263caa077c3491e6603bc1bd83270666236a077c3490dc603bc3bf8f9281df0d2437188270dce0d2437180ef08d629b2077c6e7000e48fc07780db1c4e5382373cf330dcb206458740ef813628ac83e8a29000e3a5407743499e5e3d2406d86e501363cfc003834920ba41f464f46e58136036c79f800706921b8c1228f3901910dee7998b1486932b1c74a858b0dca27d20bdcc9f188a3a52077c993193e275206dcf33013628c406d8a2f132a1e3c00389f9140e162c661880f161d036e00389f9140e438c4f4884d15ee40c204dc17b013628ba060c04111b1026e0bd8f3306921fbc0778f6b1f2a03044f483e71f3a38a4871854f01361b8c17c8327135a031462580db0a6903063f78f3301de3dac7ca817b144a438c49c88b911f22c5417c8327135a3e7415480c100cd03be3f78f9d07a605ec3f78f33109a206452f80ef0f8105ee3f78f3302f637142b287bf066620620bdc6e7140a1fbc7ce8ee316da3dac3738a29116a23d437783491e661b8c833897900820c5483c86d9247e3db432c81af1c5e32dc064837b06f2158446c8c1313ce16942a7817b0b123a5477e8e2907ca158427e91cf037e1c7c88d81e50c821e04679507993860d22833c7ef1dc62db47b58bbd06912db63f78f9d0dce2db44bc945d14512db63f783d310321b9c79981ef161e1f044f3886516d941764eb89d50dca274a81bd0e313f2281c4f49031949226b280ec98b129629244c150139aee261a7fcca4913613f566e58a009f6f3edc4f04f5da2be2802713d29f1c4e3d74934858b13e635dc4c54f7b939a162c4ed4f5da53e2f5c9344f3fa682288a79ccbdb1e913cce799866d069228c45038f2f000e27e42c58679279248fc83e87e29e6719e43368f2f06923ce45158a11000e3ccc4fb4f398cf219b479783490dca288c507800713ea3cce3c98ac69e5f288451786e51451345e15b8d1d1a2d3c769c58a209e23481c95a4f0b8f1a274c7ee89a89a2f13f46998f15155e04cc62685851f8600349448d169e0b19847884ef595ca0322770c66f0a0617b408e86fd1736478c940800c9c371bf43544c698bf21e9c75c864d1cfe288a558cab126e216042c284d100192ac60988ab0979f1e0c28d4ad18ce22f3a52fc007146213f44eb81fb21c6281c5688d33135a297c6348ef1107d2b4650381fb13ae438c03487811dc22b4470d4ee183f622cc0348adb09fa3d4270dc4fd11662afc7e185851ab6148c49585c323fe1782568c37715b650a45544a5b95b62aa2077cf2f01920aac3c789d721c60be404d8a3100063f7c19589ad14be03bc5f6460d930e179c52d89d920fa17ac2f4877f0a36148472b809d0c1a2b4433c861e95a31e04358804b096a01744ed824d06c62b42306ca5b13b217a42f5877f0a4202dc3a2809d1cae261c2f38781034e18343e283370376276c1c48ae520e2032252dc5e513a61dfc4cf8ee1130e28fc1548a5b0c9219444eb84270a42395c05686db1ca6187a52dc99f0f4e261c1548a3f1dc217944e985eb0bd21dfc2ec84270a36148472b80ad016e296c0e281c912da386c729c1a70595386e33e82250c3e12d47294a5b9dc225443a28e1b133e1e8c52d8d549dc31e2c4c34dbf8b3e16946df4743884e19e42b0847708e6132416246c38fde39dc3cf899f2916157c02086671e86155c36182e595e610f423a82e50e86191275ed06d1da253c40988ebc9d273cac30d861703261ce46754e6f857e137a733c4210c39392e7bd855d01ae3b842a04e33900620141df8cee9c571e7c0324b838fde2e0a6fac61b0c3e17ac2f486db0dae0dfc03790709be3455c0ea84e29b4b327c4cd4d5597a622fc8874d25829e0d82649c24d06c12e0e4c88b831305314644f80c8983302a460c4bf18072022a5bfd29f16ca03243f7935916fe4614818898896ff1fbc77a939e96eb19bc5a84b6581364d9a59ec5ed056e34cc028813717a208dc6818fb1001a46f463745cb8bde037a140c9a71356172c14048c388562d522e5c8131dfa204c4d485cb0c9e25a42b08da08b9726a44d28bbf136621442e54845a0f2201a140c99f20fa00e414041a98d0206a22e5d3b3134114be2c58c1685c341f401c94451f8e267ca2180ed14de38ca140ca6f1305097e53780399cce1c34623825f1eba00e4a228b7480731c34623803904be3d745bf878d052a4e948098fdd289a3c1212fce670e1a311c12f8bbf16c9097e809825f20ae0a549d2828120fa00e43c783770fce172c8954281852a4e943868c4704be152c809911705c21e6c3f780ed20fa44d482b80650a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c89a883c822304442b78add21fe063e0dd8fb28223001c97c8a350222260456e818f25692b7600392f9146e1624624456f800e04442b786610cbe199451a92f914622e044c0477b82660d8a3a8c0070ea228da2b7c00701ea15bc41e4751800e1d442f3877b107a166415a86db21fe06ec2138d608ef7001c3a885eb0bd21dfc0888a35165a152c506855312ca109c77a47518ef6001c3a88a2315ba2bbc15a90ff017206ec88a4aef800e28c40888a3525f2295256ec0071462044441e8981146a4be45c0477b99ee43fa3a8c007136604442f2877b13ba1d447f2865f146e266c15483770b322df456e4751800e20f42f2867b15de43fc2cc875095df001c41e856115dd31260039002907736a441e477b8ef6197c2f290ff0b322b740dd8c488ef7001c41d877b0b9d20ee003899b107620f451a878b13023864518865d2591386641d8c49800e20f46248a350bca386490f50038d6202e490287e29c3343fc2cc94b10dae0df456e8421280637861248133057e0d8a41dc5e5000e199487f8599169206ec56e85ce8223001c4cd9003022226cc95382ff05f628d44b289dd0cf63f9a088c0071336400c08883eb13ba4d441888a35010e25921f5c66510750446003899b200615bc088815121fe14640dd83eb0db6187a2b7c67b01e90fae08880071336400c2e785151a850446003811101720fac51a82b50b321b6a1f5c111000e266c05c86b1240a28dc3c593208223001c4cd9003022244540dd90fe8223001c4cd900305f2179c0888a351bc20ad42b28e1912c904462f585e90bca1e043bf800713360be43d39351254e0c6407a89650ade02ac17882f302523ecc003899b20060be40dd81fd0402017408885cf07d61d7a801c83d13020c5c51a4f539d36400c7a985849893197c07a4aad82622ab2071cc4115e605cc07145cf9fca28c41268a350cae17e497c8a0d284629442a58553068e25944cd92c9062e3cf406c8c7d130210e401f8c491762173a126ca3725f228d45188a19049a1ac495985e7035a2f24511898114aa0c5c4cd4d7397a206f2665c3a91946121c1ba483b857645c2126ca19049a109c5068a3725f2406a126ca19084e4be451a8a310b12320c27e8d730a36404c41d80b920be40c436e87810bd217ac12c824d199602741b1483b89fa146c2a5883aa0bf28642138589190613f428d85631ae612a456d90dca0bb02cc2e1857ea063185ca5886dca037372c3f189ff238a404c2f380b90c2d404e33180f4907706b441d4fe593ba28d45188a0d13364d443c58a550f5e4ad45288ad51446152c3248a19001217948644f9586264ad273cce9b02a6053c73c848f01553c9e9ce937505e13bd605b85209d9b005c2fa8b90999704dc28a8ccb013a3f0c2494e5d84aa053c02e4cd5824e1e125e5c5e7137d2bc60db81bb00ba04a493942298e061aa411491be8b5b16b43f84a41a1be3b3452085a119aa10044fa4a4193f21684503429b853610f46118506945719e407385e7145516b63f985ad166528ae30c88ff0c2e2f2c356483d907a0d244cd8a2b10ce2772515c83d146e19e421382cd20fa28aa41ec9811432266c0d78f2714463e544ee830f148219fc51b8af12822010441e8e5d1de920f651b907d1079397633f9411133615843df81af0f2239747cec2b7148e11dc56d84e9155231341dd800c9483266c7938a4114453e5651b899b0ac224fc5188f272406288a797d2eb0b2e345a793cf27146e42b47938a3713ba266c50c8f2f09fa320c86c91449e5f19b47978499086e17b47938a37133626044ee830f143206bc77a8f6d857e1e127b5c66d09f60a6a79cc1c51fdd3cbe54a8f278cda3f9c4338965056a26044cd8315143228dc71780c90ac238a477e83e507da36e409b82b50bda19b46098d7f1de71e1421b82be9d8f17b465c4e95a76a34fa578c3d315e226ca743c2a92285389e59080c899e702dc28f4b259a660adc73d8137046e2e4480c8b24998705b40094c89953e3d52520c9811462290450c4bd7856e32e2578c9dd146e260450c81af15e12e4635486ad09a61242592ce23147529b6759872494770d741dd83b9001928ae64f85892182320a45ccd8f0fe121a67f28a3a86933c64779877a856b0ad41a4877b9e322f0440c833100821d0a1a4ca2b146228dc35a8a0d14322f143c98c1713fe162427e9089130219642b0851b082a3a1a15ac2b51de63c6215ac2b5146e41f443494f31e4d0ad651b8a0d14620cd45e08a19211203be3c989fe81b719e42138b150216406a04dc0ef056a27b407782b513c2026c4f780db06923ccc371800713be279c83e8a5f1a0a372215ac3490ef62a541a48bbd05691dee53682b511720d2406d8f330dc6001c1f08c450ef6268c2c58b908ef71b8c799834911720ad45928c45066a001c06d8a6d01362f5c3bd8dcb19e5311652f929e97af001c83e8c4517ae162c0bd898a988b31144ae4b259c520d22536c2b511720d2406d8a6d1f290f861f0832b05763652536c0071636273c45a898c856b22e41a48a6d0ef60ad47ca8cb7139d1dee1a480db01363ccc37186b125661ad491f89d51e261dec4078b24856b3ccc04d80db069229b466182b5191228ac57b89d499131b8c7148a5f064e404c4e842b594da0d2404d8f330dc6322400389b313ba38a42b08a5f1fce) (ReplayFast.packedGroup 6 0x7bc0fc894506f62ea20fcc4a50a9607e449444a5928244f409b819304b61b8c630892884730114031804700c2010c02f81bf126a244411c893d128215c44968239127a244418b878b170224e432f8342893b1e2c5cc4239928206fc488804500c6011c030804300be24d411c8383123a020c04288671272107e04d873087bb06fc1c1891d05f20bf418a89151212157c49089291fce023484d8f3318c225121c1c377061e506a11cc06300c2017c02380430d6245e42f2849c83e300e43f141c394be1c3c1a441bf9282020c031806100be011c0218085008a070c49c81bf115a1afc32c8734837f06fc4a089110f1e0e0c2f681f106ce186435880b91d8624920f8c1f1038624e40df83830bda020c04282390c321b8c3588730847306fc1c185ed0c3202e474086ae83e324444a083830bda020c04082390c8207c41ee4239837e0e0c2f68e0083e317b41c194f9037e07bc0cd81e503e208bc8d282390e221a5c6af861f025a048c20f42398bda18fc11c8faf00de048c220800c8473187c3538403094a04cc86241f18336453c11c41c3837e2444031806100be011c02180451eb622b41c181c3038a30520e1c1af010601fc0f8830f062e0c5448e893d1f8e24220dfc5ed03de018c030805f008e010c02288ff0ade22b40df81c30326095c4048e1b127120264a083830bda020c04286bf0cb22024320456f9282244404180810ade0f7648e8377061e0f72373c6cb079115be0f788ff12220e0c2b786e7059a24e2373c91103de23fc2b78941070617b4041808517ea24f478286e70d62190437187308adf18544a085ed03de312400380ef150a13f42b78f6d122a24643cf90ee989317b435486ad0e223faa5fac78f17330c5c5c04a0d95764ad242ac911062e21521c1c383141a2aee18b891087070e0c506c66d12792026371872e87070114023805f00c2018c021866314fa22b2114ca37251a0d3a077c0cb146a08a42f385ed1432288c0778965113a2832077c2290bea0e0c07787b7016e2e62114cabb070603bc0658a350f0e08a44048a19178a4ad496482f909fa2fac1d888a0901306dc88a422993360e0c0658a350f0e08a4404896506322fd495a480981de0e0c74d8beb15761edc0658a350f0e20244f78c4914322f149648127076243e2624c38304524452404c2290706032c51a878710122fd65e28aef1431202629380cb101228d25e2cc690cae28c2114c0cb0b9e0e0c0778e9b17d6266c55d87b7019628d43c3829d178a015c0dd8255045228640068c692512341c9d192b4978b0704065883c9577032c2e789810706032c51a8abb0bda1bf4354899b11fe2ab432486191d712aee4c080cb146a288c32a899b155b1e1c9dd40ef81de0dd455689c9019628d41758e7f25552ab60888a19019628d41ba80ef13920bac07a92ab019628d463480cb146a1e1c4cd8e25254e0c6490e896512360d1a1efc5ed1fe50e0e35880ef17e90dd606585ce81df2ab40658a3501de1ac405c8a1906ea1e0c15b82bf254e123c1c185890b0a04ac6fc8a5114610e0e065838314690dd607783750efe17cc2fa86990d3604cca59858486eb03bc3588aad019628d43c38375046a0ea46e3835c86eb03bc06583df06ea1b342e743df95763a6c1d59187091a0f7c54b86af06960d645d0d0ff15610f7e07780cb07be173a55dc0ef019608dc55d8ad917421bac2e74ba187564f0255dc695091a3a8c7684aada1b2471473e80cb09fa03bc2e78df90b3204ac1bf8c4881df2ab42f985f502662aec07790dd21fe35ec8944abb8be617d409987810d4a121c6bd8362955b2aec6658ba1090e12346bd8aad00192e865e88e9495770afc15e848f1d2920f62f380b920262d6215ad0ff20b903be5e88d3e819720f42b080cb01de19bc8028d390f7d03be06582b5107a03bc6008a1881df032c5188a0d146e03bc0658a31146e1afc2fc8bc51446192c2ed8561007613f45d040cb907a15840658e0d0ac22aec641803b20fd33de9ee851e95772aec641cc8321b220f42b080cb13ba369451b4abb907a158406589dd141a00ec27e851f157627249618487091e33dc4b2817d133620f489a8bed136533de0658289016e0e046fc805d053237ea55dc561107a032c55d8e0d12c92aee01d8d170ac213f428f89b3107a158406589dd060a02b451b899b0f1e2aea624c5851562123c15f4bf39d923c14a2d86b1240a29ba5bec4c71fd52bbe2f3911495bb53ec852450d8842143466a483b900a547438a892a8adf179c78f43c98bda386a0d4c00711c9028e1548d688077001c01d8111107a1624051818d866204262b08db4814728645188a3713ba1afc660899a8077001c41e86810ade044427e90ff0b3200ec09786fd10762d243678f090bda2a5c7538cc91b1a0634821878529ee15dc00c80a3079100ee003859909fa04445e28a370ade26cc41e858924b6158406589dd03520be419a899b06ee1d4401d89ef02122e943f3410986ee001c87f8589057e06641c583cb079e2fcc3f380bf20fa042456f4199a1fe21747a58b4515bd00ee27e85990ac2001c41e856f21fe06a419a87510196277451b8a0d12ca05f417c82990d0226cc293854f018a3ef4a5c89c907160afc3c28f4b026606640cf803b042d1d4620c8bd30a4106a600381a9107904463a881110adf)) (q (ReplayFast.packedGroup 6 0x2022485c62d11e9242618982eb1851206e18588fd06260bac61483d30fde0c2c40d88fd062633f4476852d0012242433b890b11ea2dcc1668421024d242e01780310c59242618588fd0f162d84467430b805e0c2c4768909120a242c6c188f89217234c484830b11da204c46e89050f3600bc01886070f3614b4470802d0c92193c4678b150656293c46b4909861623b4003880d11ca2404474879311f1092e54f823704950c2e469830b120a001c40788e510e324044748e3711b90c2e185890111a61e3c3cd87ef119e14b44708621005e00c443888f90ce60194064862d11ea42ec1668f1711fe179c35486ad0e0210147f585031fd921c63cd802f006221c2456c00711ca162c47448718dd25032185c8d30a5a238443889050f3619ec2ab8b151a860c2a438c901000e203c47288e911ba1f3c2c58537993e234a296c52d11ca13c43d0802d006214dc2cf88e88a5b1e840168031000e241429688fd11d21534485484991da19343034797805e00c432893988a5b001c48288e90b4a14b43d0802d006214dc29a87750a9e232ca0888d70f2e3f1c19988f91782240420088ec8f2f241441f88dc8a5b1e8401780310c921e5c296867911f914b631087a701ea2394278802d006214b47b447978c0e23b2296c54d11d1107e3bf83ef8bd617a477a430b85f230a20fcce510fba27f2042d21d256a4dcc72640819dd6263203fc237045e04b4091848500b901ee03a807714763e92031c68320c9018644194bf0d51017e5a485ed0e1e2dd402f800700c630bc031866f0e1e17b45ba8641038a017c003806113be268c6e7898a80c3018c3878b1b0bda2dd402f8061040e267c4d289a10b1634d2030c0631636017c03089cf1492272a030c0630cde1c3c2f68641038a017c182806113c203143d28c4b13190186031866f0e1e17b45ba863f0856017c00380610b1629243378989188a2f62031c66f0e1e2c6c2f68b750c7e10ac02f800700c225444ab895512c6162c64f894a80c301844aa87cf12c5018603089ed141643a44d880c50a9e3282030c7750ed61f3c43689df12aa153c296405f8bda1c3c7c9404799de1e5a00dc043003600ac5454043808e2424021893d00fe5134486404780be24840408085008e24a202fc94100be244417c81f900fe243402194a51279017e03f890d0086368c49e404787de44fa022c33100f5010e022804700be01840318043061622b448a864d126224a43c48849124210f4324807f121a15540698871083d2456022804700be01840318043061622b43c489148e67179c5e4430b861624443c587af00fe243439989310a96211a48cc507087a392a48ac30b25691cce488878b122a1ccc49c4915925201fc4868677010202144a08787109224840048555084e413452285210bd617a42c48e83161a174a458c555084e3d3472b487b8efe141c0c9861890ab17c477a48498a9a107a423cf4d227920264e090c9084e17ac77a47359e9a2912398c29d0e611cce1858a548e630cbc6e6472f80de0172384c2bb2a3118562a584191c39172606c90f915d23cf42b7c4d50761107e18587ae87df167c2d28d3a86170c2c48e831312210f763e987f486870ae443d430b92820d0c49c892905f201fc486891106320c044848915061642142a5854d1242036415c850714ae00fc21a8b3a86f733bc8194343928224441808915063224243c58929068625141bd892912220c644848301122a3bec03f890d0d0601fc486854d123624821bdc59d0b4a21221a1c07f121a0a743f78811233234ec1b3858b19990c2e03f890d0cae194449683eb126108e614b81d3268907d60938419179d020e15b911c80ff020c49e89110f16017c030804500c6010c023807f1162195450641bf89f6159479e8c9702d21c72041c941122215840df893903ea24b433c805f00c201140318043008e01fc45886530472069c49c8083010a1cd439986b11f1e026a11cc1bf127207d4496867900be018402280630086011c03f88b10ca6211c17c87c483eb017c030804500c6010c023807f1a2222c20dfc37b123a244402f8061008a018c021804700fe22c433f8fc72276541c4848c1d124247341f7891480ff244403f891d047207d44a0407f92220114031804700c2010c02f81bf126a0c2c49e807f115a15c44a0407f87ba24e4488830b127a1e2c175807f0f0207bc32f8343032e3cac30a841b057e049c48c85c9000625121eec911061624f43c5823917010c2e0228063008e0184021805f037e24d41ee88671272026c041808506150f7643381ef29e6010449c86590e8624b2185c30b0e5d0e0e20c851a86171ad44a0423992222aec49e83dd128101fe022804700be0184031804300fe22b411c893d0cb6215211cc045008e017c0308063008601fc4568239034e0c2c423865912723bf44a08813123a0dee1c1891086170be471441f9923a07d61bb941a80ff07bc11c830b00fe198c2f28ea50c8639b43828709128a38540fa81f9124107d60708ae880ff198c2f281a700fe24f4512864280ff24e433185e50cba020c03f8643038a07d2185c37b127206fc0418085035a1ac4185841f12790c2e1bd8939087608e40d3865d010601fc42381f505f20c2c18e81c5122a24741d882ee894b198c77e8a5f0e7206b21bdc5e5084e10f449086630472) (ReplayFast.packedGroup 6 0x20e2411c02b008620a240dc043106d012602180489013010c4114797808620ba00fc02b003d019e021802b00cd1d6e3758eaa8c5b437c83788bb10ca418a314c8651295184e184897712ea10044bd45cb939e36fc4e545c99ad228822ddc99112ee3c2c510418b8316389229bc75b233a0a7a29ac80506ca05bc819446d8d0611b2289c6af09a24052277c5ef0be242820fcc1f9238d011e4089053008d0c76689854485bf15746b2843d11d615142f893e6854309ac15042b38f4e1ec416f897b116e284a151c7a70f5e29f48ea413594a22862018c96f170227a2016c7cb1a5100ae01682f90056237409a88fd056623c4469831706020c6446788d7119619c401f82bb07d6076c68c85c911f500b64748031119e04d447e89010f0e1ebc2a9802d119500c6151813511fa24043c3865b11da00c47d488e8854704d447e8e251201011e5db800c806304d447e800911c20acc47885e50cc64132016c13511fa0acc478854d005900be1838b80805700ac469402d83522382015c13511fa242409a88fd00560c4c469402b856623c4018813703c204d447e80090efe00b448283d3005e00ac023855111962ea447c82a3119e197461e42a38ce200fc19482a2808f00c409a88fd09de0024175882a8063011c01888e0808f00b4482831d026a23f4474804717ba232a023c2b311e2156479e8b11008d0c7609a831d11f900b6474813511fa00c400488e1056623c401685531efe232a016c513119e00ac01685351e6a232a29ac13511fa00c400488e105663dfc4784031826a23f417588e90a9a00c2289c2b311e2144c33285351196472447088d311d204d456a88fc8a6b04d447e831f11a61e2c3cb451391da04d447e8789056623c40ed86710576144c29a843b086e14dc2dd88cb06523c9c96385c98be22cda2ddc8e1026a23f418f8c908a6f144c47082b311e20aec09a88fd229a234c19488cb0aa22dc229ac2b311e219c40ed813511fa190c61186450bda17bc37188f50fa614d456991b68a6b04d447e82b311e200d49638e6d1196470447c4513856623c433881db15e610f42898aea8a5b10f43388323235a29d4289cc230b950d0e1918a5286172f947369168853710f42f288270cc61c64321917f29b906a6338843d0aba034a09ac1a911ba0acc4788cb711a606a446e813511c20acc478866d005e219c2b08fe71826232c6e788d6835304d4470802f005a0a6c46b87a511a60aa417d82d6806300b4018853518f616940d4429b856623c4336813511c200ac01691352822233c46588e90a9e3cd20d4c1a9120904d615988f11e86155c14d8901056623c418588f9101a204c48288dd11a61f2c1a188e5026a233c09788b31dc104d640689051026237415988f111a60d0c47285030cce07bc21e8b15026a2e3c2a285ef0be2037c19b43438a2623a2185c729056623c418588dd101e0c8633694f31826236a185c29b11da240435f87290f1a23a41e98819000e372c472429b86160acc47886610bca0a6a185c90111ae0c8417c88d3061624143cf8c2886170acc478862f11d20d0c47288d30f1e23e4185887d1bba23d2185c8ad068623943e7830a86870acc47885e502690c8615988f10ab620d2185c53711b90ace29688e106160acc79088ed0642233c327834305f222544694343856614b4470830b16250c861598321061614b447087a31b7a235a190c2b3061614b44708321068623b43279481119d0d0e29688e105660c2c79043218a5a2384159830b0c52176c79088ec856723f4159831d8f16234a159c8fd05d60c2c29688e10566241419085c911960c741a185471852234a2a3cbb30b7633ba1a1c3430c5a233a1a1c52d11c20c2c1a1854711ad0d0e06c861317650c762e488cb11fa14b447088dd10120be4183831d11ae0d0c46748098b92232c47e8cfd11da14b447087af10124ad22e4c8fd0b921e5e71088e88b930c64469432191f20c8446585c914ed0c8619088cf21e218b618b88d2864323e4328852d11c215741598905256a0be419088d701b20ae428385431b5a184e5d88cee8643151c95a42b38566235c19085478602234a190c02f0566235c175802d1896234a159c3210a5a238415980d90f2e1e0c28382b9119e1954309862d05f20bcc2a3852d11c2141c0178c0b09a2136447a8ad922810ae619482b88f2f0acc29688e10aba295c21a8439024e18b4467832921f20ec46d6462d86420acc29688e10c260be418e8f2907622372190c2b30a5a23842a58321001231f42138435191e3bd2190c2eb005e00c442442b391960acc46783210b92184a159c8cb0a5a00bc01888d3063233f45b888ed0a9619f4159890a8b93154c474430b91a60c2c47e862d120a001c47285c90ca223e440888708b930c2c47e878b0b923e5446e45c98c5a241418588fd0f1614b447088e9256a20c42e48301062e232c46b88cf076646cc09345c991d20c2c47e878b0a5a238495a883106020c5c46588d70b92233a316c30b11fa1e2c29688e1005e00c440d88dd121a0be418c8301062e232c46b88cf0572141c31688f50f2e23e448e86491235247618588fd05d600bc018921d0c0e152c476867d22911e5e1758796922b31f42e48911886a049a486c8e9061623f467e88ed0f1614b447088310f5e4ad446588098a96192432a88cf0012))) (q (q (ReplayFast.packedGroup 6 0x24c62b083da8ecf1d9c3c7894b126226223b2c7651fc6283c3c68a2091bb264c7a49212906f1d8c46e8b830f2220da47ec0c925360e3c47e49358efe3d42498ceeb11e50f3695f83cc8c5b109c5e08e310cf210342928f4d0c5924b63bf8b5892533fdc2e349259782248689c8742923b049c17b491b86ce3c92486c5bd283d242e2f492c71485242603c870b2071241602d8ce2920302e457748fd8f22261a47dc3bd20b22d3a47cc5ed11d923d6505878f131923c64fe878f131523b638886ae91d325d43c8896691cb262c3c889f282bf057c4f448e180f21e145358d8491bb269c3c889828c5318a44c348d789f64132469c41911ed232e04d87f0912b108409b8f6c8c53260c31489889107255c4f089a5018a29a2437c5c3001a2ebc40348238842335206dc0db0e851cb62f7952c8e471c8c32c8e2c8e4725ec3278a1c8d1f280444a8a490196001c4f9462d82160102107c427096a12b41078fb287b72a641ed456b8ac2211a25ec5e51d25070e2f28b590386507224bc3c3160511ee09b851a84872e6c73690870019058633a8fb2827f17d435640018ca200043e986e90f3612f43f840018f3630ac328862d0e460584411886f10561e1c3e986e916ae1a3c6ef87e3027e090c24b856b1012000423d47238fa61ba43cd87f28c5b1ba4396825d181518460998f5280e3026c03846019e9a3eb20b2c2b702ca0032285c95b0aa22792241c9590aa2278a209c54b0866104a208c9b1142e04361608a20816717a43c240978166025c03d80170c0204c403a810d04e210442ce81751f72517c3c084828757481494f85890755120e0038d8f01964814560912b222641d464c81e50cce2c22208c075026202cc0868271000e481404b8601253e01ec27e8abf0b0e16242088d33075707c414acd8f019628a48f790c707b909c627e91e304e244da086c0b3012e180403d813100ea13f408691e3157e161c1388589082234cc03a91e3000e481494f8b0b19ba035c2a5912f20a102ce03d84fd2952123c2f980b321fe08bc6d782591fed043603d8017026201d408682b702cb0eeca2f410d800e481493280970c024a7c03d8017026201d4086945f02ea2afc2c481f123de0592086c0070c02025c902929f00f604c4086859d23de2afc10ac58903e104369029265021a05968639258821b04343e38165068e2cb20b2d20524ca41d489591130dc61e0421b8ea4821b499451a88b3146640047ac409780f6005c300813100ea13f400383ab0c5a517c3c0810d056e2afc93982710b12165c1be929f278e091c44182950306059428585490a96363c39183f50ac220542418097115a08549e7863f0dc614a4459861090bb289c4c9830113551c8e2a582f90ac2120e902885c852b0eac3008131021a2afc2cb93c724e6091c3168007240a4a7c03b84fd0b0e17841be858900f6005c0bb83f907e60be414a850b0a961eec42e4295820e03ec290410d8c5a0eac03d8017026213f40b4829501663d4c24185230a36232c6bd93c700ae091c5e9810d07e50a5600385b700f6005c3168fb902d20eac098807528be1e04300858921fe16642cb929f240a0df49e3824707f20fcc17c8723052a29ac1988d071c7e21760f88de68e4716243dd854b05f24a7c854429582d20fcc003817300ea0a5439188150cd24102391d3cd10261c8a14ac4fd052a0ccc3a84295800e481494f84fd0ea2061c42e82950fc521765199049258918b61d5807b026213f424780b321ba43fc2dac22f278d03d609880751e960d7ca2f8e79071101ee098885d157e0afc9398f4b0756001c46988170b6a08bc03d825100960eec0b884fd0b0e180443a8785015617b434f8515016e03d43ab85431fca18b4a5648d38262217455f860124e6001c15f8f4b075616d4117807b253e0d9c1dd81710b1213f406588750156145405b8bd507b521762da82bf09fa05d40b9885d11a602ca3ccc64708b219022dac4fd057e01dc2da817502620d94a9891208c2328d46338a2680e301c4513460189fa1e643088601119d234e098835f1e96121c8368e7900b9180630090b5150a4e9c3db4601884217a400b87990c2204c430088cb24e51806a588c6d0c01232e00b807509fa43fc11d80b30a463fdc241814f1af60e223ccc13100ea13f4a4e88cb21fe49cc05981750f32148c4678483091e017411d814f1fed233ea4e8fed22411e6627e84211fda1e62465c13109fa232c21082bf1fda4b8c7a548cb89fa527409888cb1e961e04a58867b0c03180430e82591925232e00380cb026213f41c5817507760f2c55f88cb1b1e198433992bf1f9641f41b74611826205d493984fd119e184446580f502ea04c493988cf047e1846098817524e605c427e861125c6108485a82bf280602aa467c13102ea2afc93984fd0a32404c465c077296251a42f485b4916f3a6c0998584916728244f5935f0b3e001c4fd48ad9dca25f471a89ae912b27444328a0090e327c46d389cc9093413c5054839931213c44c54837941e27444ba8a9b131d16ee2dd8a0e874b27b4562898883e7193c313402b805607ca021c02b00860e921b9c04300560dca379c02b00861bca412c02b104910b6021842c897300ac02184b8905f010c0158f0e819b00ac02180cc800b00ac002482180562082415c02b0086298a414c0430056) (ReplayFast.packedGroup 6 0x103e20c83010062278c004840f03b20754338803f116a02d400689cb2132044c0bc816301560afc5f689b6874b2684180803113c60e94207ca5113d10e964d0863b13ca103c01f841908460024440805d05320e9428f80b722ae07542f884e2874b108c4d0888100ba18ec4f2840f08320e9245ac43b09d211d21d2c589053227b448280071a620e9464e89cb06ce0dc43988dd7136e07546f04881851202ec4ef8d470b1205344f688559c061f3c64e8377065e272a31dc3010062278c276c64d172d103e180878b09d909be4d082a9060200c44f1878b00121484056888104de103c276c6830ce227a452a89e4881f00fc2268af9081e215431d426f93420aa4180803113c6002429080ad110200fc28d8e5704de113423b8af9095a0174276829918c619344f284371be23bd2440c78b187e25ba137c64918c626820c4c16302d60462018c78b0012109c1f790c90cfa19d401840f98f4e002471f854b031238f41378881084e44f433a8521219210343c085eb021603e482d488192de47744f1449d862e2e5a137c7a713d206244b7849d1c790626137867d13c6278434189e90312277c3c989ec84730ca408b8fd904724b1a137c8810f4e002471f854b04de075a440c7a71c7e152c05d86d1029a351a0ebc03f06520a2c00681d710ca01742118477095a146a137c7a71c7e00fc194854b18fe03548db811913ca10340c189e313964ea471e41898f4e38fc01f83290a960a24639826f0516062400687b581aa1ed2145c03f06520a2c02e8af9083221940e98871a58e2cea432c219049e086a145c42309ce11da137c1d704360a2c13790ff03ea0bba0c4c7a718e6152c71f8289007e0ca4432800d11c60622432c54b0f4e38fc194803f012e03540c18117139602b471e930b13da0c4c7ef47919daa24ac2e1816902311b461948e02885f255479e89a2803727f4217839110ca203c3c889f9003625c436889f31dda25544c583151c5e0324122870f1a2227d2432c9cd0f2227e436889f30d7e219400d89711e8e262a125c5f5049510be4c5879113ee10bc4fc48658da2006c72389f90f232efc1c8c39113e11bb60a28c4c858f06bc3c682a905fa0b1a217c6d113e6006c6bb89708723436400d89710da227cc1c880c913161bb45bd4391872227e4433842e8ddb0e4443389f88d831e3493f442f93fa1b444f989cd13160ddc360842f17fe27da360c9cd0da227cc3c6801b12e23f744d1442f939a0e444fe898b01961b444f989f9003625c415b8561216219fc19691390f7e3e7420a839313be2cc41c5842f13ea1bf42f68ed122c110be1bb830f035e193c46a43938ac20adc73d84fb07be3f0478a84391f4e037c2e380750776293a1c8c0cb0da227cc39489fd080227d454a86d113e627f435f88811316032c36889f313fa10044fa801b1c8e1ca44b885611dfa38a43368c1307ca0fb40798fc513ed03ce2f68db91afe04dc77940458dda20aa00dc8e5159e262c53a89df226a268c00d8813101a21c44fe401b803627d489a8a7513be27c44fc8045177a2732022c9a310ca032c02f88b513f9006e4f88a7513be011436889f3157627e452b80cb101e27f44e685910b262a2c188817d13be1e8407689a3168252241c883930a9e1e4436080f3085e006a52bc9f114ae44d419889a310ca273255dca7513be204c40689cd019634044d18a8b8656295a53ac0450b12155c8258d5b13fa10540568a7513ea2a2c4fc8813101a273476e8ac513452a2e36889f30f221afc6784a75a14e40144d182f90662420c4e64045959e262c0228813101a27f44e68a6b9a3e032a022c04513f923964aa833514ad011636888e5131629ac4fa866f008929ae4fc86d113e61afc4c584010196203c7b24a578f4e35246da484b89f6155c8258e570b351d3e64e83771399011636889f313f21afc61a8cc1019601144e646dd8742212a368cf190da22734409880f06911b463a7898a88e752c430b847708e62f3436e44738c2e11dc23986d11c711d3e3a780cb14d607e483e889514ea295a44ac5e70cf6017c85d86190c2e06dc44a4a5792aa3c643a780cb101a27e44f88a5713f929d6535907d1e321d3c06581f9010e521c4a1c5e7110a04dc27f8943046e42ec74088ed0e1e4052535cf190e9e032c4fe880d13f205ec53785e70d6226fa534c55709f60ddc3c787e702f629bc2c485e70d62146c6ad8501123e10a45c881a1013d295ea2e897094a744e4206490b8bd6179448549478e522062478c79f20491d3e3f783d31e32206425283d31e321fbc40c867314a625c44fa879b131623c403280c9128e0adc52b89f7181e0e2c3a785eb0c1e3ecc531c8ff20ed183e2f485eb0efe1b6c3078f7500de148c025835e8e9f27f44c5874f1e320f4c3f7919f1031295e2f380e71649251e3cd83d313462ccc4a34a5393fa51344aa898b062244d44d182a9158a3d3c0e7c0ad039d1d261de880509b250ac3a48173149f05bc76d43cd8dea2de41e640238bce19840118d0e907721f472a83b31075008e56e802294872f8c4d143cd9d0a200c1e6880691ef23dc15f4a2580f201d42e14a0d9f36310457986690e0e365a4a2c9b10f1e260a4a0c4d521cd24f64b1878f12950f361e68715092d24e61b2827328bd132609380df20b51036213847308ee132431d840d2191)) (q (ReplayFast.packedGroup 6 0xffc3c588a900421de400285ff093e493a010c0310a9a1e9c71e807b003a152c71f8101007a280427f84190a4202b40d78317160d00163bc82ad055e493c00280208203007427f84190a96395c03d87a71c7a00c42a686db1bf22804502857125e9007603d87a71c7a00c42a68e3f0a9603e408092f5027a007436d8df9140215c4502401d90da12d402586b10b121e2c02b80bb028e007465d89ba803b07bc15f815514021b7c7aa801c82ab109c33a85210efe186c47f8362827b1e9c07c810125ea1ac42c48e3d0f161ddc3f141018f4e38f403d83170f1638fc2a582a3007b109c20f919e803b023c39480ed035e196c18b878b059629e409e837906ee00744218857105a00f40fb40f98f4e38fc07c80b70f4e38fc05d807b1c7a00c42a6810123ba08f45004101862e07bc2f585f1221a2e5a07cc7a71c7a01ec18b878b0a96149421382a280f706d42a587a7006215344b980f91c7e01ec0aa842300ba02ec5fd80eb0e6a28045028415022638f44e78313020217743c5851f026e1334501864d0bfa415c97a41b5806215342a587a71c7e25cc07c8155084601ec02e8735140202ec0898e3d139e0c4c080828913e22a4c3c581b5068e26920dac73514020ca40fa902102f32af45014155806215342a587a712e603e439a8a0100f638fc01f8e3d0a4a02ec02e8141140e05548c189ce82ab00c42a6854b0f4e25cc07c8735140238fc01f807b0a4a02ec02e8141140e195c5e780eb140a38f417592f50e1a1ae45288301134a06d401f844d15f210ac1d88c8d1a32280a0a0c68309d611da075c0eb25e9044e19788ee8203294450340eb80f600c42a6854b0f4e25cc07c8735140238fc01f8e3d01d6149405d805d08f6044c0a08a030ce211dc26e84eb140e1afc32b81011bc6086a0a0c735140200fc0a084e7090212dc73a86b109ae2b6490b41418c42005c01f8447089a39d43418f37244e281c5e886bf242d044e39a8a0103aa074c50189a5060233f2080c2f9172d03ae03d80310a9a152c3d3897301f21cd45008e3d1c7e108c02e80bb045a090401f80eb022e044c91a832902f205044e789a517da26ea075c0eb02f206140808141139e4ddc1898a51140e1ff46e640eb8da2380c8dc80eb065e05540b88a730701090605d824084bb0ca496382f2845b1e9c71f807b0846017405d80310a9a152c4b980f90e6a280471e822d048304dc28f423983da4f3c38186a8845b07142a682eb03aa074c50189a50c9a0aa418082d70a56181a0dacc73045a27c203dc0310a9a25cc97a805b0482152c3d380f90e6a280471f803f1c7a1e2c03d89f1036a281438685dd045a08e412e8a071fae195c69b425d807e22d405a89cf06ee300a11cc7350e1a281402b805b140200fc11c82990e6a2804501864d007e1e2c17592b505f20c041898dcd0f2226944e781c5051607d484a83b1282a3e5a11cca030c9a17743c58d371fad08b6502886d12e61e2c45482eb0c921a0c3388a0714062b1c6b8921321fa097414287e310be16342c78808836b00c42a6854b0f4e03e439a8e3d0f1638fc0da86490d0619c45038a0321be43f495a89cf05f20c044d2876d03ea0ecc5f288a10a72003409b92c722da10642f98e9e836b01ec02d87a71c7e00fc2a581b5218a11345be8474836b152c3d380f90e6a38fc01f80310a9a08e409b822d036908e62a580f90706152c3d38e3f007e00c42a680f9047206d405b826e836b015c02d81b50bea4b9c54b8df904a63f5c2558ab70c7a085a137c54b01f2147a11cc735007e2be420c8cf3045b015c2fa822d25ce2a5c4768df90e2a437a03dc05b01f21e9c71f803f0a9613f4639826f00f63b5470f407b8a961e9c71f80f900b631cc137800709fa4bd439a8e3d0062153482e848f074a437c14c86cf047202dc0da8dfb1c16375c03d838084731cd45008a030c9a015c01f878b0472358c4d243a58f4e31cc27e854d007e152c28f84fd015a02dc0da81d50366085c4d28297158a273a137c4fd04de417424985e108161132137c03f15f23b54767857e81f31e9c71f80f9065e09ba1a3c3471d1620fa137c0310a9a273c2c487a71c7a0e9497a40f98b121e9c71f803f1c7a1e2c018854d0a9603e413790ff00ba27c497a8423095a2a4c23b867d0d06280465a8a0684df09bc2a587a71c7e03e471e80310a9a0a5c20784e309da31cc48244ed807e3e3403c828b07c5138e14b805b007e0bac3388ad110ca3f5c4d281c50a320aa418087c8881f09bc3d38e3f007e152c341840f116a02d2207c0310a9a09bc3d38e3f0d062b8c500803f081e069c39881c51c7a1e2c1758a030bb619346d88a03140222bc226426f8a961e9c71f80f9007e38f43c580310a9a273c1898fd90a22146413784e30d06103c22681bb036a280477a843709da280a271c05b22ce3f5a207c683053208721d2c86d193d09be3d38e3d006215344e783130a96017497a84ad194e389207cc0bb029a380a018c7a71c7e152c07c8e3d13420c04018826f12de1e2c151426f84de103c05683a4881f2684180803113c61e2c2078abd13c9103e004851f0b12108c207805d21fe05344f6885513bd103e338803f13420c0401889e305d6103c432832f1396138c4f48299042e095c12483c913ce15ec37187051a3627ba2bdc75908921912271c57b1341) (q (ReplayFast.packedGroup 6 0x13dc27c82dd09e227b216eca17145e48fc46085270f46192c5aa8dc10976208443542cb8f4631520d6c03704161efc4078a99119100de01b820b1e0e51340d680070bda1c3c320863f087610dc80a82af84e611920d6cefd101a06b493640379dfa0abc21e880d226e411c46c87fb006e0102157c96313da0abc2c482dd0bda1c3c16542dd800e006c4f6896314163fe47148efd101a082c1f09139138649b2165c56113323bf4406820b14be19040e28dcf13620f840fa81e124da04dc55142af9416258c4f6854f000e43a477e880f1c82174212fc0070036082c50587bf0ab6159c81f420b8cda1a1433f8a2112fe28bc10589b104be4b44514426f92fe26c44ed8303145e28840e4826f142d0ab64bf89b11442285c151c5db1fc5097e342897f041626c412f89db060619fc3368a21039219e450b8a2f04df486c7f7425f841626c45058007003621f44f6856119660ccc827420b8cda19fc342820b101e0c9c589825f10763b1212fc3b3101e40d2120c19303cd08f61de8ed08417276c342897f13320c3c33c8a172436082c3dc867f145e314479c8912841719fc342867904163564936420b8cda19fc342820b138e0ef415b86f5100a40d429a84d90d2e1a8411b892b1115082e4ed868512fe19e49bf8a1683ef203458c41f3914a0fda0d6c1ad084e2f043a18561047e0104085941d0a4906d6512880a82f701d41e0945e81cf0204011859d01ce3a2c4078ffb0192057c5f8802301ce3a2c4078f1881cf008c0738da92111039e00380cb09fa057c01180e7019206d40f991d310ce05ea0f9d1cf0bca198439541b58416001c07380c9047a081c011815f09fa07dc06581b520fa16748f586f103922c741c581f323a652741209161057e1084795825f06661ef470e425f800e032c0af81b509fa082c07380c9004607dc8f586f1047a081c0e481f31782474a120c781048107ce2ef81f2847b001c06584fd0046167419383a71a660adc041819f047a079c139836506ba04cc1be90ff242908f60af802321aa17940bd91d283ef35146c791cf064e0e9c6998b27056e4e742f792c705b9039e040878f004601940738d4482bf008c2ce8ec51d16032c27e815f017224042f381f710824b6c0648cd5090e363c578826e82bf474c011823d10ce057c35f80c90116020211ec7ef1d16008c2ce8caf09fa08bc11e91eb0802219c1f3423d8bda3db424788ed2a2a3a320bdc15f080247ac3f78e8b036a04bc1058d770101039e77f8d8e8047167411e8e8b02f6097c01180a101ce2f2a050c5e70cc21c3c3ca80a11e2633ac6c490c50d4e2a5c35791272196456c0f24023847a006c3e780231d1620340af85cb05463bda12fc023047a097c745415f82be281a14cc4270ac20a162f2847282f702042e583770532086c14287a1047a006c27882ad1dee0b2c33d87cf02f6081c1548acd0efa069c2ef82af036905ee2e58023047a3a2c406801b050a167c5038299055a3bdc33d87cf1a860d140bd4347828a344a1a2c5e72176143430b4285847a006c3e785cb18f20a12165c78f01010abe2f390bb0c310ab611e801b0f9e008c745880d0b962134151ca7101010a66011823d1d16017c12fc80d00361f3c2e5884d02f6020211ec023000e206414c8681047a363c103825f0192032c2e5893711060554a1a429984be032411e80071b1e09ba11ec00704be032401188190b3a44d411e81b50532199c23786fd0bda3054040908703c2003474d883325010a660038d4504df46bc040423d8b96001c065825f01920e3c8fc91350416172c00380cb04be03241c780231032199c040878f061e5044001879d047a278212fc0070b96032c3e58299054644d427e8d3301021e3c0da800701961f2c12f85e504dd0a8e2e58023000e206406587cb053213f410382a323d6199c04082ad17e604ba156c0810046206433380cb0b96082c1568ec909790ab63c78fdd23a50a8e00380cb0b96081c1ca87cb0532303c0da429989fa167443a8aaf0b120a1664f808084df13f4003859d1a8a47ac0328c0f01920e2c15b8785293a09062f48133242108f63458952845b1d9c47a421b940605544f2420b92e605544b7402380462bb20daca0513ce05562d2859f0196001c00d402382aa008c33f81b483ef13f46628b72836b032c2d283490cda22ea011c1550b3a001c00d87cf0b3e162c011867316f234140f840238b9605540da80c9000e006c2c5859f0b3a057c5d186b50d7e279c77b80230cf619244b78907079a3ccc56141b5800e006c2cf859d0d22279440388030dea0f0437189a110de1c2c38a815f13ce1ad42ef86491fc6372c4b7867b1a0905560aa867f0cda06d41a490de836b27843368a030f4219242ce880710061bd41e0886f0e2a1a1495e41558b96167406481551d16082c333866107ce4e4450041558b9603241b5886d0b3a001c00d81b502aa263447a9197109a4de42b6834502f60f3410f41b5800e19242ce86670cde198450389731dee0a0c6088ce082ab001c1b5859d16f219cc5028bff1ded04f640388030e160ed208bc3b70c09044e21f8d9e820302dc9f38116806302ec0894021988210f42db8ed2803b0c8c15d81db234100163d380310a9a001403d81ef1c2e127471e400580f61e9c71e80310a9a152c71f8101007a28040d7865b003a) (ReplayFast.packedGroup 6 0x1fbc1a4906e85cb08dc6dc8e231d9909e61ca88f08123024416a41eb96fe032a0f4c1e903d609e413d8ed0804f001c00d87cf00d2021c172809b07b6267c983802687b7327c6bc43cd8f2626b21e2c80d076f359c8298cef10890e963378f430ab610f452c85410ff611aa1c9c0391b950e465888cee87031c6438d8f77092e0034637917f0a0e226c8da8548869f125c7b884450a0e0f142a4434593ae1e4c4e84321901a1d2437a43098b4241ca172c00714550b764d28a030f46281c4b986532579030e2ad80c284c3204c7b041ad848a203c19386f501062c9c26c8eb081e3283c4bb95231439030e1908b3e8147360c5104037825a0d7a019c037014600cc2b088670cfe0f6a01bca0b006e28dc05180c3144200cc4b181ad01e2152c2a7929d1dba27b4130929f25ca09bca204229856e345c04b84fd1a3a166487f86eb1e2a37e411781330d5631340f2c48d001903c607889ed018628840d68a170aae00dc051929d1dba25fc327803300823904941867f03ca098413782291ba61752137c2b70aae19fc63a929d1dba010427d83931f3a347468b8f150a32037c4de4261835a285c2ab803701464a7476e80c3144225fc32784fb2506167489b8fa708563c5411440f18ac200cc051929d006e3b747208a370b4a175426e8033008225fc0618a21014606b450b8a65082a4a7c90d82608187028c0198963035a285c01b8a370cce282c137897f0082158443388b51c523bf41ed89db05ca26644f6889f0a9e271c06184fd026e0e447d8853118dd030e019826f008206b450b897f0146199c2b0886707b63bf401b8a3712c6282c4ed8e411c520be4172899923de227c4e382b70612030c05689ed0a9e350428f40c38e5227b42a7849b13da153c07880c313da1e7413482dd0ba909be0518da9226a09ba184d07d1d8e435a16ec4bf10521392137c0a30cce00cc49840a3806e028c13782dd0cde39ca16ec26f014600cc060426f814609bc4bf866f031a00cc01b881920c23752137c03701462a540f7803723de27b4051803312c606b451b87a704de1b8c03885ed05ba13f41a289b10612031454089c7012e3db42478cad0d5e08d4533434597ae2dfa16ec0a31e0227b401b839100662122137c26f136200cc4b18a0b0a9e00dc51b879d21a61fc2137ca2f141600dc51b879d014609bc27e8c0d0fe228a491982958bda34ca137cdef0721028e01b8aff006e15840518acf0d0a37f2051ca0b006e06b450b8a2f1442192c78e897f253e4b9415189b1014649b209dc19f0276079a051c2b709fa00cc4b188751a2e34cc87f85970be608bc975877b1236276a019d44d006e028c77c80331032511405141e5835a4a7c01b92e48067028ca08866d0146159494e81ad006e4a0c5f08a210aca4a7451794110c920cb401b8a37010601540e289ed0066475c79789fc8147079405181ad006e28dc33f8b8483cb19b4051c9b112fe159401b8fe71b8a431c17c899903ca27b427d80a314420aa401b8a371f1641f491985ed103d07964d88dc513320aa417c80371fce431c4bf85c90aca00dc51b89b10f3e06b494f87bf1fce09bc5178065138e431c17489fd051213f429391cf052a30546fc805103c909be01b8946835b00dc0d68f210ab6082c40c8037035a156c105867904de013c7208b152272282c27d8427148a323c7b185891f4e137444c426f835a19e401b855b04160f6c12fc4fb084e08861f790c8835b06b401b84a5069106b60d68a870ac200dc0d6867914a634220d6c037146e27b43ce81ad289a51c4a6741ad806e06b42b0820b927e0d220d6cdd5006f001c00d8a0b035a08844d8826f21d227b42788037010e23cc4b14037800e00dc0d6826f044226c4105825f101a203c61d92f7059702c42b38007084e1034156894302162414290941d12590ab62b0862c84df08840d6820b000e3c8458a855b101e13ec21390c9148a212c1f7820f066d08860d6820b177e088458a832b124108860d6804f006e082c2b09135008210320d6cbbf035a082c00382210dc609bc1688af7055a2c542ad832b227237fc4e383bd056e08f48ad8d271daa223c11a9009086a22440378e2328fa124435542ad841600dc137941115ee088437181ad0ac244d40208dff138e0adc8ad8e7b1daa111c447426f8ac20ab44d882210dc606b410580070f7e203c4ed8e4104de266461d82cb17da0322165c0070a0a13ec4868aa5057e21d400683bf046a0d14804426f806e082c13742ad806e082c1654221806e082c11082ad12c60b2e2b3944d04df1efc407826e855b088450b8037144228bc32581ad01da0b742ad887d055a276c7208505059626621a2c35d013a01bc711859b1ab50b2e4d880ed14421e8c50b8a2f0c962fb44e382bf059633745748cef168a402216ec9b11416001c610801a844300dc5108a2f035a082c505800715ee0b741a290e913da50444b1854f0ac244d469e8041114e10ac255888f22da0e2c1de8220868b082c01b8af713b6285c5108a2f0c9606b458a832b12fe486c1418b1522720be42ad84fb121a3c5424b84ab1f4e10d429f81271f0e0bda16eca17006e2884517864b0416001c00d876f09e227b458a855b121a44e425582cb88560d3a0d6c56120fa285c01b8a210416001c00d8a990f8a026c0d6832b13324a7c4d882a90596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49543d78a331d0e265a126c4fd21b2098c3f8824c8247059c0858f4d084e08fc3318bbb038e42cc3718d4b11fe13ec09b87830bca2d6436d84a517522e9c92a91cb050a14942a5856304c64aac19a812306ca0e2c2124335938a2614162c94f106226ea142c4fb239649543c186b10b12012c0a392ab06c6272461a89c682cf042c7a68427047e198c5dd81c72166352c47f84fb026e1e0c0d385e516b20cd41428b35094a2ea45d387390e761cf49328167058a149423b804b00824aac51d8325138a0e944e342c5a4ca495417c856325560cfc1fc83c9138d0a163c1833505f2198c7a68427047e2eec0e38d4b11fe13ec09b81a7058a0104142854b0ac20cfc1d882f701ca46f492a8de707930f344cb8ae513890a16213866305090b163c1810b1e9a109c11f86631776071c85986e31a9623fc27d85e516b217e4a0885630a4a5074025870f14764994910826320e60932085cf4d084e08fc3318bbb038e42cc6a587830bca2d6428783c902160b1405d936f1f5e125ca7542c58cc617945ac8f4d084e08fc5dd81c72166143c1e48d4b00820b1423b43c9884e1b6c39d80bb1ae9042e2878f4d0cc6109c27d84fd0bca2d642398041021602c405d8faf202e495445683c9079a28b44fd83e59412372451343cd800a1eba1e4ca33133225fc97a8916874b001485f43358cc6179464d8427047e198c5dd81db038d0b8635686a9257e134c6af42998bd63d12144c1370a36147c2118f7500b9081e2b1854b129a03cc4d78b71130504762f384f281e703cc4d989b1040e0f32079c20701e626a4998811d0512158433f88671a55081e08e8289040e0a065e0856104160cda103c0f30512047402086790ac2109c5df840d1ec63f5c256904a81e70a0410389ad0512047402089690cda236c7148efd07da0f9440789830e8626c40f589a701e619647e289aa8503081c4d8811d05120104140866105310a061e68a94840f04741448867066e38a208ec289129a0b844d28281040e26842a78335135a36a44d88983133e05f42e8858b0036001c27e83a5012e0474252812e823b19bc08e85ed09323db42018a66866b0cd44d843a594f626ca19ac729066a04245678331079a206219ac56b05c10a061708281074a26ca140c2e1066a26b42ab884713620b841ef8280866b1fbc170866f0e5239ca170c18d05c2162414483350ac20ab44c189b1079a066219ac4fb0aae26c414481090d0a260c0cc8007079a2914213820f10950b860c6899f136200b4a47428993060b844cf94f3066a0a243dc898305c2267c0468813178252b2170c33505121ee45e08289134e26c4170867f13590a262b282890f890cd62b28eed0f7e267c4c1867f198e26b44d389b105c300b453842899362251417082890b120ccc4cf898306ee00b43f342e193060ccc4cf89b1005a268c1bb894515f62692144c5650f7e0ccc00384fd0512147c28d89b1128a206417085010db610a48b242e1800e0cd4170843f1bf22674a078c15055e0f2224ec681126d0f364d280071346269c5df83cc893728cc4d88b6f12c500f62b1803c89273ee475d82f688f725c4003898088df384c0064395860e0e542e6883e88d71c5c677446593a6280c00389f5132238dc510445f837a3eca229ca0f228a2642226ca210f16372c501443f812e02ec6fc87411c161bac02e8d8d016d103e14587b300190ffe8b782b90a0d0f861f9874d07ed0d162aa91c285fb29ac015429394b6147c1f085208333032c3e58edd0332496c3bf878322c2098c17e80c9288e44aa0cccedd24b6032c015819901ce0bf406484710f96147c28d8419057e2da452d41998d0a1efc40c8edd24b6032c147804301963b7434287bf10320a3c28282bf03320e2c3f683cb04de2ce4a42426f801a171c2a190e5168a147c2908ded26e1010e28282bf0d0a1efc40c8edd180221d40cc938d0fda0f2c00686eb052608d41ff868521f6451c10b875908a6117c88785208057274c1a28043139600aca26840e805715841a2867f0086272c4e9826f07b627444cf84fb177e25b4327802a881f1584137899f055213ec5df90b105f2032c3e583370a0a0a3c15f819907163e2a1ffc77b26e224a49b28542833313ec52d851f0a4206641f0c4b10b36051c55943db89f6109c306904c84df13ec5df80cb0f3642c42b089cf0f1e3b74196913900ca032413783db056e2efc06587cb0ac219fc3df878f03e230d421386b1148e395c57c949d1f662b6c0b2860b26e10f6e27d85891ef633dc05743798b221aec61a4043868a2efc85889d301961e6c3e58561139e055417e8379065a25442a782d1019205544e9879b16be09a43fa8cbf008627541148f7b17f90de62b08345177e274c065879b139e055417e80c921620be43e5867f133e0de44b69493288e04dc442802b0c9e27421bcd44d12a2153c4cf81550f361f2c3f880c51896188c60d42fd81961f2c3c7834100ca3b746c842c784d2010a0f2c1e50d5500ae3c789d301961e6c00180c90f9625b41a2872905fa0f6c4e882c706f200aa1edc67311090bf679180ca80570bf40154345939e0f6c4ee800700360d142b083e107cf350c49243e187c20ab421386790c1a26fca5890bb28390f861ed89dd084e13ec003801b0f9e273c7bd851b0c1a212c48284b515423274a4e937687b7) (ReplayFast.packedGroup 6 0x27cc0ea89f5003627f414589fb1372320425244dd8bda08d40288f6d2a2a529c00a84a9278d096e00d825a89a7152c21e91da897f0e2c22ac2bb1a3107560ea89fc887f001453b442f93e2006c4fd80050a9a0d120eac43f13fe075427d801b051627c44fd8b2d0a96154c4aa83c9085e19344f9842707dd075600d81d4887f10fc4fc801b051627ec023824c887f006c145843f13f502160428136808f2044023860319dd011e408903d008d0b4e2c4851a8467141c11b9018834322448ad823519dd065e00d89fb09f60b4a042c455010a17d400b89f1003627ec2a9800512aa13ec48688770e2e08cc80a4085832e0e2c04289f50bea27c400d89fb13fe27f486c81a1085f0a2c00d89fb165a239c2a586490c9a43244f941a1966200220cbc01b13f602144fa819713e619343c481a113e2301c95a8553000a12fc2174431800a301a0cbc1a1010a27d426984311372262c00d89fb0f16065c4e6846713fa27e41458a548863134c04289f50bea005c00d89fb057a3b4411b8db920da1c5c7c186ff028a46f44fc8faf08621944214861d131606dc1208c6305ee268a269c0850bea005c4f8801b13f627fc26989b9057a3b446dc906d0dc605140098faf086201d495f805b08523ad4166898b036e09043248c63134627f41c48c612312277a269c01b13f6262c3c5801b13f60bac14c806483430684263cdb920da05bc1d2c145002506860d08085003627ec1d284c708d60b4a263c4d9257e171a1d2c6e30b3a006c4fd82eb0dfe3a644ff425b93fa0756145825a834317d400b8513034208cc00d89fb03aa33bc16941d5923e1702042c1d500a602120eac5f5003627ec4ff81d513fa0a2c59689fd0516111c1d28adc897f006c4fd8301131507560ea844708ab0b5c4fe4447803627ec6208004874b192422341d593fe17d400b83a50b8e136426a93b90a2630940ea82ae874b16740b7817320da31bc52189b8810b17d400d89fb13e61e2400b870f074a1e54289819b04664ee4323864119de447c81186490f3205a422a8084874b1c3c2fa8017074a144c0ba819b2772447a1d2c4bf13720e941c1c38313990e9600d89fb13e61e241a689fd1d1e0e9225fc70f0bea005c00d8ed115b208dc1d692430a261aa45a594db0e8e20720bdc16f02f50b4e00282d28977006c4fd8a7d0f5e071c4b84383832e262a012c02523550a2609b8383051112b620a8cf0831f19f40c744ab879227f2252ca5113f1127e05b833e85a70b4c4fe449b856e28ec1a3c34706c9124e00d89fb0cb619344b8886113e9111e00d89fb11ce27f221fce11131510ee19282b71e4d10c698b8b90813f04dc02c84290a462f4c56d809f06bd109613e840f82ea1364006407f846a08bc03f800d0902430c3974285803627ec4738e8f104e0a121fcc3a91d450f2600d89fb0f0e0e9614592b4870b27cc32689f48683006c4fd86550cb627d402989f2866b1b1c40442d7803627ec169c28b16590ad6002921c85170be400d89fb13160c4c18b8301063225c44aa801b134627344fd856300620ad416989f903ae1924338867d13ea27cc20089ff0766228409b9423000a03645d8887683af158c01882b505a600fc0eb828b0efe13fc27d84ab003a111a169c5630d06103a15ac1830f690a1600d825b93f609360028b2c847f00143d842018cfa179c4b541fd868e0d720e3c9f1003627ec002855307fe25520cbc341032e27c20d2c05313e9065e0cb801b13f626e41b483130f160f4c3d78831256a152c0d289548387109c1f7904c834b13ec155801b13f61e2c16480ad023e27cc580864d035227d20cbc01b13f62b544ef414d877a0adc3859033125605bc24941239446001c4fa410b93e6001c50c40cf857a0692029c6630bca2d6421386b11776042c864854b0ac2158c0b3829900a620f47d780cf03863dd43008123029a1c3c7378cff1d5d053686c81968247070c06786630bca2d640b380531f5e042c86485630ac2152c35881230299070e33185e516b2014c365810b084e54b434a81c6829b20f486c82991eea065c30041238cc617945ac80530d96042c8648561107a059c14c8aa30e1e3a041c28d4f038e233c66b40cf82ce042c2f282bb0f09014e08580531cde048a029c663084e059c0a68bbb086e033c10080528247059c21382990cc617945ac823f029a507430081c30245071e0b38663084e2eec21b80cf040219120e1c2bb22e5065e92a85890fc6126a0a6c6630bca2d640b386db032e042c8648561084e495459a82990ac6152c826823f17761e145fb81c7054e0aec0e1843b086e24ec7ba82bf056a18040a681fd0e0a0b4a0fed1cb24aa152c0d385e504b607140fe81ff049a0e2c56e828522fa0b4e74485290f5d0a163e382d3040d09368e583f30f8e081c16b8bf91ada35bc5728986838f059c3318427177617945ac857900a61cec70241c39cda353a0cbc14f00961802067c10b084e198c2f28b59019e54b4263922682cf198c2f2842717763cac0cb85e502471e14085c427047e198c5dd85e516b23d3427e81c711fe42cc08581670246093429281c3283a12d42cd870f0509093609185f90cc617942138bbb034e3d3447f823f038e190c859816709f615848e588ad0a961b8c3c19255049a081c218833506ce1ebc519899715ca348476089c4866b)) (q (ReplayFast.packedGroup 6 0x7dc00587ed026e3db42f682bf00860e2c019827105c2155c1e5826e85c3000c06587d50dde162c3148293993e00aa138c2bf026e002c05b8261015624140b88293156908a60fb838b00161b8c09d83cb0782032c0198d8f1c0d07de0fb83ad019600cc1fc8043000639ec2f9848b06aa1abc35688ed0e021ac485d9117042b034486f41f7801603cc1d680cb0f3e010c86c813707163fb47b685ed10ce29043fa41b3826e06b40748565201e09820d6c557190904ee7c1900a808713f443a804301fb13f41fc9473091a165c87f85871af608bc21283630f023a9a021c4fd10ea025c003800b0fda0f3c80580fd157e16142478f6d04c217b427e8097000e002c2e18557008503f600380cb09fa00cc3e5858921fe36347f69027222e2f9a021c043066e42c2005c2b70016001c27e8097019603f473d8d1703663c545b990ff045204cc01990df1e9631343e5838b001a2c7c59888ba81fb03f489c832d064e002c15b84fd0f0a158438f80570ea204ec2f585e5023e19e40998a5b081a0ee4138413b801600cc07e832d0ac21c7c02b813b117e41f488b82b709fa1e1410a8bfa827703f41968561001613f438f80570ea244e415b8785012e17dc099866d1e960ee4171801901563f0c28c8af881fb44d400582b709fa1e1400385611c521c7c02d90b1074e020c6bd813a8047517c689801380ae051443f400ba26a004c09b800b004606b44828293077a0adc4488b4f028e344c17b827303ce2a8c11d40138016008c0fb83bd035a241407e82e105262d3c146814700250a4e0a9838881fb36e42fa823715c1002e01183bd035a002c07e81b59b7241b40a2947d05c903f601182b7001639ec1de81ad026e09842b082928017008c1de82b7070645841c2800b01be1024825400b826e06d49b2800b081203f20dac3651e96517c6c081b4870b008c15b9161026e0ef40d682f1065a296c1498d5b0a461eec20486f5100a44848194383804607dc1de82b705c20e0c17b84611ba23b6c0a2828d00250e0e01181f7077a06b415b82fd12260cb452d83831ab603921c1cdd902e6456a17ec19b068e3742170c02303ee000c01987cf035a0ef415b8c6f0be207848e7891f1226448c495832d09361bd447d81950f720d9ca638619222e4982011c0230065098609b856519e508e69a580ca819f17d4067402380460c9c17e823904c2020c1708327164e020c1d382b7070645842f4936512710e0e0cd8dd106ca46f41bf801285c30adc85d85e722c208dc17042fd8046219c01191170472000c86f858b064e2c9c1d380cb0faa0adc0f88e7b0fce0d9c6dc93652349008e11c800301960e0c0118a4120de437c40c858b1df252d40be82fd1fea4eb217ec2b704720e0c06580231482437c40c8ef905fa39ec27d85571f8221d421c8fa705260eec2e340238706032c11c8003070a008c2ab8edd0792168417ec0cb05fa1e6c507842314350bf600180cb0faa162c3f882fd215d108e2978002879328045028a0312e60e5632788508047008c6a280390196000c3ea87f11f2e42ac0684385870a108c85885610cfe0cb489c8f9d0f7d0e161c28b250efe0adc33f90b1226a1584a08913905260eec1dc86eb001a13a423a8759218a116c14f43858706445c06580030faa1ac41904383869208e433984271782158489c840d1ec613ac425423980a6000c11c838316460c9c04190d503c204dc14a94e3222e372a1c1c00301961f5411c8341a22e0c866e587e5131a0ddc4e742398d622cf401c41f7877a07dc19041c78be61a6c03783628387146c62b8522834b03244e24163819628d2087c239271a1e041ae408593820afc05b93e7021e02ac0b1871c8007000c4fe401b901221ca001c98b000643640428e968007000c4e6898b13fa327c00d89fb000627344c5831313fa071c4fb81a513e60ddc0e1878b13e20e5425d89a2838f262c4fe8003139a0ddc00d89fb038627c43449295068216241ca842f134627cc5ad81c7284e25c21a0c98b13fa000c3a741a593fa065c001801b13f60d044dc81c305d6179c0d28d331666381a0d2c1c3023a27e437481a4812b17d45d64091812a02421a0c0030705070e0e1898a85af155408f428b8ac6047a142c5f10999070e0e189fc83ab17a473341c393fe070c4fb8085810a006c4fd89f10006273456a82d70792277c2a586491dae45241c241c3800627341bb801b13f627c40ea89f315aa0b5c1e4883113be00242a58649038625520eac01b180627ea001c01b13f607544fa89fd0516000c2238b2c84b70eb43ca4003803627f414589fb04b6000c4ff85bf0499000e222825b02ea167400d81d513ea27ec4c5878b05d61fbc2e082851372000c6ab8a42850b1fbc2e0844504b605d40b78341050a41b400d81d513ea262c4f889fb106224644aa42858fde096c03a89fd051607544fa935505090d063f785c1088a096c0b989fd03aa27d432f82d70792134c1a08970888b27f41e489f304b601dc00d81d513ea262c4f889fb0c92196c7478971016a124a12dc01b03aa27d44c589f113f6096c22289f30956196c4b881a9092720c44aa44458926171c26c825b03aa27d422289ff13fa0a2c2bc8284892707544fa825b19de1c6c41381d513ea096c677871b003627f44c589fb13e612941b88c1f079225c40ec8492894b) (ReplayFast.packedGroup 6 0x14cc18691811ece1d7426a82050c8903ee1d6880f169903a62f6823500a23a04a8a40a1855e463c1b040438f02071a01dc043007604dc27e84c7032e03a4050800b006606d47628d8f0196057c3e78b92807703a405086e310ea03ec01d8f6d026604b42f68f830196002c8e68e8b04a500ee07d80431cf617cc1ad803b0d5a10140b6901f159105b607d8e7b06b617cc01d86ad080a121443a81f70b36070a01dc0fb1cf60d6c02186b102da407c25a8faf253e00cc2c4859b186a00ea0b6c0fb0832148c28d814318ad03ee43a80a10086002c1708e7b01f61a5c34a836104b2012c0b6841d084201749e386e10382053c14387030e721cf439b851f03da1f0422b87ac82db148c28d814f18ad03ee02180a105c239ec0b682711fb6107407d805c84e321d402180a105c207dc001816d1cf617cc074800b17a61594019815f04e21f3c171822f046a1a8c02e841d11ee146c5508589253e0b9437f870f011a01a41498e4285cb135c37182e51fce3bb439f86330e490b9606580f30f4a41d2171c5f306c21ab457084050a3507de0fb8a8484e303a44c480330142000c63c82710f9e1c3c046829284e3032c0748e8b0016363c05086e304a741cc019416d8ac2010c050827105c103de45c80ca81d3028402184fb10ea03a407b806f05c103de27d855704e103a607b84fb10ea028402180e900ba06b40b6825305c30afc6358f6c84a713ec43a80f701d201740d6816d01421b8c00580f31cf617cc20e848511ee044c65190dd17a60034001803301ae1f3c56f859d08d6032c88087f082db027473d85f3090a47a2074c0f709f621d42ab8043045e03a428d8d5b02da03ee3c082bf080a36ba074c04301ee08bc02d80e91e960afc542859a81d3010c27d855701ee03ec117805b10ea0d44074859a81f708bc1ae83610f020afc6d78a8508160c7207bc4fb10ea155c05080430d2609bc34b8695228e45847b6836105c201746fc825301ee03ec21a88f681f7155c27d84030a8215cc48240f78aae13ec28d8d5b08062b6c2a2854101f603dc23593330f850b8602b901f124d09c620c8e5684df12d451c42618d4e29742428e5700b902860508261057e1e040218ed1045e04dc13786a714ba121402e85611cad09be13082bf04e2100c050878100863b440fb81370ac209ba138c0a10d3a098446982be84df146c72d84b5094e1a9a130c0431da2028411782610ac20a22130c04304c20d7c7688137014208bc0a9805d09623f6c05080431da207dc00180330f9e09841af858906ce45842f6813716e62aa41228867193a424a130c0a100863b4409b8e7b045e01bc04e805d04c212c47ed426180863b448b08e7b013a24d20fbc235045e025c65790ff001a13447e188b706b63472050c0431da20284074878128920afa074ce7b02660d92050c0431da20284074816d9cf602741b240e981d202840218ed1026e1e0415f86af080a146c2b28bd315b63492074c043203e05b42cd40a181d202840b6c4b5094e1aaa050c04301d2407c05040e980863b4409b8f508143010c768813700ba02847b694f7195a166c29140a18b3624d2021c04306b202841ab8e7b013a4584005816d01d204ec49a806f026607dc2cd848121e61aaa0fbc0e90016010c1ac83571cf6028409b8133013a01bc0b6813b03ee00cc8b085ed16e603cc00c80cb24b6290493841f79bf21aac0fb822989223fac253852283ef1fb42688aca81d3010c1ab80a122c217b473d8133000604dc5b9806f013a0e2c1d680e910ce032c17488ba81d3356c0d6859a814321d427d800b01420eb46c784fd21b2032c74594468143010c1ac887509fa0d5c73d85f5198601645c8816d001604ec80a851301421fb2021c38b0016010c00180e910ea08dc27d81f7012a406437192430196363c3ea87f883ef010c0748f55046e17d443a80030d6200cc0fb83f9075a0dfc88580cb153e37e494f8711042907de0748f5510ea13ec11b85f5002e010c001947d03ee490c38a851301432de4a5390bb112a02820fbc03302be1f3c00580cb1b1e511a074c043001607dc0748e7b0be60d5411483cb02761abc205848b226e00642e3422981d239ec1aa85f303ee010c001800b00661f3c11486af0dc604ec1e080cb1b1e16b2114c0e90086000c1c5848b0032002c6c780cb00661f3c0af87f480330f041df801881d307dc09b804300060e2c00582bf1fda3db42f682290d4a0d8c138803304de388c1e0849109a22de407485890b16098437742718aae0afc09b8f6d04521a941b181f7008609bc71183bf19de43142a04229826e3db42f68fed057e07dc02180030716002c13783c1077e00340198229101a1ffc07485890b16098448686ee81d3000c01987cf01e603a474180b705262b7c3778989010220e4479894a81d3000c01987cf0bb204dc055890d109a03a42b28ef5082a0a4c4c88aab131d08a6021800304de00cc3e783c1077e003411481371eda17647f682bf03ee0e2c0058e331006132c1388363045e1a6c171858905ca02ac07485651dea3f843df84150a6e19241708ad685cb02dc28a8c4e85c7000c01987cf026e098407486ef0156162c7ba805d096e105428b8ffd0f7e213432482e199b2497464e898e84e309bc1e08229057e07dc09b800b06961aaca3e804b1eea098407480aa84df))) (q (q (ReplayFast.packedGroup 6 0x1f741b586b50b161fa2071c39107020d3c405403b8066002c06489cf06d600ec07189730636465c4c688f5113e0b2457281cf1401038e07180fb1b4506ce2ab8b8a81f700cc19580e30016155c07d868115320a3c06540fb801603244c680fb1402461450340fb81c6273c00580c90f4e19ec01987d109f6155c58a8d4305f203cc10f9197131a3e2c0b18007153229a450340e3a26a002c06489cf007603cc18282b1043e3eda044c0cb0fae0e3c958408784ea2a9a01dc957139e002c06480330aca021c4b9803b1406263447a830f011203cc19688351f4502264b98565001603240448a070cce2a64058ce2b0195021e4ab8033139e002c0648087093a28049c890e28077255c0198621001611fc1969411001603243e889570cfe02c47ae90e2804f0da47924019800e4444001400b8016219c071803301ce002c00c803b20fa03ea005c00b004e00640cbc02b0065002e0cb886701c600cc0738027003200ec83e800b13a606cc0039493019506ce0cb8003004e273c00c89d30076275400580e3239a41f45df8dbb0195065e0138987006600ec83e80e30032039c07dc0fb047104be0ca833a81f7038c00c803b101e0eb481a4027804e1e9c07d8bbf02c5009e013803b025e42240cb800320fa00cc3c683d30641065e01385f9007648fa097c03b004e17e491f8019004e1c8c01d809b025e354400580e3239a03cc95e81971fc625ea0cbc12f004e364c01984010f2611ea097c0190066038c00591cd01e6086c501812f17de032a097c0330032009c2fc803b20fa001c001858b08a5009e1e980190f4e03ec0b184650f4e03ec0b18bbf0f4e03ec0b1800707a6038c00c803b0016026c097802713d2065c434402787a61e9c07d8163000e04bc01381978cf6038c00c8561055a2f042138f4d041e396a013c7a701f6058c003800309e20f4c09780e3003200ec00580f305ba29248718197004e01040d6c5610cf21032013c2830ca6002c3d380fb02c6001c00180330b160f4c0978019007623743c78026832f038c00c89490cf20b2a097c0e30076002c0798a1113c6284c347895925a21584491897481f700cc1e980190016038c01d907d01ce44aa071c0190076002c07180fb078a032c0cb923b032e038c0978019001616ec097803b01f60f140658019035a2eac0cb800b24b641f407986f1039227549df830305b23bc456041ad832e00ec07d83c5019604bc0d681b313aa0e544b641b381f600cc00c800b078a496c065947501e506b607d8033032e006400583c524b6032c9d58e06832f03ec4098c7501f700cc01d809b025e038c00c907d001603cc07d8007000606b40cb8a11142625d45078dc90ca61d920d6c0190076002c16e41978076038c01c878d01f6001c6e5800281f700ec07180fb0032002c07980cb24b64564a3640fb8aae03ea0afc2a3142503ee071815f019600ec91f86d90066065c00181ad01f64a7c84e41ad812e00ec00581ad290a1c7c2d991e306fa089c1fc835c835b13ec00582bf10a636da0afc4fb00163f3c04685bf02be0afc42984330a89057e1228fcf19de09dc04683ad09f60d941ae8adb035a35ea097c12f131a038c94f803302be038c01d90890726000a0cbc03b0136006483e800b0196496c66f90de82bf04bc00c803b0066002c0798da9078a44c4065925b0c6e381a097c0330aae00640978da9093a0f140cc412f80661e3c00c80e3007600e42ab9089000604bc1988cb3042a032a097c0e30076422400180330f1e00e409740e381c6005c2f4842102be021c369415f8aae038c27d84211c39038e27d949d01c503de8988cdf1319038e07184fb1d060b5a071c0e3057e155c27d803b001602ac7ba80b7178219e407b80070e3e0d2414086d7031d03de52289050b36083c137845e81c713ec071809d05ad038e27d949c803300ec00c8053007200ca00cc0530016038c0af8667003200ec07b800309fa025c8e788670366065c58a85c3036a04cc8f341b58016038c0af80f70006025c01d80190cce13f48e788670366065c58a85c30066371494f907d17d24c849a94197801600640718867032e13f40af866700761eec0da88eb17d20eac28d41b5801600644338337012e00ec333815f09fa473c0d9800d1cda04cc8f38ee90b8906ce03c88e10f0217bc0999500832f1f6c3aa415f9902057a07bc03b20fa4a7c01987e301c600cc2c5898d007641f453789cf0ac234b2071c019007641f4019929f0ac219b4071800709fa1c7c25091cf00b6015c0f880411fae1d442c4861081c73bf4071803301ce00ec04d907d0016065c40780f6832f000c019929f007604be83e832081f713f42b2940b1fcd038e0718003000e030a071c03b20fa038c07d83410065038e00580f301961e7c01d809b003241f466f94e2803300643378331162a002c58d8d8f019600ec83e803301ce36a44654019969200ec005819700323dac071805315e614143c084ef025e45ac9b281b32a02356c6f49370803319bc0cb8b0f09f600cc01d907d000e000c0af91cf0032445c0b641979dfa19bc01d8197000e13f404b812f10323b242f28bf71972299c15f41979692002c0798033045a00ec83e800300a605b601c8320803317943378b49007620647378ec92a123c148188019096a531c04f415f8cce1c147ab880d1e82) (ReplayFast.packedGroup 6 0x40cc66440c1891e17cc00b8007174a030404d8b050b6e478c11a8c4d19461abc025813b06c1030624785f3000e2e94095813101861d6c06040c3826204ac284848f0be642d4a5d8ca300ba11f400640c180162332058c00b000e2e94099812b14661edc6fc80b925d2508c0058007174a04cc5578a3325ea14fc20c8bc28137001c5d2809b21fe03f42cb85b48137002c74d8007174a1d8c5198585090e123c15f8ab11af6276c9a68998811b0014a114089980e2882034c23507720f1a02fc00b1466013c4b189db063e32444f6404f8016495201dc03f00560ffc3d9803b00be074c0278fab02323c3403b818120d213ac0ef404f81aa013a02fc03f04320bd47df81b7009f24bc6ce92c680771ecc01f8c7f125e3eac2748af905da11d42018219036e4b1a019c563081900ae0ed82bb0bca326a00fc64d0516263a00cc1f307f5002e00f803b009e00ac00c88670186158400c820b253e424c01980cb001603240328b650f364614507404f8076032c00c88670016013c0298e2906622dfa027c03b0ac200644338019041622ea01dc5610032002c064880f1966368478c82f9007626244b789e31c5e00ca01dc5610032203c3df86491dfa3c646d08af501e6219c43e809b01e200ec0af897a8077158400c8867101e368478c8efd10fa03c401d88e912ea25e435984ad0ac200644078da11e3225d457a80f310ce023477e887d01e21e8c04d84fb0f7e192472b85211186355201dc56100322bd40798867101e368478c8efd10fa03c48ec809b0f7e19247f1401f803e149c00c800b10ce00ec0298efd1c52203c19881ea8077158400c88670a4e00ec1988333008206b45038a0312e628044c681af18a600ca01dc01916ee32cc86f401f803e149c00c8561064e2ddc00580c9021238a457a8d452559009e00387930005007e0aa8019004e002c06480f30f4a00ec046801e807700ac00c8867008203cc3d2800b0192149c019803b035a013c00381b30005013e019800b0192032c83180c50c262a0201dc019001603240b38efd101e4ab2015c18d0031007e66780ca8033007c01d804f139602c44a8854f003203cc06287a50b96002c06487a717c6058c0038c7b0005007e00f802b01da0302015c01f009e002c064801901e60e346c5401f803203cc03482fb00160324073804f0f4e02240b18007206e000c1c6802b03de357401387a518b613c416a80c700be02c44ad8033127a1b14572801f0ef9017e0158b490f4e02240b1802b00be002c064801901e60e3403480070006316c01d80e7009e40dc4ae80fb006503060278953016351340154089803203cc00580c9071a0224027802b001651346c54089803206d2013c00b01921e9c3ee87d7004d01a60278989003200ac01d87a700d2058c003944d203901a600c80f3009e26243d2808100161652015c00b019200ac0658019009e03cc01d8fd30016032401580cb0fae013c00c80f300d2020441f4069805601a43c780328057072401580e7009e002c0648019000e40dc4c889d327060f5c4bb402b8016006400380030c4200cc62c878f038200aa034c01901e6002c05880c8809f01a4005804f000e000c01d83d9006501a600580c90ab60064079803b00d251dc3428033253e24f47de83da80d300640738069162a0cdc06d929e80d319e494f404f803203cc073800b0192032c3cf804f00ca01a43368679106d01a607386e4809f039c3428e72804f000c00381628033009c02780e300d2006401d800b019226444e983690112256c0be8311226a33e2027c0190016032c02793630112002c8d3404f804e039c2af804e80d3006401380e700d22874027d1350181006600c87a70f36058c3b08007000600cc01d800b07b1006689a8621009e4a7c005803326ee039c01d8019244902260139411037e116463e404f81ce009c2ab83e6804f44d40e78027032e02240038003007600cc2c5800b01922c84027929e8113073c0cb80e7001602240644027839e009c0cbc197130d009e013894b01ce26544b382830076002c064890306d600ca013c03b03da055402081cf001603240cc80070006009c3ee84f1035a25dc4ba87a11a990666073800b0192032c6a28f6e804f01040e780e7001603240d681c7033200ec0058027019107b6073803b001603244c48953139625bc01389e8839f072400580c902ce073c4c491251395073e00580c901961f5c01d81550f3a019447e87f48393039c01d800b0192001c0018167006606ce2c58e448333227c50940e7977e066400580c901ce06cc02992ac8367032c3cf80f301ce066433380330076002c0649411114e06cc4c388c5129506ce0cc80e701961e7c079800b019200ec0198667282206cc0e486c31f22071c4a441c98cce2c3c27d85e5104612f20e3c89f12b106ce3ce8e77073a25ba073c0cb01ce1e7c89a80f281cf44d4065800b00660a3c0734199801600cc01d8bbf0196071c24e81b3226a039c2ab81991f91039e00580c901ce321a0d9c0cb24b6478419581b2838f2efc065800b0cfe071c3cd925b26c650448d341c78cfe2efc06580330076002c0648065255a1e3c0e3859d0b42039c1318adf0006155c718904d05ae109c2cc83ef151d071e00594328387001c00141c1806600ec2c5800b1c4d06d63ce800b019200ec0aa8c8681f7)) (q (ReplayFast.packedGroup 6 0x4400187cf0146276c51990d903f202c48ad89b1011a179c3b186170c922982058c01121b207e404685e70d5208d467780030f9e028c4cc800b00061f3c4f68a3303f24ef454640a3802207e404685e70d5208d486c80a319de02c2051c00b0022000c3e790d903f202342f386a70d5208d4016807f014626c44cc83ad1466096c2338a2128a207ea058c00b0022000c3e78a3303f2436404685e70d5200b4353807f133208d405189b106021d8c1e640a3875a0b4415b915b06da2cac6938c70811b004400187cf011a014c400409b8ec64ad2046c01103f2436404d808d077a456c060800b002243640fc82b700061f3c50b8a330ed62a344cc91df23ba2bf48088cef017e028a046c00b0022000c3e78a3301364ba44d8808d01624344005801100061f3c5198763047d02c600580b103f6004400187cf005a28cc0fc90d90ec638cc2838aa5001a207426e899919622882046c09b0022000c3e789b10162436403c808d19de202a046c09b0016004400187cf14664ba404640978ec6025a060c00b29b102c6005801100061f3c51992e903f243643b183ad012d026e005801100061f3c50b8a3303f2436404d82d1056e0ef48ad80b1144202e40348d27086102e600591df146502c6005801100061f3c51985ed118e477a04dc00b0022000c3e78a3303f243643b189b1013632042f689db060e1ebc7cd92f48137004400187cf0136285a051c00b146627b403d8c7a8137002c00880030f9e28cc510864d136207e486c876319ce025e53089da805b002c00880030f9e28cc0fc90d90ec608dc2fa823d012a3b444d883ad13b600b47aa8a9f012e285ca5391df050a043204bc011002e07e411b85f5202a2b6486c8ed1075a000c3e780951332276c267838b047a26c43b58801112e31da016c00b0022000c3e781f921b208f44d88a331da20eb44ed830715b2005c11b85f5202a133c1df8513012a1d8c01686cb100207ec6458b8112fd00b6005801121b207e41d68cc3028e000c3e78a3313b6005c3b18a17294e00b43a38e81021900b6005801100061f3c51990d920a6343c07c80888023001c5d2802d0262004415f8133046e17d404b86af16c6025454e848d07f23ec41e740978016001c5d2802d02621bac04d802d000e2e940088133057e04c409580a3012e42d45e8857d0161025e01680a3000e2e9409886eb03f6025c00881330bea0afc09585690ee6030427e80b10d621a542bf919309b23af453681a714fd02c62fa8b2f17d601740068ddb1d65025e00581630f9628ca008c007174a00b42b480c3018200440b18bc5012e02e4a1140978016001c0088ba5005a04ac2b987b71bf2173a008c7cb0016001c5d2802d018628cc09580a30f6e37e49748017155e02c424785f302621d8c90e92b5012e0be41178d8d09b210940088d5f2a2a0bd484983012959030650b87cb021502e60058007174a00b409880971b1a1bac24785090afe028c04dc7cb0b9d025e0038ba5195e001c5d2802d025604c42b985f300ba1edc2598412805b03040038ba5057e00b41b18f55045e3a6c5d0402d800e2e9406380970f96058c4cd809b012a039c05c802d14322f14631409b800e2e9406380970f960324711809b057e036c557947301963134006817502e603d2065d473155e3a6c00387cb1336277415f876b005a032c02e814f015602fc0b9800d046a0d941c594888197001c3e5899b02c608bc12c86a90bce032a06dc0970f96026c06d40c9800e03ba04dc007012e1f2c0b180ef26a1025e0058a330136276c04b83131331025e04b809b818e001c5d2837d1af6121c56c80c8812f031c0038ba5057e025c62680e71d36026c055814f155251f41a583bb03c9026e0058007174a031c0738c4d14664b1c01a80df12c600344f694730aa2026a073cad920da12347d8409793b626641b380c7000e2e9415f8763218e26c407380ed15b212349888007174a41b4067809700d503b60038ba5057e1dac74d900d0155039e0058e23133228cc0a78e5d15522e5c02e947d04960d2c32482510d5217b49c682251d21031e0038ba5057e031c246869f0d461a541b2922f012e003206dc00702c604444cd80cb94322f145cb40c7800e2e9406385870b063a6c11b813f00963d52063c007174a0afc06390b7019343fc45b40c7845e3d2c1b1827d04b21ab43bf840f0b0d03060038ba5091e1424582858521fe363426c85f3045e36bc12c83611fee09f400840a3800e2e940958577014604cc2f980c301823aac10940c18016001c5d280a30266030c2f98577026228dc3b18a330dd64ba4060801104fa328c25a804b26d2361c15b92d28183002c0038ba5014604cc0618a3302621bac9748a170be615dc09587730ec6135c5e18415096201746328dae814715dc0038ba5026204ac51b82bd046e17d456c813f0dd612d402580b9145e01749b48a1704ae4e840e2806b29e2028a04dc0c1000e2e9404d81330aee2b6204dc599013503165ee89628137001c5d2809b046e17d4644409b8016001c5d280c1057e1dd43b18a3305d63a6c04d89db018a123458f858713da16745058bdd12c602dc7c480aa818b002c04d89db000e2e943b18a33001a313423440c1800e2e942f9848f018204ac098875b0016001c5d280c101862332060c0c1000e2e9404b8b050be6) (ReplayFast.packedGroup 6 0xbc417b8007051a02340f380790069025e15b83bd06ca05140168097011e0adc1de8365005a0bdc04d80a3014a0a346af85c322b5029615b83bd005a31bc2f28a630c31028e1de82b7000e01dc03c808d03ce1c642f294fb22b5026e15b83bd06ca0bdc00380a3011a026c03c8e5903cd028e15b828d0b722a9204dc00b056e0ef41788035806a43d2047c2b7077a0d940a2802d05ee1b6c04d80a5017e028c677819309ea187c43d808e817f00b404d81450db60adc1de82f708c209ec136850714c619d43ac861f1d9611242a240a5856e0ef417b80a5014609ec058ca2522b5029615b83bd06ca0bdc00385eb032602340b784f50c31028e0f387050af2197c8ad84d51f72441204dc1450db6025e808818f0711023e2a1844b0a9100b61de82b7000e00b41a3835c805b00b41de82b7000e015c13b915b144a037c29e85e91a65015ea2f823b00ae344a016c3bd056e001c0448231005902268de808c805b0adc2f5891f00160adc1de800705fa244c011802d22b61bd404b80891572023a04bc00b0e0a458c40e816b1651023e15b8007077a0bf448982f9017e2cb40058007000627ac4598cd28113002c2a58e3f064a0414029840d0e7e2072016c00b056e001c1de82fd12260be4008817319de0394192824d1db23fc2011c00b077a0adc003800314660bac016808922b6008c0468231033633bc81d82f680470ef415b802305ee24e415b83bd00460bdc044915b005a28a4003808f04e60d740a280150152002c51982b70b4625fc1de82f703c6288432a81c505d6289404b842b1729025e00582b7077a0bc417c918d1465023e15b83bd00460bc4044836d22b600b400684d50996023c1ae814507da03042bc86db0161023e044915b005a003426582b7077a008c1b68007047637dc02b80b1002a02a426f4023877a0adc00380230112456c01683bd056e001c03c849b04e6089c489808f20e24d946898059028e125404d80972171026e29f8b9c811f001c1de8079093609cc113808906da0adc6be838900160adc044836d000e0ef403c849b04e635f44ed891302a6495404792c7012f041c280408f801628cc4b18bdd1415022601683bd056e022404780971ffe517a04bc0071a26015c0a28d811121023e00586e314660ef415b82f7038a357c385871908a22882044c02d077a0adc003808d0336022417b408d86ba0e941b24089805a458c5108277001a1c2c0058a33145e0adc00383bd05fa244c17c925514a900b61de82b7000e01dc03a802d02e605ac24d80d501c2456c845816506be04bc0d182fd122635f40448dd91fd202348bb8665042e531c227861e811b002c51782f9146627b44b1855122ea25fa044c7390e7e1862016c3bd056e0bdc016915b1f7205bc75d402d80160adc1de82f7038a28cc1758a290dc600b489081d318de25fc51086551ae100b600582b7077a0bc417b807500ee005c2f4817b211600b438286350842185c6fb835d006b0fb440e402d80ee0adc00b817b21160ef417882f700ea1c840f38739102213d419481ff00be187c201915c802341f400587730ed6004400190d903f21f3c519802d0dc63e0c38786ff078228840fd8651011a0adc455801100061f3c86c81f9005a3e0c1e08089142e00d404682b702d60d7c20d801100061f3c86c81f9005a3e0c38783c1012e022450b88010c3a004400187cf21b207e40168f830e1e0f0404b8089142e200401a808d002e09540de861704060844489408d8016004400187cf13624364016870f144228cc37f81fb0ca2023201ac01100061f3c86c802d0e1e07e47c183c1012e022450b88010e2e0afc04d906d06be00d405189b1011e11ac283880702ee02ac1f88aa881470afc17b82f103ce08240ff8618811f002c00880030f9e27b40fc90d9005a3e0c1e0809b20da023c3878a2114661bfc0fd865102ae1b8c46087730ed6189c3128dc1039a10b201ac01103f243640168f830782026c83680972132428401a80a4813700440fc82bf21b200b47c1816b025a002c00890d9005a1c540fc80030f9e1c3c7c183c1012e022450b880117a23fac5108a330dfe07ec328861d03260bdc28e40978efe17d42f9812d05c100de15f8036811b318c4cc40898112002c00880030f9e4364016870f144228cc37f81fb0ca2026a044c00b0022000c3e790d9005a1c3c5108a330dfe07ec32881f90dc61dac17c808913623aa4489408980164344519402580161b8c0128a32805b00440fc808d005a17cc3548235011100b600890d903f200b415f90090113002c04b801121b2000c3e78a3319de00140fc80a3142e02343b1921d180e030c82492e914420be467a920901b900b604b8011011a00b40fc90d900fe1dfc2f9809d011216f4677823504521aaa03fc6a900fe1a9a044c09702de170c005801100061f3c04b80a3142e023451990d909a2309c00280888163002c17882f703ce404429c82050eb2207204bc00b0022000c3e780a3142e28cc0fc90d922b626c405885ed101628841d6864d012d02c600880b110164362058c00b0022023435381f90d5208d486c83c1001a000c3e7915b136228cc1d689db060e133c1c5802d0162030e00580030f9e28cc3b192f50f5d02c63bb876b0a0e3c6c2a440a3802200b404685e70d4e07e40518405057e04dc5b940a38016)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec64a4043801600b43588025023a4bc400380030112010c0628a328113002c9788035141501be32693d280bf37e42fa85f31eea1bfc02f88050716200c6ac802507a600b43bf85f50be61b34358811d000e01bc9f3853b0e8a022400583d325e2147c72d8589082a023c5018bdd12b5023e04791031cc1023e00592f1180e4202044c00b141228cc4e2868b12c101be2f985f50f021dfc6fc80ab028e06e202fc6ff1bf21dfc3c085f50be601bc34c874b00be16f421c84da80df42840908f750155017e005869b004a047497886ff001a010c5198a171442193402f8a611361017e0058a3307860f1c8ef4043801600b43588025023a4bc40038003006b34346e589ba805b37e4012811d0dfe001c02f8089154a0edc01687470e9a1d2c0218035011e243475f800d012e3b4411a87810be601bc1b240978a961bfc55280071d7e0034405823504fe144c35781e90816101423640358bda00d2021c00b01120edc3a386ff1bf200b4552805f004a04749788007142e26c402182c1006a2882021c00b01120edc3a686ff1bf200b402f802507a604743c085f50be617b434d804300de0d9487d938d08c6477a044c00b00be37e401283d3023a4bc400280890f0217d42f9869b00de0d941de87c70f5d023e65289a7180e26a2044c00b01121ac401283d3023a4bc40038003011e017c002811d2711023e00883208113002c02f8005004a0f4c08e92f10dfe001c0018b6d011218fc215808f1d7e202c2ce80971ce24bf204bc00505d637ac08a408f80161bfc0038b6d011218fc215805f000a1ac401283d3023a4bc4008800309aa456c04787e318f2162c4d28a3f19a1023e5058ce513d9022637f866b0e8e0db44018533100a05d42688ad91c1d017e00586b1023a4bc40038057800628246e58a32806b03a45cd800c805b456c0d086ed19dd0096016800b004a33d44ec402d801604740128a1513b200d450f85db000e000c02389eb09e21bfc45191cb25e200443d5402580160474978802500ae27444ed8089005a274c326805f056a1bfc8ad8cef00d202367738e2480bf002c3268a4b1c4900b600586ff004a17b4a7b8007005a015c7bd89db023a4bc4008805f026e283472786691d4a2db475f9105086e202c0968173006e0afc76f80aa8113015c4c3405f9952025202bccf5004900b60128cf5139d0096005811d25e2004417586ff000e000c01688a3008e00d402b8a03134a278450080251375015e016800b006a011c002811d25e2001c001938900ae3bdc2cf8c0513c9015e01a8047000a1bfc408811d000e000c2c594230c92443414e909e806b011c40886ff069a39ac8a885c2805b047401689d3006a047401689d30bda001c4e786ff0006192431f842b07be33944e54035823a508c1ef8004805b002c4ed89d125e200b432692b50c9a188417c899f139e00d44a88553210900d615a80d918fa3cf41ff843519de1184264402d8016274432692f1256a002c16887c6804b0ac467d402380221f9a00acd210fcd004e76c87e68013008c1de82b7000e002403a801305ee118413981e306ba0d9460c81450029004e005800900f2008c97883bd000e004424d827304ee08c48ad801301be03642838d330a76102401282d303e2002c01192f1056e258c5058bdd13b62f7c8ef40258016008c00392f1000628cc6238dcb1411004e004800700f20ef424d827701610026009800906da1bd40b9837a80130adc1de802d06be0d9c011805700160adc00383bd0026009417e8913005a0d7c1f682f90112068c3c28009032a008c978833f01aa491489180a6805b002c15b8007077a004c01282fd12260be404481a30f0a00240ca822b00464bc40b58d13028e49147be8143224600b48ad836d2052132c1928107103a149448484150c92029c00592ec805b002c01192f1000e000c38582a5014e025a004c009006a2d3a004c3bd11420ca481486f522b60be415b800705fa2f1c04481a3032a008c1b3802d01c2015c004805f165a120c2a88bff12b9015e0059246805b002c016403580160ef4450832920521bd48ad82b7000e0bf45e38089034606540b5802d8b4e4912012d45f00ae07f2009c023077a0adc00382f7005a076c0e9945f004a0a3460c80130029009615b83bd00460bc480882f703a602341028539004a3ee4677814d006a170a046cf7d1bee52ba012c00b20220adc1de82f703b6008c9788007000600448ad816d142e0094510402d856e0ef417b8023000e00b436c808f033602341b2816f22b61ce437a408f804600b436c8f7d056e0ef417b81e71bee3204a57402d80160adc1de82f105f20bdc01192f1000e000c0168785033e079c31885ef0c7244848ad910519de132c04780c122a60a9471f82b3012f002c978801107ca28ca047cc8129821d62016c00b056e0ef417882f905ee008c01681e71ba20d9c923800b25e2029a016c3bd18de04da011c3bd056e00b417b80231ba222445a782731bee04bc04781e70bca1e1430e84070151023e01682b7077a0bdc0118dd1112209cc6fb812f0a723eca01ac4cb0eb1008e15b83bd005a0bdc011819b04e60d4ca2f4023811e00d43588367004600443f2408f8016495c0114035811e00b404b8035056e0ef417882f70c6a0db41f680c0806b002c016808f056e0ef404b853906ca) (ReplayFast.packedGroup 6 0xa104c48d000508162d980028407123c00141ff890e000a0fece9b000507ee281800283f313f400141f7802229c20f9c78f002237ca0f6c011193d07ae27f826083cb19647e241e38aaa0f6a0efc2cd1be907763cd86f683a7013c16d41cf8d820dca0e6c20f0e6900860108f2c83931e0430741c783520b7a0e0c669061506fe27f875083730c9471d41b58cee077a09ec811027906ce029840c835b049c12e41a3a19e017a0d0c67d121d02d633880b4833f0ebc846419b8a4e0d120ccc3b10875044e2f981128063158c018401d8ce200720cbc811176506564088546831b15545a1418b80963de20c0c67d15c505ee33287f682f317ac34341778bda410a0b9c5ed2a2903ae19480ea82e34f54043416f89f60b5a0b6c50b00bd05ae97a808682cf549c0394165a7b206920afd3db00e5055e7d0803482ab4a9c0b140f7a092021a06ace61006902665268072805300a405e403b9dce048417c800706260c644a8803b13a6026406a40eb81b20ae428380ea81ab00fc3388156813304847738007062600ec4e981db0632254417582f91ce219ac0a991c90e0a39b42e5935120f62da47df403b800e0c4c18c89510f163b9c09083ff000a30e47738121000e0c4c18c895107fe00143c594191dce048400383130632254417c83ff000a301c4e885630075001e773812105f2261c18f894b01ee00144c4808101aa026401f804f02aa001c1e84155857619c48a68157294232aa003c007282d03de4c3831f12963b9c1ff812081d7076c8a682f50f02049c22191a9084a152206acee70242076c1e88987063e252c2938005000e26540278a7681330484189831f1296035417c919b05ea0c4c1758121077650ca02bc5870005010e94f8042800f158c07b801326a2261c1758057130a001c001862b1319015e07b801326a2261c0a180111dce00fc34181ef02420be44c683ff01d626243c88eeb18c22cc4371838b07aa05542e885f300ae53540014007800e048417594330b3a0264040415783b60aec5688865170e36520aac12105f23b4443840f782aa000c0a1801105d604840ab80f726a1055e0018057009e0044004937882ab264c4c3831f12960f447738121000e4d441ff8989276626320a9c66b03b624cc5a8814f8f0240820a6c03d084e158c7a68e570db5050e4cc80870626276a09fc5e90bd6037a09dc6510c4d01be95a806f0f5d002e005884e825f002c24f412d80162172090c00b0f8d045600588ac8223002c173410d801622ca085c00b1fc904260059290820f002c623410580163cea07ec00b08b903ee005900081f3002c69040f580164932079c00b258103c60058a4a81df002c93740ed80164ae2074c00b24c9039e005919081cb002c95540dd80164bca06dc00b24ad032e0058ce88193002c8e540c780162ae203ec00b00f9031600585ae8187002c44640c1801638f205fc00b1c7d02f6005897c8177002c50440b1801622f2054c00b13b102960058a268147002c19e409b801626ba04bc00b1459023e0058814811b002c40b4087801628ca042c00b13d501ce005899680d3002c4b0405f8016287a01ac00b142900b60058a3c804b2ec403240158c9a508a009c00b000e047401283d325e2004400a8a331a42004a00ac00b000e000c08e8025006a005401692f1000a010a02bc9990b162632021c7af180e0c4c4c7402d8022280c510858b193e264200ac00b0dfe00b402f80950a0e015c00a8043004a0f4c08e92f10f8e4ad43d786490a9601a4326808500e501a6005811d25e200941e980350dfe010c00a805f00ae1f1c3d7854b256a192401680950a0e264404290ce80bf002c00a8043006a00941e9811d25e2017c3e38069142e2af4510406980160f4c3e3806925e2001c1ec800280d3002c97881791401017e00592f10022017c50b8a212752266202fc0070006017c2c58e5f140626343268f9480bf40b45ee83d3193e0ffc4a5405780861bfc8ad806919dd005600580251466047497880071db2004400583d30029010e01686ff000e010c03c80751f764bec02b82350d521aac3c085f3201202741144057806a009408e800700ae002c1e9805f132e2664886808c80bf002c1e992f11ebe002c51989c7142e02f44bf40578016001c001811d004a00d402b858b1466271c50b897f017a266202bc00b1412282c4b9898d221a2ab2021c00b006a00941e9811d25e21bfc677880b008610e475f84971a5e015c324818b001641aa02bc6ff19de202c0218439001a05c4016802507a6001c02b90c500b6128c81c40578dfe202c75f802d0d4e1aac866877f048e2ee43ac40438dfe33bc405802d004a0f4c021809500ae507c24b405799de202c8228ae8808733bc28385550a8100d6016803500a21bfc04a8c270bda00941e980071c9e19a4752815b086e3afc8628e23006d00d60168c270dfe17b4354800703ba2e3402d90c51d4900b601283d3000e1b3c0168035010e1d1c7408c15171a0a1a01ac0070006047401286b1005a00d400592f100860014047404380164bc402b4035801600b436786cd0d62009408e92f10dfe001c001805f0086025c01a8a32812f001c04b854b0136036488390c50d5e2e3421c8435092e247204dc00b25e2001c001803500164bc4208409780164bc40038003011f00d49c440898ab2)) (q (ReplayFast.packedGroup 6 0x9467a68555053205bc33e88d70bd23a0c2a1910f0872109c20f8781015e22c4039806902c6070c1da8cef043e46ec75b8291096a073404d861f07e60aa417f8242824719f446b85d902de1554213841f053217a4887842b047e02bc3c084391e9a3a0c2a1859d013a042c4588123132a257c518831903860ed4677821f23763adc14884b5039a26b430f83f30552090e0d3824186ce450a091c23f232a048c4c88a1b0d6a113211fc04f010e08a651089990377258c517831914a9042e008810a813b3d342aa829902de19f446b85e91d06150c2ce8011013a042e3f781ba813b3d342aa829902de19f446b85e91d06150c04e8427083e1e0405780ad1162013c33e810b038608a4677821f0b46016c25a8e230e8a41c430f8d5d1ca506de099821482fb090430e417b8bca197c1214161874220a20a9c2ff00d1027e04f8250825f049c097939a813f013c04f41079aa6021204fc10702c6070c0bd809f09e2011c042409f820e058c0bd80a5013e054c02381c300be177c3ec816082f7041c0b181c3014a1f6405d8087038602a42c58c9f00e50586063877c828f19942f280e901e605ec0ed824301c2224a09cc10d0fe9041e3f78107006a02943588147010e08c435e86bb02c2069402980ef001605f409c867701c905f63f780ef00be05f465f8c0f150604341c5809b027e1c9a0bec7ef01c904e63f780ef0176185c21480e500be1f4c05881b502722024607804d09710586083803500a6021c1188147020e00d405d80a500be002c0be81b70d6208fc01e84270cea467c0b0855500822be43c085eb048b0fe4531423f80be1fbc07786b10cee07b415f820f026607e43e987f1181e16741c5821506be084c6bd420f8bd635aa0bec17d00bd07b62f48db2837703bc88c41b7a76602120bfc0f301d20c9463e8f3d1f023a720bed02b0175051e0438107006a027c05d86b10462051c2c487df0fc2162c0be807303f205fc0568fac82ff462c054417d806a00f40344147814a1f4c03980f91939027e0838035013e09140b180bb041e1dc43b480a500e6019415481a50136051c2c4815300be32fc2ce85a104c6092410a4153820e014c01a414782a6021c03980b383da02a204fc107006a021c118823f02a609140f781630152083c03482a7014a1ac403980f905520c4404d8161036e06ec0be838900ba2cd402f8c0f07160d7c04f8147016505f635d86bd0d6a02ec034817d016204e440d886302fd096e09980aa84a704cc0014245848a01cc1558009034909461188086849b07ec26f424785520694004809a82a7054c107c107006a1ac4043803d0461051e0a38107006a02ec0438009043e08c40b18b35041d054e0a9824581360aa4039420f8016083a0a9c0870462041c01a80bb014a01cc15581a50012058c123815d048a162c0fc824921b6085459a859d02a505762a5815d017d09161238073055606940048163010e08c4168806907a61dc40838035017609140fc824921b6085459a859d0497002c839424983f22b6c2918421026617ac699424780e60aac0d28009010e08c408380350b1201cc15581a5074e0b4403483d3054e02ec358822b048a02fc8cf81610bd604fc3938a6284570e9c10982111af6436c02e835d049208ac0ea8132848b058c15587710eee16845fe8f73058e1fd211fc1a5055601ca107c7710eee337a059c133041e02ca0e5c669038d06ae1058205001906460d581cb032108ee18a8068820f17e40834239981e017a119c2b70176029404293b300be34cc2f885ef0266517c512821482a732fc02f40f180e60be407880c502a602f2118c0a50d6a025a09ec007018201cc01d813d22ce001c09e80c100e600ec1e68229131e001c09e80c100e600ec4c3843d00e61ebc676854b02be034c4b3422980a6001a09ec053253d001e0608073000e04f494f898f00e62af44c8413d932204f40278073018200ec4cc8e250caa1ebc4b3814d02bd044e52e8112833b141c1198ebf1b7104f604c8073018200ec02792b4818301cc0278229027a06742a5815f018208c404c8c2d007e08e4213867d083e11ca11cc98d027a26540e18fb5131d08c60d48053022230b20cec073009e04f44ca8a77243a26440298166827b013c039813d131e06743d792b514fa057c060864d12ce06a44c8419d827a2044114807305f214a408a829d007e1a0c5da8dd72122428c12a83f4827b013c0398675008e001409e819d0f5d08a61148995009e01cc1188005243a1ebc324819d0452065c4ca42318452011c4ca422987661ca40278073045208e40b3921d04624ad2114c073000a01cc394804f243a08a4324865d0132059c17c802b8056259a11cc07307661ca4027829b1322026490e8a550463057c17c822d98fa036448882f0845301cc5968998833b01cc01d8a2505f220440ce8529022a0a7408b846e833b204451283b30452170c495816905ea0bc41fd819d053a2c640f34229876620443858804844f17c40f08c9a844b07645b341eb8be607aa0e9c0ef03a5073633e81cc838f3dfc0e3407f812a01fa000c6b50001087e2b4859a843715a42e342198ad21242001c5850005085e2bf8002842b160400141338266000a094c1290005084e2cb8002842316640014125824a000a095c12b000504c60988002841f15d4001420b8b6e) (ReplayFast.packedGroup 6 0x375c3ac93cf03a24e344088155010e053487d80d100160c2454181a506c2270409940d18a0e1aac5b581a50126080c9f385d71771031e0c180d680f304e408a856300f2020610080c680f3007c03c80d102c501e600f8087027204543f7807900e2020407681a9010a318405d408180f2031c08a4079822a00043998079003e1fbc09c811501da06a40864079803e025c07a80110272045404081a900f1020600f8087012e1fbc0278139022a00fc000812105f202ec2b1803302ae03b435f867111be1e4461a85890b1607e4040821503120032069d3cf275d02de10483f8816b08d438b86a88157021c03981a506e2070c04ed1f7017502560f9880880a301442f680950d4e082410181ff07f2003401bcd7b006d011636e8dab008a1fc2040c5ed0e2204ea03dc0b500ee048a00fc015060204f44cd807b003e020494f809d028a3e7a04ec081022a04e400f929f03520ad2040c07b002a0c0409e899b0102014c7cf408182a6007e03d86e3022a005418080010272192404081ed041e04dc05b801f00a62642040c649002a0c040008139022a04840ab81670c9a0a743ac899109d202d203dc07b00220054180898d0c92045409e899b05d6000409c8a830fe226142ce808104c616842ac809d03da083c15f93e7026602dc055409d8f52192400a8301027204540ab8167180e034c4c8407b822a0054180813d027207bc027921d0a96054c03d81a92126080404e4153809e051690e811502420a7409c81ef00f613ec34187310062072c4e08dd707c6064c03a8061a7ce02dc99e400185f2048408a81390002018414e814481a7034c6cc8542828b00fc341909104ae087209cc0150a52054c0394125810e039e00887e280d71e4c04b406180d6000403080d18176070c04b81570f26021a030c0f302aa01ac0008015022a048405d803f05f2004436c80ed0ce206a42f68085021a158c3f88b8916621b8c0d2838b1da2018410e82970dc212bc259847680d700040ab8015022a0c041d1813d212606a4002905480030004294811500d60534063406b800214a408a812100623eba025c6db030a0dfc1f040018002005408a812105f201cc17f813902aa012c36d804f010e01a43588181030a0a743588c5f07e5012e09c801500e60bfc03480010d62045409082f9011e012c0c18185001a3ebc1488087009e00443f280e706ce0fe41fa404b8272023c05d8087009e004404b80f302aa005403980010d62045409082f900960a44006818703160fdc092839b034a0dfc6bd8faf095204b461580d10b3a04340fd806a824b02ec80387f5014a167408685a11f5e07ec0928214809702ec00883fd07f6012c12c838b07f21fd41c3859d021a16840a281fb0429061e358818187f2022c0d240d781ae15740c34139810e013c0e186b1044100063588001002a04f41808087009e08840e14001802a0454000807305fe01a401f81b280f32d7402f406b8716062c10b4001834e01ac1d18015060214a40aa811502423ebc4cc812d00022644332803f03020684468805c80d7005436d86d50d9608fc035908f017501ae0798155025a004408a867702420a7403c8015027214a4180823900d60f8a11cc121030a055400a82f913122cc45c4838b130a35ec1f9413980220be403982ff00d20614128813900d608e2128c38b07360fcc6bd81a4847f013c35881c3027a0c0404382219b9602ea09dc2090d4d01ae2f28b9a802b005409d89a8802b026c00a852900d6045401f822102ae06ce33e856304be06ca110c6210bf252b209dc053013614a408a81a9000a00541d1806b0275069e29481150062048209dd05502ad005604d8529022a05340908115013614a40b682f90d061cc401f829d043a064c09d8157002a42420b6c7310d060a7413d83e30e0e02d200ac03f0d064e5c27480b5002a26a209dc03f0136152c00289c10201005600a809a82471a0c14e807909d247441f1406b813614a408a812105f2048c14e86830e62204408b8bb51abe3794035811b20c9048e0e1809b134a04544c183a31362048c3c98156823f194c32880bc82170c5c01440c78cfa3d3411090c900a60274063810b0276047c029809d018e013c08583cd0277081c0b1411f85f20a642f48f4d0442047c74187810bb2014c04e810b009e004401980c70a520bcc17881c5071602641b78f3102da069c09d42218216013c029809d0066031c2a58375040e1ebc04cd21d013206ec0d14207814a025c0868c2a8217014c04e8033009e04f40858207044208fc029809d006605b4596423f8442081c029809d009e00cc52a8f310f5d0886029809d027a013c0e18011018e029402f80850bbe13c4073800918ba026a103c053013a04f402780330216081c03482ff024600240734207827a0c643a9895d12be002435a808b02c906ee18c8a7712bd00ce33e8053007e00ca091c67d1e9a109c04d820704421d4a085c0870376288204ec67d084e235c0b782990bd215547a68e830a86167404e810b083e08fc12882eb02463d240d380ad9e9a155414c816f0cfa235c2f48e830a8633bc8878439084e107c3c083b5015a46ec3a941a79e7e28c2056cf4d0aaa0a640b7867d11ae17a47418543221e10e40278427083e02bc05688b103860ed4677821f1d6e0a4425a81cd0c3e0fcc0d38367059d))) (q (q (ReplayFast.packedGroup 6 0x44c03380d701aa16a40b040378c9217b437e849900c22e6c0c1909707f2016405e829d02ee392401b917a82d700c403981318116021a084c3df013d00e60b180bb00e6193c05e85550072027c0528109010e02c409a86c103e620240268cbf181e16ac098882b0742026a01cc073010e00e40848dcb00c10346068931f09d206320abcb9f02460e2c98f809a8073021c0588039034a018404380b10e5207cc00d40d1856e40440cf94968037010c2d0858b0d8e1b243cd804d0326006c41581570ba500e636386c90f3600e4021804d073e20bc41586f901a9012601880bb006a4a7c024805f01a2027c0528031006a01cc043929f1b9630cc0d7816b01790426084808681a300c494f803500920f7c02f401180220342022c0110089041e0088106834f00440f8404d802201320d0c0110731064e00882688323004464e418b80222c720b6c011288d0566008888682af00440ac41358022105a095c01114dd044e0088daa820300442d840f780222cc206fc011107d035e00887f081ab00443f940d380221fd205cc0110fd5012627d81630176021c3108049013e0294005879b0612176c60b8589197e167410b84790d1901260b184fb017601cc04380b700c2372c00880870d6202ec2c5868902c61e6c31087e706ce012404d83a7056e01548d28db906ba178c11a929303ce0bdc8c480df0dd6044c006406189f6031c00f83f9040a018205bc0110f36176c0398087016206941b881dd02560e7c41587e503e6010e3648334807300441b88593193900c694f80210062283c01c8a55142500e60088031131e285c0218013007202e453789d0800707e400f80c7016e000a021c031142e02e492e89d10042283c06980050085034e50c8f11221a00444e88a01142e4a7c3d780d507fe269c9ad8fd081734a7c05c83cc818f029c00f8d7b278e0d7c11782bf00ba080c1088002817300c4010929f1e22192488680b901aa1eba05cc555053a00fc197873103ae2704080406f814e007c86d40318022008494f8031038602e45108a030b16294450e801303e100c6010929f01a60044010929f006202e45108a031322288c4e983cd06ee3c44886806f07fe26a49d5902f107d00c694f8abd0061029e10986cd01ad01861048056806303dc010929f14460f3403788e7014e0cbc324829d1b9a270406380311bae064c030413186460e9c09884351a1504061f181d1020103de0108a21017319347884021a53e008405c870f01ee05b41e640b9802200840e180b9142e28042c5818a8173294405c4021817204d405c929f02ae17b4788864900420f320abc2eb14a22844615859d1882474a07bd29f03224a7c07b81a10799036e33486a90f9a1d5c135829e8173055c05c929f01b60f340d387ae81b7036c0b5c66b141a310421e8af309de08940d5415782ae285c50981a101b5014635880510071055e94f8191017207e406d84e11e22196c4b981cb0aa6252205cc0b9253e05ac3d780050352055c0d08004834f06a40ab41a18022149c94f83df141a155457981f122d616246a3416b81724a7c517866b0f5e05ac0d68170817302e40d081a6835b13ec0e341a7942e4a7c7ea41a19426285c01c83df01b502e694f81a101723c4432d8dcb12e503de94f80f72569068694f92b5253e03dc088803907be0f3209cc15f0f5d024e00880870d7e46143f281a506ce021c5918093017a3f140524093852a07f46dc823701263ec200ec2f90002042c18c801d0576076c09c85f10bde34640d6838b12c625944af8ee31c11064608892b483174a7c0f8414f8646053a0a4c14912b5053e0a7801c80a31bf402841898556091a0c3c3a703490616008877c82570044132401f825637e400f41838c9e283402f41819aee02920bcc179132505ee33881d682f30c644ae41318b3a16840fd854080c707ec0d58063042a04c4006416d8ce2348a0abc95f0aa6281a087c1f9021d0556304802882a7273c4b98e69140505160fd824d02f6049c10580e1162d04ee5c08976805f00bc4eb899f13a639944b6402f827629544d4802f12ed04ee92889ac827317b433881db0e1104ce0fe81b6825b0adc8de82f6824322fc5e9812e80e3122c038410f840601c206dd29f0799035e0ff8003003f007c09886ea81a700b495a40939a0623e203bc077128101ee2aa84fb148a109c0b7867d0102080445881790b12027c46b80870db617a406d8fb3031e3a0c02e854309d60504106875f0eb21fec61a816280f33cf4261856f18f901c620c872c80c7082410b4059802e3ab456c80590431007e09580d71d5a04ca00ac6e3012e01c4374805100bd000617c8121022a005409c8001003e01e414e8063010a032404981c302aa02ec086814d007e01ec341873107c6375c84880d300be074412a8123034a043c9d9812c82470e6c5cf4093803e021c08a812100f20a7400f80010272024c0d2812300f61a0c0b6873107c6017c3ac93cf03a2177c27580a51af6043a091c01f002a01cc154806301921e3c3e781068127007c0398093017503d62c580ba81af080c2f986a681a30e845a340498022021c05883e90bb61b0402486c9036217fa024c2a90bb61df4049881b0092337c42d88250df2088c0c84063822a048403c829d003e01cc0008139002a01ec341816d0e62018c05d80fd07c6) (ReplayFast.packedGroup 6 0x11c00540a1810e027c05040b781ea02e2059c04f0016011c1e640a7810e028605d8093834a162c65e400b80160bac0438073017602842c580b3001603bc00f82eb028e02ec0508087009e024a050c00b01e603a40778145003d02562c580dc812701dc04f8dca8123013c1e6408d80a6007a03bc6e711fe3d6a005c01f00a6002a01bc04f0f5d002e00f804f006e01cc0b180bb00be01dc05e8065034a002c0548a9b01360184042808b823a0122030c2b7010e13ec04a8b730b42092a005c037009e007c039807700ca069402f80bb02c6002c042810d011a0122005c1a500be02ec03080a50016069405d8087061213ec03980b1003e013c607808b0716024c04d4061803e01842d0808d8d96179c06b808d01a501de02f80bb02c601dc054806f01220692037c38f01ee01ba03bc05f0176058c03b809180f6021402ec05d0091022e026811302ee07cc1bc809080ef017c05d8077010a4ecc05285e70d962f2203bc1a5010e01dc04f808a80ef13ec33b85e70d960b3410781ed0852055c0da859d0b4208440948214806f013c1e68037009e01dc0a98037009e01dc00f92b50f5e19242a9842700b225244a88e6912b5025615b84fb1a6652742f4813f025e096a03bc04f079a013c01b8065003e013c03b8ea08127003c0e48d32801f01541d382b709f634cc647822b0bd204fc0998249001e370c0d5408d82da0e2c37194f700fe06f40ea8eb5057e0dfc1af407789f6109c33a855502de016446b8e57293a35543c08439048a077a01bc04f006e0f3202ec6770d9601dc0f682be806f007c01b808d0cee109c2aa819b11621b6c0c78fb300ba0504106875e806f00dc00f804f029a04e2035c4fb0cee109c0eb8555116205bc0358d5508720ec201bc04f079a00dc00f8a0b084e19dc02c883112c501de33b86cb16e6083c09b405989f6156420f8e57292100de027801f006e01641e682991e9a053433b855511ae066c458816f0bd21b6c547910f031e150c03b805d07f2084c467821a812313043cb4059879a05342aa805706e20b1201bc01f009e00dc02c83cc80d719dc2908e570db62a3c393861680b30adc1d383230cee13ec02a8d0b1e0622845b981ed1bee1b6c1bf9155252500de01b83710f5e152c02bc7350b12064201bc6771376075c870401f8022070c01880bb006a021c03580310176021c00881c30b164a7c00981a6802300c40398035010e0044054801f03ee025a00fc0110062021c054816300e600d401b801f01d203bc02b8058803f00c401a81630022023401b801f010e02a40398091021a037c06b809b0dc6024a02bc6210c9217b460a8183038a01f413c809a803f017c04380a9017601cc058801f021a006a00fc0a90176017c04380f900e604ac293806f034a13ec04380b1013e17ec00d859d0b42029c00f821500ae084410182092286017415f82a91e96041404d4037802200c404380a902c602ec0398035016200dc08680e90036017c042808d0152058c05d808718c203dc37180fb012704ac358809f0bda39c406d4037806202ec0088037012302a4039808707be0162037c1a1010e0aac66d838f1f3213147c28fdf0186024406640378062021c054816300e600d494f805f01de02dc01b8059813e04aa01bc07309f602a40b180870162006c2ce85a1003e11c410a401b834201341cb801580b220aa008c03102c600dc08680e90022006c076811100a2069410380ed01d204340b180bb00de043c15f80d301ae05b41c5801480df021c033c035012e1afc94f858b0249005637185ed16c604dc00a810f0d3a30c41294059826a1b0404a4051810e048c7ac84bf0135006e018803700e6006c0748163021a035c94f80870176021403181a500e6010c00180a507ba0e2c01a80b1182e372c033858903f20404119809a803702140b180bb006a4a7c02f804900a20694074810d02c602ec04380b10006034c1c581f300350146074810d02c602ec04380b1008b01340e780d2802300c401b8073006a4a7c00880ed01d204340b180bb010e025c35f8dcb026a02c436081f310120114049809a802300c401b808501d204340b180bb006a4a7c0088063034a021c01a86c100e64a7c04280430006029435c80b103e61e5c02c809b029e3f1405e40438c421ca401a808701624a7c358809f0d6e01442f686fd0b1613c4a7b807f01a6064c06b81f300460e2c021836710f20d7c37d82bf1a2a152c0f5406382c6048c072814f01350046039808700be02dc008800300934ecc0524003986a372c2c480028023021c36386c9013e02c40f987970092026c008804d020220a2024c1f3074e006a01cc1f900dd006e394816d026e006c0634037806200d401b809701da01cc94f8049017a06040438163012e1afc05d8039034a13ec2f68dcb00c608d40b982031ed9012694f803501da00e40d2809702c62c8c0798049014a26d46154049810e1afc0b180bb0092018e61a8dcb0b12018a024c1d90e260ea411a8e628073021c8c28096806f00c40398035010e4a7c02486490072017c084816b034a00dc05e81af030617c42f791a315e610f404d90a126ca2d9c1548241014100de018803500924a7c01c805f0176058c084816b034a00dc0528073029e03cc0b0809a82ef1bcc41483a101a9058604380b1026a1b040f9879700b3)) (q (ReplayFast.packedGroup 6 0x1ba40478011001e026c051818b071600140398087000605bc2138adb015e16240c8836706c20a841fa400f89f6000c00280970dd202ec04382b7074e0054184800f191e43dca0e8555051100860278003000a03bc00680cb012e017c0b186e90022023c02a809b03160e2c2ac84fb000a01cc0018087009e05bc2138267083e16240c8836700da0a8407383610d6208c403f861d049e2b9a006c00502c6000c04b805f0dd202ec043800d003b3184042400d800a01ec0084005801a00140008020800b00141d980c1001a007422a810a803b024400280e300190016001801d132a00dc00082f9005a0014006804f243a19240b3865d0055007601b8003003a003201bc091005b0bac01b80e5005a00040858c0902a900860298020806f0034016852d000100b6046800c802b0adc27d8b72801b000c027800d002a08a2012c5550101008e5a98008802b0054016800d002a14a40114015801a00540608037034600940aa811f1c4900de00a80c1001a000c02780230632256c01b80bf037500de1d9832311420034001804f263e141c30a8098804700c400a80c1009e008a00ac00d0006013c00a899102be505a00ac015001a068c0aa8036802b000c1ba800d00720c644af94b512b60054a294039807200340d1804f14a900e60068003140e20c44af40138bce02d41d6819d19de202c2448f82801b0034009802c804b000c012402d822a013c016813b022a00de001804f21e100b608a8003009e43b2014c3b3064a002402a82b712261db45f281e71f063b42009c00d00260304085804f079a0ecc192822c804b28744bd86551559004e00682eb0006013c0728013021626444ca898500aa10fa009c025009e004a012c00306ea00340278b6514aa074a011c7af015a0012006c00d000200dc0018001006200562a58080801b0034001802d28462454002401380aa0f32006c67d03ad002e304823b00e5000e006862100160004001803b028602a40788073061e0c443828e6d017a01f403481631f7e03ac1c580e9021a3d62001c00b0002013c012808700e602ec00181c3002600240114003804a002c0068001002a00a4039831500d20be4001865f0072069415b819922a6089c38392c7088215e201cc02500e6000c01c809f026100e6006800b0002005403b4003804a058c005800d000200540148073062a01a405d808705a20be40278035018605fc0d78063034a01540cc808322a6021438381e1258e010c2f78441000618fc052864918650096006800b00020054085813d0016003400080150216055417582f901ca261415b808322a6078496385ef038100561f5814e801b002c000800d0026002409e81c3002a00ec0a180f9013900560058001001a004c004813d0386013c00a810b01410056005800105f220441d9801300120a748cc83fb2362052c08d80151d6e201a011c09f0125005614e8811032a065c08b8c370b85003600680ef004a058c05d8085021a0054034802300be021405d808b02c5008e039800b00be00040278035062202a40588087008a008a00ac00d004a043404280bb00be058c03980ef0016005401c80c5015202f47cc805d034900e600a800d004a03bc005800105f2013c0198065034a0e9c025803c80372f6c0d24015801a009402f80ef006a043404280bb02c601cc0588087002a006c0544015806a02ec0b18073010e002c000804f002a0194011c1a50092176c01c858b09e2008c1618184804b002c0068025132200fc4cd8431131e055433b8989131a109c1668040807f10c44c7800b0076000417c804f0cea0534213890b1e562a2442c8082804b00340058319004a00fc4a9895712ca256c005811d00834ecc0bc403f8016042c0a680258016042c18c800d000a00ec0008149002b1a0c0eb400d801a02ec0b1807300160004077804f002a01a418a8311017a02a401285a1007e1a0c0268555031a2ba466e84e9008100fe98f8157030d0096039800b00d20c440548315017a0004026855519ba06ac0cf812703ea08440df401585f2036479e855918fa135400a821b00ea05a40ba8119007e3bba00acf3d0ab2036407782f9041606ac00a80c51f5600fc05e401581b2015401281a4801b00340238014809b10d421c83b1263d011e0058155007601ac000404181c2086a00ac00d002a263c4c68991113a252a00ac00d001600ec077831912b225944ab895b001605540008683002a0e9c0684015863222244b18165152201341cf8014801b002c01d800101de0be406c8f3d00aa01e463e84d507623ca40938089008206ac0dc800d043e0a748d88d06808300ec000804f1762009408589848017013c00581c3002604f402082eb013e011c0648009014d011e023801f0c5e002a023c04105d6013c005813d010e004c07e8009034a0dc404f80b70385010600580130082021c02380f9013e056409e4041809e0f3400f800b0c5e013c1e6804f00b201040b887ae8083016400581c3003e015c02086750aaa05bc213819b02a211dc275821e80af0164023801f001602cc00f8677001604f42aa81e306ee015a059c4fb0386013c3d792b50a960574324816f219224340a887810bd217ac09f8497043e0bc40e6812e80b3007c33a842700b1011e005813d003e013c02380b300a6070c00980a50312017c2ef8106808f) (q (ReplayFast.packedGroup 5 0xc0038097010e0004054800b00e5001e000803b006200160298009000e001404380010152070c71b80ba801707dc01a400981de000c0008375000a025c02f86e9001203ec06a400980060dd400280ed01de0b44001809700be1ba405d8087000202a403980090622030c83940098176017c00080a900e6000c03781a50012009403040098006025c37480bb003a021a002c00900160012004c003000200ec004804f005d0026000803b009e0f34000803b006200240058001033605bc0a881208017000401d803100060092004c0010076013c1e6800100761564018804f084e107c8b388d6800b000401d8090800300340008005001e004c1f58011001e002c00d8013001a0004331801500122db415b8be502b5005600280ab0017004c0068001001e001405d800305f2013c0b1808f002e03a40428015017a032c00583a7056e020c5938199273a078496380190882040c07f86631b35005e0028013001e00340008343017a005c0054013800a02ec0018097010e00d40138012803700340718000802700140068001001e058c00980e9021a006c00580bd164601440d2401b800a004c0748035001a0004007800305f2025c0398087009e05ec05e80cb03ca020c5938199014a078409b8071258d004e00784fb0025005e007800d00020014027817f01d601540654013801a0004002852d1efe004600580bc801f004c002800f0176021c0e1858b003e0044006800105f201cc00b800b017a008400d40178eda179c1d98033037200a438a916d1886134400b8c8f024e4504177401f800a021c05d800f0386162c0068001002613ec01180dc8027001405d8087001e070c0018066801f001402f800301da03bc0018005012e058c37480bb010e00740028163001a0004027800f00f6032a006c08d001900460438003009e004a006c00d0386001404380bb0b16000c0278011002708c40734011803e001400681c3017600440098085084e0eb42f38021005601a4524809b00461db409b823d046e36e47c1837f025a3ebc0be402b800a003405d80130386021c01083ad00e600a404d81e9055200ac09b8db90486033a015c5630bce109c1338e57043e3ebc02d84a71ae61872010c085038600cc7a680690046292404d4013800a02ec00681c30006025c043804f002637740524013800a01cc00684fb0386021c05d858b1fda1084009816f0aaa02bc0a881be802713ec7f684210ab2395c7d7819106ce004a008c00d038600140438095017500360088053001900560438fcd0671003600280bb0006058c04b808700be1ba400e8021009e000c00280ef001a032c0b1809700be) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313018 : (runProg 6 (evenMask 217) (s2313018,get4 s2313018 0) p2313018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  intro h64 h90 h100 h106 h112 h122 h123 h125 h126 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2313018 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3257,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R Z4140 u112 112),Z980,Z980⟩,(R u1 Z1644 1),(R Z2564 u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z1881,Z2691⟩,⟨⟨Z559,(R Z3975 u126 126),Z559,Z559⟩,Z1379,(R u121 (R u106 Z2100 106) 121),Z2835⟩,⟨⟨Z766,Z4047,Z766,Z766⟩,(R (R Z1529 u90 90) u126 126),(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1027 u5 5),(R Z4156 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1727 106),Z2594⟩,⟨⟨(R u65 Z405 65),Z3919,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,(R u6 Z1925 6),Z2739⟩,⟨⟨Z607,Z3995,Z607,Z607⟩,Z1395,(R (R u106 Z2167 106) u122 122),Z2855⟩,⟨⟨(R u65 Z835 65),Z4067,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1552,Z2385,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,Z1057,Z1784,(R Z2642 u123 123)⟩,⟨⟨Z480,(R Z3935 u126 126),Z480,Z480⟩,(R Z1263 u90 90),(R u7 Z1976 7),Z2766⟩,⟨⟨(R u70 Z661 70),(R Z4011 u126 126),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R Z2217 u123 123),Z2892⟩,⟨⟨(R Z896 u90 90),Z4085,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1576,(R Z2429 u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3548,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u100 Z1839 100),Z2675⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,Z1353,Z2025,(R Z2805 u126 126)⟩,⟨⟨(R u7 Z706 7),Z4029,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R u106 (R u100 Z2263 100) 106),(R u57 Z2914 57)⟩,⟨⟨Z939,(R Z4124 u112 112),Z939,Z939⟩,Z1617,(R u57 Z2502 57),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z4144 u112 112),Z986,Z986⟩,(R u65 Z1676 65),Z2568⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1187,Z1889,Z2700⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,Z1383,(R u121 Z2107 121),Z2839⟩,⟨⟨(R Z789 u112 112),(R Z4053 u90 90),(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1533 u90 90) u126 126),Z2329,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,(R Z4160 u126 126),Z1034,Z1034⟩,(R u106 Z1736 106),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z412 65),(R Z3923 u112 112),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1220 57),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨Z613,(R Z3999 u112 112),Z613,Z613⟩,Z1409,Z2175,Z2859⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,Z1562,Z2390,Z3072⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u100 Z1826 100),Z2647⟩,⟨⟨Z493,Z3942,Z493,Z493⟩,(R Z1292 u154 154),(R u71 Z1991 71),Z2771⟩,⟨⟨(R u70 Z670 70),Z4015,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,(R Z2222 u123 123),Z2898⟩,⟨⟨Z907,Z4089,Z907,Z907⟩,Z1582,(R Z2433 u112 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u100 Z1843 100),(R u100 Z2679 100)⟩,⟨⟨Z525,(R Z3963 u112 112),Z525,Z525⟩,Z1360,(R u100 Z2043 100),Z2811⟩,⟨⟨(R u71 Z721 71),Z4033,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2276,(R u57 Z2918 57)⟩,⟨⟨Z948,Z4128,Z948,Z948⟩,Z1622,(R u121 Z2522 121),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4148,Z992,Z992⟩,(R u65 Z1685 65),Z2579⟩,⟨⟨(R u1 Z370 1),(R Z3907 u90 90),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1194,(R Z1900 u69 69),(R Z2725 u181 181)⟩,⟨⟨Z574,(R Z3983 u90 90),Z574,Z574⟩,Z1387,(R u106 Z2150 106),Z2844⟩,⟨⟨(R Z814 u145 145),(R Z4057 u90 90),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1539,Z2343,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4164,Z1041,Z1041⟩,(R Z1768 u36 36),Z2624⟩,⟨⟨Z433,Z3927,Z433,Z433⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2753⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,Z1419,(R Z2193 u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z863,(R Z4075 u126 126),Z863,Z863⟩,Z1566,Z2401,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3472,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u100 Z1830 100),Z2652⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,Z1322,(R u71 Z1999 71),Z2785⟩,⟨⟨(R u70 Z677 70),Z4019,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2233,Z2902⟩,⟨⟨Z925,Z4095,Z925,Z925⟩,Z1586,(R (R Z2458 u64 64) u176 176),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3689,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u100 Z1848 100),(R u100 Z2683 100)⟩,⟨⟨(R Z550 u140 140),Z3967,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1371 u123 123),(R u57 Z2076 57),Z2817⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2304,(R u57 Z2922 57)⟩,⟨⟨(R Z972 u148 148),(R Z4132 u112 112),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1629,(R u121 Z2529 121),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3314 u112 112) u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,Z4152,Z1001,Z1001⟩,(R u106 (R u100 Z1721 100) 106),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3911,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R u6 Z1918 6),Z2732⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1391,(R u106 Z2161 106),Z2849⟩,⟨⟨(R u65 Z828 65),(R (R Z4061 u90 90) u126 126),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,(R u106 Z2362 106),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R u100 Z1777 100),Z2633⟩,⟨⟨(R u106 Z454 106),Z3931,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u121 Z1257 121),Z1958,Z2760⟩,⟨⟨Z633,Z4007,Z633,Z633⟩,(R Z1423 u90 90),Z2201,Z2887⟩,⟨⟨Z878,Z4081,Z878,Z878⟩,Z1571,Z2422,Z3096⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u100 Z1835 100),Z2660⟩,⟨⟨Z510,Z3950,Z510,Z510⟩,(R Z1347 u155 155),(R u71 Z2004 71),(R Z2800 u126 126)⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R u106 Z2253 106),Z2908⟩,⟨⟨Z931,Z4099,Z931,Z931⟩,(R (R Z1610 u64 64) u160 160),Z2488,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3820,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1852,(R u100 Z2687 100)⟩,⟨⟨Z555,Z3971,Z555,Z555⟩,Z1375,(R u57 Z2083 57),Z2824⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1499,Z2313,(R u57 Z2927 57)⟩,⟨⟨(R Z976 u148 148),Z4136,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1637,Z2541,(R Z3237 u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3258 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,(R Z4141 u112 112),Z981,Z981⟩,(R u65 Z1670 65),(R Z2565 u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,Z1883,(R u100 Z2692 100)⟩,⟨⟨Z560,(R Z3976 u126 126),Z560,Z560⟩,Z1380,(R u121 Z2102 121),Z2836⟩,⟨⟨Z771,(R Z4048 u90 90),Z771,Z771⟩,(R (R Z1530 u90 90) u126 126),(R Z2326 u125 125),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1028 u5 5),Z4157,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u106 (R u100 Z1730 100) 106),Z2613⟩,⟨⟨(R u65 Z408 65),Z3920,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1213,(R u70 Z1935 70),Z2742⟩,⟨⟨Z609,Z3996,Z609,Z609⟩,Z1406,(R (R u106 Z2168 106) u122 122),Z2856⟩,⟨⟨(R u65 Z837 65),Z4068,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1553,Z2387,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1065 6),Z1786,(R Z2644 u123 123)⟩,⟨⟨Z481,(R Z3936 u126 126),Z481,Z481⟩,Z1270,(R u7 Z1977 7),Z2767⟩,⟨⟨(R u70 Z664 70),(R Z4012 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u157 157),(R Z2219 u123 123),Z2893⟩,⟨⟨(R Z897 u90 90),Z4086,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1578,(R Z2430 u112 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u100 Z1840 100),(R u100 Z2676 100)⟩,⟨⟨Z521,Z3960,Z521,Z521⟩,Z1354,(R Z2033 u36 36),Z2806⟩,⟨⟨(R u71 Z714 71),(R Z4030 u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),(R u106 (R u100 Z2264 100) 106),(R u57 Z2915 57)⟩,⟨⟨Z942,Z4125,Z942,Z942⟩,Z1618,(R u57 Z2503 57),(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3263 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z987,(R (R Z4145 u112 112) u126 126),Z987,Z987⟩,(R u65 Z1679 65),Z2570⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1190,Z1890,Z2707⟩,⟨⟨Z567,Z3980,Z567,Z567⟩,Z1384,(R u121 Z2109 121),Z2840⟩,⟨⟨(R Z790 u112 112),(R Z4054 u90 90),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1534,Z2332,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4161,Z1035,Z1035⟩,Z1746,(R Z2619 u179 179)⟩,⟨⟨Z417,(R Z3924 u112 112),Z417,Z417⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z616,(R Z4000 u112 112),Z616,Z616⟩,Z1410,Z2179,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z854,Z4072,Z854,Z854⟩,Z1563,Z2392,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u100 Z1827 100),Z2648⟩,⟨⟨Z495,Z3943,Z495,Z495⟩,(R Z1293 u154 154),(R u71 Z1993 71),Z2780⟩,⟨⟨(R u70 Z673 70),(R Z4016 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2223,Z2899⟩,⟨⟨Z913,Z4092,Z913,Z913⟩,Z1583,Z2436,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u100 Z1845 100),Z2680⟩,⟨⟨Z526,(R Z3964 u112 112),Z526,Z526⟩,Z1362,(R u100 Z2049 100),Z2812⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,Z2278,(R u57 Z2919 57)⟩,⟨⟨Z949,Z4129,Z949,Z949⟩,Z1623,(R u121 Z2523 121),(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4149,Z998,Z998⟩,Z1687,Z2583⟩,⟨⟨(R u1 Z373 1),(R Z3908 u90 90),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,(R Z1901 u69 69),Z2727⟩,⟨⟨Z575,(R Z3984 u90 90),Z575,Z575⟩,Z1388,(R u106 Z2154 106),Z2845⟩,⟨⟨(R u65 Z821 65),(R Z4058 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,Z2345,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,(R Z4165 u126 126),Z1043,Z1043⟩,(R u100 Z1773 100),Z2626⟩,⟨⟨(R Z443 u42 42),Z3928,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u57 Z1231 57),(R u70 Z1950 70),Z2754⟩,⟨⟨Z625,Z4004,Z625,Z625⟩,Z1420,(R Z2194 u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z868,Z4076,Z868,Z868⟩,Z1567,Z2419,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1099 70),(R u100 Z1832 100),Z2654⟩,⟨⟨Z504,(R Z3947 u90 90),Z504,Z504⟩,(R Z1344 u155 155),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u70 Z679 70),Z4022,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2242,Z2903⟩,⟨⟨Z926,Z4096,Z926,Z926⟩,Z1587,(R (R Z2459 u64 64) u176 176),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3690,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u100 Z1849 100),Z2684⟩,⟨⟨(R Z552 u140 140),Z3968,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1372 u123 123),(R u57 Z2078 57),Z2820⟩,⟨⟨(R u71 Z730 71),(R Z4040 u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2306,(R u57 Z2923 57)⟩,⟨⟨(R Z973 u148 148),Z4133,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1634,(R u121 Z2531 121),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3315 u112 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4153,Z1002,Z1002⟩,(R u100 Z1722 100),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u6 Z1920 6),Z2733⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1392,(R (R u106 Z2164 106) u122 122),Z2850⟩,⟨⟨(R u65 Z830 65),(R Z4062 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R (R Z2379 u112 112) u126 126),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,(R Z1053 u69 69),(R u100 Z1778 100),Z2636⟩,⟨⟨(R u106 Z460 106),Z3932,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1258 121),(R u7 Z1965 7),Z2761⟩,⟨⟨(R u6 Z642 6),Z4008,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1424 u90 90),Z2203,Z2888⟩,⟨⟨Z884,(R Z4082 u112 112),Z884,Z884⟩,Z1572,Z2424,Z3097⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u100 Z1836 100),Z2662⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R Z1348 u155 155),Z2005,(R Z2801 u126 126)⟩,⟨⟨(R u7 Z695 7),Z4026,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R u100 Z2257 100),Z2909⟩,⟨⟨Z933,(R Z4100 u126 126),Z933,Z933⟩,(R (R Z1612 u64 64) u160 160),(R u57 Z2490 57),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R Z1874 u5 5),Z2688⟩,⟨⟨Z556,Z3972,Z556,Z556⟩,Z1376,(R u121 (R u106 Z2093 106) 121),Z2829⟩,⟨⟨Z746,Z4044,Z746,Z746⟩,Z1500,Z2317,(R u57 Z2928 57)⟩,⟨⟨(R Z977 u148 148),Z4137,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1638,Z2554,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3259 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z982,(R Z4142 u112 112),Z982,Z982⟩,(R u65 Z1673 65),(R Z2566 u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3900,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1184,Z1884,(R u100 Z2693 100)⟩,⟨⟨Z561,Z3977,Z561,Z561⟩,Z1381,(R u121 Z2104 121),Z2837⟩,⟨⟨Z777,(R Z4049 u90 90),Z777,Z777⟩,(R Z1531 u126 126),(R Z2327 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1031,Z4158,Z1031,Z1031⟩,(R u100 Z1731 100),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z409 65),Z3921,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1214,(R u70 Z1938 70),Z2745⟩,⟨⟨Z610,Z3997,Z610,Z610⟩,Z1407,(R (R u106 Z2169 106) u122 122),Z2857⟩,⟨⟨Z840,(R Z4069 u112 112),Z840,Z840⟩,Z1555,Z2388,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),Z1789,(R Z2645 u123 123)⟩,⟨⟨Z484,Z3937,Z484,Z484⟩,(R Z1290 u154 154),(R u7 Z1978 7),Z2768⟩,⟨⟨(R u70 Z667 70),Z4013,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u157 157),(R Z2220 u123 123),Z2894⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,Z1579,(R Z2431 u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3610,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u100 Z1841 100),Z2677⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,Z1356,(R Z2034 u36 36),Z2807⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),(R u106 Z2265 106),(R u57 Z2916 57)⟩,⟨⟨Z945,Z4126,Z945,Z945⟩,Z1620,(R u121 Z2516 121),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z4146 u112 112),Z989,Z989⟩,(R u65 Z1681 65),Z2571⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1191,Z1892,(R Z2721 u181 181)⟩,⟨⟨Z569,Z3981,Z569,Z569⟩,Z1385,(R u106 Z2145 106),Z2841⟩,⟨⟨(R Z791 u112 112),(R (R Z4055 u90 90) u112 112),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1535,Z2337,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3355,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4162,Z1037,Z1037⟩,Z1760,(R Z2620 u179 179)⟩,⟨⟨Z421,Z3925,Z421,Z421⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,Z1411,(R Z2191 u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z856,Z4073,Z856,Z856⟩,Z1564,Z2394,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u100 Z1828 100),Z2649⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R Z1294 u154 154),(R u71 Z1994 71),Z2782⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2229,Z2900⟩,⟨⟨Z916,Z4093,Z916,Z916⟩,Z1584,Z2439,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u100 Z1846 100),(R u100 Z2681 100)⟩,⟨⟨Z527,Z3965,Z527,Z527⟩,Z1365,(R Z2061 u112 112),Z2814⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2280,(R u57 Z2920 57)⟩,⟨⟨Z950,(R Z4130 u126 126),Z950,Z950⟩,Z1626,(R u121 Z2525 121),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3311 u112 112) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4150,Z999,Z999⟩,Z1693,Z2586⟩,⟨⟨(R u1 Z376 1),Z3909,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1198,(R Z1902 u69 69),Z2729⟩,⟨⟨Z576,Z3985,Z576,Z576⟩,Z1389,(R u106 Z2156 106),Z2846⟩,⟨⟨(R u65 Z824 65),(R Z4059 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,(R Z2351 u42 42),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4166,Z1045,Z1045⟩,(R u100 Z1774 100),Z2627⟩,⟨⟨Z448,Z3929,Z448,Z448⟩,(R u57 Z1232 57),(R u70 Z1951 70),Z2755⟩,⟨⟨(R Z627 u69 69),Z4005,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R Z2195 u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,Z1569,Z2420,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),(R u100 Z1833 100),Z2656⟩,⟨⟨Z506,(R Z3948 u90 90),Z506,Z506⟩,(R Z1345 u155 155),(R u71 Z2002 71),Z2791⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,Z1465,(R u106 (R u100 Z2251 100) 106),Z2906⟩,⟨⟨Z928,Z4097,Z928,Z928⟩,Z1593,(R (R Z2460 u64 64) u176 176),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u100 Z1850 100),(R u100 Z2685 100)⟩,⟨⟨(R Z553 u140 140),Z3969,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1373 u123 123),(R u57 Z2080 57),Z2821⟩,⟨⟨(R u71 Z732 71),Z4041,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2309,(R u57 Z2924 57)⟩,⟨⟨(R Z974 u148 148),Z4134,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1635,(R u121 Z2532 121),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3316 u112 112) u126 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z4154,Z1003,Z1003⟩,(R u106 Z1724 106),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3913,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,(R u6 Z1921 6),Z2736⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,Z1393,(R u106 Z2165 106),Z2853⟩,⟨⟨(R u65 Z832 65),Z4063,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,Z2382,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3385,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1055 u69 69),(R u100 Z1780 100),Z2639⟩,⟨⟨(R Z468 u90 90),Z3933,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2762⟩,⟨⟨(R u6 Z650 6),Z4009,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1425 u90 90),Z2209,Z2889⟩,⟨⟨(R Z892 u90 90),Z4083,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1573,Z2425,Z3098⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u100 Z1837 100),Z2665⟩,⟨⟨Z513,Z3953,Z513,Z513⟩,Z1349,Z2011,(R Z2803 u126 126)⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R u100 Z2258 100),Z2910⟩,⟨⟨Z935,Z4101,Z935,Z935⟩,(R (R Z1613 u64 64) u160 160),(R u57 Z2493 57),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z315,Z3854,Z315,Z315⟩,(R u71 Z1156 71),Z1879,(R u100 Z2689 100)⟩,⟨⟨Z557,Z3973,Z557,Z557⟩,Z1377,(R u121 (R u106 Z2096 106) 121),Z2833⟩,⟨⟨Z758,Z4045,Z758,Z758⟩,Z1509,Z2320,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z978,(R Z4138 u126 126),Z978,Z978⟩,Z1639,(R Z2562 u178 178),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3260 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4143 u112 112),Z985,Z985⟩,(R u65 Z1675 65),(R Z2567 u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1186,Z1886,Z2695⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,Z1382,(R u121 Z2106 121),Z2838⟩,⟨⟨(R Z787 u112 112),(R Z4050 u90 90),(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1532 u90 90) u126 126),(R Z2328 u125 125),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4159,Z1032,Z1032⟩,(R u106 (R u100 Z1733 100) 106),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z411 65),Z3922,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨Z612,Z3998,Z612,Z612⟩,Z1408,Z2170,Z2858⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1561,Z2389,Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),Z1798,(R Z2646 u123 123)⟩,⟨⟨Z490,Z3938,Z490,Z490⟩,(R Z1291 u154 154),(R u71 Z1988 71),Z2770⟩,⟨⟨(R u70 Z668 70),Z4014,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u157 157),(R Z2221 u123 123),Z2896⟩,⟨⟨Z905,(R Z4088 u126 126),Z905,Z905⟩,Z1581,(R Z2432 u112 112),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u100 Z1842 100),Z2678⟩,⟨⟨Z524,Z3962,Z524,Z524⟩,Z1359,(R u100 Z2038 100),Z2808⟩,⟨⟨(R u71 Z720 71),(R Z4032 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R u100 Z2269 100),(R u57 Z2917 57)⟩,⟨⟨Z947,Z4127,Z947,Z947⟩,Z1621,(R u121 Z2519 121),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z4147,Z991,Z991⟩,(R u65 Z1682 65),Z2573⟩,⟨⟨Z368,Z3906,Z368,Z368⟩,Z1193,Z1895,(R Z2722 u181 181)⟩,⟨⟨Z572,Z3982,Z572,Z572⟩,Z1386,(R u106 Z2147 106),Z2843⟩,⟨⟨Z792,(R Z4056 u90 90),Z792,Z792⟩,Z1538,Z2339,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,(R Z4163 u126 126),Z1039,Z1039⟩,Z1763,Z2623⟩,⟨⟨Z424,Z3926,Z424,Z424⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,Z1418,(R Z2192 u171 171),(R Z2882 u184 184)⟩,⟨⟨Z860,Z4074,Z860,Z860⟩,Z1565,Z2396,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u100 Z1829 100),Z2651⟩,⟨⟨Z501,Z3945,Z501,Z501⟩,(R Z1295 u154 154),(R u71 Z1997 71),Z2783⟩,⟨⟨(R u70 Z676 70),Z4018,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2230,Z2901⟩,⟨⟨Z921,(R Z4094 u112 112),Z921,Z921⟩,Z1585,(R (R Z2456 u64 64) u176 176),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u100 Z1847 100),Z2682⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,(R Z1370 u123 123),Z2064,Z2815⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2303,(R u57 Z2921 57)⟩,⟨⟨Z951,Z4131,Z951,Z951⟩,Z1628,(R u121 Z2528 121),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3313 u112 112) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,(R Z4151 u126 126),Z1000,Z1000⟩,(R (R Z1715 u36 36) u42 42),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3910,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1200,(R u6 Z1914 6),Z2730⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,Z1390,(R u106 Z2158 106),Z2847⟩,⟨⟨(R u65 Z826 65),(R Z4060 u90 90),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1543,(R u106 Z2360 106),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z4167 u126 126),Z1048,Z1048⟩,(R u100 Z1775 100),Z2632⟩,⟨⟨(R u106 Z451 106),Z3930,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1255 121),Z1952,Z2758⟩,⟨⟨(R Z628 u69 69),Z4006,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u90 90),(R Z2196 u171 171),Z2886⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,Z1570,Z2421,Z3095⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u100 Z1834 100),Z2658⟩,⟨⟨Z507,Z3949,Z507,Z507⟩,(R Z1346 u155 155),(R u71 Z2003 71),Z2792⟩,⟨⟨Z686,(R Z4024 u112 112),Z686,Z686⟩,Z1466,(R u106 Z2252 106),Z2907⟩,⟨⟨Z929,Z4098,Z929,Z929⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2461 u64 64) u176 176),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u100 Z1851 100),Z2686⟩,⟨⟨Z554,Z3970,Z554,Z554⟩,(R Z1374 u123 123),(R u57 Z2081 57),Z2823⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,Z1494,Z2311,(R u57 Z2925 57)⟩,⟨⟨(R Z975 u148 148),Z4135,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1636,Z2537,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,Z1725,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3914,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1210,(R u6 Z1924 6),Z2738⟩,⟨⟨(R Z602 u5 5),Z3990,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1394,(R (R u106 Z2166 106) u122 122),Z2854⟩,⟨⟨(R u65 Z834 65),Z4064,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,Z2383,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3386,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1056 u69 69),Z1783,(R Z2641 u123 123)⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2764⟩,⟨⟨(R u6 Z653 6),Z4010,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1427 u90 90),Z2214,Z2890⟩,⟨⟨(R Z895 u90 90),Z4084,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1575,Z2427,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),(R u100 Z1838 100),Z2674⟩,⟨⟨Z516,Z3954,Z516,Z516⟩,Z1350,Z2019,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z704 7),Z4028,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),Z2259,Z2911⟩,⟨⟨Z937,Z4123,Z937,Z937⟩,Z1614,(R u57 Z2499 57),Z3175⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,Z1880,(R u100 Z2690 100)⟩,⟨⟨Z558,Z3974,Z558,Z558⟩,Z1378,(R u121 (R u106 Z2098 106) 121),Z2834⟩,⟨⟨Z760,(R Z4046 u126 126),Z760,Z760⟩,Z1510,(R Z2323 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z979,Z4139,Z979,Z979⟩,Z1640,(R Z2563 u178 178),Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313018 ok2313018)
