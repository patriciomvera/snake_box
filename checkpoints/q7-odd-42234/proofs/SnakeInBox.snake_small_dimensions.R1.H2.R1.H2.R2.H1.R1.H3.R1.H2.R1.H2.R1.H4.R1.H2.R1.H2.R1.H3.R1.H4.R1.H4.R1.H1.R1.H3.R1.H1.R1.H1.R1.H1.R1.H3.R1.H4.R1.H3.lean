import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7449960495) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 13422362641) (lf 3422904355) (lf 3422904355)) (lf 139101174472861) (lf 122609976533143)) (node (node (lf 1695879) (lf 8389361724) (lf 1695879) (lf 1695879)) (node (lf 1044936280432214152) (lf 105565599039546) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460909) (lf 128658162139236) (lf 12953460909) (lf 12953460909)) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 4093911069) (lf 14227767301) (lf 4093911069) (lf 4093911069)) (lf 11511308769138242404376) (lf 14027448519) (lf 16712016103))) (node (node (node (lf 873787397950718084) (lf 141303419363537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 1966097) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 123709622493385)) (node (node (lf 1812111379) (lf 141304224751809) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 31338296188951) (lf 3277113) (lf 31338296188951) (lf 31338296188951)) (lf 31339638579221) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 132505178595533) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 9445818463007429755056) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 126454038577176) (lf 15503515811) (lf 15503515811)) (lf 864796144299327662) (lf 1794139)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 138551887888456) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 6376054815)) (node (node (lf 119307817394313) (lf 3293521) (lf 119307817394313) (lf 119307817394313)) (lf 103366442524836) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 12886007872) (lf 14966841503) (lf 14966841503)) (lf 12819341499) (lf 5704933395) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 140754200363192) (lf 1679517) (lf 1679517)) (node (lf 12416508041) (lf 16107601972) (lf 12416508041) (lf 12416508041)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 3244303) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 436900847076114464)) (node (node (lf 102814874558611) (lf 139269) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 1966087) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 121510599237781) (lf 132507057823917)))) (node (node (node (node (lf 548883) (lf 132507192090831) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 14362001425) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 17249050845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (lf 3615931174303144902723) (lf 121510733455517)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 128658296356966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125765) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 14966972619) (lf 16175145189))) (node (node (node (lf 303109) (lf 132507057856721) (lf 303109) (lf 303109)) (node (lf 15369412773) (lf 16912449553) (lf 15369412773) (lf 15369412773)) (lf 4228341815) (lf 119311307448473)) (node (node (lf 3422740499) (lf 141303956250849) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 16107700288) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 53332690034767)) (node (node (lf 252215324504653832) (lf 3350935) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538930286629) (lf 8560262142083443753096) (lf 486445941139456068)) (node (node (lf 4228112411) (lf 139271) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 123709085556937) (lf 495455339820105770))) (node (node (node (lf 13490135177) (lf 6577340466) (lf 13490135177) (lf 13490135177)) (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 50033349713947)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3277149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 1053955576194228418) (lf 495453140528414758)) (node (node (lf 53330676293663) (lf 14228185172) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 6107586627) (lf 13429788191944442740780))) (node (node (node (lf 385041) (lf 1153058409375531192) (lf 385041) (lf 385041)) (node (lf 11879620745) (lf 105565330604086) (lf 11879620745) (lf 11879620745)) (lf 106115557105825) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 123710025212113)) (node (node (lf 120407194820755) (lf 10200743941) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 15906513101) (lf 57731273498697)) (node (node (lf 7084274890716363292816) (lf 16912449543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 120960776315028) (lf 139104127590573)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 15033171985) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 136903762043093)) (node (node (lf 401425) (lf 16980353213) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 139103322218701)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 16108044394) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 6778806307)) (node (node (lf 10805813397) (lf 15301640197) (lf 10805813397) (lf 10805813397)) (lf 136902151184567) (lf 16040845519) (lf 136905372803273))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 102264782405656) (lf 30239724199971) (lf 30239724199971)) (lf 4228309023) (lf 136904298930329)) (node (node (lf 3025491222364862709779) (lf 1157563659344281824) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 6510338135)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (lf 270246767524986900) (lf 58829979639883) (lf 486445941139210276)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 8265082710607389065360) (lf 131407546245323))) (node (node (node (lf 630801) (lf 991288) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533920) (lf 414381199000682522)) (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1008928926708973774)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 7315497035) (lf 495452590436827174)) (node (node (lf 87045020344130017658339344) (lf 14630838362) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 51132995624981) (lf 132507057873069))) (node (node (node (lf 647199) (lf 1925339) (lf 647199) (lf 647199)) (node (lf 15637717129) (lf 119858981978166) (lf 15637717129) (lf 15637717129)) (lf 141300197630113) (lf 53332555767837)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 12214255621) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 8265006124671490523280) (lf 12080021521) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665309) (lf 1761367) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597575) (lf 141303419363565) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 15435874321) (lf 11611185315) (lf 11611185315)) (lf 4362592315) (lf 123709622509721)) (node (node (lf 1450129) (lf 139104127525053) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 109964048269376) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 9298167940976811344076)) (node (node (lf 7896026205551422750854) (lf 3277107) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 16913399932) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 14832345237) (lf 15704342533) (lf 14832345237) (lf 14832345237)) (lf 12953526453) (lf 53331750412361) (lf 1925227))) (node (node (node (lf 319495) (lf 9445818464107210014896) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 117657945423896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691372719) (lf 9150593986187843240088)) (node (node (lf 84672462880915) (lf 1157561459784024256) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 119307817394325) (lf 3244363) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447589) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 279256166205636634) (lf 8855446076609772716176) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 141303956185273) (lf 1679505) (lf 1679505)) (node (lf 15637733541) (lf 123157382692916) (lf 15637733541) (lf 15637733541)) (lf 106115691421873) (lf 1810525)) (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 1004422578034032798)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253416822489110) (lf 6241755205) (lf 130857454854342)) (node (node (lf 123705863954589) (lf 15301927012) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 46734747664404) (lf 139104127639757))) (node (node (node (lf 1433745) (lf 2072701) (lf 1433745) (lf 1433745)) (node (lf 1044936280432230564) (lf 128655075131446) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849709) (lf 16107962464) (lf 132503030849709) (lf 132503030849709)) (lf 57729796874309) (lf 141302345474265)) (node (node (lf 1946378261) (lf 12885426181) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 5302214727) (lf 136905372803303)) (node (node (lf 3422855203) (lf 12482723857) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 51682885550102) (lf 7449960551))))) (node (node (node (node (node (lf 155655) (lf 7449927759) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 13422960712) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 122060287959238)) (node (node (lf 1433759) (lf 68726725247036) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686381) (lf 16107995236) (lf 16174686381) (lf 16174686381)) (lf 360328107062231048) (lf 9445746397716005191840)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 11511308769138242387992) (lf 14966989007) (lf 15638257865))) (node (node (node (lf 1089541) (lf 141303419363505) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 1966225) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 136904298930389)) (node (node (lf 3422724115) (lf 141304224686305) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 9298167940976408625308)) (node (node (lf 31338296188949) (lf 3309881) (lf 31338296188949) (lf 31338296188949)) (lf 33538661834789) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 123709085573321) (lf 59930564976683))) (node (node (node (lf 1630343) (lf 811091) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 128653061865496) (lf 12282355879) (lf 12282355879)) (lf 864796144299327646) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123710025195735)) (node (node (lf 119309428072601) (lf 3342673) (lf 119309428072601) (lf 119309428072601)) (lf 103366442524820) (lf 129206509461699) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 13422362631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 6107619411) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 140754200232120) (lf 1679533) (lf 1679533)) (node (lf 15637880999) (lf 136351522422836) (lf 15637880999) (lf 15637880999)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 6641530511650192507012) (lf 3260687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 53332622835744)) (node (node (lf 120407060603027) (lf 1187845) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 15906480331) (lf 130857387475110)) (node (node (lf 123705863938201) (lf 1966215) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 119311307415701) (lf 139104396091597)))) (node (node (node (node (lf 548899) (lf 132507192090799) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 122060220711062)) (node (node (lf 1187857) (lf 17249050813) (lf 1187857) (lf 1187857)) (node (lf 58827026554915) (lf 123157785346106) (lf 58827026554915) (lf 58827026554915)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 118209782161559) (lf 3244331) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 16108011622) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 16040714443) (lf 136904835899593))) (node (node (node (lf 565253) (lf 141303419347153) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 136903762026649)) (node (node (lf 5570224147) (lf 141303956250817) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 6510338139)) (node (node (lf 252219172996694024) (lf 3178821) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538930286613) (lf 1663051) (lf 486445941139456036)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 132505178579145) (lf 486447590205374506))) (node (node (node (lf 7379382255801213173892) (lf 2039929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 100067638165556) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 423388948615282762)) (node (node (lf 83417800140907063963435012) (lf 3211529) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 1053962173398221003) (lf 4058752127208773959718)) (node (node (lf 53328528777241) (lf 14362001415) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 6107586579) (lf 132507057873125))) (node (node (node (lf 647185) (lf 2072811) (lf 647185) (lf 647185)) (node (lf 15637815461) (lf 109963377180726) (lf 15637815461) (lf 15637815461)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 141302345490653)) (node (node (lf 120409073901723) (lf 10201636888) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 14832738501) (lf 66527500755017)) (node (node (lf 8264866511433774596240) (lf 16912539772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187741) (lf 118761551593620) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 15033573472) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 119311441764505)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 16107651130) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 139103322218653)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (lf 128107668906183) (lf 7181492323)) (node (node (lf 12684894365) (lf 15301910628) (lf 12684894365) (lf 12684894365)) (lf 12416639129) (lf 8781650092566125297862) (lf 16712081641))) (node (node (node (lf 1613957) (lf 132506789224625) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 105563317338136) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 136903761928345)) (node (node (lf 10134659219) (lf 1157563659344281792) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 119860189937736) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (lf 252230719546621972) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 33539064422427) (lf 8855378520966094717072) (lf 15906726059))) (node (node (node (lf 9887797121271134814212) (lf 8121024568) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (lf 292768064666468384) (lf 423388398255423514)) (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1008928926708973726)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913945622) (lf 5436448837) (lf 131407277777095)) (node (node (lf 87046200935750735069642768) (lf 15033171975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 46734814781461) (lf 139104127639781))) (node (node (node (lf 647215) (lf 1925307) (lf 647215) (lf 647215)) (node (lf 12416589961) (lf 123157516910646) (lf 12416589961) (lf 12416589961)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 12214902838) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023607) (lf 1695823) (lf 136904835916005)) (node (node (lf 1335331) (lf 12080783412) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 51682885648454) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 132507192107217) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 15436226662) (lf 12148056227) (lf 12148056227)) (lf 35738356211759) (lf 136903762043081)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 1253401) (lf 3178809) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 14832607389) (lf 15704563818) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 53331750395977) (lf 61030211084363))) (node (node (node (lf 581639) (lf 8892402629997261095088) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691372703) (lf 9150562459341049888920)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 6376087639)) (node (node (lf 119307280490633) (lf 3342667) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447573) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 5839167571) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 141303956054201) (lf 1286277) (lf 1286277)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (lf 106115691421857) (lf 53332555817045)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 7315497029) (lf 130857454854310)) (node (node (lf 106113677910169) (lf 15435874311) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 414377900465750036) (lf 139104127639725))) (node (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 1044931881714614408) (lf 16107618358) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 136354475212896) (lf 12953460911) (lf 12953460911)) (lf 44535120437257) (lf 123709890896033)) (node (node (lf 4093878299) (lf 12885991488) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 6375989323) (lf 132506789404873)) (node (node (lf 6644080675) (lf 12483436602) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 423386199232135190) (lf 61030076833871))))) (node (node (node (node (node (lf 286727) (lf 7449927727) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 14227767313) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971869) (lf 122060287959190)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 116560715481146) (lf 32438747504683) (lf 32438747504683)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 468414498119122952) (lf 9445746397716005126304)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 16040730831) (lf 136905372803301))) (node (node (node (lf 73733) (lf 132507191877809) (lf 73733) (lf 73733)) (node (lf 12148121765) (lf 16643981329) (lf 12148121765) (lf 12148121765)) (lf 34638576148527) (lf 123709622493337)) (node (node (lf 5570207763) (lf 141304224686273) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 144128933447761928) (lf 3326265) (lf 144128933447761928) (lf 144128933447761928)) (lf 33538661834773) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 12953526425) (lf 132505178595529) (lf 58830516477995))) (node (node (node (lf 9739988966106397196292) (lf 811059) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 16107372568) (lf 15503581351) (lf 15503581351)) (lf 864796144299262110) (lf 51133398278171)) (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 119860995244116) (lf 12684992677) (lf 12684992677)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 6789122479188201341064) (lf 3162451) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 1318945) (lf 13422878792) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 5839151171) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 136904768684216) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637733513) (lf 138550545711156) (lf 15637733513) (lf 15637733513)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 3178773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 53332488618016)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 14027432133) (lf 1908841)) (node (node (lf 123708011454621) (lf 16643981319) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 121510330671253) (lf 139104396091565)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192058063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 14630469649) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 123709622509781)) (node (node (lf 139273) (lf 16980484317) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 100615985488019) (lf 3260715) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 136354877866086) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 7181475939)) (node (node (lf 12684861595) (lf 15033171973) (lf 12684861595) (lf 12684861595)) (lf 12953526455) (lf 14966972615) (lf 16712016101))) (node (node (node (lf 1122437) (lf 141303419347121) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 136904298930377)) (node (node (lf 3422773267) (lf 141303956119745) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 138551351017536) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 53332690034719)) (node (node (lf 252219172996677640) (lf 3195205) (lf 252219172996677640) (lf 252219172996677640)) (lf 31339638464533) (lf 50033081294923) (lf 468429893160960036)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594008) (lf 132506252353741) (lf 495454789460115498))) (node (node (node (lf 237585) (lf 991336) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 102266661453876) (lf 127005875298467) (lf 127005875298467)) (lf 35738222010401) (lf 423388948615282714)) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3228009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772796951) (lf 1679437) (lf 468430992672604198)) (node (node (lf 53330676293661) (lf 14362402902) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 102157552558725185994768402) (lf 139104396091627))) (node (node (node (lf 253959) (lf 2072795) (lf 253959) (lf 253959)) (node (lf 12416491657) (lf 116560447045686) (lf 12416491657) (lf 12416491657)) (lf 141300197728417) (lf 53332555767885)) (node (node (lf 17044108140563) (lf 3326229) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452263) (lf 16107913306) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 15906480325) (lf 66527500738633)) (node (node (lf 8265006124671624773776) (lf 10200743953) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 120960574849172) (lf 9298240007368016167084)))) (node (node (node (node (lf 1204359) (lf 1080995317913600174) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 15301640209) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738356244535) (lf 123709622509769)) (node (node (lf 1187977) (lf 141304224653501) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 6715326495144419672198) (lf 3260721) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 138554169589866) (lf 3691405347) (lf 3691405347)) (lf 119310502125705) (lf 6913024067)) (node (node (lf 14832378013) (lf 15435874309) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 1712209) (lf 16175145161))) (node (node (node (lf 73735) (lf 141303419117745) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 9150593986187843240136)) (node (node (lf 10403094675) (lf 1157563659344150720) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 119307817394327) (lf 3342663) (lf 119307817394327) (lf 119307817394327)) (lf 270245118056103956) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 32439015923739) (lf 8855446076609906966672) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 8121024568) (lf 1286289) (lf 1286289)) (node (lf 12416508069) (lf 117659824472116) (lf 12416508069) (lf 12416508069)) (lf 292768064398032928) (lf 14967087323)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 1008928926708908190)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 252231819058266134) (lf 6241787981) (lf 131407277777063)) (node (node (lf 88521357631641) (lf 15033491552) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 50583239802948) (lf 130307900350669))) (node (node (node (lf 9961593105864873607174) (lf 1794235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637881009) (lf 125356540198966) (lf 15637881009) (lf 15637881009)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369121227842879504) (lf 126458870415456) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 57729259987013) (lf 141302345490593)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 5436465223) (lf 128108608659657)) (node (node (lf 2617548835) (lf 12214255633) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 51682885648406) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597587) (lf 132507192107185) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 15704342545) (lf 15369281699) (lf 15369281699)) (lf 35738356211743) (lf 119311441666201)) (node (node (lf 1204243) (lf 141304224751857) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 117660629778496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 9298167940976811344028)) (node (node (lf 18143619768341) (lf 3211577) (lf 18143619768341) (lf 18143619768341)) (lf 92484965266054652776169490) (lf 119310502109321) (lf 1876069)) (node (node (lf 8117414157133615939732) (lf 1966085) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 12396576851988690042896) (lf 61030211084331))) (node (node (node (lf 1122439) (lf 9445818464107209818288) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 123155503644696) (lf 11745419427) (lf 11745419427)) (lf 105015911309487) (lf 9150593986187843141784)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 16107765832) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 270248416591036442) (lf 6107603027) (lf 59930565189677))) (node (node (node (lf 1679493) (lf 136904835801273) (lf 1679493) (lf 1679493)) (node (lf 11879637129) (lf 126455917625396) (lf 11879637129) (lf 11879637129)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 53332622934096)) (node (node (lf 87421711769747) (lf 1105925) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 123705863954585) (lf 15436144742) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 50583239688212) (lf 139104396091621))) (node (node (node (lf 1302663) (lf 8389492828) (lf 1302663) (lf 1302663)) (node (lf 1044936279761125512) (lf 136351656640566) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 138553498501216) (lf 16174686383) (lf 16174686383)) (lf 57729259970569) (lf 123709622460577)) (node (node (lf 6241361947) (lf 13422362629) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 4058707078566841499718) (lf 16175145191)) (node (node (lf 2886000675) (lf 12885426193) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 122610110881991) (lf 61030076833839))))) (node (node (node (node (node (lf 286739) (lf 132507192090855) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 14228267092) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 118761685827734)) (node (node (lf 1695919) (lf 17249050861) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 117660227125306) (lf 58827026571307) (lf 58827026571307)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174817457) (lf 138553766936676) (lf 16174817457) (lf 16174817457)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 12416639157) (lf 13893198023) (lf 132506789388489))) (node (node (node (lf 172037) (lf 141303419347177) (lf 172037) (lf 172037)) (node (lf 15369347237) (lf 16644186232) (lf 15369347237) (lf 15369347237)) (lf 34638576148511) (lf 136903762026697)) (node (node (lf 1812127763) (lf 141304224555201) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 53332690034775)) (node (node (lf 252219172996694036) (lf 3277117) (lf 252219172996694036) (lf 252219172996694036)) (lf 29140480991253) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 2080595991) (lf 16912523388) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 132506252353743) (lf 495455339820105802))) (node (node (node (lf 9740205138888510980100) (lf 679987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 136349643374616) (lf 15503646887) (lf 15503646887)) (lf 864796144030826654) (lf 51133398212635)) (node (node (lf 46732801155093) (lf 3293443) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 123159530176596) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3277139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 981897982156300482) (lf 495453140528414790)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 5839151123) (lf 13429720636300764741676))) (node (node (node (lf 253969) (lf 1153058409375531192) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 102266795671606) (lf 12416589989) (lf 12416589989)) (lf 141300197728441) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 14832771277) (lf 66527500755045)) (node (node (lf 123708011454617) (lf 16644104312) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 120960776315076) (lf 139104127590605)))) (node (node (node (node (lf 1204357) (lf 132507192058031) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 14630920282) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 119311441764553)) (node (node (lf 270353) (lf 16980484285) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 123709890928797)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 138553901154406) (lf 3557187619) (lf 3557187619)) (lf 119311039013063) (lf 6778806339)) (node (node (lf 14832345243) (lf 15033475168) (lf 14832345243) (lf 14832345243)) (lf 106115288719513) (lf 16040714439) (lf 15638241481))) (node (node (node (lf 1220741) (lf 132507057660081) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 123709622395033)) (node (node (lf 5570256915) (lf 141303419248833) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 88520954929301) (lf 3227973) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986916) (lf 58829979623499) (lf 486444291670442020)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 132506252353737) (lf 16040960235))) (node (node (node (lf 368657) (lf 8121024568) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 105565196386356) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666533936) (lf 423388948615217178)) (node (node (lf 86321931657363) (lf 3326217) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16107864148) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 7969822190145161560200) (lf 3244397) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772698647) (lf 6241755211) (lf 495453140528185382)) (node (node (lf 53330676293657) (lf 14630469639) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 1744981) (lf 132507057873101))) (node (node (node (lf 385055) (lf 2072763) (lf 385055) (lf 385055)) (node (lf 15637880997) (lf 117659958689846) (lf 15637880997) (lf 15637880997)) (lf 106115288670369) (lf 68725987057749)) (node (node (lf 30238247673875) (lf 3162391) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 12080685108) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 15906611405) (lf 1621361843598295112)) (node (node (lf 8265006124671624741008) (lf 10201735192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665325) (lf 990910679573102740) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335431) (lf 1076488969238724782) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 15302008932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356244511) (lf 136904298930391)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 139103053717661)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 16644964472) (lf 3691405331) (lf 3691405331)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 12684861589) (lf 15436128358) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 53331750412365) (lf 16712016073))) (node (node (node (lf 188423) (lf 9445818464107210014928) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 8265118743802991411352)) (node (node (lf 10403111059) (lf 1157563658807279808) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 6510338079)) (node (node (lf 119307280507017) (lf 3162443) (lf 119307280507017) (lf 119307280507017)) (lf 270246767524872212) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 279256166205636650) (lf 8855446076609906933904) (lf 1941613))) (node (node (node (lf 1417361) (lf 141303956185305) (lf 1417361) (lf 1417361)) (node (lf 11208532105) (lf 119858847760436) (lf 11208532105) (lf 11208532105)) (lf 292766964886405152) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 123159664394326) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 1008928926440472734)) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913847318) (lf 7315529805) (lf 131407143297191)) (node (node (lf 106113677910173) (lf 15301640199) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 50583239802900) (lf 130307900350637))) (node (node (node (lf 1302673) (lf 138554170359994) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 126456051843126) (lf 828759099600830600) (lf 828759099600830600)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 128657893703776) (lf 11879702701) (lf 11879702701)) (lf 57729796874311) (lf 123709890961617)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 35737953542169) (lf 6376005711) (lf 15638257893)) (node (node (lf 2885984291) (lf 12215001142) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 47834259308566) (lf 1957999)))) (node (node (node (node (lf 1597603) (lf 132507192074449) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 15704662122) (lf 99517413499043) (lf 99517413499043)) (lf 4362592311) (lf 136903762043033)) (node (node (lf 1543675923) (lf 141304224751841) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 119859653066816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 31337759301653) (lf 3227961) (lf 31337759301653) (lf 31337759301653)) (lf 1482805) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 1302559) (lf 1966213) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 114912858317001) (lf 59930565173323))) (node (node (node (lf 1237127) (lf 9445818464106941382832) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 125354526933016) (lf 12282290339) (lf 12282290339)) (lf 105015911309471) (lf 9150593986187708924056)) (node (node (lf 46730922074131) (lf 3195139) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 136352864600136) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 6376054863)) (node (node (lf 101715631349897) (lf 3211601) (lf 101715631349897) (lf 101715631349897)) (lf 103915996881045) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 14966579351) (lf 12885426183) (lf 14966579351) (lf 14966579351)) (lf 279255615845777434) (lf 5704933443) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 140754200363224) (lf 1417373) (lf 1417373)) (node (lf 15637815463) (lf 128654940913716) (lf 15637815463) (lf 15637815463)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 16107880534) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 53332622934048)) (node (node (lf 120407194837147) (lf 1089543) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168998) (lf 14027432139) (lf 127558852591782)) (node (node (lf 123708011454623) (lf 15704342535) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 121510599237829) (lf 132507057823949))) (node (node (node (lf 1433735) (lf 8389492796) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230536) (lf 138550679928886) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1597507) (lf 123709890977997)) (node (node (lf 84023517438318590189256710) (lf 3178789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 57729796874249) (lf 9445746397716005191888)) (node (node (lf 2214830101) (lf 13422862408) (lf 2214830101) (lf 2214830101)) (lf 11511308765289750364184) (lf 14027448523) (lf 136904835915977)) (node (node (lf 3422871587) (lf 12886089792) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 122610110881943) (lf 7449960527))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23464688052996f0dbc4fb4cb5813602643b28ca0996722945114cb184fe091c4fb4caf8b7632b606385d699571db464d4ca993fe22f64578a22917722f445d4ca7899e17ca652c369078a11f44ff4ca38f6e32864208a22993f0f6c4404c9d818e0cc264dc49f0e513266144828f0c9a192c0a981570a6614bc5a248df8216237a49bc959126d102e246856109811026205805f0811325e1e2847c985b16b46164c95871a324e123827e977310045dc4c918ad2159439c4c8f901e092c3ad4c8d871a0d7a645c1e50d261c0a62bc4e918ad32262b780650d261fca643c56b097932162b584c09907203c41f4c81812e026c5058a130c2e1c1a63fc86d0d562bba63ec6050a1e182a63dc1b1037a11e263cc3a503ce053263bc62f0e0d31d61fe834298e7137c3ac4c718c26181a637c6c90dfd2d6e4078b5a98db13843034c6b8efa2102634c2290689319e183847498cb0de44284c6390820b8c41b4c618436317e11e827c98bb08fc1b14c5b8d92316626e860898af20343ac4c558f6e1ce2629c22f0ec5314635386de989f130c3b14c4d93321ee44c84c4b8092052a624c4c3045e1d82623c22f0eb5311625c85ea98870e8c4314c41845e0d8a61fc98118772fbc4c24c358c3e2192613c6b10be5308e1148baf8f121cea4aec4cf0e8d141628289a112e225725d1c38d184125c61bd885092bb14144d08baf12e2308c4bc80eb12da2f144b1895d087610e4044838506c6091c4ca8c2717462132615c2290f121f2c39d4c2788ba30aa611c505134230661be885098070e645f94bc187322f025f0c02b004e2f825ffc3e706812fe63b28758976b0e641838472975f14144d08b9786ea2142282c0eb17f203dc4b88c0306d204842828bb497170f441dc4505984630645f48b7517160da408d8247132a2ebc5ff841310ae258c4ae8023172e25d41e68bef1302189c025897d099e00ac01284530a0a0bcc3b48281045226425cbc6b10dbe197c5cb4c199832308e4b68377171530661b48865184e2dd2601cbf901ee25c461a8c03183225e41c88bb4983330ec0e7898d0c46308a601cbf112e12fe64c280eb17f230646018617131a18444c0802b004e267444e8be1134930f6129834098072e2c4b1895d06e20ddc4b8896d17d22dd412186070c0a16340e0808897f326146018617131a18444c0802b004e2fe261dc027004a04b2601c0eb130a30d46014bf98bba19bc32d8bf91349300e42f87650c0e130c01580250a0a300c4be4c39891613b261acc35171530de1c58864986b009c012812d039e2eba619c7df00c92e760158029173930c625c8738985f1f8c4204ba392c6008c3b2876b0ece2e8c4be899d13220fe41fd84590b4a0194616c7df108130263f18c0898572e8c4264c298e161d1a613c765045e091c3cb878d132a25f44c884cf184b1c2c3a64c2397de26025ffcbff134930862198360983f091c3ad4c1d89c21d625d1c7671745306e175808898330da45da4c178cbe1b7a60ac77910bd304e1c5886298230e744314c0f8f2e217a606c76b10a5302e3618604976b2ed44304c098fca0192603c3a710c530163c8885e9807217c3c8899c98031fe43a84bff913a26725fec4b50bcd23d64ac88f497f71e5c5d84bf990da26225fbc6170c0923de4ad88f697eb189c4324bf3860e11ea5f8c39510c52ebe5d7898c97df00ac0138bea97db12ec0324beb8b7617625f4c38b06c12f9e1e6888097cb12bc2f34be38fd201925f0c66f0bb92f7e3c08bdd874e21825edc30708f12f6630b8bd7915a217a5eac61110c92f4e308886297a3091c1b14bcf8d9618125e6c61110bd2f2e3b9886497930e744304bc78c36217a5c5cb8b12f12f161c2836097871b3c3054bc1860e11f25dfc3a7177b0c1c13f4bbb8c2e2dc25dcc3ff00c92ede1c38362976b1e4c4ce4bb39142218a5d8c3a110c92ebe454899c975b1f7439d4bab8e262ea63fc8746974f0e645d2c3e717412e8e4c88ba184520d025cfc65f110113362668746973b1c2c396490792ae241a5cdc8a117330e444304b9790ea26225cac029004e0cca5c9c39110c52e462708b78971f130c5bc4b8d897214a25c5c8ab13392e26313885e970f0e745c2c8ab10c12e0e270875e97031c4c42446b98b861ae426985f296ff0e145bb4b7d89861d7a5bdc5bd0bb12de6307860696ef0ff423e4b7587160d8a5b9c77916e322a442f4b6f89c21dfc3af490d91f625544864b6d861a0f441974b6b893e1cb25b4c70b0e552d9e1fc806496cb16f44244b638c2218125b0c30b0662114408e835296bf1cf439d856d0fc201925aec73d0e7615b425e4b578b1e2d5a5adc80d01112d6638687b90f4d2d5e177808896ab03ec07c8b5096a728f40638a5896a308d411b8b3b967600325a7c0bb0bad2d36107873e969702ec1994b4981ee0d4a5a3c49f0ba91f6e00682130fb5237e30e860691a7237c460c0531182234a45dc8bb00192d1600687db80a622ec4ac88d08fb31f6c3ec806496870f6c43f4b4189c2180a59fc49f15692cf62a08490967701d445f895b11bd2ce646f8074966f0e4c0a64b358216181a599c4e11663091c3af4b2f81b217aa596c21b06892cae06f85ea96530dcc4284b2789722c96114873c96470de45344b21963e29a41bc8a4a963f0dbc1b98a4e963b2c5c58187671615) (q (ReplayFast.packedGroup 6 0x26b409880b30229357e03d80771abd35be04b809506d20dbc1ba89f313de184c6b4c0df029d34366ab8a2b1132196403d80771a1a289c6b483691aa227fc6af8d6d8132025c23e8d6b878a22026b4cd0d1acf21445134d659082358e3db887c9abf1bac6af4d33813602543b2876d1a65343644c8611072a34344324d61886627ea6afc6550da935764328391116d356e04b8095021635661cb814c9aaf226403d80770d0e1a3436a4d558e261d1a6a9c30b065d354604b809506d20dcc1be89f713de042c309814c9a9f042c638489980b2015444c86550d35224e04d8099107e224c41d4d4d8136026444e8779107d352e04d809509c21dfc30d85269a93186c4324d47839e1b7a6a1c0c70665226637386eb1132289c69dcd0d10bd2dde3e68a22913319645038d3b0dd634dc3618a0f0b7a2ddc4f986e718ca27fc6a189f706de32b444c89ee9a8b1f3440b48998136026404b88530eca288c4208899074a11f26a1c6591a8632b44f74d43812e02546a0c10b071e05325bbcd370dd61b9c69d889110de34fc4ff8b7713ee214460c8d35021627ba69fc099012e01e403b8b7f089211e25bbc8510132025c1b4837316ee27fa69ec10b02992dfe04c809716fd34ee69b805900aa1a8c36186a09a7316ec6534d3780f601dc32a86d89a6b025c04a836906fa05344f74d338a52280a698c097012a01dc4d6811702320e240a74d2f8fba288a696c0bb018e0d0c4f94d2b81ee17d2694c5271405348e2dd85d499cb026404a8ce3872a324a651ca1f0e4e1c34511872b143e026c04c807b00f21edc651885719c5328e3dc8ca3113a28aa27ec0bb09fa27bc6728a071a46187c3198a0b140616ec693c49f0bb1348e50f872709fa27bc6728a070e1a289c6918a130c5e349a691ca27143e1c9c27e89ef19ca281c3868d2314161874693ca030eda2daa691c6db144e13f44f78ce50be218d427e89ef19ca281c2dd80bb027a1c7404d8099012a26b402b8967109a1d943b38d17143609fc103822d01a2008426d8d1f8a46347624985d899cb18ac3148a2719bb280c650c76d109913f6393871d0136026402c805719ca13f451587f31a3a289c68f876519ba3282689c3a110c1337650f870d0e4e33745058d131426288c45589ff039e348a692c5bb0bad337666e872e9a47287c393870d0d621b7c371872f0cde13e450386271405347e50f870d0e4e1caa68eca1f0e1a1cac3b2876714362144658c099012a0da41ba8cb08bc31d943bc8ba9143513f650f87270176339468e8a230e1a1784509886d141e347c50385e309f9335e126875e89fb026404d8a1f0e4e284c68f8a070e1a01ec03c872b0e5e1d9441f88171a461d94509811b1a4a289c313886114060da427e812d17be335a692c7650136026404a884b0c7a214429183690eae09fa691c6110c1e289c3b68a029a3f16f466cc65b0bad32ae02c80551a3d178666c809b012e01ec03b86411956178430686d90e0932ae32080bb1a26289c04d809700f601dc50385bd1956280c30a86d90e0a19642eb4d219146288a68ecd1d1445347e2f0869a99cb287c3dc8a2b1446339468ec89d114a289c68dcc1913fd339667287b7143e1ee45158a230236026c04c807b00f2016402a8967194620f444d881710da17843bd87790ea61a6c072863b0dce02cc3054ce5943e33945138d1d0f7228ac68f833f0676345c68d4d1f99ca289c1e280bb0e4e347a68ecce5144e0f1405d87271a3a347e4f9837b066d347650f870d067e0cec68b872a9a370ff44ff837d10a5345e04c80950eca0a02672c3c51a2e346c3db8ce49a370f1468b8d190e4e287c3868d1b0e561d944304ba9899e2ea268dc3c501760da419d833713e5346644e8a229a2f287c6768a2a9a2b16ec33785d69a2718b43118a03140e127c3974d119156288a687c779144534363c98a229a170e2c1a04d09813202541ca82809a0f1d9c4264d058eca2132681c38508f9340606f834699ff12743944cfd8b8a22ea67dc7b9110533e607b8cf7882a0d4a67ac86d0db133ce5098cf18cde21f2677c8a3113533b63dc887e99d71de444e886099cb33945114ce981760d12651c09b0132328a673c9ab12c6022c05f80c51689339604d809900f601e444e884119c720f43bc881699c30c4c4244cd7839e27fa393c20f013202543938a1b19ae289c3c0827b050208bc1238369074e0e844fb89ff13e6337e1858cda99bb186c3088a03093e281a66dc41f06a133664368a0e99af1c9c50d820f0132025465e828119ab0da442848bf92b622fa469c8d300e9334e26185f6999f03dc2fb47278e4e288a3a5c30b06a51c9e10787270e96333c42d8ccc99a31eb43d485510a69333e04c80950502215c666c84d144d332e1d082808e971d0c04d809900f601e4393874b0f6e332640b883c9987030c1984727841e026404a87650ece1da43938281144e280c1d086270c3618cc4f98a07141627bc5f5c0c717d51d2e1078a1f0e1a026404a87290e960da413b822f0e921fe450f474b943e1c3410784931986280c24f8a070e96214c5134cc78ff21d22662c3c708a11d2e04d8099012a18443c98a0b107e09ec26787f7045e1d2a661c09b013202543ca883f04f6148c3fb822f09861d2a660c379197f0c341e3832e997b1df45114cbb907a288a65cc24706cd) (ReplayFast.packedGroup 6 0x339e04d80950986133c6bd42a79456320468788990136025c02a80590cb2281c3518d810e0e18c431689ef1406288c50d85bb168e285c04d80990f0a210441f87b70f961fdc50f87130baa175c44187a91092126c24a8201054e339a68cc6271b45343e6878da91902015402c86591a3228ac42f8a23115222ac50986a313fe1ac464f89f31ad236ca68ccd1910bd36a66998c8100aa016432c8da90df2284c351862b13de288c45589ff0d62351a6d4cd33144628ac32c8dbd10f932065c6886d190134b66988a26990332046968a271416015402c86110c2e1a8a640ca2b171a196464089f310ea357c4fd4d6f91563052640cb8d1ade19f45098d2d144e32046b489ef13ee36ec5158a231b5237264558c109b5327dc4ff81cf06e221d44fd83cd08a135be44c8d2d144e026c04b805500b236a43514c819a5a289c44c8d6f0db636046404d6f941634b4513805500b21a8c6b78dc78c2237161ca8dc390c636fe4328793116d36e643a84449adf18441c88d1110c534b65058099012a015402c8d331ade214442687651b721a8c6a88d2d1b7d37063078b409b731d9444c809b0132025c04a8db90e0e185430c8a0313de1dac60c8dbf943632544ff4db99446226437c88af0c0a27fc0858d0c9adf21446dc89f71132026c04b805500b235bc1ba86a313de18643834dbd813602643db883d1082201c3b88a1f0f72285a6dcc9f71b7221426ddc4291b6d36e6511805500b235bc1b986a3115e27fa6dbc87513f5369606c83429a6721b45c64d2d8ece1dac50b8a030c1e367a694c9ef021627da664c22904ed32ae1d28472971b226404d809700aa01646558b8d0d361a846908706971b288c5c68a171992289c655889912ce01646d28d291416180c27384e1097e34cc4264d299b4a1df46648a271a5a1a345098a0f0d4e170c5c68a171956026c04a85f3109a130c3b68d289b6b026c04a89ad00f6149c29484ab09dd36966648a2714362e346838a169a8b026c04c87f70ff220f43e68a1e999336946968cab10d62234511809b013201e403d8c151991224e04d809900f201ec4498d45108136ce6a389ee9b4b3464696ccab1132026c04b805500b21a7c3838da5144622bc45489ff144e0de46a88d2c9b4b226404d8cab012e015402c869f0e0e36045138da50eca28ac5c68a170cb21d9c5118a1b1b6336ac43e4dad828e27ba6d5c09b01321edc3dc883b100e287a6d2c899013632ac04b805500b21a7c383884f1b39346e120875a971b32ac68d805500b21a7c3508da5113236ac32c88991719367e3b2876b1b3d2e366d68a1b144e026c04b8707135a01ec30188bd13fe22cc6a88db109da1e1c5c64db189b230345014daf8f6e1e2439c4dad945636bc4f987771b5936be04d80970e0e327c6544dad945608a46b1873a9b57026c04b8da99b021c1a6d3c7730eb5369644c809b1956025c02a80591a361a7c3838d9d1956346c02c8055141e226404d80970d3e1c1c50585c30d76288c45789ff0bea21440758d349b471e2c5c64da18f0e288a6cfcb8d140536765138d819152288a68dc8891a3636045114b8d813602545c64d81813602646c04d319b2e288a68dcd1b144534b669889f29a3732ac44c809b012e015402c87dd1a36201c50d8d97144e3664696869a9b371e1c6184d9991461c1a6cbc7dd0136026444e8d958f0a2102696c84d0eca1dac39c84b91405346e3ee8cab141e026c04c8097012a015402c86591a361dc439c8841113a22944518a2713fe284c34d86ab0bca1b7c0e789ef19aa053a68dc07900f6205a65dc4c30c0532ae507805500b2196465586f91a36282c3068615140e1a8450185bd168e285c6968cba9b2708a43bb873c9a5b026c04c807900f621ac4468815102e1dc44204cbb813602644468cba9a37346c513805900aa32ac31186a10c6227bc5038a0f0b86196435d8caf13e634b469589f69a5b27bc32c838b1a4a22446964d1b941e1aec68d4d918f0e21026c7c70d0e5536361a98b5506a1238647080749a37346c4284d878ee21ce268dccab0df2283c32c8d1b0d1a281c5bf89ef0c5e280c2e185d50be613d44264b7f86fa0dd41bd89ff13ee2dfc4f94d1b86d232ac37c805500b2196451586a10c4a35b44f7837d13fd32ae5078097012a015402c8a130d361a7c6558d1b1b0e05141b4862b144e184c5058629140619642e186a70be6215427b86dc9b0f284c04d80991b0e289c31386111406282c2e186a7144622746c68779111a21026c6cca71435362e2e18d898d4e34aa6c3c9ef14261964355897113e6025c36f8a23039e27fc45283fd1781346e0758d1b0d56184c6c34d1b8d5603ac68d8d87941636162e185f49b071fdc41e4d1b93de18445138d831966346a6c1ca2713de25c44f9886f112234fc68d4d818fba20f26bfc76b143535f603b89ad01be036408a4d7b8a42280a3a9c4b30e721d4c2484d69812e02541d1862b1ad135e607585f89aef170c6954d758f6e1cea6afc3d11101355e64a8a1a9a630dcc1be8d3513ee27bc08180df1a6134ee1ca88609a6f1dac4264d0d90a20df44f748999a6e22646af8d3b1a1a2f4c5134d0d9abe34344fb8d571456226432c8d6f1ae934ee6af8d571456226432c83691a76289c6baca231aca35ce3b2884e9acb026c04c8d649a77184469d4d7180ee))) (q (q (ReplayFast.packedGroup 6 0x15846d8440b8066102a669c78d10c91d861ab8353045e211c66987609cff0adc1844e31839e0ddc228441180c610425d2c04902992d6e5d289c9140e10d421b80891c6239fc567830716b61df473a883e9d031c1437f81e70c7539fe7418acb174a10cc5368e8115a23a2c73f4e8d83c211f2745cd0715a13a065678e311c3139e62c88583107d38d641c8585108138c671a8e31159138d65d28e0515a210cc73c8a6c9c632e945678e310efa281c4e4843716b63814568843501121d6426f8ca1155d38c65d2843314da38145688e8b1c0a2b44716cd0715953826024852698670db45a44ba5974a2abc71a8c3315a238247468a6c986730cc5d28aaf1c5a2f7c5654e2d9c6a1dac3b48acf15a22b2470ac3a71c1f22ac70b4ba59c2a2e947078e350eca38b45674e0d89c2185428f4ba5974a383c5ef8e0c9c1f2e947078e350eca281c4c18e31078a0fb41f583e915a601947408ac9096e2b3c40c87389d0b095c2914e81959e201c6768acc9c633814706cad1159e33545688a0713922e947078b5b060e3824536847303b628dc1ba8e809bef01240a74b7d845e2df25d2ce350eca281c4c18acb174a37dc1f583e900ca38c45688acf0ece0c1c2d58e0d159138c63b28bdc9bef2e947048a6d159638d46fb8ad10ece39fa6fbc3a71c612e967048a6d1596383c71a8765140e260c7028ad1159e1d9c40c8ac9174a37dc1e283e707d60fa45298065061612dc3a0820f065d37de5658e351c0a2b443b38ac91c1e2b3c40c87651392281c4c187390e7612b425b8227043a008403281611bed39f611382809c1f38d47048a6d1c1e39f45578e8515962f7c5688e8d8eda3a2e5648ba51d013a1671a8765140e260c3b58769159e2b44564830710720e9c3f683eb08e939f67078e350eca281c4c18875158a2f745688e8507d60fa40328e7d183a1d645618e8989863982743c6bb0be539f656783071cf93a1670a8e0f08ea3a0e1b483a71d0321445684e0f9c2a38d47048a6d1c0a2b447078aaf0eda39fe5648e7990a22e961b4836f1749383e71a87651cf2119c2368e0f159d39f63b28a0713062b2c56787670b562b243f6883a9cf71aec5624e799c0a2b4456788a5115e2b4c66a8ac708e6071443a8ac50d56305a73ac5810eb130ce7048a6d159e0c1c4558ad11cea11b461988509cef0dbc4284e75959e22bc56388a515a622ac568830710ea2b14355865f19aa11cc0e286de9ce712b42484e71896e1d02737c5ad0e0939b63e787d100c9237646e8074857b0af414e4d55899e3552735c5950dc538d670d8e349cd319d4733c3e31101399606183e30661398e0c2833091b3014c4a588d89cc31aec72fc5c30be539760cc87009cb7197c5624e598dfa210272bc8390ad220fa5d2cba514a5395617982809ca706d423d4e51861603dc1b683549c370e9c70d4e2d940e260c7164e4f83ca11e2726c70b159122fe45f800c9c971a94305492f92ae24ba724c2d305a20d42723c8471a5524b649f895b125939163cb863310d1390e3cb88609c8308241164e3f8092051271ec4c30eb138ee0248633029938e632f887c9c6f03dc51b4e35909a2b42719c63310c938c670a84749c5f08d438b87489c5b0f141f683eb07d22b4c03285ab10fe1edc4204e2b8f2e186c4334e298f2e2192713c2f31c4b08bc13f4e2386ea213a710c4930e59387e0d7818903d538760e286e29c130e347048ad11c3738145678e198f26218270bc78d10c138561838ace8a87150c2484e138b862b12708c8af0b5e20fa707ca07130611ec23988a5078a0fac1f48ad310fe01943db85ab107538261c6835f048e2b2c11f8243184227245038983109a1d9456787670ed62b245578e0914a625c451b810300923794010808909ae12b42d285229c1b1fb44204e0b89ae12b42924e09871a2e92703c4b70e7130ce1b4836f14a60f9c23947ed8fc230ca3f5c7eb00c61fb2499c959126538164558ace9c07091c1af4e01862610a41dc4dff849a0d9a6fec06100be1fba221c1bd03822d8a220c443010611026fdc4eb0b02163c41d4df9887e2d5a6fbc3c310e60ba414e4df58d2e1a540324df38d221a4c0324df18d5e1b8c2ba85f29bdf119c22e835e9bdb018403184069bd707042224de98ece213a6f3c3450682065c0724de58876041c1b04de395220f345534b5d96ba00cc39e4de18ad216c26efc70b1935377620a83509bb71e4c6894dd989e61b726ebc21d0e75306e0208c1a9bab00bc01985ea9ba716f45a34dd18c3630126e7c7850e81373616084069b970c341858a669b7718442f44db5837a182a6d9c70b0e1a2c2246ec95911b936c624685489b5b2bbc3138ab29acb00bc0cb8c089a1f00bc01985ec912734cc1538a271436285c32c884d14561d946d88a228bc30c3419742a794462e341538687140e227464086811426343c50d88930d621e4469c8a02854f288c5c682a70cfa284c64086590bc218ac4f78d650eca1e1450b88711945359651586b11aca22ac6a389fe8bc3288c32c8b8d1902343c153867d142617843c28a1b0be236a450184cf1456026c04c8097012a1ac46b18841115627fc39c85e50bf21b7c07581cf1b5917862f88da91406286c04d809900f2015c03d8059142e1c2c4388a1f0fe6205c2f0883a9b531e446da4da38f7221f26bdc22f0e99) (ReplayFast.packedGroup 6 0x28e27b6c7a105253dae01380250a0a04a27b4c4b90e813d9e25c85e69ecb171c05385f49ec712cc2f34f6190e22c4a2e6c007001617327afc87115ed3d7606483349eb7170406085d690cf18cc3bf88669eb31e444334f578d7e17ca7aac86d14c93d4e3868a5e9ea31dec60e4f4f8d623cca7a6c7f915ed3c867908cad1e9716fc2e088be8417082c14d4f499186069c47c815a9e8f0f1c7184c6d8c3a31b27a2c24d09d23caa6adc9f713de356c5054f439a62285a7a0c61b141d24360ad890d05253cfe3c2899e9e7b1c3456e4f3b893e177279cc987126625aa79bc5751d861b7a79ac5bf0e322122799c5bb0be93cc61e381c908a12456050815b11f6245417a4f2f8b762122796c1b508f13cae00c801500813ca63d485510f593c9e3b8873a9e4b198c75d4f23900e1d62790c6710cda23022e9c3331086174c3964f1f8b7e170445d4f1d8f0a2bb2499c61f12653c6e2de865b168d3c6608581489e2f03ac5b14f158b96230a789ca1913b6234a788c6131e1f042c3024f0d8e323c2e2e488489e130f1c1984f078c26179a782c65d0b37166c36e4f03841e1cea780c7dd106d3bfe64885b09dfb042c1b04efb909a2c5a77ccaed0d562be277bc93711a1121e2dd848710913bd62ec83331de7124c107873c99b3031c66c4ef1899e2af2777c78516313bb61d488689dd710a41a94ee98b1e13aa773cd2b14f53b964358b109dc71dcc3ac4ee18f0a1cea76fc0dd0bdd3b7625984909db716042d84ed9885a10ac4694ed790d62c4a76ac11d0dbd3b4e06688c511d53b463bc88609d9f18ac766c39710c53b2e0ab8b449d9318ac4994ec790d6290a762c8e911a92fbe3138a0f8efe217a2bac093011e1b8a26aca0f0032005400b8928890f17cc24386dc801b12940068930890f121c2ba85d70baa0304279855309a924d6186884892572fbc2dd892a92670ea4431492b8cb6192c2bc893489ab1294495893311761c5c26a49358e221c3c385803b0baa349424f80c112693b0e0e888c911f93b0601d8579126b135400689349d7f1de45764ebd8cda3aee25085d49d731c2c4244eb79d6a2b9435d8ad69d6b1aac3588ad498ff31fc57d4eb386260d42758c5eb0916181a757cafb0cbe2bba756c5830b1a149a755c5170a3620ea754c0e107f60d0a753c0f70bf13a9653c87b914e93a8e0da81ea9d431fb40328e9f89761cfa74ec2e905da083274dc77b0eb116262c685890921017602e805b0d3e343a74cc043007e181a73fc58d09dd331e3898cc69c8310642148a6893d736cc3dc872893cf1c3439449e396221ee458149dd81061b5a369c031005e0d12368c6d3010a1b424ecca3b01ee29c24eac9d10d3e179a4e8c5eb0332179a4e6c11106c1272602180410ec5271653a8397147d270625f85e6937b189c4dcc77f10c926d631389b18f162192010c99f004126b64c389b8934f260c4da498b92f626c24b3c9731359256e4d3895a92b3263c4ac49579346255a4aac97f12a925364b7894c929725ac4a54947932e251a4a2c993128925064bb89409253262c494492592ce249201ec02d007902360188e4081130b7473f404b805a012a022c08d0089011e0468046808b00d40224047806a011a00cc0190111005e00b8088802b0054044402193c600824dcc9cd004126d64e480209363270401049ad937200824adc9eb004125664ea802092af279c0104955938a00824a6c9b50041252e4d88020928f2774010494593b200824a0c9bd004124a64e88020924b26b4010407f80fe008203ec07d0041010e021802080830104010403d807a0082040c081004100fe01f802080a724a4029400d9252003248fc9291249233e49488ce91db24a447648c79296231a48cc94b128101d64aa80749193255446448c592aa231248ac9551229230e4ab88c29213255c4a6490592ae247a480c957120123a64ab88e8919b255c46648e792b6239a46bc95911ad23be4ac890891c7256448248db92b223ba2e6c9470b99235e4a285cc863b246418e407591c601d2029c8db00a5235646a80529193235c029400d91920032463c8c700192316462800c9187230c0064e9789721cf274ac70d16c92d861b68b609bbf1da46ef4b55806e2d525a8c03916a13a4e4288afa9bf7010c6fd4e9186f6214a69fc3fd1a7d36a63138da898031c4c6004e45875639126fcc0431bf13a3e3c68bdc9c770eac71d4de5871e3792645c8a7191503fe01b80fe85eb024417a41d1811e07420e9c08f03a5033601380cc842b00a410a42178052085a07ec03701f908ee01c823a847300e411c44d580761352252c02b0949128e01584a2894f00ac2534045804a01122cec0930b39011e01280468197009c0654e8b8f163522720c2b91c813a0e1ce8bfe9cff026473f4de1813637826adc61f1ab530e60218c38990f00cc6434ce58f023392642c033190916de04d85b689df010c27744eb808613aa276c04309d916e604d85b88b63026c2d845b5813616d22d9c09b0b65038e01780e281cb00bc07240e7805e039a0f4c09703d107be04b81ee83e3025c0f8404b807a012a0f5c09703d52d5e0218b56822b00fc08a4117807e045a08cc03f023112f601984bc81d300bc074430981320c220f6c09703d909460208250898300cc26044bf806612fa116c0310459387e04b8e1e9b63)) (q (ReplayFast.packedGroup 6 0x217a85ac0130022003c1ed83c72162256a83bc617002600440079075002600440079076a16321bc4a04f3f806600c479f873c9eb342c40104f3191563d624cfcf31133e268a859d08d0041267e4cf83a721631e4c8464f319e6200bc018902b12de0f9c1a3509d8ffe2372687cd0f131d418e21880f306a540ae73b89729e731db44274c67914a319a798c9731e623ce40098011001e255c4ad8011001e004c84e8e7712993fce00780130022269c3128ff29e73003c00880131e62256c4b9909d129a40ac4c790631e720db485889ad19b2269c853c6111ba941be2de8cac9e7325cc007801100263cc44ad902b131e418c35588a112d63ce41d490a70c6618ac4bf898320de2182831c00f0022004c798906312b542c64bb90af88520c4c5a450a7805e00b400783a91266053c0a581db023140ae008800f002642744a6902b214e42b64508c06a14f25dc21483130026004400790a6a157004c008800f0c2e18c43168987129625fc852c49f17d542860098011001e269c3118ff29e6325dc8508973214a3cc44b750a987320d12852c0130022003c815908f205610a418980130022003c85290a78c2e18c44c38b49129542960098011001e00843c98bd6a14717ac4d3502b805e00b41b4836d06de25ac4d18631205542864bb80130022003c4c78f31129a343c6af4f31805e004c008800f00623cc41a28cd512ad14d62418534a0d741ac430509fa0da2182493c0fb0be90f96464892707c940e606390389e6300bc0188f30a13b00bc01883fd068d3cc61ce8344882f105c798509b8b7a175a84cc2111e95425e12282fb05e14256121843906c9343e0098011001e19643378d0f134d4246848887ca127201c7a8509190921c7c2ea508f90a2255a846c02d0062422e1838280a113185c843c8ad1821421678f88ff0429420e0098011001e0082840c70f0e2222ea83fc27d05020b7c184507d8756218a83dc0130022003c83a50798e0a215c3805077a0d6217a83ac8a9004141ce0a7814b036207b2838c89d004141be0098011001e34e44cb8779004141b60098011001e41ae3c98020a0d3128424c8b44a0cf16ec695492b8d6216ec4af80230cb6121c424892b0be541960838144a0c721b44945061836a07b2442c7c507ba221282fc60d0bd1363e1098d8e8faf1f5c3ea8064a0bb0e8c82dc0df06854166030805f0fe5415e3c88528a0ab13442698b3aa0a7100c202806499b316f466c5051818e1762827c5af0a4d413624584eea0971abc75342d585aa07f4148504984521cea823c72b208b21141975043836a07a2820ca13002e00544ac47db84221f6a81fc3e10f8a21fa81ec711061e212281dc38b06bd40e61e88330a06f06dc08a50358b8a131c2fb5033848e0e5413e5031817a0c44198502f87b60ddc19b832f018602f4422830f0e561cb43e187c5092e2d127bcc8ab1ef12fb62f485eb03362fb25b3cea916cd3db625a8f6ca05b005c00c803ea057079c0a7502990e22bba813c22f204b201c3ad4c6f8b4e31ba811cdb10cad4086303858d1871407e2c78c38a03b188c5c9501b8926179a80cc4bb1b0d405e35d8ad8a02b16b43845013891612f2808c5bd0c99403e05980e2a01b0c1441e500b83ee0a9414941fb83f6085a804c17d0cf535d61078d74a00f22b47645005915a2e4a78cc1e71e31400e32c8d5e9e330e3c78c500183ce1c0a7ffc37719393ff66dd85eb0d163fee2858ff9891612fa7fbc67d0bd13fd638187090b0616ca7f8c6cb0d923caa5f1c7e717c5226644c8ff09fe700bc01989830d1a17ba44cc097013622643844ff1812e026c3834fef8d1a17a27f6c03b006e17da7f5c05312853fa6329864b02ae054c3318b449ebb165438443cf861a0f3c7ae4fe790da2bb27f2c68d1ecd3f8e310867d1ecd2d0630a8b409fc3133c3a388430be53f7e3bc88649fbb19d47edc3d51101129e253892f11a93f66799811d1a493b566928ed51e653f5e1e9887e9fab0c6c1dc4fd3891a158425f4f8988323e227e8c77518613a5e3c58e969f9f233446a4fcd8b7a17527e5c4c71f813f260e681850dbd3f1e25c8f6d8c1e179a5a5c20f1695074e30985e880eb01d40e9420384063db27e2c63313613f0e40184cc9f8317142f94fbf90e22a9a7decf1114113ece5b18dbb01663eca7ddc14b029a06440f64fb98b7617ca4dcc63313713566085861f1ab13ede30d8b409f6b189c7b34fb38c2236ec2f38fa101c6122c32b806110e2161c2a44fb18f961ce27d7c66f1abd3eb64a483b8975b1dc45d64fa78cc23e9a7d5cb130e1a2c125c7cb8f0e8d3ea620c8f469f4f054c3264c4f845e313a03ac07511f9155637185550dbd3e9612787629f4709241af4fa1831602d40714f9f9f3e29a2731c30d079e398a7cfc8a514f5330e18683cf19853e764368b1a9f370f4c43f8f9985520eda7cbc8031c5d3e564a48e009f2710b42158b389dd70c4c7754f9188323e2a7c7c6291ecd3e362af85b09f170f347c4c1cf08a13e1e4f980150032005c4a64f8591fa068c0e84e5b8cde396a7c1c195029d3e0632f8d5e9293069c053815a835b06b43578b388cf719ec46489489eff18ac4314f7d802e255a7bdc85113c93b1676280cc8b3719cc2cd4f798f0a2e627bbc7f916193dd605d85e89ee716643714f71817636ea7b7c6110c56) (ReplayFast.packedGroup 6 0x5c00c801512953fc6185836b06a13f060e686710dbd2d9e0de811690bb026404a827b10ba09da240c4811f81003e0078b669e8b003c8294f2b801e3fc2790c00f20592f8e0078be28faf003c3eb4bed801e2fb2750c00f1e893a660078f2a9cdb003c750407f801e01fa03ec00f00f900fe007803e8103003c0404041801e01026fac00f1d31010e00780429393003c4e44df3801e37d23f6c00f0fd9379e0078df29913003c7364c09801e379a5dcc00f19112d7e0078c089197003c5dc47d9801e2d7a032c00f00c9022e00787d8802726ac0458963018e073c8518013025a3c844658046a17f15b425f50bd8ac2151a85dc2c1061142ce0c6816ea16342c4010429b85720a6a22fc3fd08be42ca85cc86f089142d60ca81eaa1630e64007807d008200fc03f8307114a0ff443790b108e942ce0c88342a1630d8c2244cc987323322855c3a10685429e35886dc8fb7128424c87da98830e3462050a384220c3c199509f871a0d92847c0f7024d42363c88022a10718b4507507b8c5a3cc283ac39520e31e4c434501d915a4072836c79316e141ae3e283dd10fd25ee0db811692af206c3824031900e00b63be8c1e804718b442f401387ae084c19b4011899e170c35385f2801f003c0098011005a008c1c9894b006225ec1ca8c1912ad3d6636786049bab170c687c6bb194d1af607a86bd1e6500c6016838d004500be16f847a805b00b40098011001e00c43b2802f10aa255a620c4331c05261e2e18986805f00bc0098011001e3d62018c02f0026004400790b2805f00440078013005e00c24c9c0eb1881263e117827c930f1aec2fa49838b4e20da4a6c1cf024d1b4e0e28e3e805f343c4c78011001e004c83a89871306343c4c78011001e004c369894d005e264c85588629a1f003c008801320d6003c00880131a1e41c44ad4d0f8022003c00986d3129a261c4c1896512f5261e4bd80130022003c83690a71baa261c4a5909f20f6263c0e786b1210622744ad8d0f0dbd41b6009800f002200c60188956a0571aac6a34fe98d561b7a4cbc5c30d4e17d2018c851005b004c008800f005a41b44a3402d86d2004c008800f132e269c8158957004600b40188fe8a0db004c008800f132e269c8158957005e341c4c9502b86d2004c008800f0da625348158dd58c563752815c94b06ee3d644c549a38cde348a4cbc9971346004c008800f20da40ac010503391422182815c369211a25ec0098011001e1b4c430894d115222744c7896512b53fce3c09032932f0da40178993004600b40188d07132e3fa61238d0504f93cfe2dd85f6968b0b84184499f871e266e0858c2092e7042c30c8c0a805f00bc79f89a2805f004c008800f005e262c4b9802092ff196443e497380460e343c4908c805f00440078013005e31944a6402f804600bc01882d9870e0d12019c2d900650b460ff81f5065d00ce168844e8047004c008800f0066255c011885092df0c5c2e088488aef1b942bb859c92d7027c5a2492b892a2d123d2c0f706ad008e011896f06d21b4a02ec6651101016e2de86650bad00ce011896f005e00c41d083448047267c4bd8973005e00b40098011001e0dac185803312d6008c20f805b06a603ac0a381c5198a01744a0405b801e004c00889730616016c4c38023131e00cc4b5899f12f61e9463289a30c56260c4958929083e0dac017802d06a603ac0a281c5198a21d44a047a5933e25ec4b9836b00260044007908f00660eac4b5405d80260044007886f10ea256c02e89292142260a155c3d7065e0aac227405b92e6004c008800f006625ac02d861f12fe255a02dc99f006625ac01187a50212016c017802d028e418430249778c2617aa4b2c66f193d1e964cf897b12e600cc1b587a5133e25ec4b9841f0046016c0f6803312d60c2c1b5802f005a051c4afc0eb06a51e964b580130022003c30f908e8047267c4bd800f0022004c011895b07b600cc4b5902b135a18644b9830b06d600bc016841f06a603ac0a381c508a1008e0078013002240ac4d690a30d8624a4019896b1fe616f4352899f12f625cc20f830b06d625944af802310de21ac4bb899b078e3c3442485e1076e1c6c15287a51fd1428e4cf897b12e600cc4b5800f0026004481589ad0c320c2c1b5886f0c0a25dc0758cf6a143199464f502b806625ac81585f10c620eac850502b80260044007902a998b0dac20a8cc4a14300bc016800f0296053c0d88118a0ef1e0443250358932230a815d02b12ad25fe4cf897b06d62142019c0130022003c019897112ad00ce4b9830b133e25ec1b580130022003c83b895b035a00cc4d341ad87b63272019c973133e25ec850841d0836003c008801320ee256c1ed8033131e0dac6ea90a70c4e261c0d6897e8d5f1abc7b941ad81ee0c2c4b2895f004640c41978355206a07d445f81ad1672132c75350a1933e25ec0078011002641dc4ad83db0066263c0e7897306d6114283bc00f0026004483b8033131e267c4bd8f47216141de4cf897b12e6004c008800f082a42c2019c9730616267c4bd836b006642840638331133e42d44bd403392e60c2c4cf897b06d6004c008800f12b60f6c0198623217100ce00780110026256c83b8987006600bc85d8659195e428a85dc99f12f60f6c4b9830b06d600cc01785ef217332744c150b78f1a)))) (q (q (ReplayFast.packedGroup 6 0x2d2c3988a1300262ccc50586b10eca1c7402b8a1b0ed2288c50183951a1236a46a88a07045a2fec6ed8633113a34a26adc66f0dbd2cce3b2871d00ae356c5998a27072a34246becd5104592cce3b287670eda286c5998a029ab71d9404c80951ab6289c3b38a1b070e324a6adc7650716219430d8a030ed2339450d4ccd8e161d22009c7311426333450d870b109a289c6ad8a0b0d623f843a4822f1406282c50d8013140e339e6d48a228027280c3988a130d622d2c03c807700f6173c7a780eb19ce2dd43198f8713de0ddc0094d5b909a289c6668a1b0e162d2c1a585f11ab61d241178dbd10de35f45154dbd8e62284c225807900ee27ec2228fa9207627ca666cb4b19ca33326dbc7b90e1a33b439583c5041e0d026bec731142601e403b807b10e621d450f84d51ad3197c6d14d45944622746a24d5181320254140820704fd352e140827f040e08b2686c48f09d92d2e4fb8b4b19532ca45134b4b94461e4c4fb841f0132025403c8d7d169627cc1d0828104fe086c1288ca9141635446a58a0696970a9c04c809506d60c2c7f88d0d1ad208bc5038a0b04f62d2c6dd4d7d8f26107c3988a1300f201dc03d86a50d621aac50584d51afa3e1c1b5830b1a1a0d4c78b8a069afb1e4c3988a131bb62ec444e861110ea28ac50389fb1ae319bc5f34d69813202541b5830b1fe22d2411789ef075609fa6a8cd6913de0dc47238b489a971e4c04b80950b76343469585f30bea27cc4f784c301d62ec41d08f2309fa0512654c79313ee1c743988a131a9632a45038d0d13e6376c5d8889d0c3e34a651589ef0cde351a686c099012a0dac1858ff1045e09ec13f820f0756350c4f74ca9854e026404a807900ae016486d86111b7612fc00f848b0c0e35c46be8865045a1e041288276917b0f6c44cc30b06611cc665488990e62281c51188a9144e343450588bd196134366548731140e35444284ca9995222663988a071132188c3108a27140634346c089fe9a1b1cc450388990c46289c45ec6251a191cc669489ff0e6222f4318862f144e280c6c0c099012a01e403b807b109a21443b2876b0eda0da450d8a17192a0a044fb822906de3e1a45ecd2913fe22f444c4d7f87be34be33c88809a531cc4694862f140636045138d2f1afe213224dc67709361752694cd81144e32c45058d2910a136066c087309b3b025c04a8055029e053405980e69b0318c46c088989a6b0e5c4324d2f8e622134594876521ea27da68fc22f1fe132963b9886096ff4244252473196fe17c403d80770136025c6978ca50e0a1b643528a230e6228ac44c85bb13de026469585f50be627dc2618d1f0c5a280c6538a1b1b7a1de443f88411e46367469a8f7913fd347e2dd89ef0be2173c04d8095144e18ec428884d023e1d9468f4ca58e6228ac69789ef0132025c32c82a7144e30644288ca5110136761e68db69a5f34bc6ce4d3186e20c2c5bb4d2f93de21441be8ca89a43031c19b46c181ea1b042fa4cdd871a380a5bfca0b16fe289c6c090fa981331542ea4b7f93de2dfc50b885106fa27fc66e8c811416025c30a90c314452dfe50585cf16fe0f14690885113de0da41bd837d06ea27cc4ff89f7045211744e68c089a43320450587311456026c04b807900ee01ec38286c300ba135267ac66510f92dfe5bf8850996b21d426a4b8d879a21fa5bfc9ef06d20dec5d089f28e6334843984b77883e2d22398c899196a1edc5bb8a27171a2dfc4f7862f0c4a280c5038a230fba1f3450b8727093e1db43984b8d96ee289c44c8d2f142e2e3450586151e72280a5c6c09b012e2e34382807b00ee17c467a4d2f9a5e32d2598c77716612dde44c8623140e18b45018cb51a622ddc69aca17093e1edc50f87270e1a1cba65ac09b012e2e34382889900ee01ec65a8a270c2e33d265accb510992e363408b8c9a530dcc69a837d1a5144161a280b31811440e0e386de855f0abc227426386ce098c1b051018f721caa664c099012e025403c8369028a040c4fb825106e60dbc4ff8cc913e53fae7f5859ca1ff24fc2ce50fd902e20ea87dc61711313586185830d1ac227da87cc5c3109143d604c8095048e0e4c13f431d918a0c7265ec4930e7132c687a8a1b0be2026404b809500ee32f465850f7829e0534059811898ab124c62a887c996321441b48cb121ee09fc4f7801d048e04640a64cbda1ea32f450d50f78132025c04a807706d232c44f7814d029e02cc08c8925049a09fa87ac5f1109a1d0c04d809500f61d943b590f11405339e03c807700f6281c2dd85f319ce124c2ea866f0cb628ac43684d4a1e7037c2f450f18a4e413429450ef870a0d0a876c307107134ee3c98d3aa1d7066464390e9803a0392871c3450682065c87150e786820fc61f783f100c943961a283410e761cf40cb856d21c70b2403250e18f022ec286fc3eb02ca067286ec2ef0892021440a50db8c22179a86cc56f0336019278ac5c91e29435e32b8875035e06240b750d5913617b439b8346a1a716bc31086fea1a3183430150cf8efa4336122875a99ff1f0c67f50cb9da229da2ccc59b0dba1b7c2cc818111a543264fb8017002a00644b350c7914a431618388409bbb2ab454b8ddd14fd430e2d788af0e1143064b489ed11b1414e02989530f8d4116390904498a71fdc629502d81b203840b8494b93de) (q (ReplayFast.packedGroup 6 0x28ac0098a1710a234b2398c73113ee32a404a473199ca015602a87b71446281c3988a130cde01ec03c8077124a3e1c64f809492c727cc5018013142e026e1cb8fc481330f6c1bb8d20812b004c50b8099144e27fc6648013142e27cc5018099144e346450389ff074e3a2c50585bb00f601e403b89251f0e1cc4509809517be22847e28a2b13de19bc656409993e6280c0098a170f1e02645038d3f144502660098a1713e6280c3c789ff12c6026c51540958026285c4f98a030f1e026404a807904fe354412849638e62284c33785cf002627cc501807b00f201dc4928f871356258c428836906f627bc6ce861d141616ec35884870642175a511c9f31406004c6188a168137288c04d809919aa22944204925924a0da44f98a030026285c04c809504521e3c1404d4588523aca688c0bb068524964928d6699cb28ac0098f4293f70f6c6a949f3944633540098a171a8a289c3c2873b041e27ec51580551a2227fc6ad887b19ca27dc4f98d5386d6354a672c013142e27ec51587311426356c03b807900f6197c26a8d45144e288c66a809901361e1441d887119ca205a6adcd45144e34444ff89fb1456327c4f9c92513e5355e05d85dc9a8b27ec5118cd51a221cc404d8099109621343b288b5108127ee68889ff0026285c5118d97144e335403c807700f621bc4fd884d0eca1cec107904919823e1a688cd3f1a8a34446a28013142e026c04c8d9514453536355865f0db935166c08a269a7f33545114d338d6217e268bc10b07120d8a679c01b01c533560098a170f6e1f7402a8a2a99971e145c34cc99ef2288a02ac055140e1cc46794ca3818e0db41984a1f8f1a30ca50dc3db1267107c5b0405580f601e403b8055144e24947c3887d19ce287c4fd49258026285c3c68099012a332a02ac07900ee01ec50d8f8700aa25c44f740558026285c02a8933043a249465180d319922142499ccd5074a27fc03d807900ee286c4994cd58026285c04c80951a2e0a0265bc0df19030e7c1a24a1b8026285c6408ca31436367c4264c818026285c1148c810bc633541a24c81802634cc50b40558026285c02a801d096632dc2f88c810bce17b430980e31a6708a468b873c996f004c50b84b310961cc44bf85e70bda32dc11480df0e7a1e3c31e4cb78026285c259897f0bda179c00e8ca3143601540718629196d345e3c48a22996f34dc5014ca38026285c3bb8099012a328c4fd8cb7144e339c4f98ccb8452332a673c3d110fd32de0098a170eee026404a807900ee01ec4288369050209fc1148247196e3e1a65ac22919670e641a04ca3943e21f2619c62b16970eac4324a1f8e62284c03c807700f6197c65a49c1883e3fc2499cb431f0d21764558eec8e4f18a42f444fd81be17b2169c23f06bd0a9e1cf862901be37da04bc4d320950166228845705a60bd202bc30b06a9004e03d807900ee025c7c38059144e25c44f7884d012e004c4ff871d00ae1d941d28d7d1a2d025e1538a2b0e62284c03c807700f613f432f84d5012e27dc42e88710e4d217602c8a27002627fc04c80950eca1d9c6ab409780ee01e403d82a714561cc450984fd0cbe135400989ff012e0d2c43a88710892287c67683c5176a288a393c2a71456287c3dc870d10ba281c27e86590e561ca4393901a89fb0a9c515887d14460164513884d1a0e13f242ec2a7145601645138731142619bc511884d1a0e21f427ec7651b56286a153c01313fe0ff4153886f110e34fa153cd33002627fc659889a80b3004c4ff8d1100b2004c5ef89fe80b32d2c50184fd140e0a9c00989ff0e3a026404b805700aa016450d870b0ed2339c4e08ca31266006c00e84bf0bda0364116887310d62174207839108f924ce50d89331416280c267862b00ee045c6198099012e01e403b839d08f611f41f384491af62dd2619c62b126601dc08b8a0b0e6201ec36b82a70132025c03c805700aa01647c380e30bda12fc00f848d045a21741c88c2108f605bc6b086571092170c26a485d80f2094442e4c11861630ca4e0cb4b0e3a004c4ff84fd140e339c153805500b227042f48ec91822038a4e0c01d138124ce153805500b236ec30890db1266304425f8d09803a038a673c0131a2227fa5a5c4fd140e004c4ff8b4b144622ac6e88da8969713f45038627002627fc6888a0e966722845ef44fd944601e403b801313fe13f451588a10132025c1d3847b08fa0fb469d844889fb004c4ff8731142619bc51188ab074e35b2009c09b01322d2c00987f709fa339c5058b3319ca286c3858d0899cf339c50184fd00261fdc5a5809b0132339450d870b0ed2342651187931a1220ec10787b70e55339e2f884fd169635146728ce69a8b1cc45098d4d13de073c3588b4b002613f450387311426339450d8d451ab628aa6a6cb4b002613f43fb83971fc2286c51187311426026c04c87791a9a20ec51587b719e2281c87ac62b1fbd3f865a584fd072e1cc450986b10be2026c04a807b0e86288c78b8a071a72280c31987911ee7415c82685269e2f18ac6dec79310c913f651384fd1a0e286a694c55d0aae1b92658c39306c1224e35a8f7289fb289c5a580130fee21343b28c1e80272d2c398871d00261d945998a0b1a52289c3b3876d1962286c4498a03144643d460f82470c72201c3af84fd0a1217b2694cb4b19ca) (ReplayFast.packedGroup 6 0x2c0a8fec66f15f147ee3588af2a3f319bc57951f786820d1c1cf80e4a3eb33c457c51f3968621f454d91f18cde2a828f7c51723db159425e51eb961e19945744501899e1402825c06100c6103a213c8af209510962128427167147a61148399069130361bd8c0ca02b22bc80a51e78aca15ac38451e5887211ea8f1c3070efa09fa8f0c47508f20e3c0f551df8f1220da8eecd230baa16f456a51db8952148c2af8490a3b3086c6cf51d787aa220a63bc5af18ed47563c49138a3a718848e051d18eee1d628e7c777239b08745ae51cb8c2643ca8e4c61312ee037c2f4856b1be63d148e3c225069125de06f8976a38b1ddc3ad4ecb82a63b2a8e1c40b0a4547063ba911ca37f042c30c8604a37b206439d51bb82160e3c1b251b98c1e442a8dbc5eb13a2038a8dac24306c946ce37686eb0bcd46c617d8276a35f091c5c151ad820e0d928d5c4e7008546a61ed8450a34f1ddc3af51a5822610ec1b3476389ce1d8a8d1c7090d9216ca8d0c38d17a1467e123838d0efa28ac66e519d85c220f28cdc19103d546662958490a32f04443055195887601e41c28439232734641b15191901a203c68c518f920223528c6c3871c05462e27384e9002a010a8c4c19303d126b600c8015002e26b28c3c38717a1461600a80170041460e0cc80e4a30309fc13e82bf061145fe1c38c4aa2fb019425d85e6a2f701840c885b30e0145e631291230bd1438e11590e30e7d45de17e883aa2eb0e940f38148a13b200484e51738efa431a8b8c66f11022144358916f889a1b7a8b6c6650ca145ae1fd83f900c945a606e806491c70f6c019832f055608ec471821692d7107c38a896aa2cf22ac6e851658c22180a8b1c7970c4e45861ca8864a2bf0e1c871515da2b628cc1b98a2ea2b70df41ba8a68a0871c2482186fe92d70f6c1b5830b06a20d4c64f8b4305560cc416881850aba25aa8acc21d0e79455e1448ed8a2ab086c1a051538eb63ba43af483190621c0a1f4c3eb07d201921fbc7750e610fd61fb83f500c9454629788d29d3f2f8c74f514f88660d7a8a6ca5d159629041538ab8855f0ad415750d995f6196c577401380264362871c01321c5439e00990e6a1cb004c872400f8026003a7a2c0131e893cae0098f2a97c7004c5f147d780261f5a5f6c01317d93a860098ea09cdb004c73640178026005a00ac0130029006600980189be7004c6f947ed80261fb26fcc0131bf1379e0098de69913004c6444d65802635925dcc01317712d7e0098b5e9197004c46547d980261f62025c01300952d5e0098b5680cb004c032408b8026022a1f2c2b507c9452e3bd880d09be1d728a4c01300ee005400c801700861d7269ec3931a79451e00986890d0a01928a2c19320b544063869100a2870b14116514187263bf289fc2c7068d3df600980191ef944f63dc8ddea277004c6f987f0a273004c11490e4a26f107c55451358e061c1c2b385b2a26722a46e843f180260fc27f5c19b08193f2636e8fc91fd544c63378da292af20644ab512f80263d143ee8e069457004c1b1875f14561d6a896c605225702cc08a5129803a006c260912780c608b2892c5e90bda188425f512380261a2c34780649283004c00b801500322502890c8e711e1447e8388a60a23b004c25c8f670e721cf44e8856f058e0192838c3a7115641c22a3c587091e151a88dc7810eb52e0e3c18b82a23304441b35117843a3a7288ac01d022d35460db8d50a2271c0c4158700a22306440f4510f8ee21d6a886c76714b9442e26e8602a2131e5453043b187621932883c7f914bd43ee3ca8a22a19f012487b509586ea292a82ac8af21d9238e47188fea097079c383503991de234281bc7951081406e182847ca033004c41c8837060a16b46f388cb1135043e087807c9fc31edc2ca88369f1b19bc3588d390b76348c69285f310fa220485384a10306134c3e28fea9ee709cc7b94f43875637da790c57f1f193c4e214831306b13b06080807c9d330bbc1af4e5b837e07041b04dab80261bcc0f28c89107936a61218c8c9b4302b40ac4d9f848209f26cec6170c05365e127875a9b2b163403c4c298ff230a26c7c62d1b030e9c7984d7d899e35b63b48c289acf29341898a4a9ac31a9c36e4cf786d633da6adc05f0d45354605b816e9a7f293c5258a2d149a34b61b884151f1534863b48abc9a33004c00a8f209a1b396c563866515c933965678ddf157933562b386a2999315fc2af85b4995304243024c4b84860d7a4a6c0c706ee25320f7c1ed03de06446254c738026005c00c801512b5306e2778b778a4a149c2b284c0945706f45ab4a2780920a02511c04904fd285e17680769427044c3024077802601da505c37116ed27ae3cc89ea8d3b1ef46c746998d32018434e47db80521f6a503c03b20a9280e186903893ff265478941ad86ee06b24fbc7df203112162428ec093e7203c86749ef871a42524e4c60d1fdd080e154820284170b9410549ab8b0e343214dc2090535262e05b903692f714942c08528928f004c00b80150032251a4b1c013002e005400c898a8e6331cc3984925816e25ea398c013002a006400b89c8812b06fc1b3407b848e2c3203cc013183501de00b8e9880ab2b4c7a78ae2802727cc5018013142e368404a807b00f201dc4928f870e6201541bc8377144e258c4f7405580aa))) (q (q (ReplayFast.packedGroup 6 0x25f64be8a01157614d63fc853517554e7e2678ea6a73b0c9c2ec4fdb8cf23f6a9cdc307073222bc8b584748a7f16b429f539987de4b0a7ebc7c51fad4e5e81f88d0a72b22bc5e05393874a079c23e539181a232029c7ca8f271b2f9c552538b915e077c5e0538995062f9c54c4959934e19bc4ac5353961a2c4c3fc8a25134214d49a95387870a0d7a9c2c43f087a3df29c1c5ab0ae114fe4f3853ea6bf15743944ef7a6be29a229fc7cf0a7e19fc2b84d2f807600e43a64b5987c634ba4f5c6730f8621f2250c4a10f861ca22bcc86d161d14d66d1910113d633b45ac85590562061c2bc8ef70a694e0645781e718ed4dfe1f6889aa6fb16bc30a86fea6f718342f3537989b2010a9bbd19506c1438e03190e2a2bf457c92192e8a6eb2a3c3fc8a90a6e703642f653718626498c67b81a7014e2d429b7c103007d4db606d8348969b339c5b687b716994dae528836f14d54da6529836f14d94d9e1e8830d076d4d965609363955e19bc55a53619582133c571535f92e628ca9aec23d00ed4d6e37f846d0e013df600a8f7ca52f19fc94b53598c32109a99ac43526694d5e1f08880a6ab08ac1f84d5b80c6356a9a9cb0d17562c4a9a8caab07b6298a9a7c6fb08f14d3652f8c9f154d4d2e385895ca6931ee45515347808600fc304534595fa2a2c5f38aa0a16705bc85990aaa6872a5c9a0cae314fe2b4c99fc3131e5d4cf631590f2a677164440a53398d8a1b1c00c533794e619bc5365319a6322bda993d32715bd4cd617f8478a6670e1c1a15331860e0e34239483190621c02997ca7d083e2aaa996d06714650bc612182f0a657160c2c8883ca6532b7c567932794f6419c5225325a48a2c62991ca7915ba419c521532194f2107c553531fa476092c00b4e81915e3a0298ec3e724394c6e55187b9154d04f61a3813d06814c663378acca26f44dc53d523ba476005a98bcf4f15b5277604389dca62b3bac53d53138c62421a988d2cb15954c3e96b8ae2a61b2b3c8fed1fd16314b2e9658b0ea61722049428a4d193e2a02984d28525be2932983c1071a314c165498be7155104c61af813106cd4c0e541841915314c0631290f2a5ff163427652fd86de298297dc37b14894be605b803ea5ef2a5c545866f15094bd6547841915494bc60df92f0a5e7107c54052f1836e195a977c0dd22f14bb601f8041213d4bae54586b1150d4ba61c38340a5cf0b0420752e595362ab455089a315394b8e57a895d15690b5e56d8d2b14810a4e1de83b905ae0a4a970ca8725ae357a96fc3db15014b765358ca714ed4b6e5658ac3194e2aba96cc57514214b5e56b866f158548de91b8a4ca5ab463c10a52d39552105453d52cda59a29b2968c31314f949969328a66a59f02cc01f52cd882a2a6a965c66f15e94b261b7837b145d4b1e10c820ca58b05a403e52c3844a0d02960c58b1b614afe540841f14cd4af60ef90c2a5770f441de52b98c0e02cc6fa52b795c62c3c6538ac09acf372c6b352b5885229b2959cd1906c14ac654b842914fd146e28d85190dfd4abe546841915454ab654b841915594aae5488419154d321633e8c84a5534a0c4408da31bc54a9e556926714c94a9669f8a58a5472c2c3fc8b1085cf0b9c17082caa54329d41b78a5aa53f1e243ca84bea53b2b743588af69e7b3cf456c529b837a346294cca951abe298a94bc68300c94a5656985bb15c54a4e1708276a5230d1c1a0838901c949ee042927aa51f2a1c07b8a30a51b45ac8f4528b94c2357c549528987120d12943c1bd037202e403e528587a20f345275283951a4a065f38aa2a4ff45ac1a1519d85de467293ec303107949ee0438448972722845c95279860a492293bd23910f9279e43889e687e30fc41a3527586e6213a939ca7506ea28fa471c2d111c549c63b28efa93cf279c3c689e724df1d943c48efaa4db158424684bca4d730e43055269952a298c18683b8a4cf3d1c5244f6b9ed625a2932d223150e34ac5185263861a0f1c1dc521b8b762e024f3c86d243648e4249876513cd4986306925aa4a7494c32b5107a20e297292fca7f14ca2b8c6088a48a4bb22ac5c9521b8f26124c3b2921aa4b7181430192599a3204442718042a4af2a4c92acce714c1494e0b785e8a4a3339c531524f891613aa90dc77d2435493658a87f9161d2c8e2b285b0963f2c7c53e836b15552c7e58f8b22a4970c347975249914a20f20b7c0b502dd491e58c83c5248b278c43f524380c2018c206524195460f6c52d523f8e6a083291ec8b710c548ee14c820ca473278c58c5237952a25c45185235915e20f2919c1c10372195a0b7c18b02dd3ece7d9916497170c345c552318e261d22917caf5151e2a9452e8f47148148b65498aa914c22be47a38a44a4572b3c2dd8adea4532b343898acaa44f45ac912c3850681488e54385bb1509488658a8cc7161d47e68fc8ac8a43f2c0456c8aff156e133c5d5521b909a486a90ec39b20b5486e5898b0513d62c6a7bbcf771625486658087f915fd485e33785d4a42b331c5804c298eca30a2909c3a122a948461d0834098532c2c5888b0315be3bc4614520f95c61ac457e51fba3f62b62906caf50d622b6a905cadf0d622be2904c74f1576133c56e520795be48162f98ef19de22c2a901cdb316021c4c57f520195c21ac457d51ff86020b2a4f3cb1113ce) (ReplayFast.packedGroup 6 0x2b8c532870b249526ae1428b85001e190443289ab0cde3f84319944d250126ae5428ac9153651241e686750ce62e343e28072850b2e1414286a3961e4c449c74285970a1a8c007828510ca186c30f88712406063432b89ab0c164414107942527aa2c1c5608fad8ed22daa0c6cdd106860d14921818c850b2e143208fad152e26944f48a2915a62c1c571920f155a4ab438585bb10923af402a85f306260c6418d8fc101d613442698a7f17d22dd446288c305d623ec46a844512920f240cf83bb050a23827d6cb851fd619bca22407393022814029894311b2245c46888f515364c3c35884191f5a13c43198a37039e1b8c229859d00e60bd27d6d30f26ca4b6c26788471f5a17e27f5cb8510e24aa27f0d42728553efe337933715364b3418983cd07712e161d38b848a031c2c24f87692696140439487f71fc12e160078b849ba302d40c580e48d47374445586591f7e1a8c9a24fbf8cb24e326adc61f16951a8e6e888ab0cb2003c351886507424a9a351c6a30c365154351861f1ba222ac32c8d5b24ce516a6adcdd1115619646ad9283160d356e6e888ab1ab63fac351885b0c36187c8cb945f063e19643858fbf134a27a45568ac1149229fc24f876906260dc42ea872916d6336c15993fe9f7f374445586a30c36517c32c8be71f7d44f64238b4e9f7f2a6489e8fbea32f0d0c0cc80e5003a465c08889cd09da2dd417580850889517e6e888ab288b21c4a125281a88a5122351cdd111561a8c32c800f28be4584a24944525025122a2fcdd111561a8ca2cc3ab001e2192a16c01f04591a8e32c9449001e216ca2c94450c6e1964a24942d0d465132a2ec30d03595136a2d930b2899516e5328be7149d1a8e6ad8feb06860d040cc80e50d460074059856b0ace2dd45f4825705d6148c222808509dd5166319942b0c661964a134b4f969e0d0aa2bc87127a94a9ea2883ab072a4a9aa24d4491509499e9339451a6162a5a933d30b155a4ab4933544d95c632bc5245427a892509ca21cae3241e34e45604dd18cb2003ca21938d0cb22184a268dd110be187ca289455950a2a5c5468a83227a514e4388a90a8a34d141ca83a1254f390498592a6a89f2ab47a38a64a89b4e341ca944d289d50b6a24938d285a18cc940544f92ea27e45438a85152e2a347c68a8aa89b4d149c69449285a3914940d28114fe2b8ca25d20f20ce2922940d28117ce2a744bc89fd1f1950b69c69449284e2c1c3859342a84f50b46b89426a8932b4ca23cbe7153551164ba89f9288a2a1a9c6ca8f271a2c3aa22ca971f1a2a32a21c3a7288551062b79440a887003c43054418ace2102007c86d001d50a689b922ca6e30b1c1a0400fa8522c2c937878d001d495620a9370801f50a458c800f28522a4c438923924a935b65818abd254635b2a1ec871287950fe24f8abca87b4a8c5818adf157a3bc46b6543b90e2339691c8ce5160550e61758250a86b2a5c57e8a49155a29949f1d2ad1e8d25f69f18a48801f49bc3c6926f07421e5ca1a94290eca21c44f3943712fa184486d88630d0a451c00788b692fb480c3208b0316324a8c4be895d15bd50de33e86230bcd50d6937878d2869481656f922b24164812a1ad429160650a4937879710e248e4672543395be48ac7788a45199e29ea674c20f19d13b363188ecca8630d041078b6aa85f081c020542d95324d8c5f34c27899e309aa13ca9b284e2a72a15ca87150a2a0ca138a8aa8531e4c93754278d6234e2a12cad315362a145668ac90f722e32a11c01d02294ad695a8a84a8431fe456e541f8ff22aeaa0ec7f91599506e15f82c508f1003e00792c2a8332d5461254178b5a45aaa0ac4151e8d504e7978ae0a82308ac39f540f9536293c6a18a32a81b162c2a4540b95ba2d24521540995ee073c521540784520b62a02c40327ed500e553837314f1500654292230bad4ffe11a9084831b0b140c68064921b113c22882cf034224329feca6d149632b4517535f8ab24d7a9fdca5b0e1629729fcc37915514fde11292e8a7eb2aa41e38a60a7e7163c2c5849101014fc61998a60a7df078c38053ed836606f40a6527f873249fa9f5c70b16054fa69158ce114f54f9e1808472a30b00648c253e5971a2aa29f1cad315c632bc53253e18cde2b2a9efcf8707a225029eec66f11014f6e9ed8ab6a6334c6458a508fa11e2b729edcaff159234e456c53d9951e2a1c5419223194d4f5e5658ac326962aba9ead2a925ee47e498c87b9171a2a6c8988aa0a11f2a9c57b8a4314f2073c84753d383ca1c129e8c3a508f54f3e942887ea79b2c3c69c8ad2a7132b049b29388a7970e7c0a7827106914f26571930f278f2a745f38a86a78b041401f48cf919e24c29e1ca4d06f628c29e0c8470bad4efe16282c104ed4ef606e8ff6a7772a941bc8a5ca77318bc1cf80db03c637da8d8c23d23614ede1bc8a2ca76b06440c98342a76702940664da9887236a29d8c8a5113611f40f08b5ea75f18a487953ad80ca08949134f2d83823cb26d5c2ff101636aa9d5c7e527530ffc44d5041803241029d3c3e9086a11e22e9c5d310914e9600d80e4a7470e641128276a4df21b493742d591de0b5284cc84921321cb2976c38d05a6273497653a195160c3452c53538126023c372526fa4de1d9432088711a0a2c149a98b1a8a6b2b744c28a090a69)) (q (ReplayFast.packedGroup 6 0x51bca1a93659fc22a2c9b28a3ca8df029c00788650c3e2b4ca36ca85158e2a6c5298a37250a51ae0e7837708321142a34c8ad17915196a328acea8cf35ac89e546595f24c3490594639daa2912a30c22925d133f62e38cfca1cb088c872531188c609fa5c2d3111abd029e053813f170a4ad64568e8e970b4ad45c28b18a56b2e1456f813f170a003c5678af91f7f16ec3378c089e8718cc7a14e1594a629b495a8c11146d2e1609f8e15014f04fc0078ef3170a2c6405388a9170a2994569800f155a2a5c1e3926728b229225c2c13f1f7e2e12940cb8d0f6e41227dfc00f1de708a41d090e4970b3efc5c28a929b1b031c5f58ef3066d2e167df8aa9001e029c5c28fbf10e2363269ac6311a6936369428acf14c248ac1868b0b072a21943188b811ffe290a5c2cfbf014e04fc6b38b85250225d44fc8a8f1376488c5408a4d1b1a299a940caa9001e51849408adea8c34a146b38acb14ba29dca2e836b14824e3431883ab01d6354c198820f01761cec0a481e30fad4a065308acf0b76359c4ce89e11442363453d4de3945e25a44d789ed1b1b25ac4244b859ace2e14547922317022a425c2cfbf15523efc0538adf001e4a046f18b851b193efe05388a91a76003c4548d6728be3efc5478acb154a29749428fff28b22902a2fcd6715862a1c54e8a55250a3ffc51c94598c6251361d58868a87b4a9c1b88a2c9f7f359c454886110be0da431888711bc62a0454d8a33149e4a1464e4de39ace378c5268f4994ce34c45184de3a50a36346f18a4b1ffe28ba6f1c5bb19f22e045214d8d94a629b451b80f727191a8e15f8840814f04fc3518a97161e2b4c57e8ae30b76483c9568c27158217cc26884d3014e363453f40a7814e50f409f4d8d8b7628a44f489a5062634ac6c68a4906d23f12053c6a315a62b8c2dd8b0f155a2bf44f489a5152e04fc38e864114ca0c3490792ad090e212433880550e2a1c5c93180a71e911a8e3518de31f7e2a2c54386b127b13efe007813f1bc651347df943d871650f2479c8f301f950f6007913880e72b1c5618a9b155e0f3420c86b1184e211ca248fdd0b363e6c0394fbf90e23efca2c8ad714e616ec189943ca8b319bc5f3943aa8ab03441a1544da84e003c32092cd07562194a128fe115ae4e842dd8871287b2e0457b5425a50a2b1c54d8a532892106433a867300e62e3415493669f7f2b1c54d94490cb23efc5c681510f6e195c9368738a80308a464053ff875621826f1c13f001e50949ff8de325ee488c6044fc9950e1ac4540922313f225d4a008d230be62204853855309a60f747e44de3801e04fca12942b1bc550ee3378a9d0b7630226f1c00f027e50949ff8de315ae29cc2dd8ce10e263d7a6f1c8710cde4f244408be70b76378c53494338e2633829ffd4330c664ffaa19ca85050a50ae1c59138a84b5094a13d2f72615509600792cd0c662d2a966d057259a3f849b2d3a1250a2a847ff8a58a59b28f46b88a32a0af2b1c54d8a531f5228da6b6c3a31f8931de1d58fc4850b4b345368a9b146e0dc45638a9b1f1628da09fc28518ee04fc30b800f16e22c6209fcc77160e2b4c5878285001e2b8c09f88ad0fa22b042808b188fa3363c58c413f98ee2b4c142800f16322b8c5838b0f115204fc2808ac0827f22a43168869027e1f4263bc285001e415c30b8bd718ee2a4c82b82851b3a130c63b936510e235b45855365a0ae0a1430b860501d631dc0078acf22c22aa453d9365148a4e3453093ff874621929c6c31319ed4d96a2e8bfb14c13bb645686311dd9415e1429057115a003c5cc828520ae22b463b800f26ca4e3443483a928654e363189432a6cb0a1482b88ad001e18b41d38868a0af31dc585905718ee50f29a5c38b10c14a063188b4aa0af415c142862d28b1499e1868ffe99f30c4c1b88cf8a0af0a14316800f22c231dc56f82850c5a31dc0078bb11552291453d8d3114c140be26185950a3d31de94083a7050a22a40078c770c2e217a7b9c1b103d131de9408395050a4a0463b922314ce0eac5438a8f001e28c46428a830c5a1f42642c4cf199d31de940836918ee2a9453b8adb082a0c4c5a483ab148131de9408c77154629d420a831307560da456c8b49147d31de1429281205e31dc1d58a6f06262a741e6934b147131de933902e827f22a42d78c770dfe04fc82b8527091632123e8c8a90b5e1c1c37f8195252e07a404280831ee6210441f87d1102d4d2e7ff83a114a9499e93383a11acd499e2dd8eb8a05f0e9c542902f1152003c42f502f8c2e18c41ca92669cb30c1c13f8281040e450c116847d058e39624c7d02f184a083c4c75281850a003c94052a786d60db4519528191522182933ca9b146e4b345368ac306260dc45a450099f3640241dc4b8594ba51745204285850a2e141d383a1072a0eaca144b85850a2be41428b8516153fae9258ae2970b0a147f58b8516313fae142800f10ca186ca1d4b85850a2b3c5818adf133a28847c64285970a0a147f58afd158e2a2c55083cd074229649d08fff075628f27f5c285170a3fac54b8aad255a0e8453291979e8e0eac5244feb850a2e141d08fea93574e844244285850a2bf45c29456850b26ac1428b85001e465c54b8aad255a29947a38c351491465e1428b851fd751147f0c66f261526ae5c286a3050a26ac54b8ad3160e) (ReplayFast.packedGroup 6 0x3856a1285bb19c229a499b8be69bc72964532866f28b5373e5c691f110f92e163e88a5310da01ce56780a70c822e14564878515a6378c1c5886500e63f1472a82290a3a457c6e74de395a60a141d18e3b00e6334a5c2c71d28891f467b0840915a22c3454a87d10d8e1b147be926f170a523c3858713160a2c4c58b8d8f915e0bfc3e5880b10712e162048a9515a22b842dd8b0d126a1c2c38a871710da2aac20c83c7061a279451289a116362e345f3855d0cf23e6ca4647d1a90e10267b08b850fa21024547871328a5102636286c70d4a10246c78b0b128e2b6c56588ad0d4a527417f8a4120ce29dc1c88f790872480c6d5847a9b1f0c7c38587131c2a363c6f192b527d5378ea4e932300960c7c9254d8f8c5a363c581878b200a3bb49944d8d874e1e5c434440990da211436286c70db619047af8409132a28644a38aa5161e0b3497a8be7171a19dc33c8f9b26ce1bd646c890f0405102632086a50db63d7c389840910e22b7469c8aba88131c2c32086a50db63d7c18f8409108a210c36286c70c5a415c3cb8d8d0dea1bac37893eb1bc62ab41e38fff1492026c1d590ce9bc70c7c1e893cf0f6e1ce439d84b7209a12b41078227043a149c19a8065007a02ec0b1819c9b1b1e5c316831f10d239141b4839525c23634a2f8ae29b1b52641e88d8d1bc628ca970cb0707a2402282bc62d0e2622a43c8886920ae4b843db87cb162a2e3455352e18c5a22a43c888690b5e2104133873aa0af0da43858845160e2a8c50a899128ba27144b5c96b19b51f463e892e092831e4ca2647d19ec22e1436286c70d4a1f44543894120ae2a144a08a87063e3cbc6b383910872312a82bca8510da415c966cd391505415e5498a81152e318c3db8b428fa321b47b08b850d4a0c7c82b8e15259a2b8c69c87d115814b36966830d24562122966c3d1063e415c70a830d293a4b34797830d14722b647bc8ca314dd4b363c9871d063e363c0258e589c2b2b3c56192cd15923de43c28eed1c294b366c792cd293b1e4c77652cd8e3a012c925c7931cb30e9c72c9070a0af0c3436d86411ebe492c504898513962a745718be708320f1c33b8679109217042df85d11f360edc19a88d503ee230a631c8a90f2216bc631500995463ffc51f4f5f861a2a6c502898115a60f1c5f38419171a15748044b859ec24b344368f5f151e2e145874f5f8e2621b4a2990570e161c4ca4e8acf1ebe3ebc58c549da93a1e44729549d8d4a4f6c3c28e52a6473de443893229ca722ac1d383071cf21b5c0e08e52a0af1c4c82b9452a93721c456e50578e26210c436831f20ae21c458a8faf15ed415e5428ac3158e415c71d8c27155d378641f8de110715266524906714fd4b3696692e195962b6c9258a8ea59b3d8496692e115be4b84549924b25c22b3aa44ccaf14894b8643686a525c2488c54292f7195a28c479893d8a5c352249704f31875218cc7985489875222ac18387931cf21b5c0e09488a5c30c7c436949924964b84571549991562b0c69d8e149da7005400c8ed29c7718cc02487971d5a1b5c0df81b51c75255600a8019002e2552a4bc36b292b0ddc51754278756385a769c017134d354e1b58d530662084476952cda59a509c4368a96a84f509c966886d1fd5509e966886d15a54ffe44e879327fd15a62b485b4a59b21e418f942710e24b32a12c879261e2f9c54e52cd90f20c7c9e492cd0756492c43c93d5063e1904a128cd2a92317144244f61814e2c347b09490a9270c041138a26a923029c5688a95291f0c34a094e098c5e16bc704548d91a2235445d89010182085c19a4f618e263d82a43cad1290e2a52617c5ab185d522e06486710bad52260ed847aa90f2bec7d78f9ca25f1e1c89751c9873e47228b6c5bd22d916662ba85989cb322bc72c496b807225aaa3ac38528e93d5e2698f56a10b00a4842517b833245ea6d5c6f51b55473e00f91ce9ac3196c6b05019915e40629dec62527794e8e18093a2a4f31f9493c52bb861a4aea78cc6191e3144ee2b7913a9d43093c750543d889650f29d5c8a52755521634385e6963f0c7c58f50eb870a31d285ec5e521d5123624690bc80270b240094a27874a289a22bc08f0122115aa41c6b32903072436f547f85ea114aa3ec0a105254c0e9818ab5153229447a38a34a8f72ad454c8a511f5228d2a3cc3c71aa551de20c9262a71b22547388f449dcf48ac56f8a4524163b9a16bc2d714ed4c562b187eea45b2a4c554841924594a16113873aa32f210471a85b0814f21b40534e37949629cc7a38a2e99ef23d40ad413f9c6e2b0a053c00f014e04fc30b885f10ca1814454836901d633dc1c59315152533de053800f027e185c4328395014e04fc30b860501d6003c42f88a910ca2f641b48d6715264a145308cf714f504fe09f83a7232d4a167758a68a32f04fc1d0813f250a216c8cb5285801e04fc1b480a710be187ca1a9365150a2b1c54d8a37250a3e228cbd38d152e2bf45568a65255a465a9c6c13f014e1814075839507564d945428a9b14a64e34536547584524ba4a38c46b050151be8728229050209f417d8250827f003c09f913928dd39565428ac7153628dc1e68419039e114c1148e54a8df003c430946f11562c64007886128de22aca388af928e719bc9455471801e51bc7028860a8df029c00788650c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x158c0324ca38616328a9aec73d058e1ce2988c22b068d464e1d58cd28bff01dc8c9407380e62fa42ff83a72109339666484908bff2fa470c88710bfe21b467245ff90ea01cc05386cf0d9a2fa443685ff074e334c3c6861f00964c0c5679311041e09f49ae8b84a623359ca438a6114f651cc5458a3d07a2328a2ffcbe900e621d405386cf0d9a0e446698e8f0f1a187c2ff804b13de4acc03b9310a937031c19a505785fe10e482b541da83a2b2aa4cc99913be2874469548f9322275c50a88d2a91b010c01f860aa90f299453f830b14ca29fc524938986da350a70cc3a7115638629b2c25104fd421630d8e289f5b0bf46bac24304fd2fa65f48d7526ca21b418f807310ea1e4c5d8946d0742186c0258e5310e2480c9ea938915a62c3c54b8aad13d2493453f8b0728b63eb46708769079238bc8424fad961e2c1c3858fac97d335d49b2807310ea029c36786cd0f262ec42ff8be8a8db1e4c6ad536590ea35d4039886d0f26356ca1a936528d9514e3379452a8cf1ee452f54658226346298cc88110fe4c643dc91f8a8b72bf45248aad14fe073c1b8945aa8bf0bf413f545b883e1142a29d34d22622a8c43e8c9f269a1ee452d544587b62d82a21c30b035950ee53f8c9f14955096411827e8b6b149c29285650b694b861d18c349aeb4b8443a80731aea186c5fd909928514bce1a98eeb25e54fee5458ac7154228f452c91f3878e3ffa84cc7971ab535d6436807310ea4b8484c804b27f622dc3c693031c2e0da458c930b254a4bdc5b68d7523e5426645b861f0756509c621886915f21d9484c53038f1a0e8472952d3a6062a0a84ccaa9159e2c2c6b38a9316064b4c9fa8a2113c2267453d8abd14c21c2c1b5849f1f8642647f8841700662ce2970c86d116e01cc99192e127f721c46724be9976e01e45f453eb80ee4602994c3951c5103a60cc80e8a6470e5470b52e1872a38aa672cce516154b365528cc7154d485690a8afe989710f4625528194f629843a5c36b0e95492e0638128a4370c2c51652058c36303a8f8c2e304fd457e0858c5ca19f00fc0208362a0af11ec23a819303d53f161d48fc4a09b08a490850359092175418b83152069401653a91fb20ce28fa7e4c31711853e763ef8e069f2b018402f87f09ec3017c11587d89eab1e347794f298e7e279c39d4073909621d4039429185223ca2467c047119e1292769c7851f6125ae185836b12d62d5270ac6711bc7072c36f41c983921b8a6d5c6331ae31e5c5a54b55861621224c2ca9b193e2b4a3e8c62d0f1621a229ac0a70d8e1b14017853516162b7c53d8313159e4fac797453f915a18b46c64535814e1b1c362802f073a22b429a8acb15b6251c2dd853f2406378a29ac0a70d8e1b1401785350fa100be1ce88ad200a46541af86ef005e4aca29ac0a70d8a15e4436839d115a1b1c320898515c62b644d68ab10ed214d429fc2ff101636ac23e916b0a7e395a4c2c0a70af21a944c2870b1a722ada4c2c5bb19c234e453547d18af20e744568ed305fe1f4480291950dde11ea3e8cac9155e2b0c3528a6d099e1da43858981140a33847e185c5184a2d542fc46f58dea29841668a5314aa29747bc88711ace486c52f46f5859a29849fd8a5314aa16ec4568ce114961e4c5cc42cd859a29340538a850d4a2a3c5438a93259a15e63c88d70859b1f442bc886d059a385458542cd814e1a947aa87131c2a0b341c589b1159e2af469c949a859b3d5470a80a7108a1b143638e41159e3d845048985153a2b8c4d68be7171a0f346bf8f9b059a19dc37a83b69ec31a943898d3910e22aec5538b150f164a027aac0a70d4a38547aa838b13622b3c55e8d3915bd3d569f48e158f0a3bca6b8c8a90c5a0e8443449b18c5a26c22bccd71154a15e457f8b8d0f7238526b8c86d1ae22a745718ad9171a1ee4a4d4d719ae23d54422870b0e262a8c5838a1513222f9c5c684190cee19e47cd90529eab3d5458c8aa9079a3d7e43892449eab35c405386c50d8e1a944548d3b0b76338453490c914fe2e3469c87b718c629aa6b8c86d28891f4652a80a714a61b1c3628f8714ba1a947aa8a4f171a1edc5308c631a722942039c07315a22b845868afb24de1f443858b0510da3efc58d47d180e62b8454a87d114c635c457d886d15a216ec58d8ce10cde29f41c28e3a9ae301cc54a8aab15a22bec6b88f9c9ca708a48728b85850209f416f825080e71f445c280729c2b21c45844de3951e338453b4b859bc621b45c28b1915be3854902886d1ada519270acacf10da2be4438923919e12e165c280a69bc7029c5308b858f26394a039c0731c291c4638890811186234447c83c91f2901ce5c2871328a62e143e8807310da2b3c5548af91ae22c62039cde310da01cc3858f5f0f0a3d84550943b15593d863858f5f0f0a1c4c82487b70f962e3458a4f5f960e2a8c6b88af29bc7294c4368de2970b2e1470acaa5151e2b2c57a886d1ae22c3a5c2cb85150e2a14545922310da2a5c97b8c271f912e163e88b851c2a3d7c56f80a713ba37ac70a8a6115f22fa40758f4e9ebf1f445c28e1527d1390e1d08e429cab28fc6958a749c77519c4244e15814e21b44ee8deb0d4a378c70a8be901d638ec02ac05515f938ee5f480eb1e66509270ac6a51c7638541d18e338f2238ca70ace15288538ee70a949915c5) (q (ReplayFast.packedGroup 6 0x1e0c1d2804923b204d41a495ab1a3204040de807d08e6136cadcc2530ebd56de26f840b8b3e148a05bc13318c24a343c183a50092476409a86290c5e18cc254856d0ad600fcad08103016e31d41a1840b0f060f141f395b704fe0914224847b1162464475555b7860e0becada8d1929ae195a946d28d096e364aadacb191a1a2202630c049074a04ccad8863318c256a2ad8d4070f1e51ba630c135074a0124183879521f6289c10395ad22d6086c11481330c6656c401f84a918c256a2ad9c3a518e9318602487950b56318429155b1845204cc31983a50092040cad487950b56318410d82290a4615b4ad48307107609fc1768250ab5f343432d8af0ab5b56ac13f847306ba0942ad5c08701060bec13f807908e53d0e1d280491bee149c29281e10aca37968b591c700c931861d280491bca041426e84d9021200fc6308d189bcb0e940248f4304fe289c10384ef1bca040c1218d1909ae569a277c251010e020c2774f43ab5a11c47a195aaab5b344cad5c3072a2a56a658e8efaab4f00fc08c95a5843608fc13e44ef89de007408c55a3837a1122ad0c10103b638faacfc4db23b54406701824714550c8e88082110d3a1c346d18ced26be0c8c1f1884911aa3c5433d559d8eea1ce2acdc5850b221c1aaccc7391c6a210428b8efea96f181408494b6ab2f0b1c032559588960c7c985559394ce339c5255251a4a22a52ac8c8a321a517f636685fd2961129e2ac84a6ab1f21b458c558d8eee5452aaed55d15a155f65348a33062655f2ac5c371148d5626115873aaaa7346403b9552ab0f056c14941778eee412203ac1a102ee01d2ac2c7bf0f822352ac1caa906e629ea623cc4706a14f460ed93d0ab030a3c1db557f8f02344aabecb49153955ee3f0883aaa1f4f54a8755798ee21d62abbcb0f1abe2972a5bc015296d55d60ad81f7077955ce5638a9b14a63d1c51b5571944e55ae1038250a3fb2b3c2dd8b192ad247f4ab8887d0baa1edcab5557190a24bf697e8a7aaadf056c1de556d95ea341c579556b892608a43a05569a4065532ab3c2b905395596114839f0681558e12391c49e7f00ec01b8f3f1395558658b955f96061db455e555d957e127c5824b3f958e2cfc579527595962a6c5368ac90ece49d2898ca8b152e2a448988a8caab7012472955598fb2249e11380648d671acc49351c39992470aaabc70d109155563b994a0aaa72edc7c355518f02204a8dac3692369553e23a847b07d245ac1648193081d55369f48a92aa972bd43b58ab4aa93546455c95478eda2bfa142ca85050a2b4aaa2c70d19c1313e1a88c4f1f71550e6708a7caa171e0ca855541aa3e2c2aa9fcac71a4a2b5aa9ed0b508f154ee683953992e228faa9bc39300923eb2178c2fd05e154d602490f0a27f004c89f5533963e2c8453151598f1e456284ad2c9212a28b2a7cd4f9154554c642893f9a7f22982a97c22704f154b63ba935c974b0e945d245598ab2154c36e552b962a1c3458350f789b61242233c46708da43daa94c2dd0535549e56b8d7d15e5549667e8848a9231c54a485523908e0ee2a90c22f184940063129000aa3f1dac55e4e7d860239f2a8ec303044a0a02a8dc37d1489543ea878a648443088439d55198ece1dac55b551786060a04163883aaa2b0e7c89c52e788ee4b9c23d544f95fa513c54b5513a2ba2142a88c30108e60954165550f952e498c5564cab83b632aaa86cb13160a1ee458d550b848a1d72a84c48f0eb14fae1239180a3e34fac50b91f0aa0f034c2f555058c560e8c59589e710c9540e56b950194e62a2c67c8a3ca9ff189c5fd54fd8c5641f2a7dc3a1273153e651f8a75151a33e456c50cd8f6e4672607c627181d2e263c58b889027204c86654f789d65282a7ac247072a53ce5158e02a9e3227c42f54cda83e137c2d194cca9df29347a4cf49150153b6a4a848f294153ae29a8a9aa9d31edc39c9238a997532c52d54e7874626e2a57c3a1295d53969da81eca9c722ac5cc54e1991e005aa6fc6f3274d53763db8f26a9b72ab420f8a7ea9b329944e08aaca9af16342c88758a9ab18c48c954d385c60b7c3ad54d185ca0ba43ad54cf89d23672a66c62d0a4e098443243278e5e0c9c42454cb959252cc80454c98eae20ea208c0610821531e5508a731fe22962a62c3a9137150ee5348a7f266e50eaa61d4a100f22d5c3ad54c185de2052a5fd20f0be62b8aa5ec04100861d7a59ec4e5167952ee6518a3ca9732b3457b8cf1162952de00c8017291952d6a1e8cdaa00b401456454b394b60c2c53a4985930a294aa58c75f0eb20bb440a54af90ca145413f54ad872a380aa50c75f142e1d62a4ac58b0b0e1d62a0fc75b0b1e1d7a511d43d29291f463cb83ab14451bd6a0f8ab88af322a4204c79328b10b361ca8c4a814f01cc01786c310ea029a017c073109600bc43a8409059a1bd4456839d0af21f44a5054ab86da2912a54c7130f514cb629e85708a6b2a749968a68805f01cc425802f10ea102405382cd0dea1a94665853527b1396645487931cb2516402553499d4a4c8420f9348a94f0b0442054a5858e08b2a51c0f7146552761818e34805f01cc42588750812029c16686c50d8e1bd4017949d294314d4549549d80e6212c20482cd0dea5274a4fc04b26051bd637a8a4ca93b1e34776548780960a02a39d35d0e72) (ReplayFast.packedGroup 6 0x9ac2398437274504f609c83fd074a04f413590b908e5102e9488259176d040e233846d07fa3354080861d0c5202dc1d2804918360c0417d80652b66034408190b10952102c592813d04a6314421d836498a321ac43795689837119c1d28c7519aa289c112806504360e94024827f08ce0ff408080d1027250bcad58c590815144e1fe862f0a2e143c664834309220344858446d87fa335408086290c5e0e94183879510da2d7c9d890c70ace1a6a233c1010c660e9423380bb1836144c183846d21f5144e02483a508ce02ecad881010c6656a2238cad315c62bc432d8c50881712a400c84d7081511b61a18467017611c412980b7074a38fc66a8de5009256c4080863308b611b45e285b505da395cad44471816e0e9471f834908d2289a233c1010c3a18a43178633074a012423384c308e256c42898ae118c32b6c62fcd0715b1144e2898ad11636345457d45138a2614867168ac88a2755b4277c6b11f7111c608084670a12144c30e86290c5e18cc1d2804901a204e42908b2518be086c19f804309ae006462c827f060e13bc4588b1715be11dc21b843b08e131661298c5904a1317e3198c5f144d119e2338b778f1e5452233c10121ae04e40688cd518c2119c043861d0c5218bc31983a500922ddc62f827f0b6a289c103833f008222c468150d799aa3184233808702021874314862f0c6602dc1d280492b6238fc5bb8c5f0b6a2f1422d834299ab02dc1d280db03c238fa630c3a518c231e63c7913898c302dc02483a503b6051404181010c3a18a4317863316ee317c51385b5067e316621d8caa8b6b0e94024957104fd119e080861d0c5218bc31980b7074a012423380d1002a56c46f282fb13de16d45bbc79524de13ba2dac27f142e16d42d5883b0ada148a2dac4ef10ea2c5c56f847190e247f2233c049074a46c4080863308ce11c49378041230a148605b8049074a051417d95ab067e289a238c1010c3a18a4317863308e21e3c3ca84ee88e301241d291b102021874314862f0c6602dc02084ef045251bc51389ef252211649594041874a0124a8e804100c9119e02483a52362040430e86290c5e18cc09c95b11bca119c27787950081119e317861d0dae18a4319804924de01048e180210952435c2b3852280830e9402483070b5643ec29184a90081040605b83a50092052c63c91f7174a02ec06f80d103b604042908467236211c462c8b7718c201cc93785b496ef316423380b7174a076c02483a50296037c3c1958d2b7e00645bb4c6198c216d687885250b6a1594a8e806498c31e3c3ca879709dd316605b8049074a052c0688521174a076c23391b108e2040406f80bb23ee31e402184db091e316466a879718c1335605b8ba500920e940a580d118f247dc06f81010a42119c0ed91b108e2010c26d848f18b200644f781c521e22e142ca822500ca16ac75b86e315f13166039926f21ae335487844718c1213649a344678a4202dc62c84710a4201241d280b70296034406f8ba523ee31e4233807324de484c18080650b3e14e4294856b21ad484e23880b7009231e41d2814b01be01cc93780d123ee09fc51382070082089426b91db00c911c68fb80490f06137c293859f00ca08941808a2688cf021c05b8ba503b60e9402493790f2e4ca4722846708e2484c9b25379820202dc02483a50296034406f80bb18f231849bc951509dd4de61d28049060e169413f8a270a4e081c26b804089df2be458e84ee98c31d943ca8af909df21342778ad08a4301242908c611d59148605b8ba503b601241d2814b01a231e436b91b126f2012405b8ba503b631e429051b1843646c400b45218c0e1b5a080c049074a02dc0a580d101be47dc08190b107fa2e940ed852109ae006417d810121f60bac6334101816e2e9402483a50296034406f91f7020642c40ed84d7003227bc26c84db10de040411493a390d655a2938d5431529040602483a5016e052c06880df23ee0402290c049074a02dc0a580d101be47dc08190b118f214840328ce5844a0c045138795144e1d943cb8efa8a4312a429285210f2a33928fbc3a501b63d0e0f08df69aeb4e8c03240b7816e31863cb8c1b8f2a49c234cc87510de1a62277c1192b5e175a08cc5bd0b762b52081c21b02030ff48fb40b7820202dc1d2804902060214084810703b651bc1538119003e306a08cc103016e0e940ed8df7009204040838b85037a0cfc5da946f17f656a2081c101016e0e9402481191e8656c45fd84ef1a32137426b95a70036040c128827f18bf0c1cad444ef816e3d0c08083a500920bec513827f0436090c277810509b21804a464119820202dc1d2804901be034406d812f18be4b3c630852509ae136468c811905f635d262fc01f0436439462f80172b4e13745bb4c61a59e12a48b58065060256b2080c0b7074a01243c195bf0202346426f8f430a4e03442c28c1f183a0462080c783074a01248ec80b7020206f40ed807d1bee136c06d85270a4a1594099d16b27ce019205bc3a5009231843c191d9016e0214add95bd22d502de02483a518c21e0cadf8133026a1874314862f0c66346426f80b722d65704adc8348ab8345ac3c195bf1a32137c9468c950232007463a84c108fa148c2d288b0816f31843c18049016e56daadfc24505f609faadec1012b3e01f2addc13318c2))) (q (q (ReplayFast.packedGroup 6 0x1ac472355a186e233e47c88ae2a84b28cc54e8a810d6203dc7898ea7045e130ca12875cab3f21c452152df954229cc51e8ad701ee261c96f8ae49c8f391c505559d803e454aac6ca9b146e3e24542557190e6290aab4ca49155a55568158af0aa8721c498c55119e4654ac6704b3f958e2cfc2ea55079b4621cc57b4c4f9592368c5664c47989e3adc7208c47150e34ac5334c47aafa3adc6238d2b2a0e29b2623ca6f0626338479e8807188d541e0e78d2b14e2540e32d86de989f3adc7208a2f146228dc51f8a3914760c4c87c870d189e201c52154e595ae16ec56352bf8ef222a46894e1394da2b0c09f89871589046670981191585390672092be9d4b3a9453f54c99d664a3c1ab54b395ce2bc43dc8aeaa91b276456a546f80b61764a2acac1093e2c1a709c1191c2550be51c8ad71a8e2a729d1caad0cca2a6a9bcd4d319054d96abc880d2aa92fde3658bf6a50f178c94352df90ea540a8a4c79317613ac68108c39010a44aa0f6cce7035f4b7c43f4193832606bc0f6442394e61aac53844218c224d9405d85e9038f1964985412d8c2204b42f485eb0ad612fc00e848b1d6204540df8602825b184409686a522ca2d8c05991b701c6122c03084be825b470c308886506d20e9c5e680bb26ca22dc025812d08422ab45198a6915462a8418590a306660cc4732820f056213fc3088865074e2a648e18aad12f226fc4fe859b0dbe23440e38423085e166227fc65f10ea2a7a211c61110ca0e9c4bc89bf179a0da41a9835101d603bc1178b630c0e420445d827b0b1a212423f882305fa172427691490d9e2a7a210d1c30c2221941b483a7017604b4025842107b62bf45248a7f039e0c2c20f833308aa083c179827b045e336a210c45706620cdc18594b3042626dc5358a2f14e6073c71880590846108427dc91111262372096c9b312da27c452d8a5114ca293c5168a591496073c20f845107ba0f7c09681270dc61b7c2aa84fb01de13fc43d88d121021ca29b2d4351ace4a9419883db07a22a028fbc6070c0606fc8fb52f380c2018c071801b04594a46909912aa38735646ad8611176221941ca929106d2227c45091c325e62d8c352886f242a29149b280bb023a17a432c86df15f14d965498a61148a359c959d2b31551433e8678a72a68f06fc89552f381d635646ad8611176221941ca83692522227c450886f242b359c96692f3219f292c517906194d23ea45334d59a522227c45091c30c221e343cb88590f02433c8e4921502163c446a790210b1a2744a4290610daa3564221826506c9485645092151be6436c9a39020a42b228430892150c0e4d1e0759280a59b2964550928d14e54a0689b928115514a3620f874aa42b018c7fd9214a19f4a4486792159112436a867c781252221643cb878d20424a3490a90cf1be6225c96150cf8c224a44450879710b21e04810811102264b34301889f1b7603848678f45264b4b0c03250cf895e279c43790cf0daa0b4c0438deaa59b122c61c8043010e0b4c4378444a42b1e5c3c090210f1a4a34088921522ca3fec030869501c636ea90ac6110f1a1e5c436878120424a34089929110b21d9444f88a123861b540439215111217a2959c3771e114856088804b01c6018402f84bf0612007c437822d04ee08bc435921525464b346668a4125ea2bd452e8f47151d40863089020a52318446078bcd10c653f43c6878107420e548d8928d204340845b1528d8c2247dc909c085037e47f661c9164a3ef44ac08a85e9003a1a5425f51c38f2622745e651b18bd646dc059801d16c64bfc30351298c56541a232cd5908ca3bf286cc62329e1435e1158064a163099c4304e3f803e381e10391529bdf1f746cd4de38cc2378a674d0d915a133966868af115fa196c5694cd594b62b9c66c8af299930c2c5b24c59a1021c643e34c51a07a0c3c3e38c1b8e362122592c3db0661143e3c0886084e336ac55e414f872e1a9c36d8dab157a053c5678d3916161e04880414f872e417476780df0c5632dc432825904e20d7c6f7850f029d204682e80df112e3d1425a85ee8a931e04a7a451390de2a4a287d3ed29c9142632086330c562af4567849f0cb64772254cce90bb111b628484bd09d6178c82f440ba92a152215cc27f04fa0c04116413d983e2cc421d8b568207136c2568522820301945f18e06816f01241d295bf00820c1c8f18a2700ee076c05b805f058e0ae416282272a2211f49f681bd0c520514073912902021d5c28795168203148c4108e9a816f01240208307074a478c5138241016e076c032822d020250bc26d84ad0a46040c9e8847d037a065c0a2410390565672080c3a5019e568205bc06100c616ac11684b70fda53242914041874a012405b8cd502061e0cadf91d919ca0194080830723c6289c09e807703b60514068804109b650ba09ec5ab2b6e20342b6883a8203040c02483a50f0656fc09e80d12b421cc420583c50092040c3c183a52b7e04f406895a1002a4a3408088112649102e1d29455027b040c1d280490f0647640108cd519ca019402481030f06567a080ccd519ca019408183a500921e0c8ec810108da144cad980d12162136c254852282073354080861d0c5202dc233846d02061e3c1d28c7507fa0e9409c813d05f627bc2398435274504f6068813907fa0e94205813d0682) (ReplayFast.packedGroup 6 0x1f74437889b1bda12f439c4cbd802e006400a89a700864d9405384d50b7a1e146fa895b0fba32f42ea4df59b7e327c4b14dbf802e006400a803d00ee2efe3c98bbe9b03189c6c04bbd915234ea4b3c6111be917fe1ca85fe922318b4488491386d622f2488c791209d13ee428852d09f6258a296c84d0eca0da400c8017002a00f403b8bbd230913ee00c8017002a214459483792aa6259a1ecc6211fc902ae05583d7014e21d4870943487af2bf46729568815702ac148c3a1229248f2055c0ab15fa541c5568a49039e29fc1b8841f145226945329435216e0ebc45b878510ca13ec58794d90e9608d411b80eb0a5a2c54926945b0e260f5c1ec845505ea244448988ef05222302296c7851da6447481040ab81562c3c83b87810756217c27d88b6815702ac1d58dbf20f902ae583870b14fe29945568afd149250d41d7956b046a08dc43a830b083e28a44f489a515e23b54424928d16c202ac78a80f307ae0f6447c88e111aa056432e852d0c9d55aea6c8a7e982b17ac2b58dba89f713ec70c8c151c93188ca1244fb94fe1de41d08a650616386455689f306d2292451489e91776315c57e8c73039e067c20f928d01d62e44718845515820ab472484fb05e9305660a950711522bf26b8c62b1ae15446ab58280aa0f1b6ca12d42515c552f62b2856b0e09515e3128f62a89302340448276a78f1d9455287670ed62a8caad8a98a68b51547e68af0a5a7139c302810582120414a70803ea55318040df94a0a323535ca5081bf0c0d45b652886db146a4b4c43a8cd9156544661d082cd15d931b66368f510212464288bcb3109ce091c3bb941f2ac64464a5e8dff222e5192802d0f1010a3ab47efc6ff0e0e06540f44f5b8b1e149a62cc39519a5314629887fb0f4d2dfe1cc9398801316f402e887d0baa0ad40c1855b11a2232402988eb1262254c7ad800901960c946288c591091002600480a316fd3d6e2de85d50ab6127c24a87c718a2032c05180a110921e7c8b64c518baa156c7ad8c51117515ee00480a122da40442bd85369e9736ec2f584bb0d3d33ae4f39436989f15ac34f471f8c463fda35ac05f0d3d155e1d082cd850a4afc3bc8b8719d60b3438f93450aae3b543558a9f200a2a222abcc4f10e21de45c3828519d6155c7aa871f257e3f7c166934525c2186ca2486b70d6a4aa45838ac128aa2c549e38a97255a27a45148f3b0baa3d2c4238b39285f0a341db53c7878a355c1a14f4b91ee292454b92ad13d2269432080bf018a056c2ea88471e960a3c1df52a98e3e21c43bc8b87050a3d549545005850a2f9a627cceb257e0b343bc8b87050a1c7c9a286b1257e33ac166920f0ef22e1c14293c70e3f0b346758285257e3d5443a8873189e1c7c57e4c4f989e21f476ac6ab15e1313e35594b2859b155c3bc8285257e2e1c1668c4f158e2a6c56192e11a8e28da627c2cd19d61de414292bf170e313c8028ed4a813502455350058ef22e1c7aa92bf050a33ac1668c4f200a2b649e3887523ba127c55894e7285d40163bc8b871eaa4afc1428fdf19d60b3462792e10c36515c2ee80bb2009515ea2b849f1546351c51f54579532351c51a50059ad60d0a627cafd155a2b8c9708d4714910b367aa8ceb0aae0a1416694e7189e2b4ca2a8d22989f1de45c38f55050a155c62792a91e46130c8028be7261f3ee454d50058be2488c2f94c4f850a3d542ab8881078a0d0c05d88731a4a313a166cceb0ef20a1495f8b87200a0b3476acaa117ce2a2c38fd2bf1eaa2bcc1429506859b1de45c382850aae0b345198ed515350b363bc8b871eaa4afc1428ceb0aae1c7c1668d47145d0b363bc8b87257e0a146758fdf0aae40142f886370dbe073c5f38a31231a091c5e882cd087e43d68a58d18a00b292457e8d4715591d8607591868e3f17c41a590050e3e29249878aac8e3f0d2c2f8876129d6391c43e8a37134616ec38f8e3a8ec317c451e94e51a55155e3bc8fdf19d60a1495f8f55170e43d43088e270aae2a845398af3147a2bf456b841f01ee0dc443e87b915ee201c3b045578ef23f7c3088ceb050a4afc5c385571d6e483c3588a9d17ce21d454345579c4e3f7c30890f50ef233ac14292bf170e50bc2ab9425a8ae29222abc779170e4afc1428fdf10c243d43088e27137a012c7aa831f25b21b7c36e888110fa06042ab9511284a29a2a88cbe7039e28c451f8da310e65022a12c979284a0ebc1f25501aa022a82a2bcaad261e29faa25cad715c6197c56a4e278ef253d2142c2851bbb0e2c3bc9100850b4afc7aa8779170e0e845d88ceb050a1844672887528ae4afc1d08ceb0ef22ec4142861125be339443a92f706262e1c7208d5b0c36012c5248afd155a0dc40e78aad1bba389c22a4285874233ac3bc8bb1257e3d54142862b19ca21d497b92df28964a54a5f84c32a21512e1d08ceb0ef22ec4142862b257e339443a8b871eaa515a96fd33714fd0a161d08ceb257e3d543bc8b8725be0a145348a7f0cbe29c443a8a67171a21c475242858ef22e1c95f83a119d64b7c142944b2b3e569c27fc4ff1559567e524865f10ea28eaa25cae30cbe21d456a530fa41e391a142c779170e4afc1d08ceb25be567c98782850cde512aacfc7791bb60e846758f55170e53fc02594252b4228fc5248a310cbe2e3451d87b92b3d5686ad08a872b4f)) (q (ReplayFast.packedGroup 6 0x38434785e8a137535ca504ce98eee44e217dc2fb10e21e045e488ad011601fc67287b7215602ec674887d15a533a6672909b22310bee17d808b00fe1edc1fd87d710e21e045e4845d231a0f141cc8865115a33a430d90dca3d31aac56350dd99ca21fc9a28ad299d3046475b887f14922b8c6958a7e85f7022c03f8ce9078a0bec3c08eed10e256d217dc08b05f61f5c02090dca1172c64576805b159d33a61cc8ce901a2422c8aa807ca117422c67480bb00fe010404582fb0fae139c43891e90f0243728f4c11921ba3bb467285d7159d4376a758b16a1171ebc3ac87650f023bea674c39906851fd621b801685f7018402f83fb01b647a43fa408b811633a443582fa99d30ff41cc8307114a2d7c5e0819527610bee44382fa996746ac3ac93f3296131d6570898715dd0bee1cc808b07fa0bec1239187231a43ac974812f145609ac23e47ef80ca1a6c180939285f701fc84582fb0eee1d941cc808b07fa31d41a080bb01a20b1c10d826b00fa1fbc98a93930ada21b424891ab109a33a45708d2515a10bee17d87b387fa32ca17dc3fd073221bc17d408b87fa01fc1cc88872a2231d41a080d50166022c5af91a110de1ecc17dd0dd2aa611d417d82532abf1d6ca0f8814aaa706cc93d94c2a1bb11f423b825321ba1d6aa88c3fd07320d0c44383fd00fe03940c8886b2a222f043bb8dfcaa230ff41cc886b068644e40728dfd276a2f023d9c86d211608a43b287b3160a29f45898aef15a22a541898e94aa0f2144a6cca7b06ea2912a38c60b0c0a138431f4db5838236d29b9d27310a1422e3c093de80ff0e64040856d0ac615bc9b9807f0fc60ff41a0821b00fa12448d5908aa7bf22845e4508b898621b456f8e6115d91ece53d8e23148901fe040856d0ade4dcc6c9839900fe090410d820d09ca1ecc3f544e58efa0c1c13c407f80fe02042b68d930ac60e6403e90f709224f7c27291ab01be0cfc025945b28e253643be908aa9b3541c3f5547187321e04a388bc8a8b746548c6407f810215b46c9856f0ac60e641a1834120b6036410d807d21ee1244a6c85e709ca46ac3b2877d0f0209ac3f5863d10e2516c00b81df08e610ec03f545b9b5201fe426945a80fb01f403f54d987320d0410d834301b2416c040856d1b2615bc2b190f70922179c02584c309ca46acadf801729b21faca88862329ea21c475b8adf1cbe27642fc5511810215b46c9839920b6158c87b856f0bce0d0c06c8341043612448d5804b2b7e139400b94d90fd64404a83c87128b653aeaaf884ca9b30e64166938b0c7902061cc8ea922d64c9203fc08100fe005aa2dca4715de29f44ac8ae0a7bf0e641a1927f002615b42f65365900e018c3e7883b0abe21cc9b287b4a78f0fa421b8478a6cb082c81252d383ce18bc5d2523d8752187c43451f38f2618ac69d804b2a2209fa8dbc63116e54616407880d002d432638287030b5e18ea85bc4df1d353b1e8278ec70232372c4244ec78e1a3b1c833886b1e79413e6e58a6d14d228bc8f98a66a083031c7844c4782323adc4888dcb063e21249fd94eb0e16433c2ac943d0f02311a7f2c88116351a9e5768adf148a2be458c86a7039e305a7bed50b002d3b4e543831314dd3b161c48efc9d0f179c2f484b501c20192708c9f3002d37d662b92d30c0536fe3db8c22869b0d344284d3d8c5e01240104d2189da30e4687c01d236d32f69da81e898e71f746114bcf8c322f3a5f9cca115312dbe06f8b578c4a3fba1a6c84d14d22c848ae83690eca4f1ca8a8aa30eda2a645548c6d153a2dbc5ab8313069a2a0443a8987153d2dbe421870d154e21c47918a9f09863a1a5abcc6d153a0da4024951d16ae21d487c8a9e96af31b454e8a69150243e454f8b57267e2a6a5abd147275d2d2e3c4951483df084400390a3065e060c76241b580923c3c0858d3d036a07ba4d6d563222e091c5988b57037a0d8a4d3c65f108621f43cf864a92cf0e543c6910092b700dc01c8057136d25561d28bf2929716f468749298c2e53c2488ce5515b120d62b685e68fa3021c2234749893e28d22ffc38b068515665208adb159629dc4a28af48a5b34843a444fb8f820f8443f44d58f7e21f215bc5590ba9010e15b827a807b00547be852d002a21447be40218b5e1e542934019860e1e547084017802a13ec7be4015802e005400c802109aa25543c8801700320054021803d00ee24a448889ad0bfe252c3198e450fa220d4293491189aa255400b8019002a010c01e89111a3201dc5b7861b014e1b5430445ff802e006400a8929134e010c01e84d512aa244482085ff2192251607b8f4e9253005c00c8015008600f426a8955122241043c88dbf12c6189c4b38527135a16543588dab1296073c37144d5802a005c00c84d512ce26b44948945129525662e189478d7634aa4a2c79309aa36fc4b185ff2192569c82088a90c4621a41d08d311f0d24a626a85018c561e4c5a544d58f26005c00c8015134e256c4a2849f09aa22744548c7312b23f3449480a710ea155c9ef888089ab32f426a8019002e00544ad8945134e127c6fa89470b7a1754280865b135a2eec8204df5802e006400a804300ee1d7a65ec0170032005402180770ebe029a4adc4f10f0a256c7798f8692b7005c00c801500864d9405384d50f0a269c6df831f197a1964332895b113a) (ReplayFast.packedGroup 6 0x2ec2ab83a1287e4214773543f90da2c6457c8b03159e19bca1f85dca48f21b40538557248d4d061e2887f163149969059265248a54ac9a054eda52a338285ac47d08ea06cc85a54cb94f64a345304b2d872a41da40ac3a11659102e40a9509081550362738758902b162c40a940d010653b2a3cc197058a0cfc203543d91562be2a14c74915f2573453d51cd8f1a47328b6c65b22d950566868c9ea81f13b42c080851fbd502e3c9885ea7ff2a6c6568a32a4932ab45248a7f14ca2bf4a0a8a96a42b196cadc51a3a3461c0a5aed1c30e922b3c3a4878d12522be48e1874916ba029c576878d1ab61d2452287491eaa56ba8fbd43d254e293a8f7c78d1ab64c0c1d095baa2b31d245674da78e922be26a1c24117052d7643795e50f1a356c494874916ba3b8c5988fb7009641fca144b5d8e92470c3c68d5b09c2139c5ae820f045247bc2748da7009645641b48395159e359ca0791f71a8629828fbca2f145a51e451851ef89c2470c3c684e716ba08a46ad89290e92091c12a903310de50a28f4c74915513f865568a9b1fc22a828a8c53122a11d263c98748a09f329c52a50418d22232a71bc2ff2491335609a8364988f47a45624bdd95d216f456549d980c6017c34d93aa9223180c30391f7037e227689585ea8e9347bc44e886d10de21ac430885f06d21d2430886230c563adc5ee8d3b1bb624446b38c4713b229e466a8a7093b33adc6238e411222359c90a940b13b2335638690f8988f39045438ad7147229547a38a9c92232b6448885c315cd251e2e195448e934ffc44e8ddb113a217c4a38617188e21ac437886d23de21841b48bdd1a76335471b8a37147628f43a48ec78b7a196c2ea4e379c8238dc7639041209e16f45728a9f1e8e2a22827ca9b158e2a141e3958ca083295c2de8a529d8f33547638a4d1ea63382763cec715422a6c66c8a9e9d8f359c76383c729962122763ca910e1a2d524a3d60110da046444e886106d221bc8f78bdd1a76359c72089472afa3b1c8278ac320822a1a827c1192c0a1aec695904eac0b29c4b018a889d8f21bc4368a37147e28e451d86bb1d8d580e2148b48ac0322746ed4c47913a376c44e886f10da47bc846885f0c362f7469d8c46abff02140418816abdb2a7c20c8a88817302e403e54cb9ea6532c3868aa714863ffc5664e3794d238dc533557daafa2a027a9cf5314b5311e08c8c47128d335666a8ac8807f043401f5017a02e2b9a8f7d1ef0f0a1f7439d889d216147be3ee8785113a210441c95ed01060bbc176886d0e721cec107886f18e6218442f83692b322eec31186310dee04648f7889b003a0f1408b83671ace0cbc4a3ca2d14ae29544a38a4aabdb1f7444e87851c6a20e4420886b0e7231cc42f88170a2e566431186f72bd93ede30d877f09c23edc2c893f2abfb079c457847ca0af020c82b4f9d8f0e3e72afdc56f058e32243f687f2abf3220432683c502a20f0aafbc4b30e7d116644d84592655479617f91e4865b2dac19685d8a037224480d8de68e931d2451b4b67a0762d9c5ba4deb9bd6111438080850b6533be3468ceea6db0e7c9b655f587fa57ce453889aabe31ac452a5459913e516283fc3a1045205dc14082c320fd3e0e06d8f82a0ff08a483f44b189620192af7c7730f16481aaf1c78d1a2522566a38aa88fd3130c9708adf074622847788bcb1dc61d7c3f482ed061205dc1148281112a578aaf6d5ed113a1e1443087dd0e721cec437889b1bda12f42458255234d57b644e878517b957ae06d8389068556264a987c881ab035403e47e98fd256228f6c50723d957a66e88342abcf03ac4c346d78b221b5aaf2c8a11d1d578e09d8348a1af435c1a055e18d6235e2770c7cb1dc1577e3c08d5aa047408c2f355dd8b1a06fc00b55db848e1df4a7955d98efa575e1c39100a35b0e4c8d655d5a28632aaae9c62316e1263e3b4898eaba322ac69d55cf8c4e4472a94c86510c61e4445b448d906e20e42d3848d2a521ed2405c8091016005aae6c89f1d99572e0d981b106cd57263328aec8fa302143e855c796862a7aae2c1c1002d570e2b585eaab8303740cd85e8ab7b13a4a6b9164a95f02140438444a7b70b34a738797230e46341239105037a08942228b4505de52bc3ae53d78f021e4c3c693d710d6480c31180a710de4f6c56795bd14e2252c53b55bda40617c408c8ce115254f6e2f881192b7a29aa9ebc6230c620e849eb910504b257129ebc7810be21e3431180a702321e4c3b283a106c609641a280bb10d64a8cae193db27ae349cae055c58be21e0405381190f262dd407585f52b871aec57655c18f262af2adec86f19c22a0aaddd085009556e655e95b59ba62c0a8b6ccd52b6a45b266accd5147d56d6530849f148a031c2ee55b395ae34ac51e55b19a762bb2ad7ccd914c156b60c78064ab53188c8be85e91ec6035e06b807ca7130c2c9c455a19de23092495d3b503d5126e2de805b0baa126c06280bf12554f4e45793d2ab3f21c42a387b49e171c5478551f188b646228acd181010647c210cc4b922b1010e10c8043258d55ae26d95698956147a74ecb1b15562f9c54a424b84963a743ad555389ce544630186c927e52cbe25f8b2f00f94fce30392a90c0545f6891917ca68b005c365860503621c0289fc5e9227e44ea98ac73b0e7208ac25d8064a1bb)))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c91688751b4b33645764d0f9a622b7a61ed1c30571307606f907296cf189ca9446f58e8648640538b670c22189ca1086f50ed204325b3c86d0e86029c3fb840b10b62d9c1d583a1072a02ac3a1910706d21fe4a04932123522a9a5b3cdbd08152cf67a68af48fd70394311906d08151c7e205879301c60394436924d0ff21fac57a86230e3e22a483880bb1a7621a45528a770742244c88347eb81c61fe43fb840b01ca1b6c42d87eb1549216e3c983a720e222ac183862723e6021c6f047eb81c621b492692190ff2038c3dc8b8d10ea2a3a086c0e30dea21b490c924d08161e4c90180e50ff2200c402810d220e1fac6198a42821b038c37a84cf0ff2102c3c9920301ca0e84a82804b1486386455395a714f23eb43a6822f16ce2dd481d810d1b711fae26786b11cd240fc67f85f901ea52622dbcb091576257456e446b8c224522205c0e301ca102c3b2879713ce21b491c958f08c62b7c4bf90da88c7480c9518abd12ba2c2a205c86d2472102c1d083a714c22c6443a81ec881721b407280e308160ae456f88650c4e2af458192a31afa2c2a205c0e50c46219215cc611179a21940b4c3a7116d038e072886d0f0226140b486270c46012c07185571a260e848ec92390fd622dcadf82b905024d046d2822500fa0d0c8a380e10bc6019459e85b726590ae62358c3d2abd099e64984632319038e072898502d2189c02586110f02038c1d381af048e03940b486110f02189c4c2804b01c60e9c0d7822f1c32298415c8266861328f41b68a72857352ac53d42678c2229ec522805701ee2b7a0d7d59d0571038e072898502d2189c02586230c221e04436840b2b3a0c9c60e885b01c6099c071804b04f60c0ca128309035d337e8c2875c8613451c51191530ebe122c2f6887501764c2ca7c908f10f633b20d7c875279e06bc526426784ce0bdea52822d00c6465a071d59d00960bdc13d822d00be50948a9875f003a122c07185ed0cb249da17bc2f729a60c2217bc2f72abd30763c0850f0caa22da193c781072a0c9a205c16901ca261411782471446102a286ccdf0a19288e8fb8a2f14960ddc534465584fe09f4ace83030459102e436840b14fe3a945258b4314d1102e30886230816110418594b50a1b28cc54e80f700ad110620f8a4e88170d441858a4f145a2954ad38a58838f29cc3588a6e82d305a4072878110be41dc1ca83a706d243844c2886d081602ac45b880d038e3074220875f1a1e454a220c22f10ea39046b383511d4a564a130c881269a368c92041c782d21e0442f886d20ee0e9c20588b71042071c13087570a4d071e3c080e502d2217c4369077074e102c45b8823072a2614055836921c21d7c43a81c70bce17a428680bb10ea09ec1078d6706664a92205c16901ca1e0442f9077072a0da487089850e3e50dc33e88a901763e84960865710ea535c99d86c70d86426c6b3824505c6493c286827b041e4fc20b4c0e520ee0e541d3836910da43843c0885f130a288c2058f59002e1bb43ad8759045e090412d84db00fa05a4220867d0d8e408a220c85f10da02ac45b84410a0e20ec3db88751c825324ac9444180fa05a42f385eb13a24b3c0f888750caa11040e14f5989be1d7413085270b46169445b4a2381ca30742058a22983b41dc1ca90e1130a1e0409686c30cfa3eca511c0e50f0241dc1ca83a710da43844c28a2301561d6460e808509d6343e9278d0e983b005ca6b949510ea071c9294a238e3e50dc33e8fa11fa6195c99c94d70d8e53da4c2c62b035b0eac83b40e5814e1e04072840b183e06b2205c245223506b660e80a70f02005ca6b80a70f0202cc2058875183a005c65981ad0aae21b472080e518ae507c3ac9495144608bc261898499670eac5054c1d81660eac0538a0b014e02cc60e840b10ea21b40d6855727aa50eca9594ed152d26160a886570cb22614a6384ef2791288e720950e81cb102c05980a710ea21b451185790aae46140728c1d8c3e04247ac40e5a7aa0392511c0b30756029c0d68a0b8c6241da376cfb71839102e0598e19014e1e0477681ad90da2c6491c91f5159d02ce3768e1910ea029c05981ad0dda1e044368bbb19650c9e7f98327192506b605980a70f0221d443690ab009606b41ca82471fe6324cace8327857e08b20d6cd67064e06b45268f5314aa4cfc52541ad9c82359c20581ad064f2a6c5618a37141629b20d6cd672166288c0d68a43146a28fc51c8b250e1a1ee424f85bb064d42ce53492a72af942ae43680b30dda029c43a8cb31fd718b45b94cb3a7aa50d2376c86d247202cc43a9257163117f64568bde881754ac9a1418d96862aa2072d52b15a62a5c7f58a648167029c3c0855721c20e84059818d01ca535c2fe94b10c6e145426d91d900f9039605980e510da029c2ab87811a26063445b83a110ea1bb432b91832166007c880834324fe0f142b58cb324c9039605385570f02102c855806101ca42ca376c0b31ba21bb4859c81500f91bb66e880b3031a029c3c083a10aae21d4436801f22020d0c85983c5010a49948d594b0831b0e8405390e10f02344c2ab887510da1bb431686f9115a012c8ec807d2156063432b50ab8a7a102a059c3a1014e43843c08d130aae21d4436801d01661bb431686f9115a185c0c68657292a13aca5840b3814e491c85580b3230e) (ReplayFast.packedGroup 6 0x1745244ff5a7462a7a7dfc21d04ee09e43c7804a9e9b196ca404b378d1e417c0c891a28fab0e647a6446580922cda0c6c7d30f96063458c41ed86ee40ca0c6c7d310e207b40c687b719ca21f20c6c7d30f962c643db87cb1eaa1e345ec818d14c107b63c68f550fae1f2c7db81ed1ab618448d88c59204230f4347905f1d6244ac365916483db1f2c0d38fb71eaa21c43eb87d50fa61f2c3db84651fea188c62c8873163207b47df903b0b862952232c7cb15f21f2c3e9887116321edc23247e996161fa455e503b95be0b5c35d95c714ad40ce0d38a44804722b401150238cca32ba7fac8ad0d1e188c0f28ff4a00f2c640d38a61148a29ec5549443159d3f9e54f85bd15353f4e57e8aad039e2922353c6a715513efe52b8ce715113ede3c595ce85af0b5c96e85f5194e03dc51a4f7f8d1e56a2767c2230419373eae48ace9ab347ac5654cb3a5ee2e346e78a9a98b725c45204c43a562497a4e6c9cd05a601f20b1c16300f906560ca847884e318bc30e8af904e22b7a5d9c1e70c5e1c02597c61518b5144e58b851314c20ff41a0884d04521d9458b9561163a0104880950696570e6496148f38ade11dc23a819505860192289c30d0a2509c636d82710c524c3458c85f124562b3c0d38b1710a2175c440832b00822982138c1a70db617c431a8b1704ca09c453d881599ba21343b2813d2ac106060c081870dbd09c613281a7162e2134428956106de298403f817684cb2af40d38b171a6e2c2a0d3c1a7161636ac55e8265014e2bb4138861f0c622b7c0088af884e3069c13280a715da2b3c6d58abd04e2205453d94290cb63164ada481584e2069c13280a715da2b3c6d58abd16160d2c83e889f15f2252c7638adf093e343c58191ef14c11fa66ea8ade84e3069c13280a715da2b3c58c86650b7a046c51089e1133a00242eb42658fd223cc57689e70c56099453d827114c2205455488f315da2cac59788b728992cbe4798fe696573fdc05d89132b1d23ce1388a6104ca29ec40a8aa90fd2069c5858dab144226745958b2f15f223cc56f85c328b225ac58c4b2f965636ac55e81a7161600446ad8ade965720543f4827104ca36ac0d38aa914f629841858b0b11e62b7c2e1878d1d722c0a479d02101d6532a40ac62b0752310c43247e984e2298431585e7143e2c0c0d38b0b0e1619641328a7b06161fa458c91c3290a2b7c87c8aec8fd309c453087e90e23327c55442718c56037c2f58dab04e2037c1d1862b196e416c40a822500fa12bcae0806484e318ac00d801d22524e4487982290ad62cba132c62b04e209945958a6084cb09c4315871115be3b3c479839710ca09946ac88b684cb18ac1cb886506962ecc3c682648e2318ac1cb88650e22310e3c687e88e2336ac55e81a71616133c138862b072e21943b28ecf1552310cae68bab0e222c42621c5f1116e482ca428aed0b86481a138c62b072e21943c682709417037c94442719606069c6d58a0b15be2af45858271254635f2138cdab034e18ac1cb88651606282c56f887304e1282e085902084e3282c35d827094172af458584cf0ed2215c2e185fb13265682388cb190c56179c32c8be70e2123ce8d98f0e8fd32c0c31588111632221c3f4805f01ba07842f486590d12448c0cd8aed15f24f2c5308f811526368c7db48878752219e315886490230ea43158bb28fd30ea431587e901be3794ae190f28fd32c648038af90fd2204442bc87115d920468038af914c23e0438847e99632102c91c84659c722bb2231c6591101099653d901d15f23b3c6d581a70752118c56f810b08ca09941b1446396322c2c55e8b030ed2118c438887315da3e04549471190e62a4a284c15511a509c60078aec829f17c431981a7161635b4437827116062a4c44f870b15f2204405393e9029e2bb2138c6331885069e0d38a610746282c0d3886715f2261438888570a122c0c3f48271116d1fa64c28acf14c2539c43395df15be1fa427745098e22577c0d38af9130a2b3c53094e7157a2b7c24f85091a462bb4436930c8e23069c53083a320ed069e4c28867034e228458c95df115a2be456f8acf134609c4581849f298a2af2138c867114222b456795df15f22c6456f87731f7d069e43395df1552069c5818773130a2b3c1388aed0e2218c4a7890a116311c4656f8aed159e2c0c3b98af9116e196c6918493110e1ce2138c8670756334c318886d116d069e0d38985159d069e0d3849f04e1069eaef8adf0b762aa418f8867023628844f0899d0baa17640c280c119662c6444f8af91d7a196c576887515260c349fa84191b5613bc55e84c7207a21247a788c50772069c38888f29967219c43c8cb3116d219e1d5942716063dfc4338acf157a127c8118b1910c618c47e95023abbe509c5818f7f159e219c55e849f15be40cc3189022a0671e04434502393462be27f9c77f0dd93f4e57c8ec71fcd3ede4398b109f670f6c1974f7189ce4fca7accc9f122619647b84f4d87f611ca6d2c1c12985343e5678f4d148a343c3c080a71b493d3684c8acf1e9a2bb432d861f232656e27a6c61f232636e6438840a9a1f343c18f8acf0db629146dc903316324c3466c8aed10ea4a2a6dec20f1fe536e6567831f0db62aa4916896510ea2c645768b5d210a45b2687c6db063e0eac1d38395148a2aa453d8d0f187a)) (q (ReplayFast.packedGroup 6 0x79c457895493730e5c4dc4a0f8efe35745074b73872a26b24c7c61b074e41da04cc62316e501c68f9898f150201c452680992b2a2a5a5ebc62317ad34d61078e969997188c19e822b0e6e448c2f74a318e764c5411582231efd01c60388557152526ee1c5835f16ea06f488a424d871609341af8b750d6f06f408b41c99d420d9a04cc099150a01c45498285039226ec30886b6937707245338a930e922a5c04c8a8500e20a1452687790cb2217c2f488ab0176244c54046b7950e299c526862b146234c470c8a8083932a4c71380708133173c04c86db23e64bda0a7c6b7039102660388a8b01324afc549409980e202643bc8a9281332934545807101322a1c30b89292aa62a5c3328a890d86302ca6780eb17b22a040a78a671c821d2a0a7c0710222044ca708a928133026454088ad17be01c204cc9bb0c62053c93f8a310896012ca778a4d00e236f404c49bba54a217a0a7c071254a420a038cd71014e2a24542897513f226ec5498749152e1994038811b001101c66b880a715122a143a48a970cca053c92985bd1462332c5458cad00e22932665c14f0af722a4846414f95263d246b880a715122a140a787490f0a2a5c332857b151622a45dd8d3526962a1c5188caf149915ee6b880a715122a1466586ab0af5332e6b88a85014e2a243a48a970cca332c9854f49999635c454280a715123d24545865b24ca2a4c3a49450a4cb3d245458d71150a029c54486ab0af62a4a7a4d2650c623d240a75265829e499430b8f48a4cb299c5418d71150a2a3c0538a890b7a2a1c94784cf0bed332e0a78a931ae2029c5448a850e922a5c33285bd24ee28c466592889e932a4c70ac78516e12176315885c9ae335c470a8a8723862a5c1f28a929c2b35c470a83a1149a0eac1d38f489c2b35c4533814f0f1a2a3c4da8a831c2a2f545438a93115622a45408a8b2b4e309c51885c324ca2a2270ace17029d35c60a78c59072a458c3118a8b0c222a1c3588a8f1506133c4c98a9110e2004454449938bf2264c600498f9c322a4a210d0210bd5053e4c78a6708422a1c549814f1ae22a2c31188a90f2641c42bc8869150228c41d08d31149935c64c784211526053c70a8a830c4e299c54390711ae22a04ad38a309c2b108454386b1131e299c5478a8d0e1625d44fc8769099e3f0c2fc8fcb2831263e5498e1908422a1c5498749152e2a3c0a78a8d12ea27e44dd8a811c2a188c3158627151628c4541804b0d621da426785f9184a03ac1178b75149a1e4c1ca898e9c2b2a4c3a48d3b11523712210ca930e92053c308842124ba2ef46e3442195261d2454b814f07cb18443a4946d229238643c98a23177610820a7ca85014e2a240a78a31254e2a2c32d86ab07ca385453395d115254a9e70a8a67014e2a2454792dd254e2a14541894b150e422472c8a92a5bb385453380a7151e2a2454293211506252c543861725b94c8631692dd95261d244548a971826199498552b1818e016a953c39120f62a4a952c8a91525385654780a71512053c5468a85146238542de870b12ea27e44dd92a715261d249528a971502199443e8d7f20d61f0c81a88d4a54f0d2c54785bd0e16359c42452a5a1120e74543907b12962a0a944ccad149938565458a8f0e1625d44dd86ab0cb616f481a896f11f2404470a910302b1053e0a7946d1525053e54780a7150a2a24543894b1506053c53383971c662a4a0a7ca8f151a2a140538a8912962a0c31985bd0e162d5452683a325122a5c3a4814ea5132a344ba89f915263e343c88a8b115221a293fd1f3152d49de1d48e0f152549961d580a70c5649944368dc30af22a4a932c62b20e22a4a92bd505014d174e10885d3207924de0f3838f08f524b668b91bf04863caa442c61b17f501c62e78557014e01c4544457b8b9e16f432d85d50aae01c4541849f151a1e149ec92e1170e28c41f2cd47150101c636d87490f2201c41f24537894a24b42ce43e5951a2a5c2de8a8b0cbe3022038c749152e16f4545865f0baa016c2e7897513f20f9475e84991502368c6bf888511a223d449b85bd0c9a192c2bd815900e214da929c6ab151644cc35d8a8687cb2a142ab80a71512112c33285bd063e25d44fc888110fa1f0c1f281830bad491e1c68474807b0c1c2d78795003221043e687dd0fca2d7c5dc93d303ca1644796847905de00f2920cc2d0fba232c793889b044e379a916c7d907f64db2915c0bb0171440e35b910299bb1ddc09e8cdc8013002402d51f7872647d630e81b48ba7210c42385d2a3e71d24549516d81ba2f8c39c84bb096645b403251eb8c1e44728e6c56d0fe146d625690f6a357077c38244258626230c45f88e1084a50ba8d4c4e10c2a54428d1cfef0d1a03747b18be3230745f48b6c22101a53dc67b8810ea28f00fc894c15d0171446e1c69100a16718942f48f6301a542ae2d985810d92180a827d04f14b932ce43c8cb2a133458c9ed508f90f24f5216bc5f105ad14b6385852ca0fb4e849fd4c51803e473217dc55705f52c863898c5082db46d459040d98d1a564203ec0d900f905860b0807c82bb057403e416782ce01f2088c11100f9033e067807c81a7034c03e40d181a201f2073c16d00f902d605a807c813b027403e401d803a039a0b8c01d02e1006e00d8170822b006c08a41178036045a81dca371476) (ReplayFast.packedGroup 6 0x35040ed8f0f1d5a005a0c0c84d1e2e21e4944927f09e213dc0228c4d2642278c3b38307160228543e0885106d2119c36b83c510f6060485386df1182071449f84730b3a15cc92946d790f2011478b84f70ece49fc428846713c60c1c3b285f10f6e220498c86590cbe52cc410883b2bfe1b5c6d488170b16195c43a816f0e4e249463e4821989a13dc3b38b010f824c8450a8f1724fe21e494488810cea2304468865f29660114428846706d2275c3b289e30f6e16542d285ab0dc6071481b88211656494c99880eb07d217d42fc932d108e33f42698f932b01119e9b98467254140de18390ed18220bbc23d5001915e0c1c6b84f1793c622bc27b87b7060e35c4733d519109935c62d79036938b19ac73344f7808a2712253d127109907468919000808b21e4022950d01c60742130cf172a19074643c80452a1a52cc0e8887904c23a94022950d083e129c8f983db00ba2d8493b89852119129e43c89e3008a155ca8641d19e2e4c6a022c04504c24c6c43c8b291d49011643c89e3267e021496e82611d4a21440228375156e02dc846404590f2278c022933f25ba09847528ca110a2213495084a706d20dd456e81d109ee1d5c47e444d83be22bc41285ad278d011696e89e30f6e011482a927e808b1b6c99f92dd04c2278c3db8879268252cc22686590cde49dc0228add0d9e50346e08d712686195a226c879268252cc36d8851267e021496e887904c23a944f187b706ea0c1c846883b03b602dc79085b1156e159c22692f124662b74367940d03864d0e68d92c4a6834b744f187b7060e20ec2ca8d4ca67f1edc4f192dd130609840228add13c64cee8c2875909d2384299cc5a5002d011643c8ea52672011442891f3156e0dd4020908ca67321e473b8ea4a65b2a443dc8a8ca6431f0c3df8b00a5bb1df44f14c1b8d921b2c00b4999848e1d72130d32113c64b746ee91f30ef221e493f899900e2538c130865f18354c864f192dd11520e5428752dd90f244c4a8650b7901a42da953c24722961dec7018bd1037a005c8c282e11f5a542c288883aa32b012c8f15131909a21443b283692201129e43c8ea513c61edc4288b2925424c6c0228307271622bc2535127aa32551a63ecb2b10f20e344f78d53211a205c2c2858f13c60c1c3db8c21001e3044455950d25ba25c455b91f3178a2edc22e834104ae149c63e80810c7131f62938523096a18e2595c9ef071a278c18388790f6e4a9ca86926f182220ec45791311656465463e860b0096160427682810b624ddc00f9126965742341c689e325ba2adc2d585a524a625c48f9916b176a2cac9da8064a263278c3db830713de4a9c9378c11115e20ec43c950d071a44c496e8ab7144e43ec2d2823f24a6005c02095d4a5bb011456e52a781ca1fac42d5131984244c48cac6cf0d9a005a898c97324fe278c43c87b7001e3c44305883b24ee160489891951f5e47ca6a9c8170b1e1b343054c11907238d440b49c595fe1ee4584499993322b7460889c5263530464cc8add13c61e4c4558bcd1f5e49da4e2d28f254e0ddc846499993c61e4c1e8830d0db621e46af865f0cde19d4a59927701c6480c96e8ea5085233842e385c5182242344e2885d0f724c6c4ef89991aa54b766af866f24ee278c3c9839510ce38648468fa926354a9e4f18793075e4a3c8468a0324ee4a963088865072a0f92947d46d13c541ee83d8e58a137188c8384f858d1636ea78bce1913c52f0e08d8a151322275c4f188790af20eac5e19277014e47e400494b29c9719940044bc39e2e278a4e2d08d13c619648fc862b0bce17a487989e7017647cc42e8aa3122627144324983915e46144c18bc2983721d4a594bc3a30a005c17f883892770c5460d48fd843613920d1c3930345233630386030212426a281c5670b6113de4f1877d211a04142738a151322275c43c836903463a946ad950d06e64a8455180d103b602e40a492c50c261864a598ce5001249da082c4e709d204120e8d08d0eca278c0e88109230a50343ae824127890746846887909ee0744a8644f78c3e181a0e8d08d06d221e4752876513c61edc1b992a115460c1c0e888af2bfa129ea0b884083a3392c4f18307211a31c48fc927f24ee28544c889d713c621e43db800929661b745e18595034b461441d41a382162f42022c87910a20da4278884d19421d94a8c8aff008a0dcc8808ea4808b49fc6508991089a19d494492d91602561446687c11f9619bc25384f110f22134a8c8aff13ae1d9432f855d10a20da44f187b715460c1c7c2811b008a07440cf9185107616543718503034a068c26185f50eba211c117824706b23a920e8c7c1119223f4029893b11a23f2c84e81d10dc6224c27b928f0be6210c67e828b19a13e160258c9326e51136428928924fe2134650888125b2166c36e86df09ee264415a844d030217e446481211f0949fe93f8af2a51f4a3c58087c529314a3e3e087b9291d4a262f886b123f649fe3dc8af695bb2b743dc8ad8a4ef2b343dc8ac8956f2aec3dc8ab6a4cb22ac7685253887210ec00b5195a32a3b128f9d46714b5423652187b9147d420e457916b08ee11d40f2830500c905c60b881b7003505c697c81b702e13d2630684e90c053a8618190369d2f15ac25f4e278eee49ba6dec619166935c63be830721da20ec4578f209abb))) (q (q (ReplayFast.packedGroup 6 0x40cc5768af915be362c53d4e678c46421a6cec6171b3a181c36594229b1b0f446514d698ee61ce2059c6110c2e187c686887500e201cc2a49337085202cc6b48e1920fa19bcab94d6990f24c32059cf5510e202ca40acd4f1e2216349298efc84cb069c58b881504c9354e55e8b171a6e2c2c6a984c30bf1354e59894ea9a83547c4264d2d8f06324a08ec071061a0c7c554903306d22c941ca8a7b250204746624bed868a08ac5f6834299e70334003947c99d753fc0534ccf899e2a6263ecdf3080637cc11583471be608ac34b8be30bca1cfa354c65f26ad165e354865d0b2e1b72631c11b183b1d248194bf195da56bc8194bc3844e09ea044c1a70c2e2f0c5f880890dd61a2c3478b6322ca403c7fc85ea81132f0c5f8889f115a069c025861721b6417c05d8fa1183a122c25f806100c64bcc2088cf3259e40845fb918b0f022cb4aa88245144648e413d8b4501120f0c0388d67279e29947848aac983b069c5e1905f17e222b430b8d9d0c0e1b2436580172256458405d8859189629845228071061a4aca602c37706612fc60d38617183a367430386cb17e230148958f8497e3185c5f84c4d9a1233cc95c4c1d8c2e218c5e68c4d072a3072626c6171ff930765e681a7183a1e047584c1d8c2e2f345e181a70f0246c25e1c6171786278a602c6171b3a181c3658bf5a256508c25f85ea9787185c86e81a700962f0c6ce86070d921b2c37591b3002e417c895838b048645fc1708277044a086c03284af02212f0e30b8bc31761092e12593449787185c0d3804b10b22f0c8d985e722462fd425392c3277e090c11f926097eb185c5b180eb2246421c52294fb00e229ec55483711dd52f0e0d38ffb09161a2c2b28bc30d921e042764bc38c2e43748438b631ee641e2496d15f12592ea603291230dfe15942f34add85de4a6a55bc1df002d278e1d088628b6732442d9449b8cca126a4a2ca3b018e2b12467c781183d19566ee8395048e1952139ca7514f209cc84d88ab17be22ac53b88cf0ed229ac3138d8c919f29dc455870d0f2641c442d8bcd0c4e1fdc537895d14d509ce139894514ea29e43868793119e2194308862713c629ba509c8a90c4621a2467ca6901320b340718a731496233c53849e394d629dc5d48a78928b09cc3b28bf504e629e453a8a6b0ed2432c53b88a901c629cc6b48a7084e70e845258a69024b01145a1410d875638ca022c879054e5434022908d021a36ac55b4045821a2adc43c82a72a1a011493b916310f20a9ca8689e3008a49dc13988a924fe049498d81cf128a1aaca598ea510ea34b40384945821a2adc43c82a72a1a189c4f1879110ca0da493f812526361b7c43d916326921142139c879054e54344f1810d156e189c6024045821a2adc4f18879054e54343c880450f6e251430d8a13115216bc6318869108220dc1398f5b102d284e43c82a72a1a049498d80450b9e029ca598665205649fa4a2c125263621e4153950d008a173c05394b30cca278c56e86bb128a22a46a3927e928b2b74092931b10f20a9ca8680450b9e029c08d810d156e278c3c887b7127e49fca0a894523e64d2c752493f8f2216bc316884110d209cc8024821873e3072153c12526360a9c93b8c19211a043455b89e310f221344288b290eca0da41bc8ea523e61d3493f917123ea2b723a6c0492b4a16bc3178e090a52122c068936f02950a9e092931b021a2adc4f1884d0eca21441b4837d06f242348f98629054d1c9e26c95688b6f1b248dc44a78d96284a153c2a70092037c8a2951d20e6448c98042db8e9a0b6c3a3410d89e2011443c810d094e543227bc38920b504362788125263621e40868add09ee52cc2db88210e4e47cc1ed8bc30b7a49dc49f8880978721e475291f306160114595d20310911c9e43c84f72966043456e804524061c9c308861724ee34342de83a11c7524fe02286590cbe36ec86d927f1d6240849a38d9c904304349478adc8b6f278c41085b6925f01842d6856b20852086410872723e621e427b94b3024a4c6c467c65f193d208643c84f72966043456e81252636184430f8617211a49fc686902a8e4f45244f144f7821a2b7427b8045014e18444f1872719d62eea393c1250deb21e46e244f7808a029c0868add09e2278c3f5812d8f2611aca36812c821b049498d84f7008a21e40868ea50e4e52cc3f5927f2b4e1bd48468d7d17851c9e393927f0b8621e40868ea509ee133c4f18579199e4232393c01109ed04364f1810d0b6f2ef493f410d89ee04343b48b01072a133c3588992821b13dc26785f109e2011490188790e4e1ee4410927f0b6e4a240868e5f296520865de89e28e4f13dc022920324322572233c847194d09866e491b0824b21e4092826083970c1c41e412589ee399c02284f7109a1d9c43c812508ce21420c0c0d302950496426876503022b7427b89e3071a214436b953b23e60494929937722fe5192092d08d09ee21343b38b0113c60114183876503022b7443c84f11e2e49fc99087b7010e15cc2d2883b0b2246e493b91f90e4e072c062805b27821774a598f35119e354c07581248e4f3c5c27b884d0ece47e493b8b01142a13c462693212b0a24bc39381232782177479a84a48e4f13c49908c4d09ee21343b38b010f822854460893f0b3a3c5c8fc86e524fd1b5e30e80492a6e) (ReplayFast.packedGroup 6 0x4a92275c1ed0f260c3464f8b430f6e10649b38283005e1c74022848f171605f42ae8f9b0896024443c831f075e3adca2584eb0496458c917947b099e1da46ea870b05b617e47e18b9d139e28ec07a88d289d700bc64f8419171605f45a1855d26ce0c347cd809107a213ac1b48b9516da41144ad88d103ee5492275cb4308324d9c0f6802f0e3a01144b083d119da327c5c5817d0aba0c347cd844b01220c7c1d78867292e54048678f6b1c8e3d940f78f811219123e43c83af0ef2201c8128f230f6a21c4247959f292a4d942af8837115200c412d8ce507ca26f4275496187a20c342e78faf1ffe017443883d110f22b942bc903a805f2d0c18684191f36327c2ae8091171605f40178b9511b22db49b3890303ee085a017cc9f16861edc0f68a1d06ee0dac1b48419171605f42ae9367061a3e6c04888790f262d342bc802f10ce29b2017cc351b56219c5648ce512c200ba5a6ca2f218226bc51b8a3f12d231644a888d11ede1f1c14787a12a4928761bb836b06d2112c1e88879061a173c7d78a1d145e402451e88a9264528762bc8ce515e64b7c053809b135a258659895631ad2122c77441ed861a0f440f682a7959e3ffc81941ed9686327c2ae8419171605f41868f9b01220f449b381ed004e235447488d91206234405080bb0cb2173c6dd80cd06ee2db40fb81fb13c2549456f41ed83da0cc2048c2a713fa024404783d10832114a153ccc5140a0a9c5128a2112c22db44d4c20f20e21e4c1d383070c56189ca434961915634ec83889f50c560db44f642a787a20c3450e80bb00a20134034806b009e019c5a6948f066a08444d4896119ce220467682a70e4221244388a0d0c8a3c5448582929a3b19144244a1d80a20134034806b009e019c5a6948f07a20c3468e8a0d173e28447a6836f06f20dec4fa89fd13da3c6450485c310921c2c3868a19143a00c45104f4d87a234745068b9f14220144026806900d6013c0338b4d291e3314502830d16da3ff442485c31e9a28227fec72119cd3ca63be90ec9a3b2d346738871054d2d366628a0507a20c345a68a0d19ce22043db86591a3a28447b98ffd1e522db27fec5e9011e024c1bd89ed0c263fe65048f858d621b8a7b9c0bb066a3ca61078f289a3b0f445a688810cb2339c3db8cc5140a28344258d1d06f627b4713862528ae4ef48c18ff69a3b339c3db8d1c9e9b400c82f4b4d99ce1edc6af865f14222d345104d1d96da083c6b9873a969b2d341b7837906f627d44fe89ed0f120c1c45789371c6a494a5a6ccc5140a2db45a6820f097612cc94f873a998b357c33786651422283468e8a250b9e029c0478f4d13da1e042a48eed13ea33144fe4f4d8b9e029c6c6854913e934763328a0d0cde28441e8830d12e227b468e85bb0ba22824198897306de27d268ec30d07a2199467387b7109628344248f4d01820cd41078721142a389c68e87409e9b0c344248ce700d2019c0268f4d11f2242c0ad820325753d3618688491352258402783d1120207ec2f08cc106de27f44fa8f7311861c5c81e8f4c9ee71c3c38a8f4d942a337450c41fb8e4207ea78bc2ff115e079cafe847b00264672784c4ab1a1217aa6abc4931aad3b8e3b8926e9d631df493744fd98fa13f2753c89b21aa03845f146ad8d5a3d3273dc24704f138f6162819700c935be91c8b031b4652e2687d017147e29d48338ad899972fc457c4c49a0662b3c576902315bd16a62d484b70a5130f673d8ac297eb348c24986dd205e3ee25e3c78b178d2fb6087912897131e14518c7ed262926664388eb69253037c5f645ff817617fa130c6111ade098238fc61122ca181c0df8bf48d4f16b434590428b6718b470a4485890a192a1cbc3a119a505a65c48169136903c607a80f116750b4631391c084970e5c433411d8b7a2e02061d03301862c644368aed023a29ec125895915bd092e0618b1910da2bb48198eb112522be4355824b159e196c6878a6127be2252125c0c316323ac44948c3c8187030c56790330496298406382d114f616cc43a805b15d916ce8198d8d00e10b460618acf2066092c53080c710f22c4495187f72ac61c7c845424b9eaa40cc08e8a7b04962b7c07b80c316060b4443a898715d90b46588870d2a99092e5888b0301862b3c9518885157a127c38f83a120ee2bb40598fcc823b4a8c3fb88ce8187069c12592a3023a3ac40618aa917ae0e742d98a7b137a0b422d9d03315be482c9518eb10fee38f475342d18096099c5e4424b9d624a8c8198b1101862aa45eb811d15be482c530824b14f61fdc16884c31cc22bb4ab1871e85a34a8c75887f71331092e3fb836d01ee015c62485f8823b3ac40618aa917ae21e415c40c390f24a8c75887f70896030c530811d10ca217c45b82d115be503444290dd01123b8c518917d09d2332c89f935d0b661794125807c85a3112c0618a611d62047461b913714f64a8c432836920661fdc07b82d115da170c35d8357189217ea168c8751d6204740618a61186e29ec43283691dd601c208ec0c314c2112c43c90331d6218443118adf15f222dcad3934b14f5030e2258879034e3ac406186110c461a9c45b8875023a2182061d03306ee0f6c2258b11100228844ce92a30e863ac4432839514f644dc4898ff101860b4411d8b43120e5612254c4a90e593ac63c092a29d4b)) (q (ReplayFast.packedGroup 6 0x2aac2148a7d08560f4419a82a9077a02840a881a9014a02ec2f083690122046c0258c9d0f1200c410e87391f5a2c3425988490e2e1c5459d80b90ae600fc00b40a580160c341e883351102061467382710bc200bc04885d1014a02f43e082a91f360ef40d4864502b623e447480cd06f640a458940bd814a174438e81850cb215743db80bb004e0da4464905311d61e64066811b06f60db41bb8ad114fa2aac18387890bda17a425984bb0972012c66e8fad05023044113821d115e0194757863d02c6044405c400b861a0f4419a8881030a1964673855d04e202ec01385e1005e02440228799017a17440528203019a0dec1b6811f13ca2c145688a7d207e00c446c8b0d121e0f3c1dc92bb05263b6400581fd09a61904757905f18e9134e40188d11086235c2698750879f1914814420387a22204673855d01220c3447288eb11ea23241548f9b077a10b4322815a817b0c341e8833511020614673855d004e178401780911092080c1bd80bd13ca2c14840939684070c344248ce7008a1e641e88335110206142ae8271004e17840178091063e0f3c58289d720a64a841548f9b00620ef457f80a10e2e1c5446288c711f623ac48782030d7f017406643cf87a222040c28ce70aba009c048830d207e40f446488d911f623ac4878cf3052619941e74271861a0f4419a80270bc200bc0488b1713c2339c440837b0aba06141388045160625843cc88c911b22344475890f19e6174406089a884e30f442f0802f162e0dec522836f14f63304554830d066a21e444081850cb202ec01383691b1a4c340f38f1915be1afc1388df68d7f0f440178b6d19ce1edc7138739162e49b435f8d531a8203ac58589ef048e21c4aaf46bf87a2220432c8ce70aba2784048830d0d4a1afc32b815110e20ee495d9157162136362f4862904c90f3e5ac83d11102339c18685d1018221240ad81a9079d080e215842d040655ba1e7d36717160f3c1014bdd87a222043358ce70aba02441868bdc973b402c9b34b6d95da01745674b4d99ce173c3e083d119da22042ae86db01220c345ca8b6d1cc619ecac28901169a001410b4b4d8aba02441e8830d169a2e744244b4d8e361f045a64d6988ea412caa74b3b93ca268459d4d59897217b2662c78921d9142601789a113ca02449b38b8b051a054c2844ca397022c3264ec789060e0e341404bdd973a07ec4244b4d9e1a1e845a64b9d8c8a3c540fb92ba969b3b2c1de49a9a10221224b0d03f160507ee159918f03f524363c995d290bb12ec8cb42b9a9ae36920f6c3a719a500be15c802f115a07b442bc623180d00be42b802f1551215e0f682b9005e215c42e83091545217615c81ed013200bc42b8aa507a20c3438588491152188c18f87930af234ec5e68a23153a0cc42e180bb1fee2a7a42bc2b9213607b2184c6231c290ae60f6802f07a20ae442b8aa1115626a42f087931a76217418448578572339c3db88570f0a3c0c15c885707a2220432c8ce70f6e07b4017830d0bc20cd405d890d0f0a0da45ea89b5063e17b42f484bb0c5625845118a9d1532259c3588aa513cf133c4c949618f0a22ac1839196921b0ae442b83d1061a0cd4013871d1102339c2ae8e69173e00bc04890531f3610a44868871154e3de453c490d953e3de4538485787a2220432c8ce70aba39a45cf82b903da00bc048830d008a1e6442b8aa315ce2644455905305663e6c19a8429017629d42f689e71731215e67380450f320f44440855d1cd22e7c15c81ed005e024481f85fd13122a7c46c88c91156243c47589a90b9e0f4418685e1066a33cc1b68d3b14e117f6673855f90e20112275c36d1dd50ae61e882b90e3a491457c8b9f10ad0f3e037815a857300bc5548af9079e2c0c0f683d1110219645cf82b90f1a2bb41868ce70f6e3dcc2f4862b14f61cec10794ab0bc10ae60f6887902d20f445cf839115da2c2c3c682b924162b7c778887113262c421e7c3d115f22e7c1e78f5f15cd0f3e1e88ce70f6e1dcc39d820f0bc240cca7a836d14f507b61e881ed014e0f3c275855f0bfa3ebc57c88ab15e63de46528a73075252ea2fec1ed0e3a13ac1e888792a85157e27583cf03da0f4443c855f0e3a550a2afc3d119ce1edc0538ac90ee61cec10785e106d2381465244eb879e07b4247c5fd014d0f3e0f6802f10f20c7c1d78fe11536029c1e8830d155222a476891b706d2327451941ed805e21e40f68ff51abd07b648683a7091e157c45683d1194a13ac76883d1159e07b44ce89e10cca0f3a275cac909d62c0a2afc8ad0abe3afc776455f87a20c344a2833106d2143a247c02f091e157c5628ae7153e243445689611476363450ed32314e1258678e8eec921b21e46728d5e8abf123c017830d0abe2a6c5648acb159e1e147bc8a6d1f022b1c7768bd9146e04641b68b8116da2b341078ee08abf0f4402e44eb863e13ac53a839120f513ae6518579147d123e1e88879091e265456589db15d235645ee83cf91061ee43e187c501220f441868935207a1c3c3908ecb05260f3c81c448f805e0c34385884902323f9c0f68aed20e202cc6af41ed8b7a2b3c6af8119016641c2017c30d1686106464f87b726ce2e2c14181ed005e1c740228961091e13ac56580a70e16347456244eb968600bc38e804510e207b41d787930abe574c275455f8f26) (ReplayFast.packedGroup 6 0x55fa005c3a711560c1c3c98bbf1bb60a0410382f6800f1fb43f092ee800b1a3c3ec400380062d64002400380de0f4401780031102339c3db800b061a0ebc002867502fa398c33583b925760da41bd8b1f06f22a7c20981f714662a6c4df8aa10c4a3bf454e84d30abe4aba002c00319ce0f44440855d00160acc0148091061a23240fd88fb109202bc2168419137e142400280072ae902be1e8888100164d9c5c581f7015d01be017800319ce0f44440855d00160acc0148091061a2aac20c9367171607dc0be88d912a201bc42480af8c8a0012037c2b30e421e843e340038006061400583d1110201bc057936703ee339c1e888810aba002c15980290122235401789e5061a07ec5ee8005109102be005802919ce0f44440855d056602440c2800300de232449088eb0236112c186842903f60e0419888490ba24eca037c02f162e0f4443c830d063e0ebc0ba867502fa398c57d83b906d222bc0f3841325cd000e0c2844b0016083c01783d1061a220424680030cea19ac0be8e630772104c183811f03fa2b947588a27054a01b6aa5884c8007339c1e888810aba002c159802901220c3446488d511b223ec480890f0ae607ec42480030a12001400381f7076e0ef4216815a800b002c67382b307a222042ae80910052236448788d51202232447d830d042e33b414980af02b601bc0d48b9c8007000c036800513a6085c5cf8ced2b0d15ce005802919ce0f44440855d0566024446488fb11a212340c2830d0db622bc0f381fb109225542099367171607dc05786450cf6056c0368f1e8abf3dcc7fb44d3856600a467687210526212448785c70b8a231a246c9e10a122bb40178ce707a2002c246871d1ebd123657687b7041e2c0c713873a830b00bc0c28b17079f25c4522418587a206141e7848d09a62e7c4e9850889a725c451d448d805e339c3db800b041e3ac439d85fc879f00bc43c818519ce0f44440855d00160acc3db8029041e02441868a471d5e2bec3208eb11f5e39a456888d9121e07ec1838849091a29f41c6828100963da4582950d042233b41e78292891b002c0148ce707a222042ae82b30122232447d8e01129213aa152c38d1cf50616017855f148e134c2468879063e0ebc0c28a7d06da0a920c2c8af071a0612152c55f005e291c1e8830d0662031c8188e6513ca134c24686db001600a40488a7d1c0210a49b381f7054a15cc44186bf11aa19ec48088c30c8a085c38788488d7f0f441868091005e002c24684d30abe291c73290310662031c5688a7d1c0210a49b381f7054a15cc44186590176153433486bf11f2418c0ad46bf93ca00a448088c3042e11fc38e91248ae70c1c4f288af041e1edc8769001009609ec50b819f0ae61f0c39d8b048ae700a446488d503f623ec46188490b92056a2afc4d3091a0f4443c83af110215cc731855e8ae722bc18f8369030a4b222afc30d0122002c01483d11102339c2ae81fb10920acc46c890f0db60cc42e8867b0a12191400289c7169a0a4a269c55f09a514260058ce705660f44440855d0052024435f44d38eca002c014802f01220f4418689e51d622bbc3c487950efa2c1455f8b0d04260844785870b109233fc78a8ecb12162354149866b19f5123645785a7091a157c01789e50ae60214005802901220f4467388810f6e157415984d315de19ac76c85091626202c0e5455f801600a4017809107a2339c440855d0566134c2af89af14761afe3358bdd11a9157e3b28e9089a73b8c2af448d915e339c3db842b860e38d2138c1e7014a57f20c2c30724a611ec6b481df2002005c05ec04b1f5902962d38e35107e39e4009895680170c341e88335004e17840488ce7110215740c2800b0e3a029405e88c920a623ec475827106f621243d083b7077a06a405086bf02b509c604883d11102339c2ae830d066a009c005871d030a02f482980a5005e09c453e8849085210aa138c30d005e029404883d11102339c2ae8335004e002c38e8185017a414c65187430f6e09c42f0836909a62aac2468a47018e2b4403d8fd12329134e01789e501220f444408ce70aba0c3419a802700161c740c280bd20a6234405287b704e217841b4841926ce2e2c5c0828f01422c3403d878911764a9c4d6847f22a5123608d834b07a22204673855d061a0cd40138185012202f4460891d07021782215c7a126cd02f618683d1066a22040c28ce70bc20aa47cd83bd0352028405e86652936056c47c8905085610a420c838088570c341e883351102061467382a9077a02847cd81a9017a19940ad88f7293619bc2e784130f82029413885e1012221e4660836f023e10ac5218871207510ae2e7841310f20ebc21582031fea4aac4df8ef700623e4c54e8f5725e910ae33785cf082621e457b89d300623e4c96591411eae4b5a08fc36f085502f618683d1066a339c15483bd014205447cd81a908261f040058881030a1edc13880bb0bc221e405e8cc106de0dec06688e511ea056c3208b9f023e10ae5398a691aba4b2208fc11f146e2a6c6728203860e07f64578936823f1e241d7873b0e72087425980b926de00fc51e8a431466202c457848c817b0c341e8833519ce0aa41de80a11f3622040c285e1005e2b442148419017a0334473891d070102f61388ce70f6e002c01787c11626366c1868f9b0832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27844d489b313eb0e645d083fb8f1208a41fd87d8939f1f7c738488b935226cc49089e5137e273c4f4888b136e0dcc6f489d718e62782445c9a9136627d44eb89cf13d208a444592e893eb248468389e4939f248443c89a91366234c4e589f5139d27e63078c4493eb26fc4f2836906fa0dcc4d789b7125a22d24f8c36f136d26a649089e511a6272c4d489bf139e0dec1b789af136e27844f887650ed61b5c4e149f1924221344f249ed9802277a4e7c9211ef526a64908c6513c924864f089a91242275c45589bf007200ec61288d3139600dc3b28769138635241ca928d136d26a649089d711a6272c01c803b136630943b488851385258645489e092431e344908ef31365248646989cb16ba27a43a18921138e029c4e7866512c225f64df88ab13c125865ae8c9f13d124863c6861117aa31641b4895a921f3da41138df29217013432f8e391102192c32682b50aa205ec82948e78e922782469c8d311ee239c4f285f11a6e270c4858f3f138d242e47389e51fc6241668389d691f70de44d948e791ce1d0c47b89e12ba6029a47bc9d30d6200dc01d85f891cf00e401d876511ce30944eb48e791ce27943c289e091cf1d0c425926f11a7273c2e18fec919f0c547e4454782c602e2284d5f114b1134e3ca90ec88af2bb43a48aee85c7339408c82e327fa25f45ad830b2122343a171c071005e310a159cde10b0220fa049ce590015023e13f82810482450a035d295297d01a688c8a5680cf386457c40518cee3aea023ca6129fe2af2012c04d004a3f3c023404f809a009401a88d2809b0acc51282e3009a2834053804f0c46134a027c457119d01362a38a2908ae28240478093009a2844358865f0dc101360338069009e01ac026805105c627fc22b8a090566289435d85090c4618b45028d39140114261598a2509a7134c5b88a2089a70acc4738a2488af0acc51285090566289447b83a113e20da4269845713f923de1598a2511ee239c5ea48f791ee284417182b3144a28140538a0d0cb64d4a47bc8f7056628944548a2091ef0acc512806700d2013c035804d00a20b8c7158e1717a62804a478a05014e283478d8a110c2e21a4473c7931441134e1598a2509a6185c47d44d385662894510879320e222ac91e861b1d1e012c00542e38566289417189f10aae2882171c2b3144a1e0426989f5072a2cb4123850f11ce18c4456862d1152012c67182e32301239e47388cf9412233c50844d38a8e28a41598a250f0223dc4fe83a7120a2f5c2699076920b151c51482b3144a28144828a0d10ea00bc4fc490591ce282447b89fd0a8e28a41598a250f02024c3328caf13da3bb46b08a1091ef151c47b8a2891cf0acc51288e7142224145028099144124161598a2511ce284430b8b2d13ea1e045d889f10a8e28a44828665141a302c43a80eb17b239043a589fc920b0acc512878111ce284430b8bb113e2151c5148bd9193e27f2473c2b3144a239c4fe8e19144123ee8388a2091cf151c51482b3144a1e044738b2d176227d44f888f786d6115a473c44b0db628a41598a250c222814048896513e1151e1598546919f023c0498f8485c70b8c46748d78fba232c67748c78b5a45ca462c5a71cf21bfa401c68b20291fae31291a28f8f31f42f684bb1e8a0d1a35fc3070d7d00f6800803d0e431f8c46546bf874a43ea0ccc1e7071a18bc3c792d3009237dca4981070b5201940cb81992b56005c2d18ead17650ace15988508aeb0e1c63c42b38566284404780931ff215d44fe837913e20dcc4fa837d13da0acc1b4806b00d2019c028804d009e345c12389ff109a1dac8fa8a008aeb15d451045d1845215da2bac2b31422174451486bf0ae91c5e64891968d7f1aac4368a0c8ba317444f8836f13ea0dec4f682b314220da438b86b10d7e2824502899b0cde357c4fc471785664b6235fc6a50d623ef22e8c30706d217444f6837513ea1afc50c824728b61df4649914b00951afe1b482b30ba227b41ba89f50d7e28a4508884b00d601a40338051009a013c38b865f141a3ac489c8d07291d1c5e159935314211afe18390eb07fa2294633847d0876466a2e8c04114021afc8b5884d0eda174450a822926d91afe0208a0100c221342e8c7650eda28543f69048856717444fa836f06ea0dcc4f889ed13fa079c5108307115e357415983c522d60ff41f385ad1452118c38281c110fe433422445d18ba227b41bd837d13e227f4510806b00d2019c028804d009e0c1c45786bf109a1d9438b89ff0ece28541148c2d244d1c5e406945a8e2b1e2461646bf860e0064500804b109a1d943b58c95143117f66f381e516be57d22e8ca2106d217444f8837913fa0c1c4578d5d24a6341413845d18bfa174450a8d05227117f62fe8795144117f63a68a208ba3328450045c581be32dc11291788aef0ff4912445787b6115a2b9c4ab0bcd157e2738d9c8a1314245144547944a14263a48a2089a7284496c93530d6202cc504448d8f963ec4216c80710e21ed42b085471e450e069b780b885ef15dc36f42b3873657f2152c39917fd07f60fe866b0cd223620fec88110fa0f7c3e188d883f701948918bfc83ef1ce439d84bb043a089c7bf806483531cac43f820f078a48420c2c8710fd5056e1d580df20b643cca8285eb2b82313a057c78d227102462ab806f916e) (q (ReplayFast.packedGroup 6 0x29e25eec04510f92f6658d8ced16092f2e1b1822f19992f263e087bf11a12efe329864f138e198446a4bb3a78a18125ceccf711a12dc655195a715e52db657295a7153d2d462c28f5a885f0db418590630d5222042cc842f046e0d425a6c6270c5628d451e89690cbe170c3598e690d523c1479b485b95d21c2c559876912ba1fdc42d4b3b9b1640ca59ccd2b20650cee19f833b050125f64be8ab0945329542e18a56944b1d2443c8b0b0e16284a510ce4d1595286645d88d0942b2af43a48ac094272c0c3a48b06942303dc698898714ad283e46e88d0941b295452b8dd514a128263c983a11425233e571891314a907f61f48474806b00d4467404d809a07f2503c04d1675281602690529403013476149ff806a013472540f1806a01340784425806a013421249f1809a00d48a84009806a013400441ef809a07ba24dc035009a126a4f6c035009a41a2191c04d006a0c8a03ac035009a01d24f4c04d25a92796026958493c300d467e400d806a00324efc035206925ae026896a93b7013492a49d7806a013476549d3806a013484e49cb809a3e324e3c0351e29166601a85988fb700d402687da9387013450349bf806a3c7a33dc04d0cf522fe01a88be918700d446148bb806a22ea4dcc035009a2ce2470c035009a238246ec04d006a2372464c04d1191236602688d880a7013402948d5809a2352460c04d1181234602688d0890f00d424349b7806a013464c49b3809a2d424d7d5a7145926a655086b1153925f654c95a7146925869cf8d7d147d256e3a48a7a925f32cc43e431d806a0c72490c77b23511ade1b186b706bd24161a68aaa91cf239c2f348fba246188474348f7a246417a473c92f097d234e8198adf1b122be2445ca7b0e9229fa443d2d11529147e3ca851e8eff2a545868b0514fa1c2c670474f873244e20d7c1e70c3a06bc861463783b604240a44357838232a20d7c5af084e3c5c60d416d8d923d220aec0d702ba067201cd19711360c146f94035806a279401c89af02da30644df416d93c200d44f28039135e05b44ed877d035e275c4b88851194226cc1ba89c3136e091c8a5945a835f00d44f28039135e25c442889b306d244e201dc3070efa490201cc9e1006a27940b689db0efa00e44e18851109a0da43b689d7007626fc1bc9139136500ee0b689db0efa00d44f2803b136e0dbc4d9818d845248b201dc77d048e00b409e91ad230900e60b689db0efa00d44f2804910a200e44df8041060e26cc64a89f0807305b44ed877d006a27941bc8373136626dc12391872a6e452c98340378f06138430e88cc806b06344e18035137e14fc01a89bf02da276c0c689c30efe00dc4d98039179100de1ab89cb13a61ac401a89bf007600dc7dc89c6807300d44be403786ae272c0b689db031a270c3bf803917de360431388871142283c4d78e51136d00d60c689c302da276c01c8037035e26dc31b89d3006a26bca7389b306160dac1aa4035806a00dc0e78371025518de0d789b702da276c31b89b3257e278231bc039138106be0c689c3035e112c0b689db031a270c4e9863713660e2c048886f213118de31b89c7031a270c0b689db006e25344dc89ae8c6f06348b189c2835f15ec4f0418d86ae272c0c6816d13b6278404c88f6831b06344d781af13a615e44f041af938e06bc4eb849f06ae272c4f08749134627a20d7c18d135e05b44ed81af137e0ea43a741af9eaa26cc0c689af138e509c4f08749115227a44b289d2831b13c41ab816d13b6046c025818d06d206bc3b98bcb194a18dc45488ad137e0ddc83f89b2835f06341b484f10236012c1ab816d13b6222c4d9837706da26fc4db8781048e06ba445c18d06d205b446989da8e9f49944f0418d938e1d3c4eb818d006a00dc925474f86ae272c4e385bb02da276c24f85d9018e26cc2ab89e086af0d5c44589af02da276c3a78035006e55fc3c0854913662f34511924b138d0d5e0b689db0e9e3d04445804b06ae55fc04989e091a70b344f0488b82da276c3a7861f0f0251323a7c8e712c2274c3a7861113d2271c0b689db13c222ac2ab89bf12ca26ca3a7c16d13b627844558557137e26cc0b689db006e4a3459689b686af0d5c0b68b7313b50d5e7aa835706d2256c4d94357831a05b44ed877317aa30d44d789c7018e0d5c01a803706da04a21abcb73136d06367aa89b282db05b444588d3139606341ab89d70ed248144e1435791a6272c0b6888b031a1d945e689c7006a00dc430885f06d2187c4d795e3249626ca0c6c8d3139605b44458743007200ec69787130e16277c4eb818d0e9e1fdc4f087851dc242c441c416d93ca27840b689b706ae26bc1ba8de913ae00e401d89ed0f96308c4d4435782da26dc01c803b06ae0dbc1b989b3137e01044fa89d72a3230921abc0391bd2275c0b689b7006e0d5c02b841f120a26ca0dac6c9237d05b60b68d37138505b646989cb1242042c30e81b5165e05b423281dd002e23ec42749fd8726457a0dac92111a6272c30e8b3509ba0e4c8a09253036923ee3b2953713c105b61b488d31396042c4458b2f02da0774365814d0e0e1444304416d91a6272c085888b002e23ec762816d23760b7c49b48fba4a601e44df8d1711f524864d78921135325c44d949219a0e21444f089d706fa24164fa89be911724844f289051116) (ReplayFast.packedGroup 6 0xf344388793253a000c6768509285647ea3a6c74d13324a723a6d20b1a763adc9058ddb0f32208407294270e9920869058ddb29fa1d360e389a9083e330435895f1288a28e23a5c79315f10eae1d5950085670c1c3be82b30eb11abe55a952715e90cde84a83368a87138c2a1465581ba0e947a1459f87264dbc1b1445780920e7c7c18820883b137c2d28526883701241c9810d002e090c0958065096a14a42b385e68303041c232410d80920e4c086806512f612ac095823f26de0602095c27d057e09fa086c4b50b3e14a2062c7950e9901a6027884d15dd013e425845715da01a45748781009e03146728af1128a155c2bc8a5714760434059862d15aa012c32a8e5914e234c454f410d80d22ba42ab8a57009e0314672857911521e045788b2d20e229c47328a9e80d3013c0628ce515e22b145768793115215e46898a3b14ae031c0348ad5016641c44348a9f072a2622034c04f018a33945788aed11521e4c6898a570af21d0c2f88069156614fc49f87b72b8d01a60278ac5018a33944a28ae715da15e451d88a90f26344c8528a56809f013c51d8c811865013e034810d00d256c452b8aed14e20db44a28ae700d2303c5598867023603143a487931c322bc45e68a9f0ce619d456a948d039e1d2c20d841d20d61abc027812a80d3046c4f38a57074253fc025806910b6155c3c0918d04ce324c17093ea90b701a44f38a57074225040628659128a2b9c574870b0ed2216c16c820f1c4217b242dcae913ce295c08d94ff00960e844a0806911c22b54267894515ce1da457687932b4a01f4a9089ba80d3279c52b94ff0236031432c806910b62b5450ed0db1b1a36ea42dc9e714ae01a4538886729fe1b6c4a28ae716da216c576406980d2279e43386db13ce2b5450e8ae90a9229c457688ab16d9287657689e715aa251457388670e9222ac5788a9f1a620f6c5388e31072a104c4a0835f0ed2133ca9049e790ce1b6c0628659238618446dd8af101762bb44558a9f1b8a26264898a7090cf2b944f386231902217a062caed018a2b1443394fd14761e4c70c8d3b179a217c5388ad50c462db2433c86714ae2bb43a488ab143a2bc24a0c84b156636b47144867818a2b1443388e188d62bb2433c10d018a2b141d08aed0f262824455886715ca2a7c75b8d47147504366ed8aec818b251457380c5147604347228ab3093e2bb44a0861f23b904367318af115da22ac54f810d15d2155c64f8a56821b2bb44558a9f0f26398c57888e1018a28ec0868ab3193e295c9708ad51d6e34e2086caed018a043451d48e1818a28ec2bc8aec818b03147318af0818b238452b80c522322ba2062c8e114ae03145598bfb0c36173c08c83a1128a2b9c3858e3a818b238452b894515ce26245768e191bb6155c54f88a915d22b946ef87c50ed21c2c25081cf093e440c44985dd0baa02fc06285bf11a222ec46e880504663332470c0c7128a2b9c4708f3b156532063c98aec91c3212c4708caf15aa42141d38a1d91020f6c54f42fb873a3a2c45588a10f1a08a46ad804b28ea0a0472983011b26412417d91cc928b28744a28a9f11562bb2628cc5104520e5c5c2804b027632024a2c9451eaa295a5c2c2290f1a0e8413e828105be41fc85d8d0b170925164a28ac51cc62bc450e896515ca279e4548aec928b2514559878d1cc62bc42258a1f147634d41ca8c5918f22f543118a5715aa2b9475b83db1c62104caf6887315d6380c4f38ae89a6b251450f804b1cc62bc469a8a57193a4c0a69aca3b14e234c47ac8ad4928b398c5788dab147639c452b83771cf629c418589131f6634d44a24e7b9ce2295c7318af1072a458c4d88ac512ca2b92738cdab14761e3473183a129fe26c46a48ae519ca3adc6a34a1d9096115ca138a1d1d1e2a7c5788aed0f0a218473283a114ad399651d8d3112262b545e689449cc7212c22b48e188ae2bc211cc8e1120e08e2726d2312411051e0ee8ec1028d00e66f780389c0f381c39d448d8ee21232725c8cb2be5391e46591fe9c573d446e08b910ef6203495440398fba22944fb87711196235c01c4e278fc6226a70bc78723d527c6146828913e1381688881b303620d826d2c1b108e536767bc8b189b2b0c2458c4d8da52240826c5c58d22590946042808309da007c1284299ab7a09041228f2b002e043c5b141c9802e10f47d081c901ae065c14c83c28393313480781c909d936260e08d949827188c4548c129ad3484c8104d618ad63fec38f4d538cea1b7a494c62b074624a2697c6d523f9243e3c7869717c6243a44bc0df1be6225c69746b580c61ad26a0c21b05b134be1cf91c699fb01f42f44cfb810e020ca7b4b7196e228fa67bca5919e726bc5274ce7867e17b2671c28f13ad26be52589af14a9330651e8ad714e603dc9664cb78d2a1f8c25a93829967037ca0047df89761f7a654c60522f6403a4daca1f074e26d40258e8f193a51d49814ca3963202ae42f88a901552f0e64c930285870b0c5e147d980be55ec15f87d8993b08a487083a11b26178c1a24c998f1231e61c3913898eb0384a08806498cb315c8c28d97002d313e3c38f68988b12ec2b8419d81ba0672078c28d051e03c2621c6290bdd30d64378a889817030c58b49cf84520e1c4e790e68fbf1f7c3a042a584360a925ffcd0726e52fbe5898a5f06de))) (q (q (ReplayFast.packedGroup 6 0xa9c337874d0a690f5e63b8879054e19bc1eb88b7178e390c3a68cf30a6b327c29a43d798ee07b430d874d264d0dc65d08d93096e45aa153caf906e20a9c30d887922ce37141b88791054e0f5c52c83a11a910f5e1b882a722ce2a84539831f122636ac5a942a787ae173c05394e50e9a0dc43c88dab147a18cc4558b99054d18ce2e78d0d009e2b5c55094151102261c52c83c501ee29cc2ff953e87af1d7c55086330aae0f5c52c475f8c66013c1b887911e622e1c5a9805a8c6721d42ab8071005e29621b8caf91c320dc452c8aa107ae21d42d9c02f00e10f5e2e7941486e33d542e78371014e013c68685bd0b9e2cfa1b8c55715f10a9ead98a7284c30dc420a8f8b00161d242de8abd11a62d7478d8b0280d70984035800b113e1d245308abd10d60a9c56783d70c2e278a1ebc749206621b402785bd16222b7c35d8d2b14f60e2c9a587652bde2c0c24f870d09510a9e44f862313c50986168807104c2002c3a483d7054e1e3486c42a7878e0c3415343d784c20b4403883c7061a002c035886b0e922c0c4368b11009e1c34153808921f22b7a168c86f00150986005886f0016227c8f482610c2e301a130c00b10da013c3a482610b862b7a130c00b00d601c48f4826105a2318c1eb92b514b628fc56c8a7506da42ba1ebc00b00d647a4130886d113e1d245cc8a1315be1dcc02786bb240d0b46843946921124ad49eb8ad884c321ac1308e67210e51a4844839d07fa1d9438e93d715623cf4a188ac284c3098431190ac84c31d245678c630e9229143a48abd10da013c2de8749093e414453040ab8a6614bc1448a1880d7002c316879729e1002e0058b1900d63fac00582d110422bf458c80ab00d6155c5328ad30b66013c672906e80d7002c58c857b0156098457180a715fa3b54672800b16321e4403542618156029c6728ad3009e16f40058261195a0b466d58a4884c3002c30d8b190f22299461b8dc925c20b420d6c98f116e3d02035c00b01562b4c5fa86df0c663f6452440558cce175c0bc864c8017002c2a48b0f163201541308ac101562b4c2bc8afd1daa34e4a368ae280ab02ac5698261009e16f402a9455149201ac8288a6480d7002c035800b07162b040558ad304c2013c2de805528aa2c1c587870b0ed212a2035cddd1631002e055805500d6012c0d6826107ae002c58c42618156015414241ad80d606b402a80ab0c2e0984578828590e20392130ca4914fe2564571406b835a2b040558ad30c62187c571920f00d634e4587406b835a18c430f80ab00aa2b4ca2a8b190f0202ac94a82611e46130c035426181562b4c02a80e319ca17520d6c261035a0a12238c8a9034d0a1613080ab15a6029c02785bd00aa2c1c5608b4719ca15e458c426180aa02ac569945514920a141308a6522922c62130c0ab15a6031c1304285850a1e046514285a0e22c62130c0ab15a6029c5bd804e815709842388b19050a189c6c0879101550986238875f16320a1402a87790c22287413087930155098630888ab04c2358442f477988e22c641428e190f2639240554471963211c45de8afc88e311c457186110ef111c63af8b0f00aa1de431385f126c20a140258b190f26219c117847090cf0e542f886b7025609f411695e116e911c63af8b0f00aa2c1c3bc862715821da43589221194e170c23847798db62c6492e8dc48ebf2c6470c8549163202643bc828501561844a12432790ea261c0274267874e1e0413383268ddb189c714428590ce30ca125c58d06c603260e0807880ab2c6402a88210192104ca5694da8193092c02a91b7257e22a4064932324bd01561258d9500aa03245878ae315822b4c053894b009d092e41080c915c60154907824b284a0a1458793610dda21cc58a839513251bb60648821049650945248eef255a31e4a2742858dda20841258fd30192292457e920f10ea4ab436f944f050a2c62376c82104960324a128eef29ea013c0648ae30b86015490792b684973bbc3768a7f049653d40648ae300aa2b0490793cc8ddb208477780c915fa2ab457180551582107c7aa8a6518664a540358c2709862c3c68f875e8b6721a4556447190e22bc2064cb190f0a2eec57e946d1c32292455680c905a20e545ea80a719ca5552168cbbb0156184405383d681932c643c28bbb1c3251b47aa8b7301561844924887507ad015602a8b1881371e2c3768be880ab01543c5809b072a352204dc0550f16186c0f68dab0155015602a85b300aa026c63b8e1928490156168809b14fe11c4571878b18ee292407b80c900460152064d4db0192497a168c2d108e1026e1ca847119ba2ab404d8a4915c626f44d88ad315fa3d545328caf19ca21a643a93e300e111c64708d9d11c211c41ca89b088e3238404d8afd1fa621a431380a708e121a6470809b14922b8c3c58c3714ca44740538ad310d232ba470cdab14fe2b8c3c58a4911c2008c90781ed0c4e419c56948e1a84a18b470a8b1890d319647da8ce490cf1e4c58c48219c322c623a6c51d1c32482a064c229019114763a68eb681931e045d8907f0e7a327428e8c50818303040648a188e9b1d3443c88b710ea01c4410855710cd208643a80711042219e017850890431d3443c88b70f26029c619882110ea01c44d494ff00964c0c438885b808a2e32410c74d10f222dc4d4887500e2) (ReplayFast.packedGroup 6 0x123c233874d143a196464f44678012015c1ed8285193e196450e85e9017622f41988a7714d6119c5374285850a28da247c05707b600bc0388fb710e6011443f41ad844e3da202bc3d7001221e45508a9b155210c402b8a9d091e0f9427f800915361e4424791eb035a0f92247c009153621e43138dc4812f19cc26a405780122a6c43c83d70862189c6e283d700122a6c2188aa5154221e45b3836914d20c2c35889791b5628cc07b949120c6015c69580970b8e26ca218c5b3086221d4027443187ae002454d84310c222a7454c8aa500222a82218ca991552002454d8aa507ae21e43c98c331b8a28cc53484310cb228743a6939f153910c61eb848f009e21e46e28009153629a418583d715422a645548793186628cc552831f144625e4252874d153a4c2c7288873169208dc5538431110213ec2cc44a590ea0f92247c00915360f5c43c8aa90f2637145348aa5186628cc54c89791542197c355842e87af0f5c072862320da2aa21ebc0e50c460f5c8368b0a87af0394311906d07ae4ca46d58a7b148a34c47ac8ade87af0394311906d091e0f5c55e808915be21c46ea804e891f04941ebc0e50c46316450f830907b6291453d913716c10b5e7ba891281cb002456580a715360f6c5678579146e0394142c93314d9039645490750c5a185c5578ac3023230f465340098b9e0394142839d001222b42478ca5014e013c84484a500ba2b7c1e285cf01ca00241429089073a22b42478ca5014e046402783d726261aec02d85ff05ad123e2528b030012039414283d721121294247804f0cca173c08c8b471579123e14285cf091e0022142c0e50b9e002414286170ab2013c87080a68ab31994252855917ba21cc98242858ab212941eb85cf16062af424f82851b9e4772142c5590b9e0a12319c09f06a5156625280e507ae173c628450fa98653441e144a581ca00244548dda88e3005c3648fde88130774083814c81cb00240728bbd07ae102425285cf10f20a140278a4514c216f4063946e8813039400484711d99039600480e5115a173c20483a717be218c0538a610c2e3122204c0e5094a0f5c72c800881cb21e42e79007001222a4204800911520394a0586170a1e21c402740e590f2173c80380090af212942e785590a1e039402745598012185c83688790b9e401a252c8790b9e002425285590c2e385495a90068ab312942ac804f00124ad4a6a850e894b1e342ac804f001212945dd8a6100122eec31990a1155112960048559009e199499188a9094918ce4568b988ab3002495a85cf10ea01c405387730c6622a48db8bbb1a761562319c8750af701c40178a608ab300bc5278a55145a33e4525450f8c82143c5278a55145a2844525450f8a1e4284519450f8cca42846578a9c87af00242bd80090c5a2fec53083d70a1e01c40d38a4528ba2aa2287c53f00110f5e004862d07ae15ec5fd8875009e1994252cadf14c2069ca4443d7801244cc00483d710ea013c332853f0e2229821ebc62d17f50c761d08c6885c7225481942a793ae0c72004c2e31c320a9c00484a5009e1aac3378be107ad1296153866f10ea026e5f380708013026c2e78009009e029c4b3828480130a9c2de809b0cde22041e28009149e0e2c5a74009854e19bc4bc8cd900110b8e15385cf094a0b8c287809a8aa3261c56f450f90f20e54123850f116e32343c08247283e494a252c09b094a1e04aeb44a5894a1d34153866f15be15446d594628aa32af469c8b0a894b026c15385cf094a0e2c2a880a7009e421490a932305f631422a8c5490135129604d8549054e173c171c0a717e1026e2e782a705c6013c43a80a70cde026c2ab8e192615026e2e7809b054e0b8c0278871014e1dcc43a807110f219bc44083c507a2298443e930529d20e746ab834285c7026c153866f0b7a0b8c3b98c0885c70a9c337887d0d5616f4325855111020ad4326817b01361c7417185590056120c0298931094a37646a68b0b121613e45d54559854e16f490b42e38b7a026c153866f0baa1e143378c5482f302840bc815881370a9c2ac804f05c6026c70c92148ab30a9c337887117b90b8e04d82a70cde1564171804e8ab3173c44080a710ea4c242ab930485c719bc5ee8799110221f415a85bd0d56192c326855102f615646e98a9917ce0b8c03845599322281229ac0c713fd0f5e36f81cf13fd0b8e33781ad90e62f7204dc3d7035a14d42ac809b05c621cc153866f0b9e21e46b742e3835a173c2ac887507ae0c7c04d88791e620b8a29acdab0a6906b6153855910ea013c2de83d7013619bc30d81ad19b2327c3199071154a29a4551870b16a918ce6d58a44835b0f5c18f809b054e21e40d690931c32514a2acc5b307af026c2e782a71b560f5c053887500e23fcc3a685591c32155c67945598cde2b7c2dd8559145e28fc18990908ab3419c53d43d79b561e5c1eb8e19074e35242e78ee687af013c6d58797054e19bc43c85591a260f5c45b45598d5628b46a38a4e87af0a9c0278dab01361e5c2ab8bb10742186c2de866f0b9e156471d870b1a1d026e15385cf18ee0f5c70c86330ebe026c3bc804e8137026c7aa8cf28ef331dc33786ab00ba351c1e2904d14591d7e70c85cf146629a45278557014e47bc08c874d1a562a72319c2a70b9e19bc29a809b009e16f44b293fe8a6b)) (q (ReplayFast.packedGroup 6 0x1fbe0e58aed115e06042ac889b16be07945ed41cb95da22bc46585ad0fc6072a26fc8af09be232c34885ad0fc61c14234883c89bf22bc26f872116be20bc72747218b5a22bc80c8e4b10664d3a26fc8af0ab2226c9e98b5e8303013c57785fd14ae137c0c0836f06f62bc45388a3b24a61c8457643ff914e1a343498de70d220ffc3f74721914e0c1c2d392350e4213fa26fc5fd14ae1fd457884df15da169c21a87b089bf137c576804f15de262441047f59312013c57788a70fea2bb4410cd73107d1fd63fa88cb0b5a2bb23facaed0bfa295c453804f15de13fc4104435886a1fd24d8c04f15de266e1fd884e87ef2ba44fa83f68bfb17f44ccc3fb081d264e183839908e9263e0b0826c93130c1c57647b38f8623022fecaf10f662bc457683fd272a08942fe49679836442a496c0810d1615e445790150dfe24b422d82d3128b2f9467e493f867e17a2496c081060e11d49298835265524560f38625100645ac90e473d99422aca1fdc04f03022bbc39e8ae707f629c41b98375153e28ec114804f15de21343b2922d15d90fee0c0873d15ce013c57783fb153e0df451d8d052a290fee11492e907f62bb239ec18106d2013c57780690eca1db43b38ab315d21cf453887d7a31a24cc8c3473d809e2bbc1b98375153e010451d466399422b9a32ac04108af18a422b93ae8303013c5778a5706f20dbc1bd8a3b0e7a29c454f8a570fae18a432a81810cc62bb220dc6290caa060420d46638c521e54331418183b606023ebca71153e1f5c482c04f15de34dc55948b18e560ca443f473d809e2bbc1bd8a3b06de29c41bc8a9f06d21cf44cd87b08fa3306c8df473d809e2bbc1b78a7106f22a7c3e8873d0faf2ba462087b08fa3013c577837b14760dbc5388379153e2bb410184330f63000c54447af860e57f239ec11915aa2b1443c8ce50f5e2bac389873c8f5f013c5728aef15aa268c683884d09262b9c3b28fb115d91cf642483211a4915a61cf878f2ab50b3e1d7804f15de112caf683c7061a0de419883b724c61144155844f02fe0b3c0d0891489bf22bc576440f809e214457743f78ece2b9a19bc389125909a61d280cf02890866004800a82070cdc13487751862040c3eb87d3223a18a431387b704310cde3ba8c3102061f2c25c90f70f62259a10cc21901ae25146ac426982061dd461887af2ac5040e10c84b91b261dd488e86290c4e1cf4107952d18621edc1fb913b1ab202ec7d0840f0206035c967810104d232e413683c510fe2c6c19b8a6484db15a41e142698eea447431384b91b2654b461883f72276356410c810301ae0404207887523a647ac31487b7082609a4a60956324be21f449f8eae84d31dd48f5911d0c4e040c8e983f7097254b4618913b1ab2086406b81010c52364c20988b100ca1cf43db808509be56dc0f58b3104da09a492f87d1192e21fa081c77509720fdc39e84db0206095c8d3440f8eea30c425c952d07ee44ec6ac8219120a103c3ba82b9223a18a425c8d93186254b41fb913b1ab23e84a3981010cae21da4b3c77509721cf426d810304ae1d72207c775186212e4a9683f72276356410c840f120b01847ca80d710da250487b440f8eea447431484b91b2630c4a9683f7227635647d0862723a647ac39e87b728e60404807840f197224124adc85124a1241643b88b10cae48dcac789dd1d462e34aaf890504aa11da4a2c65910fa21a249fd09510a10fde3ba8c310fda24fc25c87dd13ee0864a96856913e60fdc4a2895b09b6035c6ac868910ed256e3ba84b90e7a30c4abc91a710363a124a2c875128243dc06b8161017206f41e143f7a30a0fda4a0d4950a9524fe0cb80131ab115fe8c2910e8ad3534414e4103a3a612e43ba8c31020643dc2bf856892670d7451548e1843a1ddc6cf48d380c2183459b48bd900e20ea44fc5e70bd212d406b806491171edc3f6887d1c72564c06e81e10cb2437c53847c78f8e178c39f4423860e4d94040433d860e11d45e090ed0366461216dc76b1aa908e63858c2505b608e2148cbd50c2246c42f5833d0e7909ce44f8a2f04e60a445398423038e29ec3a485571c3229fc5258a69039e1b7c32f804f10ea4182211c29114e6227c5178a7b0e92386453f8a690012073c53683e510ea29c42118c16852309cc035800914da026453d4273911609cc539862320da29ea139c8bd1116227c13994ff0c4e292c4ad846714fd09ce4ad889f00960a444458a7f0cbe013c53d879311a60e84729827291a729fc44f8a2f14d2292c1ed8e3110ea3902148c291117b386453d429192b629fc36d888b113e22f43a6861108ce0a4452548bd913e28bc6a38a68911729b4004888a913f227c53d48a9a2da17a244fc74914fe00242808a6c84e721c4139489594ee2ffc4fa8a7a90d32c6c53f8b97149113f625d84fc90c70474568482d8b4e16b4457939b22d62f040d981e500f235d2410ca3b0b5e2acc1bd88af10a630343b68ae900762b9a3bcc61509c21dec66b95530222181a3b9d0011aba18ea3afc2270ce51c465f180dd0bd519ce31091231ecd198e0869537002d17fe29786630c9516661d28e8c8af30e142d685a724a6420a2acd2791bcd13fe183939289ab079c346862510064eac8b485e8894b11cc4168476891f073436f446787ae21e402b83db0012370c6e28369050a) (ReplayFast.packedGroup 6 0x7b40058f4b07ae2eec53040b58c2202645b186070b1a3edc276401b8c22026400d80b525f227e4210401b831621d40b8801b03762d8a092c8ff0015038e3a68d7715ad0266439812501323274071804f10de002c87086230c2201144c2839104e638e456b8a3d01ee0c9a04cc781024a261404c844b17ae2ccc1d38e1917aa41dc096c87500161d340278adf07221bd4139409990de0d547f981250c221e044c288730722012c09680990112157c14c81f710420b0c3f8412d824a1e045e68611072222dc09689f718ae21d44f989d5002a12ccaac85fb048208748de91c48bf7035c5f644418c2215842f584bf09161c7a1aac87306aa038c09287810882217c311875286ab04944c2839104e621bc00587810882217c3118a230b0a33dc1c88125130a09cc18583548b0b295454e8a1b14710d561aa822f234e130c287ce610a1b21d4027444190de04944c2839114461e0443982730a1a188c04c850f020607dc0258f9522fa0b0c11783550616295451684410f49143e1c8850d10e6049404c887510de002c022887f078a2f7432c804f0c462614511878104e617a42f380bb1f421e142e186bb0bf64444287848b0eb21614a5045fb810a020ca58955f098608bc2fd835501ee486a287c781120a021c2874905824a02643c088730722557c00b8447048253341368063097d143643a850d0ea721bc0058873009e01144c4450d809e04944c2839104e61e04439890513ee25043a9822f0a1a2b5c4ac8a3c8a1b288c2868cf28ea7040c887915310321d4a482c86f116d049609288cf80120b42092c12522b2002a092c87916b62a6c43a812519ca2b3c2ab8c9f14a504961c8827316b62a6c4398875009e18c456785571c2a049452948c78aae2b3a318c06b0012185c3188ac3027e261a07fd12101fd20d654d865b15410d5666d835529462a722c2c5910b0a1c0237ac6f5130d20862b788348f0b233c54e46f58c4603dc5a68a2c8d5f1d2475245618c2230522a8c5610bd90e4643a839105a110c657b8af515ae1c4c9714391904210c41c88c2101d61abc70785508317062c0c78dba8aa3013c66986110aa11abe2188e19120910c62188879118e152441088731b8e011443c804f1c722cf4357898907162d9a218c879118e10c445b93228863231c2a4804f10421e142188ab515ea1bd43088dd515ad1e163c295ce8863013c32f87850a92208464c839517aa266464f84309333283452e49899c7221fc52c83db15412416463804f10e623fe57c88e38cbe2f72463c8c71042188c59648c7918e20843118c58918f208480e83d7118e296c6098b02918f208480e86230e3a21cc022854907ae480c1ca906d10ca29843b281a8913f3bc4730483395ea4c5c565482190de0e5431995db001600245ad8633177a2b1c43a8ce515360e5462386df039e28dca368e33103b046496d463380160024567459780e22a522b9c5330a5e2862212c4250b2e275a207cdf30ae50b2e18182ca855b0ab4167c8c121fd080e2aa88d080d3028c319404f809e2bbc1018c35009e2bbc0348a9f059e295c4cc8af1081e0da41b9837d14e228ec410881d05b2013c577884d0eca54540278aef15ce2bb46838ca11aca2ba49538ab2903b01a454f804f15de0b3c52b881d00c208a45738d0719422bb45748ab316be4a9a410c069153e013c57782cf14ae5594573884d1a0e1d94aeb8ae8903b3d14af593248fdf0e247a295eb21ad0fde26e80168397084446141818622230a034caed00d206048cf8ae880d3013c577806914ae39dc538419594021b8a0c0c04f15de06046838ae68303072c4cc8af10e8606041fb8ab30f1e21ac57688a50fba0c1c4ec84d3182230bc17788cb00ca065444d41cb839624121fbc04f1a6e2bba0e5c99915e237bc576418d83ea085a034c06915da013c57783f7039621bc54487ef14e2063451d948d06ea3baa3f7c81d0eca575a331c9e111fd0fde0348aed0fde198c1fb81ca831b1d940278aef00822acc3b6818d15cd0fde1fb882117f20fda410c04f15de22941fe918510a20dd451d81db1781198e3f7804f15de198c2708041103a388c51d466395da27d4559804f0cc62bba3f7c0690fde20761fb8aec8fdf1fbc1238a708fdf29c40349387234a2bb43b2925307ee13a466f43f7809e0fdc577473d8f96201c887848d05ca21cc226c29b1e4d06064cc8af1081e06040278aed089a29c45778a9f06d20de41be8a57147631cc062873d15cd1c862d786151fbd1bc63be88388d2712ec673873e8ae715cc44f41ad8f1e06b22fec57319f9116641c86f1107511360278aef03022ca454f43fb87b63fc418588e284072bc41fd885083032bb40c0820303960ffe40d881d115e1f8c5af88cb0d26079423c870505de07042c880168407080c8008ab2840711343908af10fde22bc2fe8a57009e2bbc1b7837b14e228ec10181e707fe494c22c87b08fdf1fbc57347f5918e392a3f7c04f1e722bba3d8c8af1cde392a390c04f15de2b9c3b6899a889b22bc0c0804f15de17f452b87210eca1dac5748307007646144208af1089a1ec2390c8af009e2bbc2fe8a5713622bc43908ae9181a28ec0f3885306d2406c7258715860e1c52390c8af00751bce2d78787106d06060c081cb93322bc20c0c18115da137c45781cb0fde1c84379882f08f1)))) (q (q (ReplayFast.packedGroup 6 0x6140fbc01500e2002c1e6806f03532e7c0c5c871009d0616025806f154a28cc54c8aa3273e133c3b482732a42219a0b8cc6302e105f6a7e8897267905c6037809124ae013c3558dab074600bc0058dc30012187c315881c82d30024a234125977e19743274091824a02448e180910e9204944429033155201bc017801500e22b3c2a4827304c204e6436804e824b02443a4812515bd04b63d489f10f4d02460178090824b155c7aa812510e20054038886d24724f9400541258a92155c139804f0b8601bc3588b38822b00bc8e186111b8501be0178da7022a00bc037800b00122b1c3a58bd4822b00bc08a8da700150456017839500de00540048ac707ca0492037c115023600bc00a807100de04943a4800b00122b1c09c86ed025a012c5e1800314b104e60178ad7002a0e541d5412d805e2bcc092874900160024563874d002a01c455083cd15ae01bc57a898d0dda2ad4267841910fe2f9c73087c30f8a19ec0be9523194d04960178af880df00bc56b81150236005403881250016000ca808a591bba01ba092c02f1b4d045660e802f147a002c0048ac70a0240ca04cc155077500be0358009005e022452988c700d600240538acb009e026430b862d01cb2b0c6ea8aae813301ac004906d159d02260358047802a16ca017c90d005e011c0358057802a15ea023c62329fe0e5c0448ade805f188c0178397030a188c01790e129fe227c027402f8c4601ac00a8071008e152483b898504e639046b38369005e2d24516404780d60f5c530401581ca011c04c801500ae47a40054015802a233c5ad4015822a039418f804701320054092862b10de002c02b8e1902590496023812500161d248568aa8824b03940238015013221cc02b83a703da386443286ed18510456072809900d60f5c00488ad10ae2d6a072c0e500d6002402381151536293c5048aa8822b03940358009022a294c311911e822b01ac0048e6716b503960728e19002a03943a4800b0e9a00240238099072209cc54e8aa5149e2a6c08a8ceb2a0a2a649cf8a32822b011c5508099154a005454e80e5009e04540088a98822b1d240058009008e2a6c55088730f22189c71c911d008903960238aa910de21cc5308e8304520452061c2092acd02d609c892a808f011c004800b0e9201ac0b44047808e45640238acf10e602d40058047159a21d4027839104e6368c672863120d9011e09280c3002a011c2808749001621cc05a871d008a039404c8db308960e44139876903521612061c0c310e602d402380e5072209cc28081250ed2133c5d58af72b4e290a092c0470a0200543a4800b018621cc05a871d008a112c1c88273024a21fca7f83db135e2962061c90d008f039405a844b0132005443980c302d201ac1eb8adf1afa011a0b4c015072209cc56f8af92b4e40ca072c099161624344398099161202d43a4800b0f72005456d839104e62bd471c887f2b4e013c1ed8a412a0a297205ac2d1072209cc20f80b501ca05a40b8830b193e0dac1ed8ff1172a27ec15583fb0cb22d8411a896b042e0b5c3318f6e82e321cc022839108960054530830902e105a605a80e510e601147db8391016a0394439804512520264a4f412592fa2ad2072c873008a00241c88273002a026443a89811596046461e896b14a64b6c43a8015072235b470940b5872209cc0048099002a21cc0728125016a21d45628981159a2b2c561922910fa21fc87c8e2f0f4e19ac1ee83170ae502d64398b4301ca005404c80b514b653fc90f40b5968602d41848a610c460e5a05ac44b072209cc4398b43024a039443c8099002a062c49480b502d22c44218897d15be3554585418b8722112c00a817194b2287c67940b5816a0c72092c009013221cc4258c0b283a4864184801b16790396004839104e6026400a887310fa21fc0c383dd01ca21d4a0e8ac513022b3456192290f4e19a429990f9006a2352072c87f07ba21f40c383c516861d9443c839104e6112c00a80e520ba049431183a110c20d0c45b80b516e22b62092c7651761039632c8099002a21cc1d7910714ba297c52d8a5512da1c4ca548fb50f4e29442a784cf11a20b5460040b581c22e2200dce390a19005600a801b2386026407280b510e60456205804f10e6049205ac099002a006c07288732386002c02286111c32452405a850c81cb470c005861120da0224278853f07ae011a00dc099119e2d6c00d806b0c2e03945299149159d006e4678875009e2b1c567801510e61d24471800a802b005400d8b5b16ba086200dc01b002a02641c88b5d23de002c0048a5315360f6c142401b8c3e464a00aca1f0c22006c7b18659096617ac4e883911a1221bc0058875022a40b489685890daa0054891829707de08ac1e18d6305cd045600d84b3013218444e885eb1a123edc148887510de3d8c00f88730106110c08a8b6317ee06ec0b841158106021443a8fb713a22e2443785eb10e60e444c581b1037e04540b8c69f0d6a208414e873f067e0f0a08ad123226a2164871401b81320e448f7801b1f6e184404c8391143e46c48108d69022902d604c80b51686015a05ace3914b1006e00d8611013221cc1c880b5259e043c4fc85eb0bd205c402f868903361a3c6978087053a0f0c0f6844682e302d4967856100ca4d5405a92cf10ea184404c91c30f1a) (q (ReplayFast.packedGroup 6 0x2458641f780122c120f6c0091639075613d83a5009506ae0048afb16360024568866f17ce069e4398596830b2644683899482fb192c32881ab1b4105c6532865f14b105a64288d0706f2296a0adc5c31eca193209fc07d19fa3a5c2f54119994229aa08aca411a0e28fa07ac5e90bda183c85f40e394ea341c53b40cf8f2a54d2059c795009218bc87840af8012457453e958b1555029e00492708137159475585b08127002458b4089819e02e2038c0ad0a6614bc153406b8012268454a8b1302ae054c2b940578eca54dc024862f0c3a18a44b18057150216945508a9d15361d9427784c30a46124c43792e480af1d94a9b83af088900be30e8a9d0c522a6c2dd862f15421d941c99101154a2ddc5278cb1087e2a0427787451269008e024910123ee54dc0118057047e00bc7dd814d010a075487885ab2ab100be083802e80af012413e8365235a0874017c9631c164dba011d53700924fb44b18fbb0b4a25ec1ae8527091609f410e936e802b18a488e400f86f225c4519400b801234ac5704009804609cc0178009002a21ac00580af009e015c00789850136399c0448071004609cc03580af1676013a038c06b01362b7a011c549001d005601184f100ae002400789850096026c0178093014e09cc0498015013601ac057804f00e22b7c58889471605024e0578015012621da053c24d04ce2f7a007c00f00d62c2a04dc00f00d62c2c02b80090c224382049c00900ae00bc450806f87fa019e63e8ea6801f003c0359032801f003c421806b005e015c0048e6700de024c053800b15f202bc02785cb0b9201ac02b802f0012026c027865f00460e745ea87651f8626745818cff004601ac278801500e23f5c7ee806711a2201445d82330a5902be0178057001201ac04d8db880df015c0178009013601ac2e18db9009d003e0178057073a00243a1806f0126029c5e9806b1cce002c00782fb15f236e4027865f16061c2c424801500e20ec444040a780d62b7a04dc78d1369024e035802f00ae00241ce88a117a62b7a007c02f00ae0024733839d001e21b44508bd31d6d003e035802f00ae0024733839d002a002c3a68bd5001e3be2048c0eb0bed01be035802f00ae00247338af9184e008a004c02f00de002400595e500de002400587491606015c017806f0012002c9ef80230eca0ff41ce94310e1a1d247724067802a01c47ee88c1220626e202bc067005e2ccc02b8067005e49941d48067005e22ac0488ca5004613c4025809281230e9c017408981c628f2039d0b51135019e0178e1900ce21b402bc057001501ae70c802e80cf01ac033806f9c3600ba033c06f00ce013c011801500e201cc0058f8114aa29745148c2680e701cc03780670db61aba039c02f00de5744033804f1616008c0088ade80df00bc308806f1726497402780670016197c00a928a80df019c308804f005e005403880731022002c7c0911e80cf01ac033806f158e1844017808900e6497457c4089805e50f476440738c22008c278802f236228742f281ed088101be30b802f00d601bc8388ace80df185c01788ad004613c400a807117a63b2480e8369236209cc6b390210852257a033c04f0046019c0448a5514521aec827406780ce00ba035c00900161d240358cca804701bc0118aaf00122852011c06f0122026c139801500e200bc3c580231f8a0e9caf28e8b001600245618a37027e261c275804f14a60dc4039409b805e1e2c7bc809a812301bc048802f0f2e386404dcb9b0c65024603780910136002c0378009002a01c4017800314a60e741668ace81372ccc017409184e6024404d8633144a029c08c8284813702440538119002a01c43a4800b001228846704091805e186c838802f0c3642b4319406f805e38641d386ed157900be017809114c200bc048806f002a01c4554903327ea51aa023c9d7024900be3a4800b001200540388091005e000c529402f805e15240178985002a1d2400583e5008d00be00a874900160244037809b0a0200bc023861108ce34fa023c09100de0054038800319e500be0178091002a002c984807100de37148b186110e9a011c527896d14ba28b45288a550832309c2678011108e171c69980f51fba3e6c1dc859b1739026e3a4800b00122a6c01780a719ca005404d4091805e00540388091015e1d2400580b30012029c6729446815f069c05740b3815e00bc315817d02b502be04881f7074202bc0598261022a0862059c0af002a01c43a4914908d6002c0598168815f07dc0258171012200540388209015e1d243c9800b178601145c68185153902be0b8809103ee02bc3f4804e84c30e840fb804b0f1a43945c240af874202bc205420980de00bc28e8eb510da002a0fbc1f70f1602441d094ff1c862e8411480a7271a08220fbc261009e07dc148838b0012002c3a4804f00de196c01790851d6e0b8a148c17104c2013c0fb85bd0122480c142c01500e233841394261812200bca7f807283ef1904a7f9159041105c604881f7014e013c0b8806f005e09843a4800b19ca002454d902b146d09860fb886b0c65086603780a7009e48545674209805e002c6728009002a511c03841f7a9fe21ac10481f70122376c56f889f031508260fb83a117a507de1d08115041207dc54e420980160244017874d116e05c40258bc30f26) (ReplayFast.packedGroup 6 0x1b162618dbd1a7a333c54e4001861e00020bec84702f9123e33a848e867b1df419e46c38b7a51ba1adc35b12651ad62e286548c83190436c46af8c8221da353c6410da91a8632086a08d37190434d454b8c82152a0b9c64102e51a7e32086d0809f4b1402740e781ce013a0b1c163009d15062a0804e8d0b1a1402746898d12013a0afc15f009d05960b2804e82d705ac02746878d0e013a29ec53d009d1a0e367804e8d031b1c027467f8d8a013a33ec6c3009d19ee341804e8cc71a04027465d8cfe013a32bc67d009d15162a2804e8a731b3402741ef8a72013a000c00103dd0cf61cc833c8ca3007c703463f83da0ea231ec65f17cd01562de80548c771e542114505873224b2086c629021903c628280f084e322bc138463980c21a9a2dcd0ab0b7118d63098df48c670b249b8446d891611b2318d275046506160c282e283f718840fd45538f12556229bc5530a6d17fe2de85fe8183018c7234027804e0302316c787139d047e1bc811e818b0e24062462b8f2a1b5a313c6ab134d188e453901a816f1e0c05b4133873204ca015c02b13d900a601489e8801b00ac006461f9836498220ec77b0839186e3c1911a8c2f183c3934611870a4dda2fdc01311e500f6453803c8bef1e3ca4945e58732379209ec777027916ce3ca95368b37560c04945898d2a3db22c3c4f1224d16165af95fa8af74eec104455fa786165a2abd4030599151e9b5828488134a840fb434da6d208ca17dc48b23d906261a682d6829f06cc8f84023809218bc204802282570da42218a4f06f628cc095810717a104ae2218aa9019346140164023848e01242af402180420de40118aa880ef01243c1812a8047110c010837900462a94123837b146600b40d19185153a46b40a785470a7d015e8a080c90a5d008e0108379004634dc54c402f8cae013a011c02106f2008c3ca8aa88047110c010837906f628cc8fb836905f6090c01180eb020e34643a181891551008e01083791552008c010844306f20dec5198369010a01247dd884d00ae0d82011c2fb0886090c03b802106f22aa4221802106f20dec51983691a0e2134551802f0045151e21f8003150111962a3804e85f700841bc837b14660da42218363155254dc8fb874301d6041c68c81898b4a26a454e8f33031218a454d402188860da4527837d145a119417d855714a20124010855f8f062f440958fad21e9155e527844305f634dc52e8ca114b62984284d1852ac5119622182472776153c221824708ca293a17dc2fb27760de42a7837908cb0df451680218042298217dc44306f20df4516810706d22f420a7c44306d20de40a795db1549053e221837906f628cc1b48d371532053c3148a9b05f6041c2f889a90b76329c4268a99005e053e3ca814f00460bee6838aa2831301243ca80cf0a4e02142618d791f75053e3ca9537009210242d78e0911460bec00b402188861e54a9b804927760da4010814f031210242d78e0911463e1c17dc58f0b1a20dc78095170dfe1f345dc4189888600849dd814f23ee295452c95f100921e546838a5b0a92294c2778f33098603ac29384650b2a38720a7c61d14aa18a452985bb149e18bc52c850912da046c2788443069621ac52f8f3317023d5c0548fb91a0e3f04268886f149a0c6445f88bb11e2239407e80cb2906053c2ec866d0a6d00860108a4f0a7e110c3ca95372776062452c91f702d229543e58d9b22e2294a095c2471a5a04ac5a28e02831306242218a4f06fa28b49dd83691a6e2944024862f08123e1c2d18a4f06fa28b43178049004214fc8848ead10e6293c5269309261610649e786590f6e1bfc38082fb038a20ec17984528313110c527837d145a4eec1b48d3714a20124317910908122d447c34021949e0df45168443031200841cbd1bf1836090c29741898312013c0b88a59149e14fc355916f11010086010818983122982010ca55149e0df451693bb009e28a435d8ca714a201243178e6109860084530418994be293c29f837d145a4eec2218369220e155c52a855f03120b6c5284189872e012470485af0c5e43c429486c50b0e163ca8b92970cae1c040c48065096e15866838a5a8abf295452c917114a60b6c0b4854914a1155e4b991f70a9f34dc52845499b3612e431489d10fd914fe532829106f22ab2297c10b07260d8a296c1ed109d148e41d883705fe0a6228eca7f266e21f2044d3c50111144ea898bff10a222541ba8a40801300247bb450180121dca275c00910d111ae004895a88cf0024431444780122fba221c0092a6511060049200886300245ec44218012221a205c00928e10fbe0048a0687cb00243bf43dd80123eaa1edc0090a250f5e0048e9c8777002486443b180123f921d6c0092ac10eae00492508753002477d43a7801255721d1c0092a190e860049384873b0024a094397801249ba1cac009265d0e46004935087170024740437180122c7a1b5c00924d10d56004929880f7002403d4327801231fa18ec0091dad0c26004863485f7002445942e780122bea171c00913410b5e0048aaa85ab002445c42d1801218e2166c00916250b0e00483ac854f002453e4299801222d2148c00916350a160048abe84fb002431e427380122b82133c0090c750986004863e849b0024749423380122b4210ec00914c508660048a468413))) (q (q (ReplayFast.packedGroup 6 0xa4201ac45305ae211c04c81f705ce1edc34f80930f1200d411989650cde0874114874100b3124c2ea4035813207dc04987b7184602640fb869f01261e2422982d7006a086416687b7043a0e441bb8baf044e016403284bb0e7101663df87c105ce08640e782e302ea236448b8058864b353c788858d00ad00d61928035046602640fb849510de165c186821d09fb13f43f7449585ce00d4119809903ee114c16b8291196608741868c9f0b2e197c2864325806a08cc04c81f7054e0c2c659821c839b15a4221403585ce1d1414880350cb604e201ac0990e8a0c9422982d703ee073401a8495108e175c05d82af06d20c84634821c892b104c8a08394839b211c0c1c55b0ba900d608d82d705ce1d2c3a4884705c61f24247895112a6253c0e68919123e175c2ea82f703061254228803506fd1d2642382e705c61d223a5c2e705c6104c1ca8ec5043a211c3a4d48b091d1d1622982d701320b9c3378c9f05ce19bc0fb821d11020f14ab24325864a1a7e34f821d01320a440fb86f598e6024a34fc291061a0dc2247c0532b110c96220827308a60b5c17382cd05c61f043df848f119223ac4b2866f091e046c10e8325054e0c5c0658d24864b19bc1c48847108a38ec2eb8881064a0872229c453054e0c2c10e842101322e9c0fb445388a61bd434f821c8e3f12ec6738e6c8deb0b3414887c1108e0b9c171830d061e0c442cb850d0cbe1aac37a85730c951bd64e282908d3f02640fb86619b7e024a229c09903ee21bc2cb830d0ba20872145c8470d56193204cc71d074602641b84231914a4dfa102c8a507da13148b9889b101a140a060c70d05160844118820481330b343dd87bd0e3a0e8c04c80c108a519163418539002d13164528f2888a71c3409243b98b7a04e2092cb6502710306166870d108e0b9c17183270272196c36c40998e3a024c1d182cd0f6e08cc04c88a510de165c0608125113637cc18283b908420c3410e921d070a01ca1dcc71d01260e8c04c87b7059a03040928233114a226c6f983050d2a04e4166870d0efa465c4248e2b0d3d0496437859702720f141fe821d061a1ef43dd870d05c607ac214919f054d030638e83a3012608cc04c886f0b2e04e419382cd0e1a0b9c3db8009098a03041e283fd043a0c3442487bd0f761c3417181250c9219142294125877a1e8c147812483d721242e483b919c60eda060c8a5059a226c6f98695060a030404280832bfe304480687950b610306452889b1be60c1434b886f0b2e04e438680c1010e07ac330838d00e51a7e2e182728cc34874788821d04e609be18690f883d742e423c8475074a07aa060c8a5113637cc18286950d2e21bc09c870d002e030413782730b86029c92991e084df183c3028603002e36a42698ea1142e141c35f889c81830c1445291970b6220f48ce8c6705d209bc06044c58e3a0e8c0498233013204e445287b7098a226c6f9830526563cb435344c58e3a0e8c0498233013204e434f800910de165c19388a5059a0b9c17187b7078a232c2c482850ca61a9c0df95ff038243b413182a708521c9c2624653860e4caa04cc71d0746026409c464f843a0a9c22188988c8f08240048d7c891318a45fe43b587e613da1d9c2d71a8e0b9a04cc71d074608cc04c837190de165a17ac21d005a0dc204cc2d708320b9c16687bd0f760b8c04c86ab0ffe20043ce879b05ea198446089b902aa194c42383be8133026438e83a311120b5c20c83af05ce1aac16687bd0f761c3417186470f5a114c146828f0cc2049446c83b50766245c38f8489050a4ebc10c81cf28fd191e16b841905ce1aac16687bd0e1a0b8c3d1864f1f4e1bd432383bf06360c642b946f585ce1aac16b84190c9e0ebc32686f51091026616b82cd0e3a024c1d187bd0f761c3417382e30f6e21bc19381390b2e106404c889b0cb237cc17a84530f46193c670864d054e1bd41db83c727ee0872327c8470c920efa229c7ad0c960a3c2e4804685eb1ffc400879b0c9e05540a98a0e81330b5c437859702720c9c17383c511221c7c7a284190f7a1eec171872711a20bd43ce809913a50bd63de82e30f76106439388d9122e1c342628285275e32dc10c852b039e1eb4229828d05e91c9e7d381532a4513163de870d0912211c18d83190ae61eb41da865289131eec3de88d511821c341db83b90f460a34147815513ae271c4dc8497098a122238fc2d70b2e10643de87bb0e1a0b8c10e830d0e3e3474931471f88320c341db9263136e0a3c2e489d68deb165c18c806a8db31b64299864a8ddb13447dc46d99092404418c89d6817f02fc01544cd8eee0da4880844285971c4c3fd84cc85431e24181822110720a8411382ca85430ba415046738ebe19cc3f08c4e82fb24ec5c083170ae605f236bc38d060e36a455b847a8dab357484a46d1863e0dec2af800314911b3e42880928d9b08cc13982e70cb6348a2bfc0790afd092e0858b3504963c3a363c30d06611b163bd94f2896f185460d910b002d0bae68b82eb1d8904ae527802108860dec519812b072e2a72095c021088604ac5528a4f06f628cc55486c506d217c43638a990f2a012469e862f0b5e43c42c784d71cfe545c25b930f021a448c9f744b7946616bc31780490f2a14a435d86cd00ca213425b876715451b360f1867b0e011b1e0958d371549) (ReplayFast.packedGroup 6 0x1edc25d88d705221a64349869e8e8b0ef42cb469f8d3e1b3679387408d3f189410c860d04e60a9c39a8307115e38d442086fd08f211f421a8369215e165a34cc4cd002209a43db86990d3e1b343a0c8af09fe1e241838cc500963044176827a8d9b12ec4578735060e33142a98c1105de393a34fc4bb0ee21a7c34785528d3f260c0ef88af0e060c1c79646998022133425d869791ae0a44349d16b0ca308742b4c3e90a2f000c2cb44cd84d200443db83a307ba024c3468cef10de04e4210841309aa392c2d690f904e6183448885e726b6163460d8c39101e38da209c13919de0a9c14c83fb8c1a18941cac27312b2086214cc68d114617a405d829901be0b2e31c8f4485330f14327426980221edc31082690746024c451868d19de16bc2f481971d4207ea134c0110ce6024a0c6d0f904e5059e6cd8789060e217439c40999a9e4bfc78840678f6e05da008c011012500d6256810103c209a200ec2472abd004604c81f700ce0a643db8011046600d4166818d003a09cc22081f70f6e05dc10e82e705c6059c14882558cde121a0b3c7770e7213148b9880d1dfe145c09c865b17e90076209877704660b9c88b82a70852165c1ca87390e7621bc148866f003a3e7425683e9059500763bb82410ab6315c00b830702ee030c12a825702ce139c9f982611956076c08483eb003a05120b3c1671ad60f0a1cac77705ce2e0c10282910cde14342de8c0883ab0c1c0ea84e4831b1edc0fb855b02ee08743bb823305ce0bec337839518ae063400b82a7027b04f41238113213d0e5617382e304e61104243418d85ce19bc18381f70f6e05dc10e877718ae005c3e082e311020f141e883e30b2e279421b8901195608641b69389031a0d4217dc30703ee1ddc14884c522e6229439c9599101a04e424982fb27e61b3214cc067013207dc3db8177043a1ddc00882d705320e5401682a70eb608bc4e0439585e60b5c0fb8177043a1d0c1199185101a208c26682a7072a110c1fd844f05220f141e3889b0d32165a266c2d705ce091c59884c3099a165c1d091ad06ce0864075894c899b10647a384ef0432068c139429985ae1edc04c81f70022019c0bb821d0eee00d41738569230a13344208299175a375c39c820f0ca2091c598848b007e167c1b38219082637e47a385968ca307dc3db82d702ee0874221832f078e0dc2266c1f702ee1ddc39c82fb099a2cc4153839506a208bc8d345698eee20ec39c82fb2af1156e3bb880f048a0bf43ae883b05f61ce2247c7891bad019e01a801101ce143404c81f7006a0044073820904660b9c166848f05ce019c148866f07ad123e09c8291012619bc4fa835481cf0b34233820880cf047409c4011813207dc00880670126039c2cb8291000627d410e442f8b2e0a444fb8081077b000c10e40e78126004404c81f7006a1edc07389f70ee20fa4154828318ae10d4165c771008e154c6eb898e85071dc415489f707d2040c14182a7008e0c1c2a98dd71bf6058406b826d0172104c21b80eb19be08bc1ac428387d23c9c3b8843319f6194406183c302ce05848c294f700ca55e42c087d881cf019c0498011013200d416680090a1a082414882e717023c2c2e185cb04e6197c1048881078a1c4c0fb82e30f6e27d43c4821d1cd22f244f288bb121207cc07382a905960ef414182190e72184c06984bb0bd256b405c43bd850a1dbc5c742cb8cbe1aac10482e302224b3c9e282a713f208642178284855312cc39c42838cbe1aac10482e3085e1b7c15381c508664cc2073c06300be154a033c86f002202640fb80670272039c2cb809903ee00d417382cd0506086435587f90e2621e40fb82e31702170c1398de31f8e0a14782848f056a0aa43d6864907790a0e5c085c304e6074c78380dd09760a0a157cdd504e5039e04c82af03ed019e10480390125011e3bb9284802302640fb82cd05ce0b5c073829100ce08640238209001204e4437859700220abe34a86970507154c049401180223e3c14240118e260b8c00882730c2622a48798765043a1d1c66382cb098613244ed8d4f054d011e033821901ce0a4404c81f7006a0b3443781030f6e011c6f9869501262eb43b882bf1112465a023c2d70b2e32cc10e83c70832040c14282e705c60c9c09c8283055e09cc73084c7076e3c143d182a9051e011a157c61303a6353c788810b1ec6034c2748dff06ae1a9a141c139064e0b5c2cb8cb3043a0f1c20c8103054e110c66d822f076e0dac1578283051e0e0430981d31ec6179c454923f01a50e0614282e705c609cc7e58f0513ad019e0738291013207dc17387b70ab608744378c7d00ce165c16a81f70ad20b5c20c81cf08a20f2c69483808ab7156c2cb80e708a5156e16b8fa905cd0e061718381056a123a033c0670d263d121c0c2d703ee15a47c440e785ae02640fb803505ce0b3417187b701261f043df869f0cb221ec32f867511aa23a448080e7039e0e0410e85690ab611421c0c2d705ce073c1bb845108320cd6286859681cf0b5c2e782cd03ee0864659821d0e82082438988490006165c9d98913066a0a9c10795f7042e07cc06980e707011d0610c8d9b10f20a644fb87711e4e1ce48cb84b3057e019412980dd03a6454a34fc093013207dc3db8c23092915a608d8c99015d156e64c8394892b0e44440445390de)) (q (ReplayFast.packedGroup 6 0x1edc15f83a308d2379c4518477094e57fc37b927c88ef46fc11986630b7a228c0fb86590e422d1c14244699bce228c2348017230a0be43784469894e1bdc1818c6a857f10ac05080110f6e11a46f38477008e005c0898de71146205c37982bf107a1bdc25342bf857e49ac39f44778142004416680830462082438986911bce198c32c886f0b2e08cc2de8233126a175c10e80bb1e8a4c42234c0a1085608cc32c813d00221edc14884690df611dc00b83d70742137c085821904860d7c95883870439137e1b382ed05be181437c86f7107911de050813d0cb2044c14883d707420d844408387072111a632c806300be1a84230c50d07ad10ae008868d0d1e1a2c2a983a284631dc4632413d8dae004409e82330462448c34683a30ce60a1432b8653115e1edc2d38559201a08242c790d1055d08c609e82330ca6004405087b708ee08c421c925308b611842d38cef246a0e8c2c58c450cc108c6008847703be0794457813d0466194c869828504624eac26f8139230a2ea410484158c1a0aba118c415002222bc118859704d2146a20ac2cd0f6e00441d1847703be10541048713027a08cc32988af21a60a14234842b0dfe210491a860d0eca1fdc280c95d04e510ae215801088ef194c00888af0e0a10ae2d386d6827b194c00888af01421edc09e842b11360a4428087050af2169c10e925308ee0da41c782190462280c2cb4501827a1edc00888af0856226c1d186530142077c20a8501087211843c48c108a37264c10e450183ca22bc2e785db0dfe146c28045db83ca22bc2d685da8857004405086590856198c6f386cd03ce0864837821d044a15da366c0110856379c18286630b7a028432c813d115e340c23e821d071e32b410c442b874604f400880a10f6e1b343c4842a8df7197433d80648d9b169c37d9253266110ae45790c48337149c2c790f0827b194c00880a10f6e10ac09e90410746066c28dd1bf071a1e24800869f009639f4032413d814210ac28d86cd0e9604f4632474b8d9a10ac3298011115e02843db91bf071a0c1c3a4d00100963eb460846cd8f12146e2158653002222bc3db83a303ee0ff446587b1043a16b40f386ff0432185406382850772349a215c5cf0ca6004445787b70dae169c21586cd07161c141d19381029e11a44658c2f09be146c2c5857088571edc00886d708561e2482083a2885722bc21545598022169c45787b7101a156441b877107451b5e00886d701411d166c3924f16611c560ef91848daf494c45786d68d9b22bc382838b08d23642329c01101421edc32946979b52306a329c8af0d2e22bc3294697a4a61b5a349c5a70b2220da330c8af0cc2494c2d3870508c21e2471a4661915e19840ef93308cc3005c2d393d30bb70194182924684631edc11880a1074600444578cdd0f120c1c2aecda91821133617f82ed107910563b88982824b329c14240a18142049428643bf8b4e19fc38242b5843a22bc153836d0f120c1c10c8e35086a3572092c0a1024a114a0c1c49b050905fe2d78d9082f72d5410e4125824a09cc04980450f1205fc1198665014200443db817b02ee156c62b8017092a05f63c488af060e077c61693c682f7024c022878902fe08cc33285bd01420ebc00882cd0f6e08240bd88af060e40046168c1107d24cd43a081e5124d05ee3e082a705c60b5c44083df179223d40be4125812601140bf8233059a0a9c3db812504121c4c6648c230439049635d82330cca16f415387b702ee0874185864b0f3e2122050c2cd03060a443df87c10842165c0bf8233054e0b8c214821703060a441d180930842165c0bf82a7059a049415a88490e321c6c3d08771085208cc17187b7077e0edc0bd887b0e722f2424988bb0142176a15ac125059a05d62108b81041104960c18291074604940088093115e05fc11982a70f6e16ec139867d02ea10546d784cd0f0e1bcc96082b4899b19f420a82a724da1e2415a446fa2d616b49ac42b58cfa165c21488af0e7613340f385530cba30b4017846908de374415a83430439133645794bd00ca0c14a0d883905de304220ac8af0ee2361c4c181df297a154a0bac01102fe08cc2dd82730cfa210c0c182910746049404984210b2e0b3417187b702ea19ec9e98bc90b5e26fc20a87711b0e260c936815f005d1056166828f054e10a40048415005e05441df44158a561eb2199c36d04310ad62cb81511715060e2cb82a7085204e4210817f04660b341718183042e0ad47cc418382fe08cc09c85bd0aba060a10bc5bd1e6a212438d87a113ae0efa092c125043a165c10b826980060a4210bc13902fe08cc2de8597024a087449a859705ae049410e83c7054e105421082cd0f420eda092c42102fe08cc33083a307ba04920fac67d0c0905fe0bf87b7099a308c049417f859a1edc00882a7099a09a4049833305220b5c10e839108860a9c18587c10e3a0b8c20f89c112263ecc0fa845102fe085c48089e486671a34677813907f6179c7f784bb032e154a134c093099a0044134833300c2018c8be433384d2133434989d10aa509a63db84cd0d26361c1348285054e0044306862504e6086434b86cd0d3e0cca366cc8504110cce42385c30cae17b405d833318ea0872199c36d0666083c366469f915e1c5234bc8af0e2a1a5a34cc74505211a4e26682690022) (ReplayFast.packedGroup 6 0x9d412f8bb7037a0d7a092c1f7005a08243db8011027a0e8c4518221007e028440b8143050a1da400482cd0e2604940618500828716bc3ca8836824b00b40508011074600fc00b80090f6e088445182cd03ee226c104813d05ae0a143b48125028621bc6f6414385820f141fa806502b206dc0ec81970432096c12e9064824b1edc008813d005a0e8c11088a3113607dc10482850ed2028401f881700120b341e2871305ae20f42d683f502b208643e88500807f00b40508011074600243db82211146226c0fb8209027a0b34041803f024a090c4518f45070e16b48ce835e824b090c3db8143050a228c092889b078a0b5c43781b78e26056410c852f0a01056610e8597061a3ffc11941438106228c44d85af233a056441e82ed0285056645185af233a020c44d82df0287050c09c86410c2a0d9c384810b231104963b4828505fa35c201fc0a100220e8c0168221027a1edc01f80c39146226c30689c90bce065c04a8c3903f616bc28594a6812b27240cb860d1146181c6de82cb201d00fe00883a3027200b410482730c82170c35d80d9024900b604a83a30936089c24d87b70022028404a83a30ee2032404180c3007e08840168d8702b227dc032841103b2335c25e41598f6e0044050813d012a0e8c3b8849b0192021416b8291007e020c061802d1b0e36c411082cd0822335c0ac86af0d0200bc0af84b1009d056611980850a1a10fc33283c302b206ec0db860b04e510460428db10eae176c21f84110785176e3578681005e057c6a881b906cd12f6154815c88db021408986cb0c1611b4381449b812a53741d14411836e0d9a01fc09507461edc01f8f2686731dc48c295791b2e1cc4809403f812a0e8c0508221027a00443db87711b0e00fc62b823102261b2c253860b067211b201fcd87007e122c598403f858a361c06484770ee200fc7ce8e3d00ca375c8a3403f810a38fc25e803f0673490c20883a106720d8223bc7710ce627dc1548f27058a38f447b824722a502560508221027a00443db88a311360afc04a823310de04e4175849b08ee3d142d6851b070e15661a28e050e0a396c320451b8672576a23bc0110f6e02541198139014204f411088a311360afc43782eb04e6170c2cb84770ce61d1223bc4770439126e00887b7012a08cc09c80a1027a0884451889b057e21bc17582730b86165c5ab80df28f208745d68477861a0be61ee884885d7183471585e7094e005c8c2823118ca093c7d2876311ce3fec1758dec812b1edc1108011114604f444d82bf01420f1416b80950b5a0fd47a2859705f2087423b8e0315ba00b223bc30d08ed0be610e830d05ae0be41b1847787263ffc10c42f98e8601ea04ac7b70442004445180a105f220f442091850eaa572c38281c101290be63db80111146088415f80a105fa005c17c81c1037e32e217cc705036206cc65c41438e0a1bfc8c4814319a90afe2d3880d0efa20da110c0110f6e0afc2d382211146379c17c880d24f90be600882210cc61a3411985bd1bce0b34104871310de165c17c8403126a087217cc7b70022028415f822104120b3417c8663027a19646f3868d046611dc35d82731146156443785bd092a0a840fb4495850a2d1c11944778e260a8c171837108c316f42ff86d885f30b34104871300220884331868d0466379c15182bf0cb21a94364851b03ee1eec2de82e308ed088600882bf01420e8c17c8209044219fc364849505c90be6406956284430e8c15f8087010a028400882cd0f6e082424a82f90cae448c17290d10c3e130c110876517550be600882cd014204f415f83a30412002417c86f9092a0a1438982910f82021c171823308c216f4424894b04e6137c24d87d10431137e0ff8cbb1801118609e865908c1125609e83a3014219641eb862d092a0a4217cc713052219643db83d705f209cc26f8285110218b41c844df92ba37543b2949d0df50be632c80850b4e0be41eb8559050a137c2864559810a2cbc085872089bf0b8c14887c1046619644ff83df8b7a1c4c424849b0baa07fc66384f518010be632b867305ca3c443068fde85cb0abc14242bf8cb204f405080110f6e0afc37586e70dd20b9432b868d0d16448c1d1854b0ce60a1417c84df04e60f7c32044df8ee21a8c79343df859a082400495ff106e1d946aa42f985220b5c1668c1b0d960be4118883d1082082400482e905da1d943898747193e130c10e8edd0c0e3b3c08842e580220afc37486eb0d4a196416682e30f6e08cc172867d18361b2c2de83df1bce0a8c17c883d1082461410487130f12137c0fb43df8f6e467409e83a305220f5cafc82e923bd0b961668011027a0b5c15f86a505ca08cc13985bb0cb20b8c1ef8de70a360a8c0fb83dd09bf1eec23b442b9f960a121efc2cd046604f416b80a102b20a42172c6590cc60f7a15fc42b057e137c28d829104e608cc32c813d05ae0284166815905c90f7e14882e597ce0cd20acc5bb05c61aec5f385970742327c10e8881078a0f7c5e488f52bf21934325879f109202b40ac819f0d7a005c10c82e5071204c41a1451b846609cc09e82d700220b3417186631bce21bc15185970d761064639821d061a17fc10b44df885608cc15f82730b76196400882cd05c60e8c0fb83dd0cc61eec3de86bb08ef21bc36c8596857f10ac09e80a10022))))) (q (q (q (ReplayFast.packedGroup 6 0x67414887b7058e209c0608613038e32241ee88b10c261da427c82091a9a27cc3228df4838f03742f78e390d110306220827306d2110c0ff813702ca047c10e830b060e097c17382850812125c24e819d05220b8c3db80c1038a07846a986e3191213e422383dd0d3a212446a85c703961caa060c44303fe04dc2048165033a08741b4830704be0a1414882e7023e0c2c22082c904e6125c24e82e30f6e046c225887f1cc234cc1f083e3038e03ec07c88d511a2322450088c3088e224c06088dc85931edc27a84f31a9a1b8c0e281c719120f7445842c7888607fc0b2819d05221edc13a8369088607fc09b8165043a0c1c12f819d05220a1420487b708fa11d42cc81c503b632241ee82c70592082416ec76911610b263be8c5729850b1e17382730882191c3be91851cd620fa0cec30716be22940ce425f80921e546a582c7050107fe08f9095066608720b2d2fd012504de0b2909505920d3409b80150a8d04de164834d023e05941b7909508860da416e87ed026e097c52c41378fba29943f680dd0f120c1c3db81ff1c721a242f685e90e6e12cc2728281048204dc23242dda5fa059216cc7ed03c20fac25242c9823e05941b7909508860da497e87b7060e1f74532887d0cde296443f83c52bf905960b2811f08860da410e836d01261f743f6829104320b24165c4350a2d0b260f083070f6e0b062398275878a21fa131c1090c3a2e920e4c30105924e4a0b2c16525fa072212fc05f25dd081e024878f0b4618bc6fb8ead1cb907260b28092833b10042cc41658f6e047c2218369060e1e243ee87ed0f96021c0b2821d05ce0db4138821882cb110c183811f06d242541b7827114b1021e223878908860c1c08f81c9212a0dbc532844303c2021c042836910fa21fc6788659078a0d340ce8473089238e40b241ff9a6e29720e4c21d05220db410c81e11c72071c29c8c5704120024389887d0f4e1964001852b005e05942cb41c784e621fc1e2832b07a234542cb887d0466059432c819c823f097c0e48547054e081c08f8a7f03fe29ec3c48443060e292c1b481c704ea000c69b8a6714ee10d421b9185107616048e841c7854e425422181db038a097c0e48547040e1b6c08f8a7b03fe071c13182af802e1e248c2855b0a4627dc2d841c784be081c36d81ff14f61e242218307055e29dc4068c571076071c73542af8392151c69b82a684eb29fc1838a4b08e60f1436d82a711024cdc0018d3714ce29dc4fb83e884c734dc53b425f840e0a9c08f81ff14f6425422187b70db629fc445851c840f0a9c08f8a7f03fe29ec2218307149642541b48a732bfa1a7c1f48206823f07fc53d878908860c1c0e482a71496425422583691f3e1f740c18e3504be29cc08f81e7049257f212fc6db1dfd097630c955284b732842044249915e232c20083ed16be41042d6927b233a57143d842239942151a103c00314cd07fe20481c90a8e3284153413b8bda04ec2f34101880204020e4c2a725fa0a9c84a81c903fe152452583690886081c3ee87b70a39081e2a485f704421e5435f8049060e0a041038cc5107622942d285ab14fe4b7c05b80652872078423983eb1abe299a0ffc443054e425411083690f2a0124183840903fe352a110c6bf0f2a0c1c17685b5101a02da0ffc0490f2a545c2d280b714ee341c15341a58f2a0c1c04385a5034a16d20f5c1db230907261538a7b036f425422186d5270234f46c486be8307229418390c70fc62d7c4658598829f1b4443e8a648133026400a80930143214497d8a6081331e3c59340158f1e0052016c02d012501c635d8460807f2cc43bb924f0e7100b60508011059a1edc09e8221005a00fc09a82910f82053c0388183013208ca0c1d1bf0ce6183482f84a71ec6180c88884ed0b4e1c0204cc2cd014204f4110802d041200fc3db8011026a0a440a787c100e202640f5833481330a443e080990b7a46fc10c871305c621240db84a70c06137c00b84dd030506de33282e30c2a0f7c1424099852219941eb843d076245fc1c84071826a0a4410482d706960b3417186a5183619f400480990466119c2de866521420f5c808864b087a01c4afc81ff05ba0ba4918876508b1026633e86c918361b2c339860d20be179c7b18c3901324ae412486af2476088c0e4414f805a1edc00880a1027a088401f813504120a443db814f0ce608cc0db81eb0b2d06de3168391036d053e14881eb029e165a0f5c7890006412410e414f84e60a14267814e836f0174286414f8a1e09ca09ac2cd04121c4c451889b10de165c09c8135036e08cc2de814f04e62124186821d129644bc142414f914604e4166889b10de04d40db82330b2e0f1416b91bf043207ac0a787050b5a3d14933821c829f228c37e9189029e57fc08982631e0107ae8df84a723121c0a0dbc8a3041219cc172860d012a46fc7b1940e826b04e410481350ce60a1415781598d92030a09ac13910de165c233830d18e6087201fc7b70022028409e8221005a0e8c01f8125043a228c44d83c5059a07dc3de87bb04121c4c16b82e310de04e42cb8419061a07aa092c8a310de52bc2d38087070e0d7c1b0813518224cac12c8124826b0e1c2d3825f04a61a4c092c2d90e0a1bfc09a8e04807f1edc11083a30022228c44d80a1005a00fc00b8817024a3d142d6883d106e) (q (ReplayFast.packedGroup 6 0x1654678823301f607dc141842e81f709cc17382e308820a140e5849d01f617e427a88b081f703ec43f83e107c606520c1c17b0315021e046817b02ca047c10e830b018207fc2218087108602dc1048b8103160b32043c1650492060c3c48086830703040d78443011a0a14421813708820b9c1398165043a0b8c0ff811f194e17d47e5820901f2201c22381830e3613ec04b8e691431021e124808d035e0b9c0bd844302ca0c1c06090ed107622940c5873b1dfe324409e8227010e0192124c17b011a062c1ee41af811a110c0b2836903fe1ebc0f3817b1aba0924148821d035e15a20e1c34f0ea106be457865d20960efc21a417b811a04dc22181ff018205940d7829110d6111c0c182730b8605ec08f418385222294435830707ba1c4c3c48cc50412361c0c18e35044200ec59141af826e110c08f808d043a07fc08d844b035e165c0e1825105ce197c13986bb0b860b8c35986271c7239a4354890b0f863cda128c16503fe110c1b487af078235720e1c08d023e08741858137031906be04683bc826f06bc2218165060e023406081ff06d204dc435829103d6070c3d78251246a16b432842518c3235743d783071016202456e86cb086e18dc3049359209638f4128881f04f1070e04681c3026d08de40282371999096e21b8caa83870b9c4358291038608720f5c3070efa0ad40a0cf2326ca3b6c45e4137835e059404680c103fe110c1b4813d04b60ad417381eb040a0a440a08269230a203c71c8109086e191409b426986d2110c0ff80c102ca06bc12d81eb02820ad4102808d05221df409e830704d210d4160426989d21d620a0c2b5040a1df418381db230a20ec0a085830d4e14320a0c77d230a20ec3ac8df509d23b6c0a082af00c6352a0f5c44303fe03040b2825b011a165c1348f2903d60b1a134c21d114a09a2163c11f011a0da422181ff0182059412d82b50efa111c0d78307043a0c2c7948841232e255423e91851e4215948258567038206e47838879005e0d3474a82fa856b1df41838d5d20aa09c48c28add179d096e04681af043a096c2cb800302ca023406081ff08860a4415a81e705ca0ae61248d5c856b0594221808d052222942cb8307018207fc1b482b508fa11d40ed8262856b0234173816508860a442238209001204f408f82e3078a04e40aac4290e261aac3938e0102aa04b2131c8a508b649ec224889b0a06467212dc08d08a602341048165088604f422381af050a0874060825b03ee006c15a82e684b71c4c16e41af88860594046821d018207fc1b481af0442134c17388a50522070c09e823b9c72085e0018334838721cc16341b783b6098a0d2c6290bcd05ae31291e70bcd057630c81b682af186460d825d176504de0b581c2811b4bf410b81a5023e0dbc0ae8a4d026e0b7c02e83c5018207fc2218369060e055c21a8cab230a005c1578245212e023427241578182110c18382df0efa203441d8581109a55e40ab4223a30a1d6210bc05d078a07fc22183690f5e4bf20d2c2df018207fc22180b725f9057697e82df018207fc22180b70a8e096c16f8443023e07fc1b7813714ca05741a6805d078a0da418395fd018202dc2a382230efa296433781a507a60c4c214896d055e32ac15c81b91b0e3bfc93688bd1b6a111c273887d0f7e321c10b802e844729643378a55109a13bc27a8d22834b203473a883a816f02dc04281a482bb0ebc09b82df00ba0f1406081ff08860da497e815d081208ec111415d860e57f43be89f702060aa46c385531bae078406e847324f60abc0de815d0bbe052209bd2fd023e0dbc22181ff00ba0f141b4813685cb229c9c9889b0602379a16fd2fd023e0dbc52e805d078a03040ff844306d20c1c42687650ed61d9c2a38409009208842fb85b52b5620ec0f085ab00c906de60d94b682af1d9408f836f018207fc221840914c21db43b383071076151c52e85a5016d017602e811f06de03040ff8443109a1d940ab82df081229843b681b70a8d0b7e31282a91bae057c0698a6508c617a211dc0490c52107405b4157823e0dbc52c815714ca213402e896d03fe21fc44081710cea14340c58d67149a111c0228a61085238044f28bc90a920edc48388f50a8e0a3414789490ed608ec7894157823e0dbc4b6813910d621bc2238d67149a3c342148e01076e05540ab8289051e1092164c22109a5057e34686250bce12ec725405da5fa0d3408f836f03fe110c1b4830700ba57f452c813727ba299209bc3072bfa296445293b108fa19640e28fe90271017608f836f0886017453288cb1a0a110c452811f06de0c1c06081ff030630bc2b28547194234dc2048d8714b901761a6811f06de01749ee8a5880bb0d3408f836f03fe110c36a88af03ce0924532805d110219641df84352096213408f836f088606dc2a388af01821d943b5876d21da297420491851b0e154c0af868124da00ba060c0c1088607fc0b2813708120da4183825f0445030622181ff02ca0674148821d0f6e030443f83d1034d0b1e2cb8f810315030609b83dd0182110c0ff8165033a0a4410e84090f6e072e43f83290e5d072633283be838f1da439440c186d207fc09b816508860c1c12f8493074e030445781e72bfa18940e4880300263b7c03240c186d2110c0ff813702ca0874183825f074e0b9c14284090926) (ReplayFast.packedGroup 6 0x3f617382cd0dea0f7401681f7054e0b5c171809d01fa09cc22095a7043221bc09c93af0842165c2e186b30be60a1466d8fa7025a130c629864681fb0b9c16682a705ae107c37a83dd005a0b8c04e91cb0432073c4378139064e10842cb906308a20f241e5812d13a6080a04ec09d028a049434a815106d221bc07e85890096072c0ff894503e21f9c11487c683e30da40f8884c83ff086c0ff41f18eca44042c341cb946a0df454c40fd86d2054404e814501fa04940e582590aea13c403081f1063e173c12842599c062f443c1835a84a309441be82539546341c5524251947e341c8a641cb8d2a064e13e825b12890516092869501fa05441b48a0b01be13dc10d85ed095e4dbc05c8193028a095c2cf41c3896a310a07ecb6f01fa02740e1837d1551070e07e8a4482e7546c554412586d23d141a1834101c2089403240fd8d1a0da445180fd1e8a0d0c44d80e116bd03f6346930110d604e4451815106d216b43f186390c1a03f42ac82bf024903f6451889b0a36049407e881705da3a6207ec83704d620f204ec1cb01be054427b8a0b058a37cc2028f45076a046c12881c301d60d2c18f821b06fe17b448d84af11b6027405c80fd033e05cc09c41cb82a20da4a0281cb1e8a0194070834283970da40a894051be6094c13481ca84a701841b48151280a37cc12881c301d6461c13b834110d6072c0fd827910de226c1b0836305aa52bc121825904a616ac87e427980c22d7c049427782a250146f98251038603ac1b4827904ee178c62e894484f33594049427787e6165c030836902a2086412881f7038603ac8c382090e1650146f98121039616240fd82e708821b8c2ca85710a5609cc07591870412086412d807d10d604e423f82cd005a1ae407887aa8397054412881f703960a140a88251038603ac8c382091baa04e2128d407045251840708e9f1e89070e1b4815104a250146f9826901c201942c481c304e509a61a185ed096a3d1212dc23f0d6d09460fb81c3039709cc0e58138845714f403e41cb82a20a140e580df009650146f9886f02a2072c1b4822b068221ac046820f059a00b4128811304920d7ca57844515ba0b843b1827f04121d945b44249845e092403d4251a30e0d8c104822f04931da4663422b82a2072c1b48f4528f208ac0ff807d0492461c1b18209045e1da4663831c8493044c124835f22fe08bc03d80170ed2331c2a182cc84930d74949844483ff08fc0ff82d28457178c2578945139a08fc0ffc36304ee06f4170844483970da41a28343058a0fcc7a284051be617a42f684af1a822734088928702e602e20a8c0af239206bc13981510387261c09c41af815e1ad40d781b882a303ac0a841b9823206e20a8c369015e072c35a80df035e070c08c82a70b2e0d0c1e28f451c021a540a885ed095e0d1410d80b883970fcc82d411986e6046453a41c385ae06e65f98aa2835f32cc05740cd83ce1894401406980d203320cace91148506360428d8a81571e6401682e30f4e02ac3d4416b88c20a24a544167846604ee6ef828480e304ec104877d02d6198c34682330b7a196403885af074e1752038c79902d60f740b3886f0b2e04ec1048de70fca0a8c34682330cc619644518837101a11a4171807104e505ae09d82091bce1f940234167827608246f387e5008e21bc331868d046616f4210879905f104ee6f3868d0466198c32c88a30e861c4c047813b0b5e059c43782a305c6165c21084610d4a1aec1398615094e3c3c7ef41678e26198c346816596ca08ca09dc7130cc61a3411985bd1092379c3f2886f050a1c4c331868d0466379c15186590f3200b417185970842118418686a50d7608741398403237e377c0fb822b0e7e42f41a3408f914608243cc802d007a0a14047868d1bce410411987e51bbe07dc43782a0811f023c3ee869f1c95023e14281f70ed21fe43cc802d0e262574394827309264dec1d3405d82ca0b9c049805d011e04ec0aad19f041104ee09c805d0d2a023c1c7881510de165c452806116be226c1fe821d061a21ac16687130319023e435805d059a04f4437859705c61a54452806116be226c1e28139054e023c104800902a9023e34a88a500c22d7c44d83fd010e21bc2cb821d078a023c2f680bb0d8d023e0308b5f0aca45ca02ec695114a01845af889b07fa0f14244816502d601741d2830702ce060c8b9877d011e159409d4183aa92213a0b5c06116be21ac45283071b52467c6828c1082cb1a5445381e702d504de2cb82cd005a1ea414687a705c604b4298806b07963f541f7411fa322180a07dc04519e20b9a060c27704f21e54025408da2aa01f2043c08d026e06bc22082e708860594183821d018207fc1b48087009202dc3ca82210b6a0b2441d88a50b2a16ac14880030b2e0fa437181c52b55021e043808d026e06bc220827302ca047c14280fb0fee060c40381950411060e07d87f7010e02340d7817b08860594183821d018207fc223813d030608243be91850f4e14ac0dc88a50522000c43f8597078a096a0dcc1db060e21048cb89550ace07040dc802e8307023407d87f7050a021c09b81af088209cc0ca811e81f702341428087026e06bc220827302ca03040ff811b023e110c0c180fb041200240cac4cf038617e207dc13d05ce0c1c10e830b08961df4262883b0522))) (q (q (ReplayFast.packedGroup 6 0x6066398086829b007c08c886f029a480c09c80010c6216f44288849015e3b4c7448d3c829b16bc451877b216e4de400b885106d202bc317804903ba34f40a695dd1b3104660c4811910a1050e1b98a6b0eda29d202bc131021646fc597805681b318543ba8142803f007c06c81810d9e024c2ba93f88303036400f86cf010e2ddc057417b85ae0ddc1cb821882b30e5c09841518cfa180a0a1c4e12a2103fe270950b18362d0206cc0d90c7d03760f6884c81b3024c00f885115520da42cd837d00462912061d0510431027e424939d16d50256340801680d716f4792401f80d2007a00ec7772ac6445c177801c80d3024c55483a90eca21442cd837918f2298202fc59b10a1007ea758092801f2d7c3468fef0bce064485f87090916206c3ac400190d6007c000800f02060824035821d05ae00b416680090e2621bc2cb830d00bd003e435801f00d6087416b802d059a21bc2cb830d001e0824004871300bf51dc3d388490c9204e2007c01f10de165c03582d70002003c09c805f06d226b40bd405f843a024c5d6820f197d003e00f82d710de165c20c806b043a0f1c18682cd001e11041b583b705120a3c1c0813880670c3c0c0400190de0004007806b0b9e007c16b821d0b2e0b9c01985f102723ea410c91f7010e017a000c86f006601ac0078139003e0b5c142821d03ee00041b4817b06ee08640d18613166a042c78782090986163435387690e1607046bd836480030a142e7806b0be2003c173805f0b2e0b5c1a582e70d56106410e830d0b9e3ea410c8613166a068c261820905563c1420b87690e163f0c000823880bf1aac16b8597083208741e382a70c9e3ea49468727013e01a420b80fe803f01ac007801e806721ac437800f00d604e40d2801f80422142007c0330d1a003c45180d913921834253809500be007c88887dd04620564381409593921a343bc81cf0b6e030c06e8b5e803f0364019800f003e017e306868d0bce272443788a3166a06d406e848b09da2d7c1758cee803f01ac34680d90c1a179c0078033094e272445188e72222012c00f848b1a121c2430f809500be33bc1168829105e090c13d40d9801e21bc03581510c4a036410187dd19de37b4ae0855281b304e431288a30d1a03642d7870903c607745af86410b22050a101c06b10d621bc09c81a500d607cc0ffc07510a107ce52d8ca114a10546007886b00661a3403581510fba33bc23b8145026907c65288a551baa29720e7c8a30d1a18840f941a5843a09cc2cb83dd04dd0546035886f10d6054410e82730b2e0f741868153a1f204e20a8c06b028b2144098c12b06fa4eda03bc39300ed003e3468033001e188403583d91fde179c255886f0262165c16b821d061a0f1c0a280dd01a601241c981fb047e51249634145843a02ec6028218826301aca98400f801e024a07cc7330e21003ea7580330d1a21bc007862528ae2d5c45485e701a6037439a84bb047e45f41068295026211140ee8dea801f01ac530800f10a101d61bc812a80671a3403581450c4a00cc0f888a310de03642d7870903c607745af8cef034a101c6e682bb058a12ac5ab932b107a034c50b820c80670514312811b00d6021c346815110d6228c43781391ace39040e782e305ae0a9c142821d059a165c019827303a603745af829919dd00ce1e386db0d764a3407c8cdb24c60edc228803302a601d41478289038a15cc3ff84cb1eba15f20e7c151028a1a340ff806b0c4a021c0e7806b0d1a074c043820314b63ce452841ff82a20514035886f0c4a1a340ff87dd28ae33bc2f38ded253e22a20ffc06b10de359c09c886b0c4a1a340ff85e9040721bc0358d67010e02ec06e8b5f19de0f1419841ff9ea643e452a415181260514312868d02a201ac04381cf9ae622a20a2c68d028a18840e788a303e716bc8218709032217a20e7d5130125065e02f840e828b07c40cb81cf028a04e20cbc8a30d1a01ac4e4860d0c7207cc3ee889b032e38f48218c4d175a169c69041f38c1a1a342f388a311ce122c48841f18126073e03581cb810e21420a8c06b02a1070e043884e82a3021c04e4145872a0a9a09bc95904e5049e5818a93162229ec4a38ade824b1decaeb40fd8d561b72076c5650b7102761d6885480d701ac04e885080d721ac03580fd280a37ca035c06b16de03b404940f1928a0192076c21900d600b416680fd05ae0274451886f0272165c20c80b1078a3d142018405111e16b431c88fb0e3e183414283dd04e6261c73084cb098e03c422787a905e6360a058ccef16be0384999406b81fa01ac06f84f709fa074c7a2827303860a1409381f680d7024c0928def07ba13c417382d70432073c171809d10de165c09c8327083201ac13985c31f4e15546f886e31f120ab422a406b85ae165c20c82cd005a0b8c715860f001217a42fe8e8708a21e9c05d81f305460f2c299857300d604dc18d85cb01da02c2092c2e705ae086404e8125078a0fcc7c48596824f191c07e81390ec2261a092c12503ee03f414282e705ae08640e7809d266602ec166838704920d8c0758126824b326407ec86b01260a9c07e813907f643745af841281fb1bd41ee80fd0d0e049413990f910de1082092c0fd1be6100c37a83dd005a07dc092897709261cbc1078d00824b0b5c17380fd0d0e1aac32c8d470431) (ReplayFast.packedGroup 6 0xf6c581886b023e037456f8b110e1a049c7978ace824f09943c1841a823f068c06e411d8156028406e8d052bad03e608588df036e27bc1fb40ed86f6290a06cca3706f6294a056c001071a183c4e682d3032e3c22055c0012a0e072c04ec04129d5022e05d85e480ab1a5c000401180220154045886b027200041c68acf16222c2c1ed811c811704e402a886b10de004456785bd14f62c44585943315250046000801119ba02740008011027221bc02a80d901160c7c0438dcb159e16f44298765239e3bd405d80c7148a186412e93c522e9022e0458010813b00040088cdd002204e44378a7b15be2a4c045836f10a61d946a28b7d1cc1022e530817701160002008c86b1606004402a8acf07720272008cb0300aa2b3c09c886f0b7a0044549409d813a2c42051ca530b76295204ec0012aae0e341ed40558002229c346809d07b2015430688d322fa2f8c9d44055800202741ec8055027233743f4409d80aa0004453868d013a272430684a7014602ac05685b71b52005a056c60d0bce234c07686ff0e121b240f38c39189902ae30689c90d1a0004afa857701c22084acb40a38c1a129c4e4868d000221ac0b69253002e093c9c391bb014616245c88e4b1bfa403a051c00102da494c30684a7002e093c8dd93871392229c469900f06cd0276435809d00aa04e45818b1115be0604585409d80aa04e40008adf0d763614037c0eb234101563468001114e015430685e700de0f6425d88d317c6392a037c05500de021c296868d0c1a179c00088a7013a079c38491e70b72141c28c811e813b021c4e480a30d9644ac5c8809c814705b43068dc1195101be34680550c1a0004afa80579042020202ac001114e21bc02a886b027221bc093405580aa021c6b3805714f62a4c56f96031489015e000815f0c4a03e43f5405580de000200fc38719d10046588954514f500064358055003e000409c8057002208cc17386ab0146082400480ab06e1028e11985bd05ce196c3ee80591b0d01c633682b680ab007c0088055109a21443b28c790041015609c8011003e000438e806910a2155c2de80550d56196c7638135109901a654d8b2914d901560388aa08023007c03482e7000208cc09c82cd03ee0f7400882d70146196c2de86ab059a0b8c10480091702377c1458055015a3af42ea8b2129521ab436e8499059e080414383ee8147000400f82e7046607dc0b2865b0b7a1aac1718743014608746568219034609cc7dc815b207a3c6c24240a3803e0b9c00082330cb616f435581f7063e01544248ebd1e36175c32583b30145059632d85bd0d560b5c17182a719c2277c2eb88f920221ab40bc414d80662122035c4d11386230c14687fd12723342034c01f0002053409c806912f22a6c5508aa7154620d42de884d19421c3442883690042015442485d500d644f4808864b0dba1b7c39183f30a6216740d08a81127a274c09640698272053400f800100d22bcc5648b010cb621342de85d5026b192c36e84830a6213e429b406980ae04d4683885119422c241b4855700d22aea09ac00100ae053409c8165183216f438681350cb62144650837900aa21242eb806b0c96028e36e80a30a62167406588ed128504d600f8139183255b451e816b14e6091c09a839306c6579c56b416b86e609320b2c521183232845948a37155e29b41c98068829b007c09c86ab2ada04e4355801f0d762b5c5508b2914e604d660c81a3147901c65948a7280d3091c362405781262aa402b8069003e3064585884d148a2144a8f81cd0aea0082034c0dd00af01a4554885129d630641b98a7b00ee291200fc86b00ae0b3400f8071005a0004119814d114621bc2cb81650412002409c80ab0d4a1aec139937d050a377c0fb87dd026902ae2de82cd0e2600b4171816b1092199c18c831b0155059602b886f0b2e007c1668071000208cc0a688a3027216f40cd831f039e05940c481f70fba2eb46c3833911360b1423681d9080d06263bc8285093e068c061416580ae0b5c1e3830d000208cc2de8419003e09cc35d818903ee1f746c3849302ca1c6c38c85d9076e17fc14480268337015c0a6801f2bb208720bac849273a1cba0b4c767147d015e435805682570c44015939d0e59015e00f88a302561f7409c814d02d205d40cd884d10a201d42bd80570ed629420cdc84d10a21d940988075033607c20bac01f18e604aa0b4cc73020e2142095c14d003e05d409c816915462a943b381dd0256214a0eecaa5154e000454d85bd1546228c0c08a9d1bd20da40ee8aa5154637a41b4876700022a6c9018a99093e12a20c0c7670ff237a41b495e7179505a60ba818102d1080e2d987d0830305d40a68181003d077619b85af0c2a129c65e84710e1245fc446919c834b3b141c4824a830330644269549018a0452072c0e5159505a642881690af505d60a68175030106263868934830321441b4813100ea008c0f94175803e57640a6410786d204c45e8810701910536435814d000208cc00f82cd031221bc0c081390b7a05d445187dd00e2226c1e2886f0b2e2eb4639820f0bc208720c4c14d000221bc210813907ba05920a6c01f034a0534071c0e310a20dcc0c4414d829a007c0d289210231073e6f68e26836b443452d414d90d605320cdc5af0de60124317819a829b007c0a681a590a2)) (q (ReplayFast.packedGroup 6 0x117c41681df16be467485c40a182721aec2e1886b0022023c02e80991ace2124050870d1ca9028653c8d2b1485026600088a50141023e008805d00e6021c428805480e7000445283fd07322f044c9845f10de06cc5af826300020c1c4528795185e0b24465807280bb01540008011001e0e3402e809910d602ac90180ad007a552409c80e5011e2bfc5478ab9016200041fe9430816303940f8830d01dd02b600880ab10d601740008055060e22940078139011e2bfc57a8acb15b6483432d8ca1157220cc3ca80eb13de30440ce82d117e902ae8cf8000811f015409c8d050e8621ac008809900020e3402a8307114a003c04783fd1a064ed45af855c811f1d0c047409980020e341f6843318cd0176000838d00aa0044183800f10d621bc09c919f2406017401e868d09aa4eac05681f101560262056c00107fa02c2055c25b2a92480c0f8822d018208bc726942104de4dd202ec001002221ac8cf920302720e344378055001e01740478a5d01332b6c1378a8e811f317c90185c3011e060452d89351519023e6838b0080ab21ac1ee8055011e0262050c1e7057213fa04cc00f04e608cc2dd886f014d023e02a82330022000443583dd03ee0554000838d001e09cc2dd801110d60b3418388a50ff235f41428795185e232c633847d0866494c42485971c6a0c345af845f0439015643583dd001e09cc43781390b86029c000801110de165c43583dd071a467c047805d043a0c3402a405d80020c1c45283fd243a02043f1807280ab003c0a98272807309cc1858f2f0465003e0008011114a0c1c02a800f0fba1e2443590c70076011c0b5803902c9011e00088a50fba1c5a01cc01100aa003c01d87890fba000486388a5060e38d46628039230a011c77f8101014100ee00088a50f1221ac3ee8cc50076026202ac001114a0ff41cc8993178221bc22f81b316be0d0c44d8341044a379c49580b500820694131400f8022003c02a812d00ba000418388a5033a184c1d2816b0156092c000861301560d5c09c886f114a49ec35382630c0611f461c88911e0d02ae00088a508ea11ec46588911e0e074c2b2812f107a407c638405d80ba0004008812d114a003c18380ab015a04a2055c1cb00bb0004008812d10de229402a83070156067430983a500ba05ac465847d18ce076c12582628157000400888a5025a21ac0078009060e02ac07a80ad815a1e549298e79237103d6000801100aa04b4452886b001e082400480ab071a04f40fb9203060e0a143b48bcb02be01cc23e8c67216a1f945af819106ba03d4a1680c082bf00042008891201e17b424987288157086410e886f0b2e0c3404382a720c602aa096c001002222940af819d025a05ae07c82c882bf057c09c416580020c1c3ca88a5185e232c2698c11113657fc177953c82bf0044096886b00020c1c3ca88a5185e232c278800f02be1484007920300aa00440008307114a16f40b2838d10de11f40e289ab0d56540a0b2c5bd010e070c0da816515e6336451f41658ece2bd453b80251481057e02a821d04660b9c66c8218825b21ac00780110002049c094d5491099049e90181f7050a08cc09e82090ed2326a08fca5b1a0e297202ac00f00020044452803d024e047c346860d13924eac2f3812900aa322c5d441299222063461c41278002079c0ce83a50c32188c80a8e4a823f04e4007801110d6023c08f8ac9159603646f4411f81de0004437803d011e552408f80ed0abe0c3418d831914b625b45288a5d1bbe1eec3de85bd1756132445d88d10cce2d1a08fc001007a060c04740ef8b7a2caa076c0ed14bd02660008307114a0ffc60890c705de16b4465934f1c95023e000808f059900d60ef843b08f5003e0008011060e22943be800f013238ac4f98c570566005c3fb819f006a18d40e093d0806b1df4000911b006a072c055c087027221bc00082e3043a04f416683dd0432165c661812c8133003c008877d00020c1c4528099006e138461788cb0142461441f950b2671028663d8f2d081500960638cad0cda19c42ec938904261f6c01280ef0251026604c801100020c1c3be811f039502660008011060e1df408f8087001e00d40fb821d074e04f41ee82a70132067410280a081330b9c119821919b204e2007c0110efa0004452803d01321a34306800f0fe902660088001060e1df401e811f010e02ac04c8ac91e722aba04cc011000200f40af83070efa047c043812714ea28fc52d886f151a10a40088001007a1df404c8eb2824f02ac008815f00020c1c3be803d023e00d4093813882bf00040ce83a5056904d621a847881334e241178098824f16f4093813514a22d545354135810e3ce2093cf530e1a2aec3b681948157000400883070efa00f408f803503ee0e9c1ee80aa823f0e340d1804b192502ae0008011006a04f401e8087054e21bc050c59708521df4759822f0e5e026610781d4806b000445288070f9a3ca200ec1231a890046049800100220ff465a80aa802304e405080ab0022000404c8af914c22b3c35585bd0cb600d458881cb071e0f6c5c08b0b133a1c7400e811d890e2b7a01ac0a1015600043e9884d10a2021c01a8cdd2a8100d600085f70f1e01246eb8739006a12b49b7409980020284055809904ca072a050c0ab0002541c2e880a081570004055811d071e) (ReplayFast.packedGroup 6 0x3341f440ff8c1a054207dc62100324af44054025915e202c41b88390b4e009207acc1b0c05030e3db8141008902b63be87b7008a201c82a40ab8efa18842d7956b1a8603fc5c8810f230901560f28054813f062c022402585fe005a008c011004a024a037c0031525009603781ff004901be008863f00de0044a75406f813e2142013c001163100965308011804e0004012808700de0a44119801105ce19bc10e81f70156082407a8285018602b410c899f06a902b600082910cde02b207ac0ab00de08240088025010e0b9c11981f7018603e410e821919b2062c000829101df19bc5ee40c380020a4417382e3016f272c13940ab804a021c0078025013f186c0434025804a009e000806f05ae00441738291043a259411940258002004403782e70466009414282910cde08740fb809f04121da46ef8b470b7e009c055409f8002004403782e7046600941d382910cde087404f80b7074a030c6b181ea818700045ee8290816f0004142829104660b9c33781f7043202b60638f3a813f000414882e7134609ca012c06f0466004400080b709e20a44173866f043a1e54183809f054e009410c8221015a012435f83a50b6a289c41d8d4b047a50e48a1859527ce0714372402583ee0b9c06380250157000414882e70cde22041f08b5903ee428c055409f80020a440fb821d05ce02dc337809f0186086407c82730b7633c439185d48187000414882e70cde336444083d10669027e0fb82e7013e18ac10c8cd90316030a05bc00105220b9c337861b054e02dc10c80e501d3424c5ee40e58882419c13940b78c3602b405b40c3800203ec148406f80222144010808700de04a4007c00f0186012a064c00119422b02061c247019210ec8d6406f80020044428802100de294c5698b5b0133000c542406f800221440438011004201bc58391f915e6296c058837b147e18ac56c8af3132247ec243406f8022214401080870c36024442880110042021c037861b06f6026407c80b5aa76290204cc851002201bc01080870c3602640588d070cde2b6c2dd9090816319bc19093c08133341c57a40918002341c587406f823e01bc8d7808680df2964010808714aa01bc7a7408f915e0262039c307003222bc1c680350182090c4b38a16804722bc219900100320c1c1c68c8d0bf600d44628a168023008c0fb801104121c2c119821d00e60a141d38769011e021c19685bb0b7a09cc33e91bf04320ddc16b818b024d023e00082090ed21c2c14882e3011e17042df809116d6084446180b1042602ac33b88d4816319e42ee409180020a4404785bf0ed2377c013c7c50f86174c013408f8ed2023a039c01100460824119821d03ee01cc1b4808701223ae42dd85bd04e6185433e84a702a207d478784d909ba0864088801706ee3e8c21c82d6814310cc2cb4091800208cc148830d0642016c19a40738122008c00881f70466028403940ad860e0e9412f40a1846602840008233043a0a44056839110fe1c9419740ad915e40043db8cf510fa19f432c937c81430824385839c8123000401181f7043a0a4481f80010046087418582a706220c3c42381f704660a445ac802b0122080c061409180020a441198b5906220c3c42381f7046600ac2ec827306160a9c42382330176031c10c862f009234f41c9814b09860242039c20903ee01cc05040ab8b8200ac2ee40a18002087414880a100020a4438584a1043a2d641718eb90b8216fc46a85d3118502863e283e10426411a039c00103ee08243858291043a211c039409f800209cc2dd82090e160a44039c5d3109240fc5ac812a80bb042c4f787d08073294c02e80d8804700440948011004600e457f80732a7500e60088039025102660f391e50fa1023e385809e8073008c01c807390a2017603a93811a7a1afc6c48d5c8073008c008884d0ece316a011c11f002300441198039004631b41d380010c320a443be88cd020a07d402cc6651f99008e0008011046609cc2dd821d03ee0a4401c80230062021c153830b00b20b5c5928b551f6640f4387821300a2009a02cc0010efa08741488307074a357413882ca808f19640e4402380220f74016823304e616ec10e81f70072008c1d38174804709cc2dd802316aa0a9a008c04710a201d4008808680470e4c01140478072296c42688510eda0da452880870047186c011403d8eda2aba01cc001007a0a4410e82330432031c01c880700620a9c48982d7115e3ca43db8873075500e6000803d043208cc016821d00720a4402c80c7008d01663bd84e10c2a16bc0a88e0d0b7a199402c40478d8614341d5403d839600e401e87792a7225c46508a34807b00e43bc81f2807300f4023821d0466086413982a71a620b5c01c880700320e9c5f5405587d604d201cc3dd0071011e0e5803d800200440a282d705220874119821928ba165c5a1803b90e600b2008c8af060e0e3401a80c8801f0c1c3be8c9480030044007803b00aa0004008800f0fba1e248638dd7114a21ac1838e35198a04e40238073185e00f4465854b11360594487869b01d246148da818f18f602e202ac0010022003c3ee8789218e22941838e35071a494c23a8c91119500f600088a5033a0b22007c86f00ba00440478001007a026402580ab010e003c02a80a115b23ce455840ab800222941fe8bc11326)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2407d8a5d0406003c02582611f5a1914301860502264962007c005010e00842868369060e040c3c480cd00aa044c0c58111095a003c2a09253002e415c121952f0e720a7c40c82f0820708fc7df405580aa191430540fb80da14340e48004819b136426e925325d902660028021010e04ac0e4406d800a0084043806d14ba18ac2a7406d800a021c010899f0216015404183690c56022403681f10cbe02640d08a8e8133000c0db408993fa0c1c3c4810b0c8a182c77e92530b1e138c2c0883b0fda058c044408582261a9a041c11f0022020c002837b0169020e0028021010e0da440a4055804227bc043403f8cbe2b1a007c4d91ce500160078005007e07d2007c005010607d400788510306087410c8233204609ca007c00f03b6085c07d400f800a07d4007803f90a2060c10e82d7214208ca007c1db019a07d400280fb042621440c18233027a33d2003c09914a50016007800501f603344fb808303b6154c34780072a26087416b821904e634c4153400f81f6020c06681db001e015421f8085020627dc3b88553183e091c01f868f03b20d9c0df895680ab03ec28480cc801f03340fa8031039d001607d81db000a05f4097400581f60334081808303b607d40029185115e27dc3b8800f060e154c794883f0f6e169c02a846b038500168c287710eb200142c68640800b18940f388af084e074400285a70afe506a041c15701f6076c066823102ba08ec041823910a20a9c0c1821d05ae0864a218232847310fc88b415781f6076c066823102ba08ec0418851043a08e42cb408381061dc46368156847708f407d415d8ee2315c081860d2aa608f404186cb094e0574302804b0586238408740058ee23c9c0029112846303ec06681db046208f411d8851046608640c1821d140605f42cb423b8476020c3b88157a39e055a11ec771267508c63b88c571c221834457877103be1b2c3818605224600140de941a819b04bc428821d019a0b5c43981dd83ba060a066c851043a060c09781f503b603ec0668273046208cc3328d25018e085c10c4231825e076c07d817d0ce608c2066c1db10a2087409781f501f6033411982170432081e063817f80b6060a066c0fb03b607d4097817f0199078e3c385af0c5e02cc69e80490726163c2d4951700ca078c1034231915e1a7c439830707d208f434781e5274e08c211ec69f0fda0194113874084630c1c3c4869f115e005c2a985a71cf24f4a0e6c53500b5033630688af0f120334183823118de3d8c2f4805509da31320bfc17f0c2a19cc457869f060e00640e681e52b36015211dc1df115e16bc36586150e0d08e6119818314060862118d123060a1a3c3f682a9108238d437484ed21a108b63328be682ff18542d788af21861bfc0f28c1b0fda0bfc0bf4221848a517a10bc8af0d3e0fa427f42138ee212343e58d8f089902ce2d780b2804b22bc3c48307006a0092003c007091e42ca108c8af077e494c23d40258f960092107c1830cbe0d52106c7b71c7106ae16b81ab005a21f204cc09902d508163328caf13fd07c60f881648407385c2a741f19a6e05520eac003151e06de69b8a8282c310cc1c6878905b2375c154936f01a602e439c81610976154a095c433071a1e244cf89cd18960b4c43982a9057a1fb41f593311c3e0f0a07dc0fb03aa1d94428821d025606dc0c182d7054e08340ee41b790a2060c10e812b040a0b5a095c1db10a20044457919f054e07c42cb80cd02560e540fa4127942e080a07dc85103aa08740fb8183036e0a9c18580fb05ae3ecc3928b4281f721440c1821d03aa0824001859703b600440fb8769050a1c2c17180190fee03ec16681270a1903ee80087b7030625fc07d41b783b6004442881d503ee08243b482850eca08740c181eb0b2e06dc011c6210045083681389c0840b00c40eec02d1685033e2d787950092033c0868ead27dd04ae008816d086a18343be919f01560334aa981dd02561814345868f097e403c2f541dd8efa0c1c60d8c830b5a537a095cc6f0e061bfc0f281df0b5a005c1f48065052e04aa07ac0f50866077427192ec84070c1c1c69253126e03041b28475006a045c8a141f590a207ce0c18217043907560ea801110a2076c0fb85cf043a0b8c36d818306460b320dbc391043a000c0db8597007721cc166401b8076006a0f8c851043a07ae001818283bb2e8c6d4946483b7214417381d5005a076c428801b0305076e42883ab03050756439812f90a204ba0e9c3070efa030a000c0010d85053e000814e839f000435741cd80021a820e4c0010da10716000853e835700040d54171800205c20e1c00109d506de0008430836b00049b041b380020f5a0d2c0012529068e000954e83430004abb419f800252e20cec0010745066e000920e832f0004926419580024bda0c8c00120b1063e00089a4831b000458a4189800229fa0c1c001052106060008aac82f300045324175800229220b5c00115a505960008b0e82bf000457e415580022b020a9c00115c50536000840c829700043f9414580022c1a0a0c001152d04e600082e7043a0a4409a802d047504d6439812f80021a62096c7c50f6504ae1e1898b0c09049e02289c517ba13ec3d3866911aa14cc321814c8067134401941018f8a21fc158872a819b22bc06640f58c1a36a407a40cd89fe) (ReplayFast.packedGroup 6 0x28e5bb800281432d2c0014099a3aa000a04bc5c50005023e6158002811331e400140879846000a042cc990005020e518800280c3000c457838500c2079433d9083077e494a03dc571045617b203ac9f5000501ce18d88ba80e31884282406f800615e44578385006a1edc022880b107901ae0b280559a0e0512023d1f9250500ee57a93e1271d00e62a28592806722bc001860d21ba129c019925308721b24637925b17521a2c10f92268067000c2bc83850c1a43749c3908300c620845d484cd1835009e00182250436448c078402580060c1c48a83990c1a4e6c4c98c030b5a1a2c410893f03be31bc91a8a170181008e2898002804302043428f6c802b000c06f91cb0d121a142f24013863e000a002c6690cd623444eb80128007000c049800314c200140ff401391de0a4a002c003000a024a008ce3910fa1994563400590a2021c002884d0eca446a003c615019a0542002c00314c20014428808706f629140038199001900160018a61000a000c1e740058396000c530800315f20014008899f000e076c001800d0e3a00545ad80b10cde000c4ce920b02390046001806e801b5504426400780060372002c0270007001404380030e86001c0e2800d043a0b5c17a8377100e461403d8219005a46b421f800f971a165a006c005000e021c0838002800f0014043919f000700140438369000e004c10e800304320ddc16b8307115e0034012869f0f121d2445787ed0346079492980a508f9003600380130006003c139820903ee1c2c0068285026a191a006c011043a001410c837705ae22bc1838273010e006431087950046157c186800d118a43e432b400d800a0da44578087060e00d40934003801e004c139821d000e003416b80210066000c119403383ba1e243e582a9091e1cec069822722f100860098005001e09cc0038087002207dc01982850c8e004c104800f04e608740fb81a70e160c3487c818a80070b8c0c18003040a0cd2009c007001e001404383690026297452a8055026200ec0129107000a0da40438131060e22bc34f8021004a03b40bc82db14a219cc80080390f6e1fb40d1814f03ca011c92940558026003c52e8007000a021c01d81e30a9d00ee009811e806718940598795021a1a3c067400d801a001a009c007000a0dec03a800d1482001403a800d115e0c1c043836900261a7c0e48021886607f2009c00506f601d40068011147e173c3b3837b12d205d436d81c9064655c2006c8af060e00140438d5d09fe079c92980a50b4e1e2400886252b361c240099234800f04e40038a5d0a9e0014007800714ba00346838a5b00421e245168a5514b257c40bc896d006612e47d89107007601544cb850c80ab001452c81210dbe05c4286403b800a1e2425c8fb101da157c01d85c300aa1a2434287ed035a019202ac713000a0da4043830702061e247b38d5900aa130c28a8e250ea1015625c8d9b0f6e1fb43d3919901ad00ee3898f57170217d42f986c101520c640908c1700d500ce52a8a592be205e416880d90cde2fd2006c54f1a0e296c52c854909e22954af88179000a0da40518a531eae19bc4d18d250bea120429b80bb01d61b4c3704007801e00141bd803b000e28e451e8a41010a1ac4002837b12d205d400680ed039239a427d809711aa00cc2e1850c80672e0401985f2801b1ac4002837b12d205d438e87cb1b36023c06c4007807600140078021010e01cc003805516b602240cd815302ca05540d28ca6800f0014043800f004200ec04186bf045e13c4039871d000e066c0a9815f02ca05ac0cb818d034a1c4c5c08751061e0c84188807109a200342ec4007800a021c010803b001e020c039800716b60226044850c800f00ec38e8005001e0264002800700062a2c548922301622e02041c0730e3a020c0cd815302be21cc0b5818f0282062c186865b090d020e03980828133265457a8adb15964834047c0b104a9020e4398082811330ec0e6408380061c744ba8a8715164bac54281950162121a039c1610a9201560ea81f0807700141bd8021010e004409480b50f2a106a007c005010e003c01d821d02f60874002808706d222bc0478219060e00d402a87890d3e040c0398083009608cc7d68e7d018e306c00b806502fe169c37d93d280ab08740c1800506d2021c047801101ea000c2af403b801e001404383690076023c02a8a5d0ac201cc2a74055800a0da4007803b010e023c1bd8a4100aa01cc042cd37146901ce2d786152002033403987370a3d020e3c48673017a187a02ac005001e00ec0438369011e004407a81c880770564043400f800a021c007821d0076015410c837705ae020c042812b040e2d6a042c00f05ce01541078083800a087428681eb0abd015601d800f05ce08740c18005010e015404182d70c7a069c0ee408385ce060c4cf8f810b2d0156173818306d20c94119866f03560154044403b801e0b9c10e8005010e0da400881f7064a08641bb82d703e6020c0428285041e453c124803a810b1e54066860f0c2e2de430185a50109020e97681eb014101b6066860f0c0636a43224055821627ba007c005010601b4007805502f2296452e8a2d02e21aac69b8a511c2e036402d81230dbd0156007800500da020c1bd817512d202640e680d8801f00141b48087010601b401083070206)) (q (ReplayFast.packedGroup 6 0x24546ae87af22d616b472b9441230a07041c54065807603cc4288369009e004404c806500e60204086827d013601e43378bdd10fa1edc06b409b800603cc06980451c7203b43428944810300ec032885106d2026400880810612026c079800300e601144288369033e2f7406c8db723f1026e00183070efa035c64480db03c21f540a488132b45020601d80f300ca01cc069804500f7000c13a921c80cb000c01d80f3002202644288369008202e4086801505a201ec403806480f7214404c810d017203bc03c40658efa019403d84db1e4501ee00183070efa4d948b5804f1d364094288825710760d2406a8c8880cb000c183877d26ca45ac07991e30442547420e820b002e01940eb8bc100f6136cacf84c1105614a203dc5250a4e20ac21640158006013c079807f0c76011404080030b5612d471c868500f50046001803b10a20da43be80f3060e004400a88af1242012c4168221050220fc4208c1b100e46140c88585235500564288099002200ec0798369009e1df400a804b23c6088403e826100f2315c00b8f7104c2102c303864509ce462c00081bb245501f604d800301a601fc18380f30efa0204030807d002e1d5c08784af039e044a04dc00301a601fc18380f30efa020403e87570c16073c322407d80060184a06883b00fa04fc2b3809b0bd9018640685a11075005604c8011007638ac001885100f2138405c80f306d2013c183877d002a42dc03081bd021e06c43ea8b83026643a48ed82572151005600a840a817306241ba8174802b424c2708045002a018467a868280c346147be4015a126011467a8538802300ec04c885106d2018400a877d0022042408282228023000c020885106d2013c079801100e703240a2404f8006090447e4011800603cc18380410efa030c039885106d200448c28017281a3784409824501a213941a1822508ba0a7c84b4011809e139c30580110d05013e00180d10172004402740738efa315a00ac0730029026601d885106d2576a01fc77d0fad00ee4288369007e00ec04c80e2820f000c0d78850818b06041b98188807700fc42883690076041c42687670132044201dc003007621441b480c5013204a2088ca3f06fa2a8a083ca4106fa2a92060c0030b8a18842fe90dd047e086c0fd83030181011e00185c50c1a129c86e80270682053418180c1047e090c30f403b800600fc428803b02ca06040af837d02ea041c0b5804702a613bc42681b50ece2ddc0a24107800605d422b81f080e3094c1be81691481011e01f885106d20264428884d2a9247dc083403b807e21441b48071109a026401d8767008d01c6001803f10a23264038810784a60df408a40718006115c094402f80060204345850500660c1c457803504221bbc03889ef002e07bc017816f022101c608b8925222a4b3c2a8802e80ab01c4001403f800600fc0b289f500a9025633f8094807f000c42889f5007e041c08f8d0724e5047e520837514ed0476001916b27364e5493d82ef156d015e001862100ae400201fc03f023a000c4fa830700de047c0928d0719ea2b22092ccf51595047e00189f50a0a1884094411d807e000c428836913ea0c1c037811d12fe000c07f88af04ea264c929867f01f10476001885106d203fc4fa808d025103fe001830703ce1ebc108865d22d501e65368375146d00960018061060e22bc30690dd004e0094060927b00f2077c401808080c3000c30c81e71aba1ebc03081c1089245ac2d68f172029022e33e88af0c1a195c07f937d18de30e42f34061800611bc3d7405d800636a40858c1b00ba00cc03080f90cb219740458f3a81f3000c0308307042203e40f7802f1ba23544088d0ef08b62f1207cd3ad000500fe0018111000600fc08e89f501f22144ab686ab0cbe318408a898702421b7a08ec00313ea55b4001803f13ea03e44288369023a062c08f41238416030208fc04517ba33c471691f8823b000c04086850326023600180810d0a0c1c3ca84b50bda179c046833f0676030428a823f00fa044e29e8490811b000c0408685096a17b4046853d1b52124426b861124a6369400b40f981f2000a01fc003007e04464fa81070045043653983751479041e00189f501f30104094403f800621444fa803f025101b60018613010243cc2b58976807f000c6d4810b13ea0c1c3ca80cd00da03e401f956d17ba0834083410b8006519430841078b4a202441d40f98006183c04085ab096a147a036c00301f203343ca89f51b520da403686450c16044c00b85a500720114083858b17ba21fc32c83c52bd200ba083c00300720c1c41d85930322158c2a085e5274a4b3a01cc8090071040e00187770e9d03ee00f800281eb5764001406780ce000a079c0030ee21d3a078c66b23ad03b6040800281d72a643b68aa281b347e43b6936280e7000c3be807f0732184c15a80df1bea18dca6b86a6800b19ac33488d100e6001206bc8070efa0c1c82a936510763b6c79140d380061df4211403f8cca00fa059c783016500860108002819f3d8400140c7800616bc3178b77073e0124a8e85290ada052a05ec0030b5e1dec317839f009234f48ec841d09b602f40688146817b46148bb8016817722bc0ef8681077502d600180190e2a4e52059d5d7000502c6092800281530c4c759835301e626ca052c0410005) (ReplayFast.packedGroup 6 0x197c00f88730002001c10485970026000400682e70466007414285bd0d56197c0fb870b014a08644248fa700b63f3418c80bf0f8a38e200ec0011e3607da009c00d002200042cb81f7000e0b9c32f801f0896082400982a708420f9421485cb0b9238e44f58fdd1fae04b4468891d117608d47598359017a04847f440138002165c00980ed0a9a007200fc001001a368c166401d8002003400882e70d56197c0fb870b04e6170c7ab88491cbe056c653831909a222ec49e859d01f9004e07687cf00c601a4183806d1b52042c404853b0f6a0a6c09140078a1a00040038421003a08cc10481f70e160e74000818b005a001c00e8013041207dc385801f050a0e9c0e3401f8cfa22bc00c937d0cba0472003c001003a004c104818b001200040fb800704e635f4142801f1b5222bc0638307006a03fc04a80f9002d007e80080c700521bea003c001018e08cc0fb800700ba0a1200ec50d0002004c04582730212195c4578209003a0a9c0c58009003e258402b8284803f000413981f70d4a434c3238284803b0424063802e8027143400082e70412165c00f82a70842004c00e8001001a0044119866f03ee1c2c14283a70ed2377c7e189eb168e4f7411b87c50b820f5446088d5137223a42ee910301590076000800d00220b9c119866f03ee1c2c27880a50432008c4248fdb19e227ac7eb802100a61c8c4df89430bba08d400e82f68043000400681f713d60082011c001001a004433781f70e1608dc25088490042440c4df8f9711b90086000800d002207dc7ed8fd711a1004e00680110002007c21082a70b2e0b9c22581f70412004c139949107ca171c4f58fd71fba234446c88bb124608d46a28f1301ee02f2009c001001a00442e7820903ee1c2c2f88021050a1da40c5802d002621f200fc001003e08cc0fb820900460a146ef803183160672011c0010022003417382330cde08240fb80b7001a03346d486450216169401c8bdc803f00041048001001a031c0fb801f050a1da40c580eb0599007e06380a50119004600082e2801b060c000c023001a004400f80011882070a006c00d00622144000817280630034000801f00223104a83400d80220034065801f000203eca89400d803e2134006806b007600c403980b1008a00f2018c06b003e00c4039406b802200340388b5a808b011467a400d801a008e00095132262007a006c00d003f008c0009513109a1d94044801e80bf0314041402380be007e426806b0046007c038c09f008a004467a850c8047008c428884d000201c2039c0012a25008e426954903da0004008810300d2027c06881fb0046004408381030142000421980c91b52387c14e83c2806f1834082803680c301cc3c480870fbe1fb406280de80bf032c0084059820e03b4345811680871df43069553020a000c01382411a36323c021827b1836448c41188250dfd003604f8011014200043be810701da040c183807f00c2044421a88af001a09b201fc3c50165004e43f81870e5604049af8013119217340fc8848801b387c0644001807e0034000805e801b003402c8001007e043c03b8098801b037401f80a30019037601f80dc800704fc0014117928a000a08ac9930005044e416800282230cf4001410f99d2000a086c5050005042648a8002820f0a940014105a1ba000a03fc07f0005040e5bf8002805318cc0014013802600a2077d51d000503ae6db800281c74e6400140e1a72a000a06fc3f10005036e8c3800281b345ac00140d7a20a000a06ad05b0005034e873800281a33aa400140cb974e000a064cbb50005031e1c28002818b038400140c381be000a05ec013070502e6009821481670d0c00140ad8026032a050c3e7000502761fc80028123087c00140738452000a034c399000501961c3800280b30e240014049873e000a020c39b000500fe050803f028a000404880c510a100fe01f8001109a01a4039403f807e00ec42680030f2a16bc31780490a52124c03285c500b2007a01fc03f0082000408c403f808200fc094409980d22132020c03b0132046c020809d013e238a04ec98d13fd0266001803b0002115c08d803f0a4206144ff4091807e024201ec03d159102062d68700807f000c1cf803e80e70204428406980060e7c3b291012a910106001800108ae01a2000c00300220f9cab28003013a000c0208073000600441f3839b263a01045ad80991a22000204fc87300210266001801107ce010498e839b0f5e213406c809f10f900ee2868010803f2b2c3b38ac88023214400f803b002205ca01dc01f002221442cd801f002200ec03b8003002221441b48ce929d500ee001801101322ddc00640378c1a45f200fc03702060044a758003003e00440209506803f000c01b8011003e02cca7540378022214401b94d90076000c2ba80998022037201dc011001900de001801100820032008c00310a20da401d8ce910a2004404c803b006e02bc03281b88103050c075406580061df49dc80bd1912031a01bc00310a2026400880c5007600dc08381b902ee1edc49740378006214406280af22b600dc32a8b77187e423c0c589ff00d100460018011013200ec42883690efa0c1c03288af00f202e4040804b105a20fc4209185023a01fc2b781df04ce4052040c0f3015a09d405a4079800622bc183877d0082))) (q (q (ReplayFast.packedGroup 5 0x12c021401d800a1df4183919f00fe22bc82a88410b5a0472009c00d00020b9c2cb80090432004c16b8015015e3e4200ac0f50009004e000800d000a1df41738069009e0054025822123c601f413e809a8013025c00680010092002406a83c510fe21cc0ce40098002003400482e705ae165c1e681a910b50026000800d02120b9c02080c30012197c01f88808013003403d80010061001e8cf8005800200340048005046600740168cf4800b001c0308004800f00042cb800705ae004c00ec08f000900262868001003a001e03a8005801a000400281f7004208cc332802e800b00040068011004609cc01085c3000a001c16b820903ee1c2c2e78873059a00b4004801f170219ac334864720d601343d487a700a6240c10085331262128c05c872e8047000400680110042008c0128005000e0b5c10481f70e1600ac01382a710e60b34016800910fa1e9c3358643109224ec18b906b0ae5009e3068105004e019425380e31896034c0f4912318360202015c00105ae07dc3858233006600d4153800d0cca16f443e87c5109225bc18a8d7f00563f3201ac61500ca129c62584b68067000400682330cca00a62de802903ed00be00f88730009009600680110002008c08d8005012e08cc4ff850c80470034000800503ee0b9c010865f10e6007a010c50d000b00040038005003a0034000823305ae08b42cb4005802200340008021000e0b5c2cb80130f320f3410481f70e16008c01282730b861aec87c8b8d17ce0f9418c87c50cb20194060842b000900960008023000e0b5c2cb80130042025c10c8799041218340828025015e00bc1428001002208240fb8769054e0b5c2cb84190e160f947e185cb0b9202a2017c0010022003421082a705ae165c20c83cd03f60a8c0d98351046a3c2c002402580ca011a011c001000e007616b801d0b2d0086000800705ae0034000859705ce18f400ec18b00270004006802d1719001e00081f7000e004c00e8001014222bc104887301c213fc08a802d03ca08642198435054e00841198025004609cc35d9066804b00040b340238d9201a44579001165e4df42c280d680430004081805903f6008200ec00100220034003801d046616f43328597002622bc10481f700d20c1c01182730d7634e4012828500de00d400c880b0dda039c18d83191186014444180f107a62352011c0010466008c012402980021252012c0010b7a07dc38580a680470034000830700d208cc45781f700de00d46d484b7027500760008007003a09cc2e18013041207dc38580a70002043402a8021882a0a1200ec013006601a40124013801a000400381f705ce) (ReplayFast.packedGroup 4 0x248401440098002001c0fb800304660b9c0048f1b0509003e0068001000608cc0038665004200a2003c001000e002e16b818b005a0cd45c6800c800f001c005800f0026012c4578003000a1df40348307022603bc41f86fb01764612009c007000a062c007800b000602d400c9001013a46145dc80ba801f002c0038005008201e2005c007000a2484005804b0cfa22bc3be8069060e044c0778841107e1bec8c281df12ad002e33e88af0082079c30c93590e0616b437d80d9060a57f2003c00d00020b9c0018233000e00140e98cf0800f00040018233000e0a9c052821901ca00260068001000608cc173866f01d20012001c001000600143b880cf001e00dc13980090b86017c35d8013054e002c8bc8218801f000400682e70006001400480671c710026000800d00120b5c00a802d0a1a003a00ac0050e7a000a009c0850005002600280f30007000400482190036000c1538137003e0052001c001000a006c00182732bce036a001c0010042001400e8015002600240b6860d094e0e840829185002e07a41278fa51b2e1d8c1b38601000620c498f8091224500860588004803b005400988af0142001403f811080371434009401580020034173801b0027000400985970012086400e82d7002a0a9c00f8cf904e5007e00280090156)) (q (ReplayFast.packedGroup 1 0x242de866518110026000800b000a03cc003c001001a004400782a7000e000c119800904e6261c07b89fe8013000400680030466001c33280050012) (ReplayFast.packedGroup 0 0x180010125000e000800d000a001c3b880030466)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  intro h44 h56 h58 h59 h63 h64 h84 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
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
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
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
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z2821 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3991,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1523,Z2214⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u84 Z1003 84),Z4077,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨(R u84 Z1200 84),Z4148,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨(R u6 Z647 6),Z3917,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1400 u20 20),(R u71 Z1991 71),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2893,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,(R Z4007 u56 56),Z878,Z878⟩,(R u63 Z1543 63),Z2260⟩,⟨⟨(R u1 Z373 1),Z3303,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4094,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2380⟩,⟨⟨Z533,Z3585,Z533,Z533⟩,Z1272,Z1847,Z2548⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u84 Z1416 84),Z2040,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z928 84),Z4026,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1582 u127 127),Z2276⟩,⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4111,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R u63 Z2401 63)⟩,⟨⟨Z571,Z3694,Z571,Z571⟩,(R (R Z1317 u89 89) u122 122),Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3954,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u125 Z1458 125),(R u57 Z2074 57),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3100 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z985 84),(R Z4059 u56 56),(R u84 Z985 84),(R u84 Z985 84)⟩,Z1621,Z2333⟩,⟨⟨Z466,Z3385,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z612,Z3899,Z612,Z612⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z777,(R Z3971 u56 56),Z777,Z777⟩,Z1499,Z2156,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3995,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3187 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z4081,Z1013,Z1013⟩,(R Z1661 u161 161),Z2362⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨Z1213,Z4153,Z1213,Z1213⟩,Z1827,Z2487⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u71 Z1999 71),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z886 84),Z4011,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u63 Z1547 63),Z2264⟩,⟨⟨(R u1 Z382 1),Z3307,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),(R Z4098 u56 56),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,Z2384⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3613,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1280,Z1851,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3939,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,Z2048,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,Z4030,Z935,Z935⟩,(R Z1586 u127 127),Z2294⟩,⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2413⟩,⟨⟨Z576,Z3746,Z576,Z576⟩,(R Z1321 u122 122),(R Z1901 u69 69),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z749,Z3958,Z749,Z749⟩,Z1483,(R u57 Z2081 57),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3104 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z989 84),Z4064,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1627,Z2337⟩,⟨⟨Z473,Z3415,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2463⟩,⟨⟨Z619,Z3903,Z619,Z619⟩,Z1375,(R u70 Z1947 70),Z2650⟩,⟨⟨Z786,Z3975,Z786,Z786⟩,Z1509,(R (R Z2166 u105 105) u122 122),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3999,Z854,Z854⟩,Z1533,Z2252⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3194 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2369⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨(R u57 Z1226 57),(R Z4158 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3925,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1408,(R u71 Z2004 71),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z4018,Z909,Z909⟩,(R u63 Z1553 63),Z2268⟩,⟨⟨(R Z391 u137 137),(R Z3311 u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R u63 Z2388 63)⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,(R (R Z1292 u58 58) u154 154),Z1866,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2059,Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z4051,Z950,Z950⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z450,Z3372,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R Z2429 u127 127)⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1915 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z760,Z3962,Z760,Z760⟩,Z1488,Z2124,Z2783⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z993 84),Z4068,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1633,Z2342⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,Z1799,Z2469⟩,⟨⟨(R Z628 u69 69),Z3909,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,Z1952,Z2674⟩,⟨⟨Z791,Z3983,Z791,Z791⟩,Z1513,Z2170,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z872 84),Z4003,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u63 Z1538 63),Z2256⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3204,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4090,Z1041,Z1041⟩,Z1701,Z2376⟩,⟨⟨Z526,Z3559,Z526,Z526⟩,⟨(R u57 Z1234 57),(R Z4163 u56 56),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3929,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1412 84),Z2016,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u20 20),Z4022,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1565,Z2272⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3315 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2393⟩,⟨⟨Z566,Z3665,Z566,Z566⟩,Z1306,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u61 61) u157 157),Z2063,Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3096,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z981 84),Z4055,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1615,Z2329⟩,⟨⟨Z457,Z3378,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,(R Z2434 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z769,Z3966,Z769,Z769⟩,Z1493,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3158,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z999 84),Z4072,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1637,Z2348⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,⟨Z1193,(R Z4143 u56 56),Z1193,Z1193⟩,Z1811,Z2473⟩,⟨⟨(R u6 Z638 6),Z3913,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,(R u7 Z1971 7),Z2678⟩,⟨⟨(R u1 Z800 1),Z3987,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z2817 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z2823 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3992,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4078,Z1004,Z1004⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨(R u84 Z1202 84),(R Z4149 u56 56),(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R (R Z1821 u44 44) u164 164),Z2484⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1401 u20 20),(R u71 Z1993 71),(R u84 Z2683 84)⟩⟩,⟨⟨⟨Z35,Z2894,Z35,Z35⟩,⟨Z880,(R Z4008 u56 56),Z880,Z880⟩,(R u63 Z1544 63),Z2261⟩,⟨⟨(R u1 Z376 1),Z3304,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1715,Z2381⟩,⟨⟨Z539,Z3586,Z539,Z539⟩,Z1274,Z1848,Z2553⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2042,Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z929 84),Z4027,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1583 u127 127),Z2281⟩,⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4113,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2409⟩,⟨⟨Z572,Z3696,Z572,Z572⟩,(R (R Z1318 u89 89) u122 122),Z1890,Z2594⟩,⟨⟨Z735,Z3955,Z735,Z735⟩,(R Z1475 u89 89),(R u57 Z2076 57),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3101 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z986 84),Z4060,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1622,Z2334⟩,⟨⟨Z468,Z3386,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3900,Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z778,(R Z3972 u56 56),Z778,Z778⟩,Z1500,Z2158,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2836,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z315,(R u125 Z3188 125),Z315,Z315⟩,⟨Z1017,Z4082,Z1017,Z1017⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨Z510,Z3521,Z510,Z510⟩,⟨(R u57 Z1220 57),(R Z4154 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u71 Z2000 71),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2899,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4012,Z889,Z889⟩,(R u63 Z1549 63),Z2265⟩,⟨⟨(R u1 Z383 1),Z3308,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u63 Z2385 63)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3632,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1281,Z1852,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1421 84),Z2049,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z189,Z3052,Z189,Z189⟩,⟨Z937,Z4048,Z937,Z937⟩,Z1587,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z442,Z3352,Z442,Z442⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,Z1751,Z2415⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1322,(R Z1902 u69 69),(R Z2617 u179 179)⟩,⟨⟨Z752,Z3959,Z752,Z752⟩,Z1484,(R u57 Z2083 57),Z2780⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3136 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z990 84),Z4065,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1628,Z2339⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4135,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,Z2464⟩,⟨⟨Z622,Z3904,Z622,Z622⟩,Z1376,(R u70 Z1949 70),Z2655⟩,⟨⟨Z787,Z3976,Z787,Z787⟩,Z1510,(R (R Z2167 u105 105) u122 122),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4000,Z863,Z863⟩,Z1534,Z2253⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4086 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2371⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨(R u57 Z1229 57),Z4159,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1833,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3926,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1409 84),Z2005,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4019,Z911,Z911⟩,Z1561,Z2269⟩,⟨⟨(R u65 Z396 65),(R Z3312 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4104,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2389⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,(R (R Z1293 u58 58) u154 154),Z1869,Z2579⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1436,Z2060,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z978 84),Z4052,(R u84 Z978 84),(R u84 Z978 84)⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R Z2431 u127 127)⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),Z2626⟩,⟨⟨Z761,Z3963,Z761,Z761⟩,Z1490,Z2126,Z2784⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z994 84),Z4069,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1634,Z2343⟩,⟨⟨Z480,Z3427,Z480,Z480⟩,⟨Z1163,Z4140,Z1163,Z1163⟩,Z1800,Z2470⟩,⟨⟨(R Z630 u69 69),Z3910,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1382,Z1958,Z2675⟩,⟨⟨Z792,Z3984,Z792,Z792⟩,Z1514,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z873 84),Z4004,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1539,Z2257⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4091,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2377⟩,⟨⟨Z527,Z3581,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4165,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3930,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,Z2022,Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z921 u20 20),Z4023,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1566,Z2273⟩,⟨⟨Z421,Z3317,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R u63 Z2394 63)⟩,⟨⟨Z568,Z3670,Z568,Z568⟩,Z1307,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2067 57),Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3097,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z982 84),Z4056,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1616,Z2330⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2435⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z771,Z3967,Z771,Z771⟩,Z1494,(R (R Z2142 u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z1000 84),(R Z4073 u56 56),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1638,Z2351⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u84 Z1194 84),Z4144,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1812,Z2476⟩,⟨⟨(R u6 Z641 6),Z3914,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R u7 Z1973 7),Z2679⟩,⟨⟨(R u1 Z802 1),Z3988,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,(R (R Z2196 u59 59) u171 171),Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z2824 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z3993,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1526,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1006,Z4079,Z1006,Z1006⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨Z1204,Z4150,Z1204,Z1204⟩,(R (R Z1823 u44 44) u164 164),Z2485⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R u71 Z1994 71),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z882 84),Z4009,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1545,Z2262⟩,⟨⟨(R u1 Z377 1),Z3305,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2382⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3587,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1275,Z1849,Z2554⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1418 84),Z2043,Z2719⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u57 Z2927 57),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z931 84),(R Z4028 u56 56),(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1584 u127 127),Z2283⟩,⟨⟨Z434,Z3323,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4114,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1747,Z2410⟩,⟨⟨Z574,Z3697,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),Z1892,Z2597⟩,⟨⟨Z739,Z3956,Z739,Z739⟩,Z1481,(R u57 Z2078 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z987 84),Z4061,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1623,Z2335⟩,⟨⟨Z469,Z3412,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,(R Z1373 u123 123),(R u70 Z1944 70),Z2647⟩,⟨⟨Z781,Z3973,Z781,Z781⟩,Z1502,Z2161,Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2838,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3997,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2250⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3192 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨Z512,Z3522,Z512,Z512⟩,⟨(R u57 Z1223 57),Z4155,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z667 70),Z3923,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1406 84),(R u71 Z2002 71),(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4016,Z896,Z896⟩,(R u63 Z1550 63),Z2266⟩,⟨⟨(R u1 Z385 1),Z3309,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z4100,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,Z2386⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3633,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1283,Z1854,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1424,Z2051,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z4049,Z939,Z939⟩,Z1599,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z443,Z3353,Z443,Z443⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1752,Z2419⟩,⟨⟨Z578,Z3795,Z578,Z578⟩,Z1325,Z1905,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z755,Z3960,Z755,Z755⟩,Z1485,Z2086,Z2781⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u125 (R u121 Z3137 121) 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u84 Z991 84),Z4066,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1629,Z2340⟩,⟨⟨Z475,Z3420,Z475,Z475⟩,⟨(R u71 Z1155 71),(R Z4136 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2467⟩,⟨⟨Z625,Z3907,Z625,Z625⟩,Z1378,(R u70 Z1950 70),Z2661⟩,⟨⟨Z789,Z3979,Z789,Z789⟩,Z1511,(R (R Z2168 u105 105) u122 122),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2856 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z866 u20 20),Z4001,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1535,Z2254⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3199,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4087,Z1031,Z1031⟩,Z1695,Z2372⟩,⟨⟨Z521,Z3548,Z521,Z521⟩,⟨(R u57 Z1231 57),Z4160,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1834,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3927,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1410 84),Z2011,(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4020,Z913,Z913⟩,Z1562,Z2270⟩,⟨⟨(R u65 Z399 65),(R Z3313 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4105,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,(R u63 Z2390 63)⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,(R (R Z1294 u58 58) u154 154),(R Z1874 u5 5),Z2583⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1445,Z2061,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z979 84),Z4053,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R Z1612 u64 64) u160 160),(R u125 Z2305 125)⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4123,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,(R Z2432 u127 127)⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1920 6),Z2627⟩,⟨⟨Z766,Z3964,Z766,Z766⟩,Z1491,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z995 84),Z4070,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1635,Z2345⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R (R Z1186 u20 20) u56 56),Z4141,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1802,Z2471⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1385,(R u7 Z1965 7),Z2676⟩,⟨⟨(R u1 Z795 1),Z3985,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z875 84),Z4005,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1540,Z2258⟩,⟨⟨Z368,Z3301,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4092,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2378⟩,⟨⟨Z528,Z3582,Z528,Z528⟩,Z1237,Z1840,Z2541⟩,⟨⟨Z682,(R Z3931 u56 56),Z682,Z682⟩,Z1414,(R Z2034 u56 56),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z925 84),Z4024,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1571,Z2274⟩,⟨⟨Z424,Z3318,Z424,Z424⟩,⟨(R u70 Z1093 70),(R Z4109 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,Z2395⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,Z1309,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2070 57),Z2760⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3098,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z983 84),Z4057,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1617,Z2331⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z607,Z3896,Z607,Z607⟩,Z1365,(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨Z772,Z3968,Z772,Z772⟩,Z1496,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2790⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z1001 84),Z4074,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1639,Z2356⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,⟨(R u84 Z1196 84),Z4145,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1815,Z2479⟩,⟨⟨(R u6 Z642 6),Z3915,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,(R Z1979 u167 167),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z804 1),Z3989,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2201,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3994,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z313 71),(R u125 Z3186 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1008,Z4080,Z1008,Z1008⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z506,Z3501,Z506,Z506⟩,⟨(R u84 Z1207 84),Z4151,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1826,Z2486⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1403 84),(R u71 Z1997 71),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z884 84),Z4010,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1546,Z2263⟩,⟨⟨(R u1 Z379 1),Z3306,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,Z2383⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3602,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1277,Z1850,Z2557⟩,⟨⟨(R u7 Z697 7),Z3936,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1419 84),Z2045,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u57 Z2928 57),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z933 84),Z4029,(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1585 u127 127),Z2285⟩,⟨⟨Z437,Z3325,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4115,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2412⟩,⟨⟨Z575,Z3703,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),(R Z1900 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,Z1482,(R u57 Z2080 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3103 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z988 84),Z4063,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1626,Z2336⟩,⟨⟨Z472,Z3413,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2462⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1946 70),Z2649⟩,⟨⟨Z784,Z3974,Z784,Z784⟩,Z1508,(R (R Z2164 u105 105) u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3998,Z845,Z845⟩,Z1532,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3193 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z4084,Z1022,Z1022⟩,(R u65 Z1679 65),Z2368⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4156,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1830,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3924,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1407,(R u71 Z2003 71),(R u84 Z2689 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4017,Z898,Z898⟩,(R u63 Z1552 63),Z2267⟩,⟨⟨(R u1 Z386 1),Z3310,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2387⟩,⟨⟨Z554,Z3635,Z554,Z554⟩,(R (R Z1291 u58 58) u154 154),Z1860,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2054,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z4050,Z942,Z942⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z448,Z3359,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z4119 u56 56),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2421⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,Z1330,(R u6 Z1914 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z758,Z3961,Z758,Z758⟩,Z1487,Z2117,Z2782⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z992 84),Z4067,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1630,Z2341⟩,⟨⟨Z477,Z3422,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1798,Z2468⟩,⟨⟨(R Z627 u69 69),Z3908,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u70 Z1951 70),(R (R Z2673 u20 20) u56 56)⟩,⟨⟨Z790,Z3980,Z790,Z790⟩,Z1512,(R Z2169 u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2858 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u20 20),Z4002,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1537,Z2255⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1696,Z2374⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨(R u57 Z1232 57),(R Z4162 u56 56),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3928,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2013,(R u84 Z2693 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4021,Z916,Z916⟩,Z1563,Z2271⟩,⟨⟨(R u65 Z405 65),(R Z3314 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R u63 Z2392 63)⟩,⟨⟨Z562,Z3661,Z562,Z562⟩,(R (R Z1295 u58 58) u154 154),(R Z1875 u5 5),Z2586⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u61 61) u157 157),Z2062,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3095,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z980 84),Z4054,(R u84 Z980 84),(R u84 Z980 84)⟩,(R (R Z1613 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u7 Z1124 7),Z4124,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R Z2433 u127 127)⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1921 6),Z2639⟩,⟨⟨Z768,Z3965,Z768,Z768⟩,Z1492,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R u125 Z3155 125) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z998 84),Z4071,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1636,Z2346⟩,⟨⟨Z484,Z3443,Z484,Z484⟩,⟨(R u84 Z1190 84),Z4142,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1805,Z2472⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1387,(R u7 Z1967 7),(R u84 Z2677 84)⟩,⟨⟨(R u1 Z798 1),Z3986,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4006,Z876,Z876⟩,(R u63 Z1541 63),Z2259⟩,⟨⟨(R u1 Z370 1),Z3302,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4093,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,Z2379⟩,⟨⟨Z530,Z3583,Z530,Z530⟩,Z1269,Z1846,Z2547⟩,⟨⟨Z686,(R Z3932 u56 56),Z686,Z686⟩,(R u84 Z1415 84),Z2038,Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z926 84),Z4025,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1572,Z2275⟩,⟨⟨Z425,Z3319,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4110,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R u63 Z2399 63)⟩,⟨⟨Z570,Z3690,Z570,Z570⟩,Z1312,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3953,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3099 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z984 84),Z4058,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1619,Z2332⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4128 u56 56),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z610,Z3897,Z610,Z610⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z775,Z3969,Z775,Z775⟩,Z1497,Z2154,Z2791⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u84 Z1002 84),Z4075,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1640,Z2357⟩,⟨⟨Z496,Z3488,Z496,Z496⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,Z1818,Z2482⟩,⟨⟨(R u6 Z644 6),Z3916,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1399 u20 20),(R u71 Z1988 71),Z2681⟩,⟨⟨(R u1 Z806 1),Z3990,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2203,(R u63 Z2820 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
