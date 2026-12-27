import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192058031) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3539303) (lf 29139809902627) (lf 29139809902627)) (node (lf 101716973658265) (lf 16643981398) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 8523833435) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 1089622) (lf 128104447402149) (lf 128104447402149)) (lf 139101174472861) (lf 16980353243)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 12886089792) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 128108474425509)) (node (node (lf 85837127663781805736280084) (lf 3391803) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571348) (lf 131953475846196) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 1080992019110461608))) (node (node (node (lf 1089541) (lf 1974385) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3391859) (lf 125905692598437) (lf 125905692598437)) (node (lf 94905178124558541550600218) (lf 128658296356966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6376054807)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 17046741118) (lf 58827831861283) (lf 58827831861283)) (lf 69823350956087) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3211543) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 16107315312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1613893) (lf 13208364209916567142438)) (node (node (lf 6375612447) (lf 3391811) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 130857656139978))) (node (node (node (lf 1368199) (lf 1007699) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3473789) (lf 56628540203047) (lf 56628540203047)) (lf 846779546229620890) (lf 1794139)) (node (node (lf 10403111059) (lf 2089153) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1105992) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200686117039) (lf 1810641)) (node (node (lf 828750302635262088) (lf 3227941) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466419) (lf 125354526933016) (lf 1466419) (lf 1466419)) (lf 43435608825923) (lf 62129454243941)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813337) (lf 119859653066816) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 7584129069))) (node (node (node (lf 1286289) (lf 17114783975) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 10201636888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 68723570810909) (lf 120410684874907)) (node (node (lf 99516071190675) (lf 3227907) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 16644104312) (lf 12684992677) (lf 12684992677)) (lf 35738221944865) (lf 15772459235)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 126455112319016) (lf 12282388627) (lf 12282388627)) (lf 99135754491495030974873608) (lf 66528037642313)) (node (node (lf 2885984291) (lf 3514795) (lf 2885984291) (lf 2885984291)) (node (lf 66524816023577) (lf 16912449608) (lf 66524816023577) (lf 66524816023577)) (lf 6107603027) (lf 69826438324327)))) (node (node (node (node (lf 548899) (lf 131407411994831) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3309933) (lf 55528357437477) (lf 55528357437477)) (node (lf 136902151184553) (lf 126458467762266) (lf 136902151184553) (lf 136902151184553)) (lf 121510330785989)) (node (node (lf 1302663) (lf 8255135803) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 15301910628) (lf 128104984289445) (lf 128104984289445)) (lf 9298023808194401697964) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 14228267092) (lf 12819226791) (lf 12819226791)) (lf 6644392003) (lf 127558718603428)) (node (node (lf 14832345243) (lf 3178813) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 1053962173398212802) (lf 1925227))) (node (node (node (lf 565253) (lf 7584161873) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3375481) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (lf 12617996332616565440534)) (node (node (lf 1543675923) (lf 17114718399) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 10201653272) (lf 129204361732267) (lf 129204361732267)) (lf 69823216705583) (lf 14967070927)) (node (node (lf 2214797333) (lf 3244315) (lf 2214797333) (lf 2214797333)) (node (lf 132503030849709) (lf 16912621692) (lf 132503030849709) (lf 132503030849709)) (lf 97926090784102505085681668) (lf 131407277777095)) (node (node (lf 4228112407) (lf 3424585) (lf 4228112407) (lf 4228112407)) (node (lf 135802505322663) (lf 12482953274) (lf 135802505322663) (lf 135802505322663)) (lf 5436465223) (lf 1071985919098699946))) (node (node (node (lf 79791760533807327459983364) (lf 679987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311931) (lf 104576584825608357357961290)) (node (node (lf 14161240211) (lf 2072817) (lf 14161240211) (lf 14161240211)) (node (lf 4094009387) (lf 1106006) (lf 4094009387) (lf 4094009387)) (lf 140200551866543) (lf 1859683)) (node (node (lf 50029859659795) (lf 3227943) (lf 50029859659795) (lf 50029859659795)) (node (lf 3557187603) (lf 136349643374616) (lf 3557187603) (lf 3557187603)) (lf 56630151028807) (lf 66528037642343)) (node (node (lf 35736342732825) (lf 3490135) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023607) (lf 131954281152576) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 8389435437))) (node (node (node (lf 1417349) (lf 2039929) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 12080685108) (lf 26940786663461) (lf 26940786663461)) (lf 106115557187757) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 17046757502) (lf 3288719399) (lf 3288719399)) (lf 11806208975238511067168) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 3391797) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 50033081278531) (lf 132506789404901)) (node (node (lf 6644097059) (lf 3309923) (lf 6644097059) (lf 6644097059)) (node (lf 101717107974313) (lf 125358553464916) (lf 101717107974313) (lf 101717107974313)) (lf 5839151171) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 140203773452495) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 3342703) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9150449853405433594024) (lf 138553095848026) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 120960574963908)) (node (node (lf 1695903) (lf 16980353213) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 15704563818) (lf 128104984289417) (lf 128104984289417)) (lf 9298023808193998979228) (lf 139103053717709)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 14161584323) (lf 1892455)) (node (node (lf 12684861589) (lf 3277119) (lf 12684861589) (lf 12684861589)) (node (lf 30239992635415) (lf 12214517814) (lf 30239992635415) (lf 30239992635415)) (lf 6241787981) (lf 7181459499))) (node (node (node (lf 1613957) (lf 132507192074417) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (node (lf 103916399583387) (lf 139653681234026) (lf 103916399583387) (lf 103916399583387)) (lf 8120885321)) (node (node (lf 1812127763) (lf 140203773386943) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 12080701492) (lf 102816082649251) (lf 102816082649251)) (lf 96111964126363120197550110) (lf 17114587295)) (node (node (lf 84122774184073) (lf 3408159) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 98966247473176) (lf 106114751766697) (lf 106114751766697)) (lf 125908377182403) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3293515) (lf 10805829787) (lf 10805829787)) (node (lf 9076653869361651925158) (lf 128655343566906) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989319) (lf 7584178221))) (node (node (node (lf 368657) (lf 2023603) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 68723570860077) (lf 104576584825607806998102042)) (node (node (lf 29139004465171) (lf 16712081601) (lf 29139004465171) (lf 29139004465171)) (node (lf 401453) (lf 15301927012) (lf 401453) (lf 401453)) (lf 7084410014100092207262) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 100066832859176) (lf 3959840803) (lf 3959840803)) (lf 127007486173379) (lf 66527500754985)) (node (node (lf 12953329823) (lf 3440987) (lf 12953329823) (lf 12953329823)) (node (lf 35737953542185) (lf 14227767368) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 136905775456441) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57728185999397) (lf 12483338298) (lf 57728185999397) (lf 57728185999397)) (lf 103916399665309) (lf 68725718605901)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 11275477032) (lf 4228243499) (lf 4228243499)) (lf 106115691389105) (lf 8634112179769926238370)) (node (node (lf 4093878299) (lf 3522869) (lf 4093878299) (lf 4093878299)) (node (lf 11363464594523139899412) (lf 105565196386356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 132506789404841)) (node (node (lf 12013838499) (lf 3424613) (lf 12013838499) (lf 12013838499)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 14698586323) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335443) (lf 8855513644349823500462) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3457393) (lf 99517413499043) (lf 99517413499043)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 990909030104334484)) (node (node (lf 270353) (lf 1720444884832075870) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 16644087928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356244511) (lf 52232909938767)) (node (node (lf 819738705199775878) (lf 3178773) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737416605737) (lf 15436226662) (lf 35737416605737) (lf 35737416605737)) (lf 15235342531) (lf 61029808136231)) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 11437233557518980268054) (lf 128655075131446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 131407411962059))) (node (node (node (lf 319495) (lf 132506789224625) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 3375485) (lf 56628003282983) (lf 56628003282983)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (lf 5704851481)) (node (node (lf 10134659219) (lf 2089213) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200686117051) (lf 1827037)) (node (node (lf 720660063086346376) (lf 3277089) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855234388183685070992) (lf 10201137176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1026937276495052932) (lf 9076843046387410583718)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 9076653868811560468630) (lf 139650460008506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 8389484621))) (node (node (node (lf 368669) (lf 135255098540210) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 1187845) (lf 127005875298467) (lf 127005875298467)) (lf 68723839311925) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 15704580202) (lf 11611234469) (lf 11611234469)) (lf 9371810785588483047582) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 116559507521576) (lf 12148170915) (lf 12148170915)) (lf 40136939708425) (lf 62129454227497)) (node (node (lf 12953329817) (lf 3342685) (lf 12953329817) (lf 12953329817)) (node (lf 66524279119913) (lf 15435874376) (lf 66524279119913) (lf 66524279119913)) (lf 16174948557) (lf 62129856897103))) (node (node (node (lf 647175) (lf 8389615723) (lf 647175) (lf 647175)) (node (lf 89464347826474012186542088) (lf 1089608) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557138605) (lf 12839352759550854397980)) (node (node (lf 7822230220957885309060) (lf 3293449) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 12215001142) (lf 7449600047) (lf 7449600047)) (lf 12953559201) (lf 6778806309)) (node (node (lf 6241394717) (lf 3473719) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447573) (lf 119858847760436) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 12013887651) (lf 3408231) (lf 12013887651) (lf 12013887651)) (node (lf 136901614297241) (lf 15301640278) (lf 136901614297241) (lf 136901614297241)) (lf 14698569875) (lf 132507192090831))))) (node (node (node (node (node (lf 286727) (lf 140203907735759) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3391851) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614280873) (lf 16912449622) (lf 136901614280873) (lf 136901614280873)) (lf 6241820741)) (node (node (lf 1302673) (lf 8523833403) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 14630469637) (lf 128104984289447) (lf 128104984289447)) (lf 139100905971885) (lf 14832853149)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 589841) (lf 11745452199) (lf 11745452199)) (lf 6644342851) (lf 125909316706469)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314768067) (lf 1117020816129425576))) (node (node (node (lf 73733) (lf 7584211049) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3424627) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178115550791936065562) (lf 131956831289446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839052823)) (node (node (lf 1450129) (lf 14093884496544365527102) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 1105937) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823350956079) (lf 69825364418639)) (node (node (lf 1677910037) (lf 3227927) (lf 1677910037) (lf 1677910037)) (node (lf 91882494649641645356941328) (lf 16643981329) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 55530236715075) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3457347) (lf 2080595991) (lf 2080595991)) (node (lf 135802505339063) (lf 105565599039546) (lf 135802505339063) (lf 135802505339063)) (lf 990906280989769924) (lf 130857656139946))) (node (node (node (lf 1630343) (lf 1007667) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3506557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 855786745484361882) (lf 52233044189211)) (node (node (lf 12013723795) (lf 16980582641) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 105015911309487) (lf 14832771233)) (node (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 126454038577176) (lf 3691421747) (lf 3691421747)) (lf 47833655337027) (lf 66527500755045)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136309) (lf 125357211287616) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 8389533773))) (node (node (node (lf 1417361) (lf 17114783927) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 11274616837) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 95507501207548606221221916) (lf 999920078253867210)) (node (node (lf 117108257235091) (lf 3260675) (lf 117108257235091) (lf 117108257235091)) (node (lf 846773498580123812) (lf 16912449543) (lf 846773498580123812) (lf 846773498580123812)) (lf 11806208975238779568176) (lf 15369789635)) (node (node (lf 120409073901723) (lf 3211569) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 128654135607336) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 66528037642281)) (node (node (lf 6644080675) (lf 3162467) (lf 6644080675) (lf 6644080675)) (node (lf 66524279021593) (lf 17046683720) (lf 66524279021593) (lf 66524279021593)) (lf 5704933443) (lf 61030076833871)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411994799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (node (lf 136902151184537) (lf 128657491050586) (lf 136902151184537) (lf 136902151184537)) (lf 121510330785941)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 15435874309) (lf 128105521160357) (lf 128105521160357)) (lf 9298023808194401697948) (lf 14832804045)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 704529) (lf 16040452263) (lf 16040452263)) (lf 97322144410151951708749891) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3195197) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930791) (lf 105565330604086) (lf 34638441930791) (lf 34638441930791)) (lf 1679437) (lf 7449960547))) (node (node (node (lf 1122437) (lf 7583965233) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 3408249) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 5839167561)) (node (node (lf 1812111379) (lf 17114587327) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 11274616839) (lf 102815948431523) (lf 102815948431523)) (lf 69823216705567) (lf 17114587355)) (node (node (lf 1677893641) (lf 3277083) (lf 1677893641) (lf 1677893641)) (node (lf 106114751783081) (lf 17046683665) (lf 106114751783081) (lf 106114751783081)) (lf 97926681079912863791333380) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3490121) (lf 6375596055) (lf 6375596055)) (node (lf 135802505322647) (lf 119859250413626) (lf 135802505322647) (lf 135802505322647)) (lf 6376005711) (lf 7584178277))) (node (node (node (lf 684626317392527492) (lf 1666398938913718322) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 33539064504365) (lf 104576584825608357357961242)) (node (node (lf 7748434236364146507923) (lf 16980517057) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368683) (lf 14630469639) (lf 368683) (lf 368683)) (lf 140200551866527) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (lf 56630687899719) (lf 62129454243913)) (node (node (lf 10625473221738958618640) (lf 3293529) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339772715033) (lf 136352327729216) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 13429734147099646853164))) (node (node (node (lf 1417373) (lf 206716307046456) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 12214255621) (lf 31338833174565) (lf 31338833174565)) (lf 106115557187741) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 10200743953) (lf 4228259887) (lf 4228259887)) (lf 11806208974138999439392) (lf 15504007331)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782372) (lf 139649252048936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 136904835916005)) (node (node (lf 6644129827) (lf 3342691) (lf 6644129827) (lf 6644129827)) (node (lf 101717107974297) (lf 126458065109076) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 140203773452463) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3375473) (lf 95119098552483) (lf 95119098552483)) (node (lf 9150449853405433594008) (lf 139652607492186) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 990909030104334484)) (node (node (lf 1695919) (lf 16980345020) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 16107044869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564735) (lf 139103053717661)) (node (node (lf 100615985504407) (lf 3424531) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 15301640209) (lf 35737416622121) (lf 35737416622121)) (lf 15235326147) (lf 61029942616103)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (lf 663629) (lf 61030076801099))) (node (node (node (lf 1105927) (lf 16175194321) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 3539321) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (lf 5839069209)) (node (node (lf 5570224147) (lf 1148553160883421374) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 12214255623) (lf 129204361715875) (lf 129204361715875)) (lf 106115691405495) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (lf 125908377247941) (lf 9076870068535266394310)) (node (node (lf 10805829783) (lf 3342667) (lf 10805829783) (lf 10805829783)) (node (lf 9076653869361651925142) (lf 131953878499386) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731143) (lf 8389484645))) (node (node (node (lf 630801) (lf 1859795) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 3539327) (lf 127005875314855) (lf 127005875314855)) (lf 68723570860061) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 2040001) (lf 46732801122323) (lf 46732801122323)) (node (lf 368677) (lf 15435874311) (lf 368677) (lf 368677)) (lf 9371810785588751548590) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3457321) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 113263053914246) (lf 57731273269289)) (node (node (lf 106113677893785) (lf 3490139) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953542169) (lf 704584) (lf 35737953542169) (lf 35737953542169)) (lf 12396576851988690042896) (lf 62129856929895))) (node (node (node (lf 253969) (lf 16712016057) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 12885426181) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100906021045) (lf 68725718605853)) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 12080021521) (lf 7449468971) (lf 7449468971)) (lf 12953575609) (lf 1876069)) (node (node (lf 6241361947) (lf 3359031) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608667668) (lf 12080185396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 15235063971) (lf 3457381) (lf 15235063971) (lf 15235063971)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 14295916739) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1597587) (lf 9372026984762365821102) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (lf 120960574849172)) (node (node (lf 401425) (lf 1720444884832075838) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 16912449541) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823350956091) (lf 69825364451415)) (node (node (lf 819742003801809030) (lf 3195157) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 62126769446953) (lf 15704342545) (lf 62126769446953) (lf 62126769446953)) (lf 14161633475) (lf 13208364209916567371846)) (node (node (lf 2214846491) (lf 3473729) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835849238) (lf 131953610063926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 131407411962027))) (node (node (node (lf 581639) (lf 16174948529) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 3391869) (lf 56628540153895) (lf 56628540153895)) (node (lf 855787295844221098) (lf 139654620758136) (lf 855787295844221098) (lf 855787295844221098)) (lf 8120868889)) (node (node (lf 10403094675) (lf 17114800369) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 12885426183) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691372719) (lf 14967087265)) (node (node (lf 828750302635278484) (lf 3293473) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855301943827497320592) (lf 116558433779736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412670172895966150788) (lf 9076870068535266164902)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (node (lf 1515577) (lf 12885491776) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 8389484589))) (node (node (node (lf 630813) (lf 17114800375) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 1089553) (lf 127005875364007) (lf 127005875364007)) (lf 68723839311917) (lf 122610245066955)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 16107044871) (lf 12684992683) (lf 12684992683)) (lf 9371806279240076607646) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 11274993704) (lf 12148170899) (lf 12148170899)) (lf 5436416071) (lf 66527500738633)) (node (node (lf 7084274890716363292816) (lf 3211615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524279119897) (lf 15704342600) (lf 66524279119897) (lf 66524279119897)) (lf 1080978823360118928) (lf 62129856897071))) (node (node (node (lf 385055) (lf 8389615707) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582280) (lf 14227767301) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557138589) (lf 12839492372788570325020)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 12482723857) (lf 11879702699) (lf 11879702699)) (lf 7121298999747529801888) (lf 7047258149)) (node (node (lf 4093878293) (lf 3522871) (lf 4093878293) (lf 4093878293)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 15235113123) (lf 3424615) (lf 15235113123) (lf 15235113123)) (node (lf 106115288703145) (lf 15435874390) (lf 106115288703145) (lf 106115288703145)) (lf 981901281160872082) (lf 132507192090799))))) (node (node (node (node (node (lf 286739) (lf 140203907735727) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3178861) (lf 55528894275619) (lf 55528894275619)) (node (lf 136901614280857) (lf 17046683734) (lf 136901614280857) (lf 136901614280857)) (lf 6241820693)) (node (node (lf 1433745) (lf 8255266907) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 14630821978) (lf 128105521160359) (lf 128105521160359)) (lf 139100905971869) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3326221) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 1187912) (lf 12819226795) (lf 12819226795)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3506491) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 981897982156300482) (lf 1117024664621465768))) (node (node (node (lf 172037) (lf 7584211025) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3473779) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 52232641470487)) (node (node (lf 1712273) (lf 17114783935) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823350956063) (lf 69825364418591)) (node (node (lf 2214797335) (lf 3162395) (lf 2214797335) (lf 2214797335)) (node (lf 97318524526761) (lf 16644186232) (lf 97318524526761) (lf 97318524526761)) (lf 55531042021443) (lf 128108608643239)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 135802102669479) (lf 12482838586) (lf 135802102669479) (lf 135802102669479)) (lf 1695823) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 3539325) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1548349) (lf 51133398278171)) (node (node (lf 14161207443) (lf 2072825) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 14228185172) (lf 3288703019) (lf 3288703019)) (lf 105015911309471) (lf 1810593)) (node (node (lf 32437673631771) (lf 3162407) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 56629748359235) (lf 57731273498697)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 35737953558569) (lf 126456722931776) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 8389533741))) (node (node (node (lf 1679505) (lf 16577781943) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 11275378728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 95509714830349899919622172) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 3293443) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 16912539772) (lf 1433647) (lf 1433647)) (lf 11806208975238779568160) (lf 15369789603)) (node (node (lf 120409073868947) (lf 3309873) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 131952670539816) (lf 12550824083) (lf 12550824083)) (lf 50032947060803) (lf 62129453998121)) (node (node (lf 2886000675) (lf 3195235) (lf 2886000675) (lf 2886000675)) (node (lf 94300641436780481776779288) (lf 14227783764) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 5704933395) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 140203773485263) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 117112149942421)) (node (node (lf 1695879) (lf 8389369917) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 15436128358) (lf 128104447385737) (lf 128104447385737)) (lf 9298023808194401632412) (lf 16980353237)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 1187926) (lf 16040583343) (lf 16040583343)) (lf 13356277955) (lf 125909249589412)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 31339772698647) (lf 12214403126) (lf 31339772698647) (lf 31339772698647)) (lf 630859) (lf 7449960523))) (node (node (node (lf 1220741) (lf 13577312605488242360368) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3424633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (lf 8120885333)) (node (node (lf 3422724115) (lf 140204310388927) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 11275395112) (lf 129204227498147) (lf 129204227498147)) (lf 69823216672815) (lf 14967070879)) (node (node (lf 3825410069) (lf 3293467) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849705) (lf 17046839422) (lf 132503030849705) (lf 132503030849705)) (lf 117111747289283) (lf 135805324288167)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 135801968320663) (lf 125356808634426) (lf 135801968320663) (lf 135801968320663)) (lf 7449747535) (lf 8389533803))) (node (node (node (lf 756683911430455428) (lf 2023651) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 33539064504349) (lf 104576584825608357357895706)) (node (node (lf 1220629) (lf 2072769) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 14630838362) (lf 3288703013) (lf 3288703013)) (lf 140200551833775) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3375401) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405347) (lf 139648178307096) (lf 3691405347) (lf 3691405347)) (lf 56630687883331) (lf 62129454243881)) (node (node (lf 10805829789) (lf 3359067) (lf 10805829789) (lf 10805829789)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 13429788193594112835628))) (node (node (node (lf 1679517) (lf 16712130793) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 12214902838) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472891) (lf 1810525)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 10201735192) (lf 7449485359) (lf 7449485359)) (lf 106115691421881) (lf 15772442819)) (node (node (lf 2214830107) (lf 3473717) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782356) (lf 100067638165556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328513094859710530) (lf 128108608659625)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297269) (lf 128657088397396) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 9372026984762366017742) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3408241) (lf 99517145063587) (lf 99517145063587)) (node (lf 9150449853405433495704) (lf 126459138850916) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 120960574963860)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16107217008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356244535) (lf 9298154428528259072156)) (node (node (lf 100615985488019) (lf 3490067) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 15302008932) (lf 62125695688745) (lf 62125695688745)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3375425) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835947558) (lf 125356540198966) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 630853) (lf 61030076801067))) (node (node (node (lf 73735) (lf 16175145169) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3187075) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015911276699) (lf 138554572243056) (lf 105015911276699) (lf 105015911276699)) (lf 8120885273)) (node (node (lf 5570256915) (lf 17114833145) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 12214919222) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405487) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3211553) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 102264782405656) (lf 132504104607913) (lf 132504104607913)) (lf 954875284410613892) (lf 9076870068535266394278)) (node (node (lf 12819112095) (lf 3457359) (lf 12819112095) (lf 12819112095)) (node (lf 9076626847213796245654) (lf 136351925076026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449862223) (lf 7181475917))) (node (node (node (lf 368645) (lf 1859763) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (lf 35738221977645) (lf 121510733439179)) (node (node (lf 29139004497941) (lf 1974465) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 15436144742) (lf 499757) (lf 499757)) (lf 9371810785588751548574) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3506473) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 105564391079976) (lf 12282405043) (lf 12282405043)) (lf 126457193447558) (lf 66528037642341)) (node (node (lf 10805813401) (lf 3178845) (lf 10805813401) (lf 10805813401)) (node (lf 66524816023605) (lf 14630469704) (lf 66524816023605) (lf 66524816023605)) (lf 14027448525) (lf 69826572574827))) (node (node (node (lf 385041) (lf 136905708339384) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582308) (lf 12885991488) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100906021037) (lf 68725718556749)) (node (node (lf 7822122132367603810436) (lf 3178761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 12080783412) (lf 4228243495) (lf 4228243495)) (lf 12953575585) (lf 7047258211)) (node (node (lf 2214830101) (lf 3408183) (lf 2214830101) (lf 2214830101)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (lf 129206509478091) (lf 136905372803301)) (node (node (lf 11476983971) (lf 3539301) (lf 11476983971) (lf 11476983971)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (lf 14295916691) (lf 132507192090855)))) (node (node (node (node (lf 1597603) (lf 9372026984762097385646) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3539313) (lf 125906229436579) (lf 125906229436579)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6376054867)) (node (node (lf 663569) (lf 1720444884831944766) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 16912523388) (lf 1400875) (lf 1400875)) (lf 35738356211759) (lf 52232909938719)) (node (node (lf 819742003734659206) (lf 3227925) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 91880723694654925561987088) (lf 15704662122) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15235375299) (lf 13208364209916567371814)) (node (node (lf 2214846487) (lf 3522881) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579116744491030) (lf 136351656640566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 131407411765419))) (node (node (node (lf 1122439) (lf 1085498367650955440) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3416479) (lf 56628003266595) (lf 56628003266595)) (node (lf 855787295844221082) (lf 139654889193596) (lf 855787295844221082) (lf 855787295844221082)) (lf 8120770585)) (node (node (lf 12013707411) (lf 2089209) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 12886007872) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691372703) (lf 1827025)) (node (node (lf 828746454143238280) (lf 3178789) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855301943827497287824) (lf 10201251864) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1026937276964839556) (lf 9076870067985174806694)) (node (node (lf 12819095703) (lf 3391829) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 8389533797))) (node (node (node (lf 630829) (lf 16712130791) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 1187973) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 68723839311901) (lf 122610245066907)) (node (node (lf 83418980732527781374738436) (lf 3195139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 16107233392) (lf 11879686309) (lf 11879686309)) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 119858042454056) (lf 12550856883) (lf 12550856883)) (lf 44535120453641) (lf 66527500738601)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (node (lf 35737953443865) (lf 16107044936) (lf 35737953443865) (lf 35737953443865)) (lf 1728595) (lf 69826572574799))) (node (node (node (lf 647199) (lf 8389615675) (lf 647199) (lf 647199)) (node (lf 89464347826477860678565896) (lf 14228168788) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139101174472885) (lf 14832853205)) (node (node (lf 30238247673875) (lf 3195149) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 12483436602) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 13134550210374361710628)) (node (node (lf 6241361941) (lf 3211577) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 1117024664621465828)) (node (node (lf 8338730055520019054755) (lf 3457383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288703129) (lf 15704342614) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 140203907735783))))) (node (node (node (node (node (lf 548883) (lf 140203773485287) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3195245) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 125358956118106) (lf 106115288604825) (lf 106115288604825)) (lf 12544200348022960848916)) (node (node (lf 1695889) (lf 8255266875) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 15301640197) (lf 128104447402121) (lf 128104447402121)) (lf 7084401006900703232156) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 14227767313) (lf 16040452267) (lf 16040452267)) (lf 6644359235) (lf 127558718603460)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 1117024664621449384))) (node (node (node (lf 303109) (lf 7584210993) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3252619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (lf 47834326425623)) (node (node (lf 1204243) (lf 17114718431) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 10200743943) (lf 102816082665643) (lf 102816082665643)) (lf 69823216705591) (lf 12913148743045081579550)) (node (node (lf 18143619751945) (lf 3195163) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 16912449553) (lf 106114751783085) (lf 106114751783085)) (lf 55531042086981) (lf 135805726957799)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 129207784521898))) (node (node (node (lf 79790579942186610048679940) (lf 811059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 3359103) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738222026805) (lf 52232909905947)) (node (node (lf 12013756563) (lf 16980582593) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 704519) (lf 3020251173) (lf 3020251173)) (lf 140200551866551) (lf 122060556337312)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 131951596797976) (lf 3557187619) (lf 3557187619)) (lf 47834058006599) (lf 57731273498665)) (node (node (lf 35736342749209) (lf 3473751) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953558553) (lf 128655746220096) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 8389435469))) (node (node (node (lf 1286277) (lf 1144050661371723958) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 12080021509) (lf 1384489) (lf 1384489)) (lf 106115557187765) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 17046683655) (lf 3288719403) (lf 3288719403)) (lf 11806208975238779502624) (lf 15772475619)) (node (node (lf 837756402579759250) (lf 3375413) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 136350717116456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979623499) (lf 66527500509225)) (node (node (lf 3422871587) (lf 3260771) (lf 3422871587) (lf 3422871587)) (node (lf 106115288719541) (lf 119860995244116) (lf 106115288719541) (lf 106115288719541)) (lf 6107619411) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 140203773485231) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3309935) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084382990303170461848) (lf 136354072559706) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510330671253)) (node (node (lf 1433759) (lf 1711436586065559612) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 15704342533) (lf 128105521225897) (lf 128105521225897)) (lf 9298010295745849426076) (lf 14832803997)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13624713411) (lf 127558718357668)) (node (node (lf 14832378013) (lf 3211583) (lf 14832378013) (lf 14832378013)) (node (lf 34638307680295) (lf 116560447045686) (lf 34638307680295) (lf 34638307680295)) (lf 5436448837) (lf 7449960491))) (node (node (node (lf 1351813) (lf 16175194345) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 3449251) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399648923) (lf 138554169589866) (lf 103916399648923) (lf 103916399648923)) (lf 5839167513)) (node (node (lf 5570207763) (lf 140204310257855) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 12080021511) (lf 129205167038635) (lf 129205167038635)) (lf 69823216672799) (lf 17114587343)) (node (node (lf 88520954929301) (lf 3490077) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 125907840311491) (lf 128108608413863)) (node (node (lf 86441664369572614550798358) (lf 3195211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7010591510958326464662) (lf 126456320278586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449731147) (lf 7584178253))) (node (node (node (lf 237585) (lf 2023635) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 3473791) (lf 100617059377319) (lf 100617059377319)) (lf 68723570860085) (lf 104576584816600607743361050)) (node (node (lf 29138736029715) (lf 2040049) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 140200551833759) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405331) (lf 98967321215016) (lf 3691405331) (lf 3691405331)) (lf 56630687948871) (lf 66527500755017)) (node (node (lf 10805829785) (lf 3391835) (lf 10805829785) (lf 10805829785)) (node (lf 66524279136281) (lf 139650862661696) (lf 66524279136281) (lf 66524279136281)) (lf 62127843434569) (lf 13429788190295175299116))) (node (node (node (lf 1679533) (lf 16712130745) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 12482723845) (lf 57727649128485) (lf 57727649128485)) (lf 103916399665325) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 12953575613) (lf 15772442787)) (node (node (lf 1946378261) (lf 3506485) (lf 1946378261) (lf 1946378261)) (node (lf 11363446580124630417428) (lf 102266661453876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328519692063703115) (lf 136905372803303)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (lf 6107586579) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597575) (lf 9372026984762366017710) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3441009) (lf 125905424130211) (lf 125905424130211)) (node (lf 9150449853405299277976) (lf 128658162139236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 117112082825364)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 16643981317) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356244527) (lf 1826911)) (node (node (lf 711652314142883974) (lf 3522835) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446959) (lf 15435874321) (lf 62126769446959) (lf 62126769446959)) (lf 14161600707) (lf 56631493189671)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835947542) (lf 126456051843126) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 761933) (lf 109412288176132714901618730))) (node (node (node (lf 188423) (lf 16175145137) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 3219847) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (lf 8120868937)) (node (node (lf 82814444134824463330082835) (lf 17114833137) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 12482723847) (lf 129205167022243) (lf 129205167022243)) (lf 106115691405471) (lf 1144036915530023070)) (node (node (lf 6789122479188201341064) (lf 3244321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 105563317338136) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1026932878448541828) (lf 8781695141208057757862)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 100949364644900102929465414) (lf 7181475885))) (node (node (node (lf 630789) (lf 1728691) (lf 630789) (lf 630789)) (node (lf 127005338427555) (lf 1089543) (lf 127005338427555) (lf 127005338427555)) (lf 35738221977629) (lf 121510733439131)) (node (node (lf 46732801155093) (lf 1144052860462170304) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 15704342535) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751483038) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 11274879016) (lf 12550840499) (lf 12550840499)) (lf 126457663250566) (lf 62129454227529)) (node (node (lf 12953329821) (lf 3277149) (lf 12953329821) (lf 12953329821)) (node (lf 31339638497305) (lf 15301640264) (lf 31339638497305) (lf 31339638497305)) (lf 16174948559) (lf 69826572574823))) (node (node (node (lf 647185) (lf 8523849851) (lf 647185) (lf 647185)) (node (lf 89464347790445215167578120) (lf 589829) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 12214255633) (lf 7449468967) (lf 7449468967)) (lf 12953559225) (lf 57731139264549)) (node (node (lf 4093911069) (lf 3424567) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 12080300084) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 12013854883) (lf 3359079) (lf 12013854883) (lf 12013854883)) (node (lf 136901614297257) (lf 14630469718) (lf 136901614297257) (lf 136901614297257)) (lf 14698569923) (lf 140203907735787)))) (node (node (node (node (lf 873787397950718084) (lf 9372022478413690945710) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3359091) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6376054855)) (node (node (lf 1187977) (lf 14093884496544365527102) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 17046683653) (lf 58827831894059) (lf 58827831894059)) (lf 35738356211743) (lf 69825364451407)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 16107044881) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8338874188302428700867) (lf 13208337187768711561254)) (node (node (lf 4228128799) (lf 3547567) (lf 4228128799) (lf 4228128799)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (lf 14027432133) (lf 129207851638955))) (node (node (node (lf 1237127) (lf 1007715) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3441021) (lf 56628540137507) (lf 56628540137507)) (lf 855787295844155546) (lf 1549304248150851608)) (node (node (lf 14161191059) (lf 2089201) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 589831) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 140200686117047) (lf 1826977)) (node (node (lf 828750302635278472) (lf 3195173) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827363070096) (lf 119856968712216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1630279) (lf 1908841)) (node (node (lf 14966579351) (lf 3424597) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813353) (lf 12885606464) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 7584129101))) (node (node (node (lf 9887797121271134814212) (lf 16712130743) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 10200743941) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 68723570810925) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 35738356260913) (lf 15504023779)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 125355600674856) (lf 12282388643) (lf 12282388643)) (lf 5436416069) (lf 57731139051561)) (node (node (lf 2617548835) (lf 3342687) (lf 2617548835) (lf 2617548835)) (node (lf 66524816023593) (lf 16643981384) (lf 66524816023593) (lf 66524816023593)) (lf 5839167571) (lf 69826572574767))) (node (node (node (lf 647215) (lf 8523833451) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 704517) (lf 101716168335525) (lf 101716168335525)) (lf 139101174472877) (lf 14832853197)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 12885426193) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 128108474425541)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 128654940913716) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206509461699) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 3506535) (lf 1351717) (lf 1351717)) (node (lf 136902151184565) (lf 16107044950) (lf 136902151184565) (lf 136902151184565)) (lf 6241820755) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35946b58b570eb22f5a6b5c7650eae2d7a6b2cd651831359e36f870a9acb2f743af8b649ab311f41c04d539ad60dba696ca3110d5345653b82730c6229fa4b8c9711aa621aa689c21719f31b943844cf790a61c22666c2310e79332629887069977128444d4273952e33241394a598dce1cca1c6c231076909ce1398a97071a296442f8a6b077a32aa52cc96919560f4453187790ef62a1c54987bd118a2a6a4b4c3bb10e923b666b8a38871b09cc1dd8d2d14be299c1c68cbb11d329ec1c9cd6714fd0e365338273152e29fc65583bb10ea34b452f80fb14b22954010838d14d6342c6608493072629dc026813d01de18ac53d4393846233e21c6c73f071a0f1453187790ee62a1c5458a770d96152c6668d650e3d09ce54b88ed14ce03ec53f827311a6231446788bd14e62a6c5498a9f1a26124c250849b14d629bc42f8d1484e723b45338d2d14be009c01283f908161034437887314d629cc531834306de259c4b488f311d2287c523894f132e09cc54f8d630942189467b889b109608c411d87d10d921cd45454273804e008c45d8a93063609cc1c988b51ab2138a6b5c34314d5358e250889c9a37009c011823b0ea609e24e2ca2f1389270652489c091db23b4655c8d314e523b647688bd153d23b653f80fb11da32ac53548ed94fe188401380230942227452388f3129a27b46b5873f1ac62a4c4768a631a3609e26b5cd2d14be101443a8cbb1ad329ec6b3c62b14ed32ee4288a59004203bc65d838105c20e0a67ac31b04f923b639f87790ee623b45438a8b07261b2c3eb8cf5199935964fb89ec9ac71cfc3b7877513e7358c54548ed8e7e1de43b98a87151633343eb89f3113623b45274d63999a2a1a4c8c0810962243450689909ac308c43904d5f909a339e1118ce6931728dc4c54d5d8a961c6a6adc6e110b1356622c8a9a9aaf088c3bb8d558dc21c222d6c5ab0b59354e4788a329aa30d5c233837e9223277c473c08111ce24426a7c44f083d32ae45e8a9f119e2a4c4628a9b10be342c66083ed10ea124c1188cf914c632ac545876b19a5353642a87a29a971fac44c4d4986860dba6a3c3ed10e934b66968a7e9a8b11cc4494d4382ca110a4abc8f112ad254651789509a83319c4474d3f948e23cc4f686fc9a7b01c4299870c999b00a40138ccc98cf319c4b54d3b8fae34e6365871a9a6f1b2c38f4d358d961f5c3a0871c9a6712cc68a4d3184a61cd2697c35d098e10f2696c63314ed34ae18480949a53265c2724d279a4a265a2d6c5ad113126264c484649a4b28f44b449ef947a27ba66dcc610fae336a691c7e10e4525ce4b98a49132923ae4758a2c9a432584492ca351249347e5168a2f1331347644e85b51135242604081511212249e51b89269a371cfc0138023047609f4545831b0ede2a4a68cccd91139345e3ee88989a2b0d741d94d13804e009422c837312ce344c4b4495392a6138c476899a99f31cfc45e8a9f04a61de45458a8714ee33e42a586cb149e327438f4d1391e623a452389971136209c2714d119462343e64e871c9a1b14cc0384d0b90be0d541f683b29a1311244474d0791da254a682c52d0c21340e4b388f3148e2262680c88f19ff28ac67eca3d147533ee66b89669957009c01183ed10ea1cfc67c82791956291a67cc8cf11361f5c5494cf7804e00941a1836f072a31d44b34cf593de1c74679c8e913f1332e665895299e3088c3844cef8fa21cd2676c5f10cfa1992675c36f19d323c44b84ce78eee1c22672c4771125338e23f807099c328ac51e896906dd337e1aa83e9076926f651e89bc99bb100c43a4cdb913633665148cd79492291a66aca9319a71ef45434cd193ee28a2667c5490e35333636586fc9997286c5184cc9917a231454f8877153525265138948998f10744bfc8f312fd26ae52c8a55098a130c04a4955804e00941b748ef92aa23bc4d54cc58da6212a651cca312d1330e2f08a7a99830d5442f83ed076932fe1a2844f06d532f61a183bf04760dbc38f896713ef29244fb4cbb90a2213c30a8617070206542d0807099730d0c5238a4d11e623ac4b3899512ee0db42728121072d32be2e38cae996f204c2e38094996b0adc3d44cb3849a1dcc39c4cb190ba2162657c30d012932b613a89f7195729244a64ca990ae10bc3324ca78dca2162652c9ef194728f45154ca1872a1c7464fc979193b286c4fe40c381862162648c8fb1921326e21e81c10cc932660b28664992f23b44f94c95820a0e5a649c23b072932463e0805e991f23a44b4836c991b2184645c6e710b1237e46f80d311ba002a644c70d0e0e1de41134c878a42185a642c9091907017c47ec8df11f932063e9871c98ff23640054c7d8dda160c3d34c7b8016017c46c8a3511f531e61ca8c77945231d6524897298e711d44494c718b021acc3314c6f894e226a636c23f048231ae005808111ba28dc4844c6992120202633c8eb147d31962898c638a1e1e82630c74910d5317e129873898bb07fc3864c5b8a621c3262cc75510d5315e074861698ab14c430b4c53842a0e0a628c0ef0c2d313e1ea8b8a989b2e2c625c3df16a131265f5874917dd311e07880ef00e22bb457c83c7160131165c686311721310e6208b8b07aa2db2620c3c307922dc261fcc3f183630943a08c32987f30fc60a8749183130fe3a187551845) (q (ReplayFast.packedGroup 6 0x217443a4e95837610f2749c2af0875241e48380809d2315d43d04e8f8b421c326ebc54b1bad3a362cd870c9d1711844474e8985f20bdc1ca40d581aa11841b64e8791a62fc4741ce8317a13a160be836c9207017c4ee89029d0718c45f24e599cb22fa2740c5150f4139fe3658be892c71eb45f948dd91ba002a47ec31d00be23f44b14d4d9a9a10ea4d3ca27134d39f6066836c934b28dc4d24e7b8176061407b4e7983ee07d421d4e7785b210ea73ac7d1116539ce11f86d70e3939c63f088989cdf0adc21d4e6d84463542735c3c316e939a63188bd09ccf1eb45f64e6597de396c5f94e638bce2f9a730ccfd1429397e37387a29cbb0c0c3d14e5b8f7a2fa272cc7bd17dd395e12983b093f728bc4fd871c9cab0d2c253841e9ca731bc44d84d589362e2a269c25907710ede26a808f09a50ebe1db8851075d34c64328d309ca312bc727c6a51139366637588651b3137a642188471c22226a4fec72113f627f45178a1b149a25e46f4889a9b4b0d7442c843b088213146d24e4d8aa616ec2e3883c9c97328c1b546938d261a440384e4989ee13bc1d84e4780da01bc2434e458e8621ac668871e9c870e0c1bf819101e9390625e8113076538fe5d88449178d38f6018870a9c770f1471cc34b092a0e5271bca21109532863698ca09c6b085c3844e258476389438d4d2b808234aa719c02d0062185a718c7750e1d38be1a28343171138b633286670a36161a715c6cb0d9a3082483ca35120d38a628785869c4f0d141b54e25993e0e52711c66d1a11388615b87a688372c14586841b0cfa18ac58449bf945e26fa70fc5830f4138763d68b2893e328bc4f84e119c22293a70dc79f0cd538561a18d7d077a38524d4ca2f1351386641787a09c2f1b4c3f08dc69c2b28fc4bb839692f7267c4bd4e138dc21c1a708cc9d0e35383e37082230e19383643f889a9c171e7c2214e09818e059a6f9c35510b137ae3e887a29b57210c44d4695892613a220dc06100ca106c5848695118a36ac5924de384160dba588ccd9113128ee3c9889c945b0d9c42c441b8d1a106a479cdbf1131106e4798b151652106c6f188d5119e2c045168b24883723cc6f58b2508361cfc59488f3162a1ef43a18b211632029405187b3107a1fd458e441b96222ca443d88f3162a19b45868deb164a21ac3de8a2b164228f445f8a3b165a223c222841a9bd72ca458a88cf1bc5372e12687349b5f34246d4ccff10d5368e3e8889a9a17124c1d84c8b86ae356a523c76b0e6923ce4798df3165928b61ea8da891e72c4403080651b5e1a543368a2d088a2c3434d88950bce2ca443d806300c2223c51c8a49139a291c325889d1132050c2498b050c622c9446788d31642123424888f306ba37bc42f8d0b1b46322a516cb0d145a2c044698dea945b2c34588869b112a179c03080651b5e1a54594887b0cda28b45258a3d1476273c32581431b96342457e835d1afa2bd46f5885f07da21d41c0837f0c161c0442c4dcb89ba23ca516cb11165221ec042808300c601840438065113a22646b1849309361f4457c8afd06ba10ec21e81690032006c15d85850dc21e823c9ccd910d5106e34d85e7145628b45148a3d145e29244e78a4d11021e4c325889d0682050c249841b1b95381e2b187a09c0b293c4168a1994362862701c74b1ab936a66d48af49c030d6c42c4dff8936226a2fdc019003a17ea6fec8470729242e48580809bf71b7c6fcc7690e0d365e00d81651b2d37de2c287a09beb215c2c1866b087231f26f9c8bd1be336dc5924def8142027c2028ddc9bdb1dac36f87089bcf21f4227888e9b6f379c5864da987920f846db8af915da04440778da89a1321f46844deb9bce2c926f4c8430729379e3188b049b5f1a346d74de59b7e1c826f1c7bd1641284e5238a491425378640e87a091e72be45968877010a020c58084d91ac6291c4798a39111e111422c844915ea2bf46efc3570879377607781409bb723b44474c8b9b421f5c58e8c8b163137663e98dd78da61c6a6eac34306d5374e0a1864a990f03346434dd181d20e126e7c41101de10526e6c79b0885372e21e8afc9b4321fc6d04dc98ed620726e3c23b0e3933ce11d884b0e3a33cc5104dc58942358c6e1c3951b8329344bbca2f12ed36fe5268dbd945e27ea3c9c881139a287c5238649109622642b186c90f261f443d08b1c9b771b9c3d04db986aa1b7c42c4db78142027c1dd83e1027e2bb26dac20b06e536ce11d8db1863609ea6d7cb091b5b2c343158b049b5718b45864da98142027c0418aa5022e04741f581409b4f27045144da5819205a26d1c083154a031408b4da18faa22626cfc3f70769367622288929b37096439e4d9984b21ce26cbc5870cd5267652984e511e323c44ce4d958fc21c6a6c9c34b072d36461f6835506fd363e2a5871e9b1b1f8438e4d8b8bd2236a6c4c1051b0f12541cb48dd946e2372642cc85010136161a183969b0703541b64d81888e13926bfc3d5068a111c1b548fb91f6017a63fcb2d0faa2c8246dc8db18fd35f622c888e9af7035c1b64d7981021fbc48789dd141d227e24d889e935b28d44d6448b8a1e166c29d4489891601ac2444d778be219926bac877111e28e44798a4718dd35ce129829899c712046714d719002095c39a4d6f87de0ec26b6c5a10a6935ae2d0853a9acb) (ReplayFast.packedGroup 6 0x2fea782c92718d13c0e78183df07aa2d3a781cb5507b22dc2780cf01079a0f645b64f01969e0f0c5a84aa3888e2a8a77fc88311022eaa77ec88309a93bee1a583949df30aa43d24ef793ce1ecc50d4ef581e211ec1c04ef39de62d441f18b329de70f3c1e68b2e9de32e643d98b949ddf06ec0b44eed87c6011413e4eeb983e1d745b54ee9860e0c2c0fe4ee784ae1cf2772cc1b0f6630b2771c2b70f453b862e087a09dbf21f443c8bb09dbb1eb45a34ed390f621e46054d8d8da6363226ac4d51da53b6e24d84a71715135644e8ed109a93b667688b9b1b422e6276bc1bb02cd3b5661887b3183d3b4e5d18d6317113ac67588c2b0f66306271ec02f1c793b46253889c9d9f2ebc5cb834b094e1072766c02f005a0e0a765c6ef1d930d6442c4ec790fa21dc5dc4ec58be63b0e37688589d8306fc08b4ebf8dd21cca75ec35910b207cc1bf4ebb813e013275cceb716a20f1c5974eb787ba0f145994eb18f5a1ef460b4e3795322c940384df78dc2387a69dc7bd18352ba637686ef003d2b96018853115a12b8630b81930c212b761ad85f510b12b6643d887d17552ab600c835b15592b563de8b7a95a30d9c01f8041075d2b360368166959300bc0168386958b010c020873c8c4f1b2c11d89cd0e3e189c1cc4ac18e1a29760f78a5c957b1d8c4354ab98dc21e8c38481f914b92ad61058cbe95631d045b04aad81d22aa61c1838105c208a2552c5f10b0615ec32985370c212a8e1a283d104160daa54ec495078a138a548c6e10be214c4542c5830a3d297616c822694ab0d2c24a83c504760e544b9c97309c5292663286e10a6637da51ec7411a75007e54a801e946f2a0451b4a3594fa28d2517ca75145d289e5368a26944b2a745124a239532288a50fcaa1143d286e5488a1a941b29e45064a0794d2281a4f5ca6113d527a654689e893cf2a244f349e594ca27924f1ca7113c5278654289e089a72194269404990ba01224eeca5d13b9274e52d89d2807b00ac01e403394ae00ca4c9c0211325025617d8eb0809b00ac026404b8056012a011c0970045011e04b8046804700d40114047806a011a00bc0170129005600a80948027004c04a401f95ba007a51bcac9003d28d6562801e945f2af400f4a27956a007a512cae5003d288e570801e943f2ba400f4a1b95b2007a506cac1003d281e558801e93d72aa400f49e995aa007a4f3cad1003d2796556801e93c72ae400f49e1959a007a4eecaa5003d274e551801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a4c9ca55003d0236046801e807f00fc00f405f9326017a040c9dd0101002e4ee800a939727744e549b193ba26c249dc9dd127523e64ee88f8925b27744964915941a2452480ca0d1201239650688e491c7283447148e1944e23824a0ca271281248e5138922923b289c48e46dd946e1b724e7ca37140d26be51b89ae92b728dc4ad493f946e24fa48dca37123524be51a892e92b328d44ac4945946a2512425ca2f109502de51780b6939b28f471b490f947a243a4e4ca3d139d260651e8980934329244d0499f94922732486c99f1219261e4cf8986830327840c0490593c224124dac9e113a5268e4f089c88b6f286c2db450b9436142a425ca231095268650f884a9263289442546dd93ca1b72497c9e30db9245e4f586dc922b279c36e491393d21b722dbc9b50b6d142e4d1850a921f268428541af926206ba0c0c92f030102de48980b6921b245c05b4905922a02da040c90f01012406486808080bf241402f48ff91fe017a472c90100bd002e472800a91c7238c00548e191c2002a757c7490e9e2f7265ac6ef196932e61e08cb898db00e46364e4d808639326cbc5f91b2d311e0168c4691b3009c46c4e458d96391274cc6e11d31227e441889e9a471b4c69144d386be134a72bc8651d5d39064328e569b730fc47204d7190ca36e265bc6eb1ae132ce0218cb6821b00dc086432181360c8218fc09b063d0c8e04d8322839702640e540dd804a0372637c88318dd0c7604d831c8423009c108420f804e083a085c0370215091601c8244848700e412142478072091a295c0290a5514a601485288ba702742e940498dd632ca011c0230091011e011804681b7009406d4eb590ee226a759c3ff1aa13ac60518eb09cdb0fec7364d6d806235b26b5c0311ad5154e02185528aab010c2aa45578086155a29cc0310a71013601e804c8bb702942ed40f3805a03ca07ac02d01e903de01680f68673028c19c433781460cda19ec0a306790cfe051833e83b702840ed404b807a012a657c043195d045e01f8116823700fc08d4119807e0462131c04104c50976020825c823b00fc08e4535806214d207cc02d01f10cee051833a845f00bc117426180820982132c04104c9097e020825e8a7700c429d4537806214da29ec0310a7908b6017822c845300bc114422b805e08aa113c02f044d39ee0168e7a9c53166c714448b8062122a46cc6cb0daa1b5c005820f11b228d449e4eb185ae0cea757c35d1cad3ab603784909d5720247544cc59426226a510ca3d14423312754c5810f413a9e2c086e710121e82752c77310e93a8e3bc88749ccf399c5f74ea186d625ae517896a9d3f1a6c5f34e9d84421c22501ca3d14053a6e153830e9d331e842cd87069d2f))) (q (ReplayFast.packedGroup 6 0x1dbc43a50698fbe0c54834500986be4022834ce051135419e3368d9ca0cb08ec77d42358dae08d438e50638c224186287905f8b3614da7c0c84d1f0141763de8c1ea0b71a1c308404d809a0502747c6e11d1e1b843868709105e319429a50598dbe1e1282bc2eb04f541562f886870c29403680681caa0a724ac4af86e118fa1e9c2bd904703fe0dc4069860102a2212c03d8fd183d63f42828c96b06d93f061058fc11f51413e33a86771e3218142254fe19206257c22783451fc14136441896719d2335c52288991bce1f7481cc6750cee40e2572c6e10be21854308885901c60d7c5724541895212ac227834507ae360c06a8cbf06da3fc44ea88ff0402033c2e788e10a824062825cd1d113608040d382f31fef31a43ea8ff6a093166c3344fc38f7a2d7a7d3c345147225fc20e82f3083e28fc4b5903d01022404634895f12563f0c2f28fa702a208047dd50478a6a1c32633cc671bcd41161eb8d7aa067319c1b64fe1997e3f848194e118fd615247088d4aa0870014055844b05494106136882ca05b1f143de902d19052b062f88b9117fa2fe442f86e110b20d841af8a3715ca2b0463e503f8f7a2d0281ec025004e0dc281dc73f0e9a40c443a50398f8a3c6281bc9c50c51397e14e87d10fbe0a944af89031636397c58b503580b20d140ba816d06e240ce2118201054940c642e885f172d40be3de8bd6a05b2a1c3b58a8aa0571ef460a4fe5819a3f9255cc76b1571360e1eb8d831e7e320a814c49b1e57111c7954fd389362272225c34508963f4a807d00f0cc5409e67f8de6a04b29743d3502394ba1c22810c6c90e39407e2fc836110b140764ac82a4a037179c6005019990623ec63488db0fba15a42db5017985a1b3460d50158f5630b27a2c4471e89404e1af90118dde2162653c35f194d403e0dd8668a01b240449c500b84b61cf2804c2550761296660a8c1710ca2962803c185017603ca802c1850c31400e4c08996a0031d4411d886b18ee3bea7ffc5f10d0e18540668d9d06d93ff61a28ffc921336741a2836d083e107406981a712113ff62268e849ff7165c6414ff998d23fde4ad82a49b070d142268d829fe73fcc20e4ff588463fce14e87a288a31144165841c9fe312ac2548c689e4b0d2c7924421883a10841a9815098f31d4411d8c7910d53fbe57a8013002e00545034ab9957221627f6c5650c913fae4c08fdc9fd323b444e4fe797d61f5c5f741a3834602c40a84fe58cda18527f1c6cb0e8e1bf27f0c1a51f893f7e1a28f6c9fbb02ac0578423139a0bc47e84fdb868a113c6f38597198e27540b9817d083e0db44ecc96b1305275633c88e513ad24562cb8345089e19e44ea89d913ae249402f8f3f05961eec4b38ce9084628cc0a8886b000a001c05a8751122a26827ecc01513c93f5e00a8a22998f0d146634f119e2203727eac7e118493f4e10383709bef2fc42f88b251532306c7e786e11bee03b407186110f46288c29982ad00e13f463c882a49f9f2fc47e6c5f10c293f2e7138f3f1f93080463d4fc78a6218427e2c3451e7e0db447280ab125605427e1c345147e28e44b5884b12fe107c20e81eb0f2a0a9402c820702a23f0606983709f730d142278fbf1a3a2934525896b19fa26047bf8f3f1bce107c33a8fb9124a23ea7dfc345089e2404483892b1f7e379c33a867711f6331e79f82cb198e259a7dfc345147e28e44b5897f1f72107a7dec79505493eee06c83709f730d147bf836d1f6f034c0a84fb5993a24c27d9c3d9068a113c5158a2919fa34944c08de71ebe389c7bf836d0b2e0804069860111f623fc47089a1124a256436c81511f630a942114faf90ba1cf27d6cb810fae2df27d5cb7f0faa2e027d4c6d10d9e23727d3c5e30bca23727d2c1f505713e8e2ef8c049f432f3c24a8ba09f3f0d7c1b08a1e9f3b025c04d827c9f37107c7ccc1430cc93e5e17682f704e93e56475898292470e5c744892302193e4e7c482a49f231f5c5e24f8f97863d643ba87d717913e3660c87d5182d3e2e5e387d517913e262f18f878db2212a7c2cd2706d93e0e3778f81855a1e8a7bfc345089a3df606c836c9ef7005c00980409ef3249c4ad82a5084602ac0a84f778dc21c327bac6df0ed21c227b9c20b0eba3dc64b88e269edf25ac7b6c36d1ed7033430a490985e624227b4c5c11c513d9e7b0841e9ecb0b841134f638ed61c1a7b0c98714a53d7e1ec8f3f868a3cfa7aec7d718dd3d6e2f185e511b53d665e1876b17893d5e7a689cd1eab17bc4704a3b89360f7c51d4f538f9a017c5054f51962e2b4c6424f4f8ece2f5a643c9ef1a4a1bf4643836e9e9b1b647a5c5ed13993d2611c823518d53d1e3b3886a96232c444354f459afe09bc2714f4396ce3cac6194f418636138a79fc44b1e7b081c1b54f3b84fa09ec0ef82469e7317bc2f6814b18d53cde24d8bbe9e6b09740f687089e6723c45294f3183fe1c22797c7750e113cb62538c929e570c6c1e884e29e531dac5ec4f27923a24a2792c4a7072d3c8e1de836c9e431b4c3f089cd1496226278fc5c70aa53c7636f876b10ba1cca78dc5f30a62147a78cc4ab0952321278bc85507653c5606e88e3123d3c4e0a68c7a9e23247447f4a5586362952787c34513993c363d58c349e0b3c140a749239246242a785ced11e1327345254d0f8476343a783cbfd100e) (q (ReplayFast.packedGroup 6 0x2c9454b83bb089e220c1a2856517e2177c0268a4d1496293c4e28cfd130228646f387c50a0619dc33a87ad0fba2394481892b12be18143378371068a09c4100826d054a20b421185a9034618a2026c5df110622646d087d70fba01342254503a072379a225cff1089e220c1a2844b06e208041058a491bce28fc4df884b0c0e140c36e4a498cee19d478c4565892603541ec83d716922c8c56f8b25152e0eec2278883068a10642fe8565181e29245258a4f19fa260450c8de70f8a19c4339894711f623943ee8959123e369c1b880dd000a3f726d3c27104da20b42e78bde9493179c44188991b421f5c3ee8a49009b03340264a499fe2113c441834508960dc4100820b128e379c51f8a391096267c36e85090c91251e33886731e3115961ec83bf173a0f5c5a483bb214e17c433e80cd01c618441b881ff0416306c2988a230dca1eb43848c2d0f0a219457240d5889e220c1a2854106da03542b2889d149a292c4758cfd157a379c3028bf08acb29244a385e71b4e15945268a4b11d633f455e8de70cde2fc26d3cb23160e2af433790268acb220c44c87dd197e080479f8345089e0db44aa87bd1fe2369c55e8bf11efe034c3378f1911ba379c2b28a39133e19226d3c88311321f747f8895b0fae368425484ab068a113c1b68955145628c467e89cd1bce1b742838ffd0ce220947f59018928f12a479f834512aa220c4a38a4d149623ac67e8981157a379c5918bf10cee19d43d68fe0928f12a425384ab1492220c44c8da11b4e1f5c4a34a4995be18b45614947997e080479f8b2321662af41238a2b1492251a6d3c88311321f746d084a9095632fc1008f3f068a113c1b689551fe229245158abd17e23dfc8278f791bce261c5224a49868a113c1b68cfd1302379c7fe8f788a83113c441834512ce33a44bf8cd7148a28cc44e88991b42379c3e28abd0fa21f7461687c3152e2b7c5918d3b0dc23c640b98ff481ab113c441834512aa0db406690a701aa22745268a4b11d633f44c08abd1bce107420f8adf164634ec607866d1ffa19c43d6829d029a191430a861b185a3f2c42588530be614cc36a87a70f463094404858481ab0d14227836d197e080479f89550bfa220c06a8a4d1496293c4758cfd157a379c56f8b23181e3ff433888fb11ca256448f8bdf1fd6150406e40d58952129c65f82011e7e0d14227836d0bfa1ef444188991b421f5c3ee80d51492179c8588947048e42cc7f8803b006e2b7c3148da7157942ce04b809b16461d8c55e8ccb04f542c648d895b054a360c2118983130a212c4da86dd0a1219426c1c14d028e0372524ccbf04023cfc1a2844f06da303c8588abd1ffa409a06ac88311321f746d084a9095632fc1008f3f068a113c1b6895501aa033c85885e7149228fc51c88eb133e2af456f8b2312163c6447086711fd929261a280d50fba1f5c3e884a90956113c1b680cd1e7e25543de8de70cda19c44118827104a185430d8f5110a6213c2fa85f300622b145248acf16263c62524c5211e7e12a4255834512aa3d4408f84a7092629246c18f19128e00ec01a8abf1e7623be477856094932c6c57b8a4909a6024408b50b1895212ac4418c0f15962c3c55e8ff1145626047bc504ba0962ffa857cce9146621ac856c76717b9412e3188bdc9213242482588c516d1426e18b84e29af70f4c6bd504b9212220c1a2909b11a623145718b27186a2f3424d844707a2412a855c49b20e942a64418c691fe241a2853c5f10cfa1852852c7ab17f9244648886a6a1473034850c69b17fd426e484909b118a30d48418bcca13f145484ec5bf0aa5420e1e89082a137234c484493b913236843eb8c209213220c1a2890916ce2d9484d8b551e06126c223893b11361f443ea87d716c62d8437387a316ae0a743b08f95883a3e54435493b888e0d145268a4b14a625ac475898111e235fc1b68c59083a107c27281e1058e05bc0cd8129041e072c49d8942a13724244668b68a13318b45ac504ba09641d284ad09517a5425e04e809b1059425631b8be4a1272f6c31b8beca123220c254908f8fbe226a846cf9d04162c4a845c62d17a1422631b8bd69cd318b47345087805a00c453e868d0c3542063188bdaa0ff2ffc838cbdd0c6230ca7a2d07711062f2424d8a3b113a2934529896b1e8923d647a80229fff09f413c82e906413eee1a2844d1f753d0e5f7862d17fd2426441834520fe235c83b9081210e242456f8b231796126c7a1490991062af45158a29146634944c08cd711e241c483a8d1d11362efc55d8aff068a220c34d8bc10d023ffc5de8f7f121141c624d9071177d421e83b8883068a30cc56d8a93163e2f245ee849b088e1d9c4358a2b145234944c08cd71e7e35fc1b6841f083a347444d8201034e02ac0b782f30102240463488dd12be24ac1528f4d02a1420683b908121062f2c842cbbb0c622efa841c883093641d4799889ca103220c6198bc917ba1d9c51d507f919a41e283ec5f10cfa198c363858120f715ec2ed507998062f843188c38a0ef0f641e88bcaa0e3349424d83450d3618b48388bc09e873d0c223904b9332265c4ca896b1302335c79f8e27083e412c20e5075888e3d02839c635177d41c67ff8bbca0df18d45ff4f4591e23d12836c82d088a0c4427d4f439796111c7a14f4598663d145e4506b90ba) (ReplayFast.packedGroup 6 0x27543a687d7046a09c2135c96b068a113c1b68cbf040207fc0b9903d12a2220c47289031906247c4af89b9054a01ec03f87df062a0bbc7e2866f0c8a360c42586c904d61cfc416827b008a174a135c70911a62f0a06ac6dd04d6220c51c8cd711321f5c06a84a721061ef4283426b81aa0eec25484a72106113c44183451bce1f143e187bd0f5a34ec655812b04d619cc4a3890311f61f744af88992076141c5268a4b1b7a260411a82a5084609c60a6864511b609b636a884a84d7420c253844f0f7a04ac6558d3b0f5a1f0c3e28de701aa12a425582710cee292482688e5120624ac4af88830fba22645278a19149626045268dbd0776420c1a2903b0a0e08d4152842302a2034c1b8826b04da1c842d4882c84e3420c0958cab1a760eec441834513aa05f40b9903b0a0e1f5c44c8a4d149625ac6de898106e208d421182711ff1141e81883bb0a0d09c6136820104e20f5c4348883068a1f7444c8a4b149e260450c8423105a0a942e7895f139618fa283c87511a63d6206ac4a90956420c2278883068a34ec655812b01aa28fc51c896b12fe267c66b8cbf06da3cfc44c8da104021f74634895b054a108c0b780ab19063de446e86711e723fb2095c8d315fd0356441844f0f5a1f0c6f387c52106129c6558d3b09520d1406a8f1911ca23fc48187dd123e25244af8899149a292c527895112d6260465f836d1fc208047f5866f11c203742f685691096141c36a85b7048e20a4415812b04f534ee4698aba81ab12a425384ab11060d147fe817312da259c683897f19ae108c44c87d70fba209c4118d3b054a257c4ae80d5010134ee10081e504e91b762278883068a2b6c5498b1f0db222745268a4b19fa26046f38451083a107c36e810b87a2042a36ec1730b2e240c50488ff12d6113c1a28ab5197e0db43e5820101561e444708f571f12275236cc49b0217234c5e4404d9212013408586dd0db234ec6fb810b0dba2c8c56f8697089e220c1a28c0f18021a943518da7147225fc66b841f1136050c7d38ced17e1369e607907707ae2d240ec8b2315be2a5c2278883068a379c3e2866d0f861eb43638c2d0b9a369c33b88e5190624ac63490a9212209c45268a4b12d626041b88fb7083d34ee36c810b0dba2c8c56f8a97089e220c1a28d3b0d3e1a847a28a3f147225ac4bf8cd7197e3cfc20e9091113608047fb4f458d421a7c2278883068a379c3e286430ce219cc20f8c83130e31a452990909a77042c36e8b2315be2a5c2278345181e34ec51f8a3912d6237c1b68bf11e7703348534d3b82161b745918adf152e220c6f38fdb0f8619dc46f89671a761a946004d3b889e220c1a28fb91f8a3d9c84848df889e220c1a2897f19ae107c8488d1d034e3efa36cc10b0dba1b6469d8a3f12d6300434d810b0dba0f5c5a48d3b147225fc5208a19147e126c5e581d9112e2c8c56f8a970d2e113c4418345181e30043518f451e76177c4d088df0f861f1471bcf191f7609c482048df8bbe2b7c5918ff1181e26fc25484ab152e220c1a285cd0d8e1a0c33f8e37058626dc2c78fb10c0e3e2436d88de936f12a42558907136e18ac2e94fb1924e0d1402d858f0c0e034c7bc815103d6108a79dcbf10cfa3cea7a2c49b17962c8c56f8a970cda40e479dcda71cbf1eb46164d3b96462b7c54b8d3a8db3042c36e8b2315be2a5c36c8ce9148a34ee6f387c50f5a34ec607869f128d34ee616866d09362f2c5918adf152e1a5c6d38d3b1491369e5f88fcf1aee401c0ec907c8db31b742278cbf0402369c51c86d91bef1a6c60046d992fe0d141b680cd1e7e12a42558b2315be2a5c4418c0f214e2fc47bf80d318021a8c2ef8ff113423de436c88dc9b4f3cfc5918adf152e379c7fe87c31e3234ee3518c008dbb113c441834507b21d8c55e8a2b146228a467e8d251302286466b8de70f8a40f41b590911ffa1f0c3d682010dba107444d87d71cbd1b767fe8345089e40f44418897212e23ec7f089590c863ec22b2c41d0f1e226a2a0ca2b19fa379c441844f0b2e34941ec8ffd13023dcc25584a91e321a7c7d989148217042c619444b868a113c302836c82170f648578f4307b20d14227836d019a429c851404d9212013444190770896420c2a08bcb15fe2af45148cd7113a042c44c444b9e8a30ca026c909089e220c1a2907f009a112c44e8a4d149625444b588eb19fa26046f387c5083a107c3e187ad0aca05cc1a2844f207a220c65f836d157a07fc1008b231a7630b464188fb11ca1b844dc8959123e1c24152873f00f601fc18a906905de3f142e9827b0cde01146c1444b889615961ec8c008897112c52688eb157a3002225c541110622645858c0102171f743eb8f3f068a255425484a70ec62af45158a3119fa341c6f38ffd0f86209c47f8f1901ab252401a8f3a809b242483f844f11060d1406a83d907ae0efc54b8adf16462d240ec804d113a293452589c519fa26046f387c5083a107c3e187bd0f5a0a740b98c8311f6306c6168921124a2564370810b13aa068c3d185df0c521e9c2e1884b0a0e07ac49782a50e220b9440e410b938a179c0a5814d1096042c0f586290a0e236a026c0d507b20f5c5a48b2315be2a5c441804d12ce33a48268cd7148a22646d08de70f8a1f443ee8c2d0cda1ef44a38df7181d013625480d507b20f5c5a48b2315be)))) (q (q (ReplayFast.packedGroup 6 0x20b27a2c45d039213aa663c397198e127c4834f3f908e0daa552c5f1214e19f48038665154a19a279cc4c708753cde3688347139938de1f683b09c2300ec6418d3a9bf30ff46a84df7902222ca6d3c6e90dd6286a69dc5b11a1b06b46344cc7872e0bd41cc4cc584a60fdc14b4cab819e0d241b64ca38c2a185c0ca8d0c990330c46148ae58da63202560c7050b452ae63ae886a9493005400b803e922b07640a046d98d3e352a0f1c1e30936013436c88d517951b6624d804d0c6e23545dd454187b23dca135c7f50e69078e0f1844f093612ac02688211106292483b8aff15762f2c5398f7317862eec7a38767145628a467e8d251302335c6f38cbf1e7e3ff448a894704d607fc2a08e110db1292646a804c948700b4018861a84d7165c441890304d6282444c878b0f9526fe31e89be93bf1d4443549cb97be26fe3198c00937318d45e949b79fc61484308490985ba1c2246fc5331bf11b7634f88988db33dd45e246478c6e18b45e9463f980e1a6c5fc45a98bc2192a2c7cc110d36300a225ca2b10d5078e026849b119223545e6412b9192300a026c90900062d94095888303c601345b3844b11361f443ea87d716c62d8437387bd16be1e8c3b59022889717f45318aef089e0d145268a4b12d633f44c08de70f8a107420f866f0cea19dc3de87ad053a2d74472890316be414c5b141eb99460db2026c04d03c72aac5318aef089e220c1a28b5901aa2d9c0f1844b1496424444d8d1d0fa21f543eb8b6316c207ac51f8a3912d625fc20e841f034e2404040891f12be140c65f8371015605bc06e83d311a62d52281c1e1058e0a920f5c85d0dce2aac5318aef1e8a1ef45ae8b5f0be22ae20f1ca6315de113c4418345113a2934525896b19fa26046f387c5083a107c0b987c30f7a275447289030c8a247c4a1884b03d6083c65f8371025a360a095c49b16aa234c095418183c6083a095c0d516cd042e7e18b6481ab2d5c3188b5a80f32d64026c62d16b5000e484804d01aa042c0c0800307a232ac09587bd00f10c567e08c6880f3000c1dd83d1077e01e42278883068a34ec18a8a3f147225fc66b841d083e424444d8d1d034e1f547d38c690bc2256c42581eb0f8a0a9218ac00307a20efc69d83bb00f2113c44183451bce1f147a286750cee1eb4472805f190623ec49589bb0c7e1a9435185df18d21f7c18a9091149a292c5278dbd1096260450c841d083e16a41778151000e24bc3a6882d0e42152c2e94079995604ac69d88830896292c44d87bd00f1112e2278883068a33f44c08de70f8a3d1420f87c307e705cc4ea40798fae40c44698f8f10e9000e28183f30c8e113c441834500f2163c1f986470006259c22540039bce19dc44187c50cea240c4af844f0f5a19bc1a2897f19ae237c20e909100060a92225c3f30896379a03cc88300fa01e403f869f1f710fce323850307e5191e1a289551a4a32ac4cb90aa8a071ef44418b130a062c5c3b588d315fe42ac4cc86df12d63cc465f45038e9a1f5c662909687e7113c441834507e6140c2c7ca3f147229144b5897f19ae23c465f8f3f083a107c848889b215608040d387d5054a257c69d80808a07220c7ed869b158e3d121f9c8830d3e34744768fda8303035408583f3068a113c2818a3f12d640f451c897f1486126c25488831a7604ac3e187c50f5a191c2c7869f1fe23c644ad80d9206a051c0c0458f8db2140c51f8a41143228e44bf849b1a7604ac3e287c3068a113c4b5903d112e1594351858f1c6d191e24d812b1a76191c81c458f895612a447389df12160d14227896b207a40e47f889bf11061a9c2ef884b136e163c36e86071f121b6c06988e08dbb01747d846d9893612a44418cab1a7604ac2818a3f147225ac4bf8f7f1e7e1f0c3d68f190d3e3f82281c49b025634ec65585030c8f1a8c2b2c8d31e6d0fce08580d507e61ef424d83d707761594283863f0d36187433e87ad11a6126c249841917863b6c5e3885f15c90fce06a849b0216113c1a287bd0a0e0fcc51f896b06da0334853861d0d3618fe4698bbe8c3b234c5e043f38936141c0958d3b195612a42278883068a379c3e287c30f5a09ac3398ffd02e6259c4bf842307e61a8c7f8895b054a07ac30e89a08acb234c59b450791a62ef21f9c49b094e124c20c8bbf17ee2e441f98ac084d7275434f8f188217035436c8b1f15262b6c135810b089e220c1a28507147e28e44b5897f19ae32fc1b68f3f083a107c44d8d1d0402034c0d382f312160204470895f1f25141e2278883068a379c33a8677198e240c6418a090a0e1f2c55a896712fe335c20e841f113634740d382f318d1141e441834504e225ac7c4836d01a63f2a138c883130629342b2426b82162fbc58f8a9315b6113c441834504d628fc51c896b12fe335c65f836d1e7e107420f889b1a3a080406680ab034e0bcc485808111c2429c4af8c0d054a191c7c3426b963e2a4c44190a11fb503562278883068a1b7484180d5113a29345258a4f12d636f467e8981143240f46f387c5083a107c3e187bd0f5a05cc09588e51206320c47d826b1256257c4dc8d3b04e219bc28385a9054a3d6c03d87df05de212c0a88007125e1d3439090a90ab6174a2d4c96b040207ac1b886011095141e03e807f20860542138d083077e34ec0b9812b11f636f444183450a0e) (q (ReplayFast.packedGroup 6 0x295e008800f001a2a044c6c631141907460e886c6922b2a0431a891514c1049617a812483cf079c0ef836a824b0ba42714067815231ea010c00d001e00440338a6914da04941a589e3206a2894816806714d229c4016802f070a1114536800d001e0044092834b13c640d451288431ca200844478a3f11d63e244678a988043019c5348a71005a00bc1c284450706008454c84050022003400790b080430034007801100ce29a453681250696278c81a8a250cda290c53e86750cee263453a8fcb154212844218e5114b6295c0108f89145228cc66b88f11136347444e84e509c60bb40d082d119093f2e81c8125001a003c008806714d229b41a589e3206a3f2c512507d8f7a40e645f8a94a06b29c4016802f08e60e12092c98d14ea29b409284a115420034008800f117222fc512902d803e3f2e008800f001a1eb43de8fcb14361b845444a2190f22882092c1251ca3019c5348a7107763b32092c06714d2263453a8a71005a0044007800d005e04944bb897b133228cc7c48e5115313e26538802d005e019c53483830022003c006886b205a29942008f7da16627aa092ca6d0022003c0068397024a26644758f7d1446019c5348a71005a0044007800d005e0e0c7c48a6108022794435902d8eba41f45444f8994da0044007800d20693df6536839700ce29a4538802d0022003c006802f0706101481c4f3d8cde21ec447412594da0e5c0338a69131a29d4538802d005e0e1422281249ca30e0c1c28403088a2794271831b119e2a5270ac4551e790b3622a836b059a138a486c0d312191bde37b890a951b0ad422149e19282083a46ec5b10e351e2e4cb8cfd1af9019e0068011001e019c51b46f79292091218ac30d09b1019e85c8067216901a615a84c90885019e85f8011001e003470a8a61217242dc20689e50dee29f42ef8a6d0686263453a83bd06d201a403384a1218228942488877218a226c68e8e51062a23741ca431594b6295c63489cf10ee1164010897512ee33f469289cd1332223c1b5878b062a42ec41382d30cea1f2a46ec011001e003470a8a61216e10344f28a6d04762a3442e82330462296c52b898d14ea21dc25090c51a3a39440408a0f18d2226c3e884590bbe0d0c1de802d005600841cb89e1020e04e446e81c509ca26644b5884b1f123df436487ef0e6a1f0c81650c588b212841a183bd149a294c861c96b12ee23c41b5839504d242ea7f4c8770cde1a6c7f49026a183231485c50bf8022003c0068e1514c242e485b840d13ca29b41a1898d14ea0ef424e8313046e0e544bb89992176231451250bd91021a6c6e250bb88b2138a85cc6f714fa0044007800d0c5a288a7e4c343077a127c08483969f8b081c7e44f7d88ae3df26c0c3bd092a3602719c7d51c1927865368343131a29d41de8a710022003c00680fb023a06dc1cb81bd092a10f44f146f78022003c00685fd210e2894521867d13c221ec2f38e331c2a298485b8a430cda263453a845914da0d0c1de80310022003c006802f10a61bdc54c8d4106d610347e289e4a16f00b4015800d027a0504385c1b302391bde4298459006200bc6be8a3f12d623ac425836b10d61cfc37b870aa147227468e89109c2b0044007800d1c2a428c51150b38c6a28da70aca811c2a18bc8434e15931a29d4006800f002228945368a81020a00b4859866d0c5e28d485389e110f6385425090b5917a2a82859ca81006200b430d862f14f942c64f58a810c6629e23f3c7e7120d41f6018802f0e7e1d4483e50af895e0e5c0d5889ca15702ac0a74101895e04041cb4915880e24524c6c98d11aa00c4008800f001a00bc00f87bd15121eb47bb8a1aa1531ddc387498d801a003c00888cd1449119623288e513192456016802b122913b61c184ed0709428e31a8a80a1431eb400f507f91ca2634231507d9ace2a32834c6b50cc51c2e3858a88a0a726845144d1184760f346888abca09f119c21d4cf38fa61b4c679504d8fba1a8c4504125824a13920bbc4e902ee138a821cd9d09c5410612784bb075d3f2e018802f1f9540f62568e89113540ee15a87a2a07327ac81ac105146d04960e280fb005a00ac092813914c13fde25083949bff220c6ff4a718022003c006885714e23fda813c8771af93f161058fc494e30044007800d14e2408e5118ff98c5a28da7fbce3314693f6e36786d111b53efe008800f001a233c7f04e3d8f921b3c3688c7a94e30044007800d15023efc53e8a71159318bc4f54a71801e003400888c5144a29c442a88cf10e6007c71e8fda94e3003c00680111592281c4628a2510a200b401588bd028204f443a88cf1542073c00f811d06ba29c47fb804c95932314016802b1ff22984564840512293fe67df8ff914f9406618d8a9c9ff318bc5404ff78ef23f6a7fac00d001e00441e988d3145d3fc62a58dd89fdb1eac00f4feb8aa61cf27f0c7bd003d2b26034806706ae10142468ac88a4f149c2928c7a9fbb0c6c4f24fdb8f7a2a227e5c7bd1f8b1c345444fc3934228e27e0c5c10cd13efe42b8e329f7308ec36a8399020e23827dbc4051f6703bc1c04fb18a9a153c6354fa7890612140384f8f85c23e3a7c9cb4d0c662f8a7c7c18709213e1e1cb8c8f991e25d27bfc851087a110c16d84909ef310f416d84429ee7112452a4f6783621b1a7abc31b0ec6) (ReplayFast.packedGroup 6 0x3c8c7f7406395f2137403180651bde311c8938aec903f36dc592886f21fa443a030d131160236b4584912b1652021404180871b6e2c944678b2100c20eec04f8aed1bde43f47f7887507a2207a030cdb7164a2c64580910d00c1207e57887791c390186050841b014a1b1c34b912b165221dc44c912b1652021c04280831b5a2c245768def1fde1164030806309ba12444678b210142106c05286c7112a207c526896b0f7a2c543d68b1d0d6e17c48538611019a038c298836d13ba0d0415b90d898ff11641a1836c96332c6458e8db7164a22f44678c7e96332c644678df096332c0426e8b1922632cb445e911098c705f44ea4b1996421f4420d8dad161244ac40f80a50142020c04388950fae235c58c885d0d8e1adc2f890a70c22216405e8c6322612c0658088d32221453e33986711905453640e87a2a29700640b3514988ba451e33b888ea28b23c427550fd90be43f28a1d0c51ac545061fc887487370f241cd4e079c0e192289fc4d903ea110a89ec5f710b1028e1e380d708b20d0c6479126813f028c04f83bb07ba0f4c5788af50f7a2c541118779053544ee3ef84ad1d6932662fc8c98a27308741c251378fda3ad289ac76519eb01141ee8cf4a26721dc44c513186c62772897c0f5070944b622d84e2a25723146f851298faa37fa893c4a1192944962c1866298bf1db462f5123863613aa890ccd91c19447e1c180b91c8511f623e8892a23b0b44271511b904e410a88cc3b9050a0eca88bc1c709c944560b28440a22728ac51489c919ae19243c68898903f2c1440f9111964a18c4586510f95da44363198b0c95032a04272481f903e233c59051098a2614ea40fc81f1c3b2c543de9108903f1b8436f80a5014602140438e1d164222ec3ba881f107938763708b1d118a3872885c1650cd144264628b28a20f36fc44d51058a2614da881c9cd12ea3252880c5e71e1200b2061c0c5018543fe2f88858a1fb028404f808321f143ee2188892a1f3050409f80b902391cee426873aa1ef219442c50f581de1852879c6fd108e0dba878c52f0f42171c28f50ef87ce0e02876c35706aa2e2c875c449171143a623983570875417e632905ea1cf2e245dc8e171761439652988f109c500c61da80310765400e00d80f4953b12541a58a9d20061072871c35706fe4386237847100e128464738a10a1bf132415a880f116621343d150dba1b6198c332858102c6421c86ec2b508760c343d150dba1b20ad486d865f0b0210f40e09086a1b71e8433485c902c6421a86cc4410cbe1e9a86bc2eb211d43563b98cdca1a7223c3e1845311f54346428843d0886065416d807094a326d452850cf8dca1c32866c7bd17293d562fc85f7144d17b62f68f54a1970d5c7d94f058ca219240d281731e0943264f8896b1e7e1bf2863cb990f5a2e6a843caf9002a004c00b8a26a0fb226c68e81a105da31a2832c05f14161f2a811c6f91e7d33362538c6f072a1f446664fc18be23f046bb4ec1818a3b027facaed002a005c00989ea9f7f0d0c1de83949f4f215c42783b1076a06f408b4f7d9efa0e541cb823b020a2d0a7becbfb20ca2ea27bdc383017e390a006c00d1f4d29260068a48994700346514e4b801a3dea69ec00d1a79022e006808a81130034044403f801a00fa568c00d15a10236006808c808300340204043801a010a562c00d15891a4e00686929c8700347214ce3801a338a644c00d191101c600680709a1b06540c4843e9543220434d889886eb1a344628893154228bc464801f06ea288a538c59b0b090cee16f833a86eb0034428885710aa0104021861506ea34345038d2507aa28ac6308a7110d534362228341019a0dd450383d506d92a86006847d09de13dc2368ad09533061c0b34a958da6212a53ec2d90571290e0068a4294e31cfc39c89e894d30f0c1a18e4b10d516ae2d58d0c94cb1b9c432873c94c31b9c430873c94871f443eb8ac513d108261c08385080608a2101c1e5048900be37387f50e6d00ae11c8f970e390086104820318f50046102834706dd003e1f783ae801b0084008800f001a00ac534802f07da0fac48acf7d144500be538802b8022003c0068a4307762454530802b005e29f248ac9151fea2a6248ac011001e00341ea83d9145e24545324a438022003c0068a43005f00bc8114a898c5628da017c02f15120044007800d118a3efa53cc62f146d29d63188a36948700bc544800d001e004451a90c7144a1ef454a88d514ea421c511800d0022003c51a8a43218e289483e8aa1005e2a243369027147e23ac435875b14f1431e3468a42a0fb00bc83e8a8898cf319c65f5087801a0044007802f1512421c7df50c1824618a285fc6e7101640ea85cc8890d3628ea85bc1b7022d42d634d8da0a1671dc469850b188aa08341b950398632082413a50358d422272816c6a31a95397672e825e94e329c45344e5d861639727e5c7e11c19148e29186cf0df90e3607d838c9f7f3efc5124ecd894a3212016c8810d362272015c02d005605043628a4294e329c47664cc58ee63312718c2531c8238c41494f898daa1b5c4704e518cc617243d041a1833e068444e4e3185fe0cea52bc82f116500be52b8a99118a00ba018c30904bd00be007800d002228948168a57153200c40178e30950333f44cb4a6d90f2223a52dc78f0839))) (q (q (ReplayFast.packedGroup 6 0x9345ad876717a53c7e39a8f1f0e7147ce78f8734a3e31d3c5e951ef9aa221aa865c84f10a6204445985c50e7937de42786af1bed35466a88b910786432c5bb4d51877617d42f98a3710ae213c6a88b7707b20f545ad8bbf0496476625983b09aa30eec2fa85f3146e215c4278d51076a0ec47d384b301de2efc8ec83df16b535461dd81ed049635448f6cb5b07be2efa865c3bb07920f3c5df8b3d08ce432a8f5c54b0d362f526bcc89b1a3a35e288ec2d5223947a61e2834d04663fda8f3c16900e206e423a91e5855610ea8f1c7f90ff6004a8f0d1e10dda1bbc4f251e18f421e9c18387f91d29477e8ef8b5f0ea230528efc7430eba2d82868cc1d0eba2da2030c06121a1438e03090e2801b01840064a4980c22922651c061194534f60308d3c802b018400a401380c2004a00bc061002d1a4e030869299c701846714cb380c232ca025c061009532be0308cae80e3018403851dd85aa41fa8edc0610d121a1403851d990ae17cc2fa8383042a00fa0c7c0ef031a063c7d988570c29475e1ea8c60a0a70d141ea905318c1051647f8145121547561e98caa9faf018400b8fd6a3a718b460251d1986e12845e441e58792079443550e180c243828e7c2e122c3065424646f798de1f5c8488ed10b6a129c1a588831df642bc37b4fd9923624d274ac061002e3f62674c06110ca0ed439c91610e6926263d68c2089bf070474a42cf8942129c5e68eb3176d00ae1df823b0e8e1b2c10586fd13da27d44fb8c7512ae33a4052871f072a0e64015827506d60dbc2d981a9059e137c0bd890713114736030868b0d1e01c28e5c6850cd1472625088a0a38f471c61e887b1825471e43b88811821471661a8877186d470e3d387a1060e0ae28e0c061002a004c00b89e2a37f1e843d286ef237b0c1415c4ea590ba3a928ddc23b0ea61c7a8dcc5bf0a2a16128dbc01d0afe0aea8dac0610af601c434181570cc946ce1b28363140d46c62a991af8036045a8d6c813116545ce0db9172a3571da439a51a982ba11028d3c2af0f45462e8c58b80a34b1f845bf51a3a3322e0a8d0c63116e5462e8c58b7aa33f335c016519d88923cf24a2c9451279466e3d58b7aa3332dcc3188b76a03b1eb45bf41e5946623c45148c751456260467e887d08920d2c68487c51df6107c20e859702e61eb447d812503ca4072855c64f0c92069c8555197837a032a8caca4b18dd464e253834b0739043e0878088a323093c6b7518f84b61cd28c6c0a711b5462e3de8b84a3130b8421d51878d4a22740d48628a30b23b47e9518399ae267c44e88990c920be42d78d78a3031ecc5bf517f96de0d2c5b64d87877a361a8becbc922f71ef45e15179877a0f445a85177976645d63de8baca2e703040b3517180c2004c52447418d961c6c3a3874116c945be158843aa2db3ed46ec516b849e0ec28b4c1910921459e1fb844303ea097a83ac3050f452a8e5518d2720e9323e6478c94a2cb018400a8017002628928b1c7a11d6145860de8caea2bf2fe43de8bfea2570c2c725c0611c95449e3d987bd17fa1fdc5ff50f1a2563072313c7470c4d33361a58ccc83c70da40f14cf38e9a33ca001c2670005013644a804c8ae31bb42b84817878e449a39dc061030a01c239bc73b0e6d205640a8093102d078e13381e2800722540014021804e0082688c7511a213ec601d8fb0809b0da4026445190fa1142790c87f1e413d2601c8f489db3220c76c45718ae243c27a8ca8b1ea13bf620c8efc9ca7220c7294fd391063f4a70ac3d11c293d364428f4c9dc317247704eed8ece3bb26cac6d31b293fc63a58ff08b5702742d546d991021b6269dc03b1a753b9e3758ee69da3220c7684e55910639528aec6ef1c4129864038a60a0830fbc8204f3986ba3ce27e8c2cb1fa13c6e3718f1a9f4b0c0c7d24a7d83de29f26d3c6e71b4d456e61091598f5a308a8abc7bd1845455603080150026005c4f4515395aa2e028a8c7bd16c944c603080150026005c517512b9e1a30ba85bc0c1216d447e0308013002e0054562511196ce094c6124d2b80c234aa725c0151c95443e2538efaa21b0d541c083b1088a124c27150fd803208747214f2388b23a5e1de8dd49c3b128411d8fbe9be30d8c42c4065a1ae01926f7c86306ba131c1d84db786aa390c88f8019006136b622490189b5703bc6c9c401070533be4308858988f12847df4b2d86ba356a594c1f704b92c961188cee96431dac74b4b1d83de08a258cc0ef0c312c5612583b0961b12546c94b0989ca13ac175831e960b00640f68e4294230d0c1cc47f394221fca580c90715fb1fb475a82f501492be630d86150be614da079c01b01e52bd66ed889a95e334941b94aed85a20b5427549dd9906207e47b80228837217c6a340a58d961c72050c3551c6d027e0f68228810f0f7c55c4085878a1284365874704761c745008c9d12f6293c6d58ff6810708ec4fd40658fbe20b2030cb0500c24442031c17909c90186586806115fa2c0445e8b2d0936028420d80a51b5a2c243638697119e2c8440f912b1652112443e889d14a623c4031806515e20c6c79584e315ea027c6f78aec80cb233c59083f71d463872031c06115fa2c0445e8b2d0936028420d80a51b5a2c24363869722562ca443e889d149a25dc4b5808701061adc85380cd0892021457c834b00c6) (ReplayFast.packedGroup 6 0x173c5e94f0783ba2d6c107824b197e0ec41f48b769aa3138c18b831b104e090c152871d108e1072580ca7f161604ac5d4847f18062efc45f8bff23e207945808b9083cb12540f24b018bea17cc51b8bfb04b222fc5ff847f1806214c3d68bfd1e0e1e8484e8a6492e317d42f98a3707aa0f7c5bb8b5b042a354237bc2b3002911fe23f88cd177d11fe4b8847f17f223245ff87550be22fdc0958ba9111217d42f98a3710ae214c45c8c050dee2ddc1a283d5088e2c047778f71853a07f237bc12b175222e4602849b12e211fc5fc88c917fe1d542f88bf7111217d42f98a3703ba2c2c5638a7f0bba35444358a2b145228cc66b8c7511e23f4c6ff90911a3a1a843eb890718d21a345fd89331ee22e441a586f7072e273418d8fa909d205dc07e81ca9ee317d42f98a3710ae09647b88385070611141f484e306362d6a7b8c5f501de3e9c1bc88929aa3215c6a8497188fe2fe44648bff0eaa04ac5d481ff1f2a2ddc7b88bbf07aa25c46bf4f718d1a3e5423f88c917fe04ac5d491ab11262ddc0ff8bf90eaa11147b851ab9f2a2ddc2fa85f3146e07b442b884f07b20f0c5ad8b911ade443627788929f2b17d42f98a3704321a4c7ca847d177d3e562fa85f3146e08545ad82190d2607b423f8bf911922ffc0958ba9109e0f7c62c8a3311e2224c18d844506ee0df480c910d1721375666b88f12236226a6a8c3bb07c212061c180ef167911fe23f88c917fd11fe0958ba90bea17cc51b847f043a2ddc10b8b5b07b207fc10d8693112611147138d2514562af223fc47f10a6224c304870c88ff214c0958ba9090a2ddc23f88c917fe47c42408bbf07aa11141a285f117ee22242fa85f3146e215c3848dd503fa0a746a88eef89363e5223fc48516ee04ac5d485f50be628dc42b885323ce1c2416d847f03fa2efc4648dd58e7e2c046a8c8b9180934ee12c824b0f092c061ea823109360134435824b14522e4463a8fbe890b2c04241848523cd2c0642b83850c16224a095c5f117ee2c2c5638a7f10a647bc5158a2919fa349466b812b17f22c048fd8c05110246ac2228d3b092610a444d8d1d113a23243e886a11806223c2cb86730f462ff43dd87e9190934ee8f78a2b1a4a28a466b812b17f22c048fd8c05235611142f88bf7110228c464e8cfd0bea17cc51b8b0b14fe215c4298d5102d611dc0c38c030886223c15b81ef0b2e2ff43848f750f761cfc3bb8bfb19062d6c3f08d8d1b2a3f2c44c82391a7535468f78a2b1a4a28a466b812b17f22c048fd8c05235611142f88bf7110233f46a885f50be628dc42b884f23fa110c46481691dde300c0db81b1111e19b490081ff03da08741dc8b771baa2e42900c8530e1220d436351fd90a648028d5cc050bea17cc51b85f110ae213c42991fd235610ec900c1ef055634f28d5cbf71102124c44d87d1235611040dc8168a3fb17c45fb8c05110217d42f98a3710ae213c429806b23fa124c44d889d0fa21a5c46491cd180646ac22081b90306480c0ff821d16ee480400a84c3096a2e447918bbea407215c42981fd0612480400a51ab856e07d45fe8fcb235547f62f88bf7110217d42f98a3710ae213c429843b087a39e415882b7031205540c18bfd002a48042e491fca403175c36351fd8d2e171444c873d0fc22fea8d5d1ab17f547ee45f8b01909e215c2f885f50be628dc6a891ef145633f46928a311a0e28cc478812b17f22ffc58091fb180647f4429870d0a6648043d68bfca4030adc3d1915d101a16128ffc46b08d201c28fecbf7161629fc0ff81ed03de085c10e8b5b16ee1d8c8fe8bbf097210ec221844508d605a453481b707722e428fec87b0f8a0c6c22c8d7d0f8609f427184eb06e619cc472819f024e24e40e551fb91722c028fcc8530e1a14cc30491f7912643a623b8ce588ea01c2580cbff02562fe48f78a2919ae17d42f98a37180a2c045fe87d51c1a43a40f782ab0f5a339460151f18ec22f4a672d1cd19ca479e4298d3ca1d3124c2f885f50be628dc42b884f10a610ec221818702d206dc3d68c03119a479c5df853309421c345c881ed07712c0660285f117ee22040958bf923de28a466b85f50be628dc42b8853056e2c042498deb9bd6226a580ca37056e10ec22187a3088a061c0b48091011e06dc8ae881d14e2134c3868707172207fc10e873f14d22dda095d1ef1452335c2fa85f3146e17c45fb8857025643a4602888116022ffc8f887ab17fa449c3e8889b0926110c0c381690122023c0db881d09a62e442508bbf08da47d63de8c02a3e32ffc2f88bf7180a220442b88530876124c44d87d10faa47c2580d0e9180a17c45fb8881025647bc5148cd7146232745158cfd10ae214c4648c031602111421d849311361f448fa512790a61e8a580c88116162b1c53f87b3111e2ff43e487c70ce61e8c47d87d10fea226c44c8bfb035a1a7c3a18b00a1d3449c60188b7224e300c09591ef146232742fa85f3146e215c427885317fe1d543d58bfd0f461f44407880d1e0e005405288a9046210ec22190e903fa11140db8b7703fe0ee45348b90a24f04ac89391f590a61ecc8f8c7a317f9373e1bf8dcf070904ae2fa85f3146e0adc5fe87ab17fe1ecc09551ef8be6213c42991ef0e7e47c45fd91f51e3d47ce39f91f117f6214c42791f50e7217cc8f951f5a3e22fec2fa85f3146e)) (q (ReplayFast.packedGroup 6 0x42965fc90a517fd0a0e1b18093003a131c35992af0506216c95a86e50e0a1dac3bc885904c617c40fe8535086e166c33352b58d664abc141885b06c64ad42f8866310b215cc88252b58d664aae95592afa54615cc8fb52a38cce10ac449428386c64a8c3728705255e3f042f88533086e10ac0ae8cef0f0a07f4038828305c54abe95792a2a5670d0c1ca52b1970a407680e8b80a55f1acc45492ad8e0a1b941b1801d0a6a166c2cf86670b9610dc2aa872f03f94aae24592a9a2ba4a82951c6b3003a4a8c953c663254b17c429c52a38b024a8675890f0a3372e048cd8b7ea53f306c61987bd18714a7623b80709b4f167c29a4a4394861f5c3ea8da713d14a6e1dd83c3076a421a94cc08d14ea3f5a94bc08d01160aec50d82db11261eb48b2529598da0e527f0cfe113cd4a4e038857b0f4146a687091a8a52306f40db8442a51f0c2426c528d836e030408e528b80da01bc247528982823a8c75d427984160f4413c4cd18e860294668886aa24b17dc892528786b20d8c5c3844f17714a1611c87e58fca1c7291ec015247945b6369916ca5070cd43b88298a50317c47e08e290cd13cee61d83c3088a2f8c3b0886b1456349479d836ca4ff201c459527da19a2e7a93dc85906b20d6c021527990aa0e0a93bc6df0e661cf43b6825ca4eb088c3b68708a4e7087c1c352718f562e6a937cb9b24db1ef45cf526b8f5a2e7a934c73d0e6e1b7c3c352678dbe1db439a4f13828e3c4a932c7ad17313d061ef8f409e0f3c1c5fe52638222105a930c36106be0dd292fc4cf0d6222ca92ecbb124b71eb45d9525980820ee292bc3f1075d495629886e30e0d494e0258292a4a313342678016a49f0fd4267924d82260eba925cbff23ea2fe27f6c9e71fda286a924c45909c9491e1fa8ebb027148fe91d923ea48b44ac39c4c5f8dbe317a921cc1f0f7a30f2920c4b3087948e691c8c36a47f07042e4830d247b004c00b8a1ea47717240e0830d002948e661887ab183d48de25e8d2b06aa0f9c25d9171076948d6405880922e148ce3ff880122e148c64a088fea45f1eb45b1522d86aa0fa4720522ba142286a914c0170026005451b522786aa0fa48f84f998cda3e628b5c35507d245aa912c071244714cc308522180da062c90fc5db0d8d487637586e9007d486e72180f5243301ac114521797ae2f8490ac7b317b5484e5ed92118f5a2f72907d207180516ee2dd85529c9b0cdc726520da39a1852905c21d0705482667f8d08a40f15945fe5205844a1c32901cebb027946d626388b2928b1ab48da42ef83be0bbc1638944a403101c0ec813aa3fb0d6c1ac8a1e8fcf1fa43f351fb87e234ca8f9c0eb070147c61298865076947be41b82e2a3cf11ec23c8070a29f453c33251ab8be235dc8a7c66302ba15ec038426988b20494271836b059a09a44a2c245128a083a033c87709421c5436a80669ff7116443b8999147e293485d84e51afa0b4483e81791ff542762fb85f913d13ea62718d2706d53a4e23a8e929f2b0fdc43a43cf879e2cdc1e48b32879f0f841e78b8a96032d141f08bc6930f3e9c125804080cf11641de8343113629345258a5312d625dc67e88f1072a0e5c6be82cd06da079c0be859700cd15963d68bfe857b0b6c15e4481825630042b2848092e31f844798d8c890317c45fb88891602226c4298971180612045df8449025630047ca8889113634744c388cf17fd261e3e8888916162b1c53f87d5130e3fcc5fe4f958fa204ac60085f50be628dc427885306962e444678bff0faa1f5c5fe8bfb0f42096484e873c9603214c2ee85f109022efc4b88c0314962c04224812b180217d42f98a3703ba215c7ca834b068a2e445bb83ed119e2ffc3de8bf9043a1c3430683829f2b2fdc339867114962604526888916162b1c53f841d083e212c228829d029a1e4447f8bfd11c21e9c3d186cf0daa170c5fc8bfb14e23d8a580ccfd1a1125c609588c51801120609588d3180111fe10e870c825725c453f8ac7161617c45fb812b175211fc6018b01180a3e545158cfd1452335c51988f109022224224849b1a12139427186710ce64474641907c9f2b25c48f9886a9e0f1ecc5fc497192e212065df848111aa2ffa240cb01180a11fc601812b175217c45fb8b0b158e29fc8f8894710d625c42408bbe928f22245158a2919fa335c8488f07128e1f7436e494789561f144448947120e434a783ca2919ae42445158cfd0f8a222444e8d1d0d42241c634914f21a512064108b01180a11fc60185f117ee04ac5d488890bea17cc51b8b0b158e29fc42b884f10a60eec7838b9109020ec424984bd097600542d28f9516ee113c1a2804d130e107414e8fa903f9261e4448981130e292c5229091113a1f1444786a10ce219cc6424fa9842e3d5a7cac8570bea3e9c23f8c030be628dc0778383043a3d5e3de8bf889033c1c5c883bb160230140958ba90bea17cc51b885703da092c5ad804d07c612045bb4f07877617d42f98a3710ae0f0c1e783cd16ee2cf45ad80ef18a5354630683849603230423f8c030be22fdc0958ba9111217d42f98a3703ba2c2c5638a7f10ae213c5df844912e222fc5ff91f103ca2e445808c61145628c45198cfd1a4a260450c8c9d11e2223c3e287ad0f7a1f0c33988ff120623ec4a0894912be354424984970932241c3ec8f071eae) (ReplayFast.packedGroup 6 0x305e1418ef70be24c94980928102ca10ac449936f0cc6305c25a9370982f3bdc2f8930105064a040b2936f0cc61a5c215889302ba10dc20c9325092614849b9934109b20c5494782ff01161434296851300e20b8c7728faf182e1e0410f92e2982f07fc954873f0ef64b14715889d1a7e305a772c1ff0d2e1cfc96e8ee50f0e087c8cd8c4f26753b9634b873f0ee23b9296ed2a925b93b96772822aa68313249a39340a6e7130c9b8c6a92683005c9a0536f9c52143c046536da5ce41529b5c355070546968d28b7ca6d32e841e18b86a6cb17c49b2536787ce2aa29b2c61525ce4a029b1d2e7214d4d8639e935f8a1a154a9aec0c1022d4d6e9738614a6a330bc3f08c26a69b10041c053019dee4a040dc8fcda5ce3f3277bd30109163bdc9a6828326b64a8c98286a926a14d6e4648ef6a6b3004c00f53578bf24d4a9aac85f06ba21629a9cfe114493bde1419301269a122c9828ef6a6a3005c0098fec9def3bdc354934f802e14e277bc48b1932198c2fb8ef714492b9611d8ae4a69b4c042458283092612d426484c3265619a43318165085610d404588932699313e6278b9d077a2f2a627cc41189d4d36289934b8d2e1cfc996933b25a24d263239343977a0f245c7533ba5524b1444e8a4d11d621ac968532d90da2162980c48b260a0a0c99693012676135c46588c725ad35661aa8d58a677122c9829347159a22ac333530189164c149a184db09ae4c042458669109e215c2fb85f9007e010499d534389164d1c5669342a68f1acc33193458bee17e404653438752005c00993419dee459299fc7b313cd2b3600b8013159a14ea99ed171267713cc1da53399532224a99bd337110621fc5d853379772221c618532d89160a0c995932d0cd14b9e05d92e6a66b3b7c5db8887185d4cce1a593318bbe33ca997ce5f18714cb60479300a65717dc2fc808aa6072fcc3168c02a60314e429e801b15994b062cf853c9dab18b45f64ebd80da01bc246428385064b04992801526023b549818ebc9dab1b94382931c9d7b4c0414192c1264a005426492810856224c2f88e290cc61a5c1b184190986124c2908ed5259a3af4971c73f25c61dec950531584320b8a75ec87310da3af276ad30125824a0421588930be20a0c71486630d2e4c9400a84c3099212d4249873f25a24c5487a873f25a24aa434b8ed5187a2f345cf889d07921e4a76ad2d125521a5c76a889d149a31144758c4110d54c569549314a653293447592d89dcb1854077907925523b9498ad2c51a324c52980c28325824c949808014a64f2f843188c02a64b07040dc8d76a6470c6c5e152dda5a238ac990889d25ba2932990cbe30c62301298fc5531dcd4c0698093038dde41d2980c08f258217c400c930125014b06141801d26064b043728705263a00540b181c10cce38a42bd8534a63b0d8c184931b856207f298cc4c90996005298bcc010c5e2d2298ac3cf10d54b5e95790a50c5a405661990151835305e5af8c15182e2e547e58dbf1c2d4aa695492d6a6070a0c98153139d8e220c5db53118c762cd283ac30d20e94c3e5b58c3b170e0f645b58c29187631e45d0530d987a4c2e9858c1ea5af4b5c61e530b8f7a30da984ccd7113a4c1e8e98bf4a607007429c85350dca1c14036859b26064c160e081b90ccd4c0e00c80151a56059c182866910ae07f2980c61525cf06140b34131826218526c7cc051852363c5f14283a5ce0a0c04880191f82059c0c28fcca5ff0d146a752fd96fa2ddc5bf8ff116e54bee42c81fd10c6098a973c01d25ce15cc29a44f589ea1b1a97cc7ad178d258e4b18beea5ef04f409f818b01ed4bd6369871ca5e72fbc2ef8bfea5e32fb43698beaa5df18cc59a52ed8f5a177c5fe52e785061aa497352eba3ce0f9c1bf52e99752177c5d352e78122007400c92e5a54e199a967cc3d185e25c461352a782ce01b429a43a98d66199a141c09306c60a0c9538fc10be210dc96786e50e0a1ddc3b483a8a5bb27c46de86fd25b94b8e01592a9258a4b84526889ca5c327c46de92dd25bf38ac96d52dd982e2fe460a8bd70a96365296dc6fd0f662dfc1058b62a59f1aa496752d99e0221aa96bc87710fe30ba96ac3fd1f654b3e96792a6a5a330b460d87b318713f567ea8c2ca55b305c3f08c14a54f1aa414192a7105e4ab2953c6a9003a122c95352c59daa30f2955c09301220dfc1c280f51bf20fac26c428386c6024c14192ab1f8217c421b92cd25a21b943828779258a2162968c6a925a14b4e11d8970a5a34aac967c5f1003a198c2b98536805730745718b27184e2da45cf8b85068600aa966c6eb19613e4e7c98c04a59730dc611897118554b265f08c030c662d2a76ecedd16894b1e611854b17b94b1642f92c384c607f2960c01d0a714afe43f89709c5738ac60b86d318290ea60fe826307522162954c87710f230c2141c28306c6024495486e50e0a4aac7e085f10a6610dc215815d10b207f4038872d1a764a3c17183310f094aae35492aaa57b300c5f9862f1695397e72f8c32a5574aac95452b9a2ba20542e552ab8e0a1b941418363003a14d4956859b22ba199c40a84370e5607f2954d2ab1f8210ac954858125714aa69558fc10856224c95452ab8d524aaa95dc24b03f94ae644992a0a56f219c42c52b586fe0e1420080f4a55f2fa45f687ab17dd))))) (q (q (q (ReplayFast.packedGroup 6 0x417c99291bf8d563fe26e4c7751b91417e1db84ed0dfe41d4141905f03823b8400b8acca213004c9d58fd6a0bf0edc27686ff050644945664c17837202242fc8664959b4e6460b853489db13b414183b7159a4c942f8905f00264d6c7e0505f85060edc56693250be24184334816700da01ac88291c29ff317c49ad866489db0edc186905f09d937468288a4c959b122c98284ed159a4d143318ee10b92442403791be959b122c56680170cd214ec4298c1780de470a276c30d1df246fa1dbc283182e1c1497283b71ff213b4449842b08ea11dc213846d250201c42cd852f09ea4a8c3348041007e22ac42784d9076a21cc6e844ed8506305c38283b71ff24b9437f84930e7e13b429885f12502442c0b28435141a216445792990eea1dac3bc885f15c913b61418c170e0a0edc7fc92e50dfe124c39f84ed0eea1dac3bc939909ea48ac9478ae50bee005c354910a95cb289c50f8a1b003e27944f48ae5261336fc7e5528f86ba217c42c85f726e548ae27a9347002e4436915916489db0a0c60b8705076e3fe4972910d1cd64e84276510d9932442c2fb84eca21732649b786629ff3024c18282ff265638a427a8669011610ac0ae852f251d39ae00985c109e937469cc84f5274526361ae85f70a5e21641d190e289eb17e488544ef931a28da276ca231ff228d2260c1e704d10ede1db910d25ca4d9426044dba3ce0d6c6e842719f962ebc1a2844f04e1130626083b7182e1c1414184f509da1dd43b587791cd64b9426d80931c524cac1ff84ef273d4bb697692f29e1330bc5cf8c271c2e2da2712c3bf1c4939ae99a930f19e733cc7358b7699e738bc0268bb125d22e245d78b5319e62eca735cb8116de2db45bf8b75169e4ccc5be44ed89824b9427a84db012638a4141932b076e305c38284930e7e39ac42886630cd21a5c97384ed1e124c24994876d10cd4ca696c84d0a6134cd45148cd7113a4c3a735c4c109ea4b9426d8309061a024c99a8c170506124c39f933d0d2e4c249b08ee52736227452688eb10d631143238e6aa61f3ebc61e4f098d2e4cd439f87770ed24c3c784932911394c261418c17098213d499e92e509b6024c184830d26c2130497284f509b6024c714828326560edc60b870509261cfc277939f07764c229d3cbdf180218cc5a45309a66a4c229cfc38725ce19a29b0c6ff26c14cf697284db26561bfc06350e7975e439c5a9530f97722e841a5930e89eb13041db92e50506124c39f84bb267a213c42f8865275a13d4331533d876e234c1db84bb09824b9460b86ff0506124c39f939f267a4e9c9d6cee527571aa400b8013275348a43168a34a74f1aa49d2c81b223d4cf660b83b7273e0a0c25d87770ed2097c99e85f70bf24e8e51b898d14454cf69cc84bb25ca4cf41b0866902ce01b429a93a18d52005a99ec4bb0d524cf29cfc3b705064e7c42b85f70bf2288c51a8041007e0ed431d83f113d54e7e60b86ff0506031a9cec6471d0513d671485b909e94e569ca8bb6a7374e245fa4fab9f562e1a9ccc59b0a1e14d22ffcbaf0fae2eca268cbb5187601345c144c1876e4b9460b828326ca130425f92e50dfe17fc45284d0a717479c1c245ffa66a17742fb85f9268a3d5450d89e3146a0d2c2ff87750ed61de400f915519e63a522ffd2290c5a3f5a268c6ab018d0ede9728c170e0a1bfc14184d1076e135c049932b1c5217fc4498669030e4b9c0b3801b06c221641d1936b20aa391c29a53879e0621aa9c1cbb517060d1420f45ffa5ca134426b828326560bfc1828c170e0a17fc29885330116185407480e709124a3e17180708bff4b9426884d7012638a4141932b076e4cdc60b870509261cfc2ff885f10ca0e8c334814325ce4dac94792e3270e3c229c0c647177917fe9c0869725ca134426b8309076e305c38284930e7e4e0c3ba876b0ef217fc9c59397976e30f49cac04d17094e2e99b8e6727164e2444e9393149a18ac3118dbd17b236545ed538ba66e4e2444e8a4d14a6271447893930bbe18ac9c58bbb174a2dcc7958b56a7272ea40268b768bff33041f6835501f60dfc22285ff27232fcc9c7cc030c562f822ffd3371cce4e2444e8a4d1496271467e888f0bfe4e2c3d6938d97b618ac5fe538b97fe4b1c314538997c618ac6025383a7021a5c97284d109ae0c241868093266e305c37f84930e7e4e0c9af873d251e3c2444e8a4d11d621ac9c3d1a3270b191c1ea8bbca70713441419383182d28ee34b93070c8e2e9c5de8a3b16b14e0e37f92e509ae4cac6f983b6a6131a5c772886b261228a29c0d2e509a2135c0498e2905064cac3314ee5987630b45ef8c01184a3f2c2a58dbf1b29134660b86ff050613442f886ab1dca218c06344d18d5613429bfd2ef17494df65f2937b97a24de63198b3aa6ef2f1c9bac7ad17914dce9158a24a6e32ea49a0c63516694c065df8bbb178a3fc45e452e5812238a498252e3a66a4a3c784886b145628a4475898119ae226c69f91a525ba29bc55b8afb1ff62eda96ec345088e107a784cbf1176a30b46008c2517060d142ef86d31e123f2a947cbf5180a18b461d4faf98623bde3d68c369a7f2f1c7e58bc489a30a0c69f8ee50bee17e4995808909a13b963328663037238a404984d09a7f305c37f8283099e218c06385f70bf24dbc97240c790b2199433180c726dd) (q (ReplayFast.packedGroup 6 0x4d72409c81304a21cf2a12c21f06fd50063188be2874750041d154238b8638a2a10c2db0709507e1c1838509ee3af2952cba309422e2235dd2a50d755076830900ea8372ee461e8b871d8e5066227842298f3129c63c54178dde1bdc3d146bb91621aec9f6859b0a725056a088614a81b055c0b0940d00e1503e0db8161077207d4044526387720ec4931803e8d77503c35d4cd184763342652cca51fc5504e03882b901ce022aa08c663280a19a2a07d0610f061fd46dd540d9f0602228bfd2e7070938be717917e8d774a9435d540b90ae213c1dc83b107d63b02a04c3b3076200fc12a9170a80f4a0482a940583764b9a35dd3470d76500429c5403967a18c459c54018d5238a435693630cd129260098a491c960ee29fdcef310d54fe63f087b3184d31066208c4f16d94fc62538b9c8e170504556870b02794fae31289cca7c72edc6138c2f173e1f8463753c78cc60e8c24553ad975a126c5e15347a0c214dc2d08662a5ef2edc24d8bcca0032ec424d8bc6915f082c5c248ad8d0e35aa452c01302cd1aee33e8d6a876f2edc61c8b69173e2f341e6849520010e8e3318ff9012238a2141c73f09260a0c2d083b707464eb400d85f70a1e14342899347115e22b438287750ed61de49aa88a5102a4f5c35d801709b2231c2348eb325521aa433585cb086e1734171831125ee13c29adcbdd17fe18cc5a352f79a32226c6df92f69a3334643eb87d518414bde44d8a4f143220b4955cc2317ba2ffc6eb8c2a9a33308c3f08c2a89e313c45c346bb9d764d5433684930e7e0bfc68c93e3088a10ac870847510b219ac95488710d2e1aec08e813f2592223c51f8a391b7a335c9d8889d09e138961ff8380931b1aa42e548a58bee4fec42d93f889e330a45f18c37174230146188b6b0da6152c3e983431c49109e1ab93ea87571dd429b43a385061a049d688ad0a621c141db85f7268e22bc289850f0506168439f94010d0601c445292a907464cbc1d5886710b210d4213866b1a324e821d5c01b023a1a0c03885f709261cfc3b68ebb131a346400b84d90d5219ac21b843505c64aac27892f70755346618282ff05c5263634184930856438433580f725b21a5c35d81391a324fc21d5d2d927e228a466b889b21264d6c9e343a38a1e143428985f7115e14c4341801b0926130c1ae93f5131a005c42c88151dca03dc35483a30756172c361813b1d074d6c74148a58bee4fec3358435114a2162a00c8ad0e0a0edc9d6850f0506168434180710d7217dc3358437085647ba9ffc68725414d1e289850f0bee1e9c83a8c65086e19ac0e09346a7fb1c9c42c53fb89921acc00b53f98cd610d442c53f7972a0f0c5bd53f586ba43da9f9c2af0f4d4fc69ad8bf4a7df172c00b53ed8eee14da457c1c1115d4fae1b1822aa7d31e9c3d185810fa23ad491e504986ae41229f3d075055e4f963d187a70b0220729f1c433084e0b8a9c9d3931809194e32987a10b9220729f0c67d1ad94f7e5da8de71705323637f88611d4e1db4646880726be2ca439e53dd879a31e29edc8591d960d6c04453d990c637ca1dbc3b70d720a0a9ebc68300e14f563d692c6a7a734245df53cfa79e49729e8d36109a218b49c99306a213022c88443b785064eb400d85f7076d4ee65f693b917e94f3e6f3901ca79b4c3c9df9393009a4f2e5ba93c98c562dca9e3c7d517dd4f161c2837f07d603d29e1cbf118024f063158bdea77f2e9c9decba50c562ea29ddc62b18054ee67e58beaa75b0a0c33e93aca4b72ec492d8bb6a76f0fa49b553b599b23d1a9d9cba9020a2cd29d8d2fd17014ebe6178be11806309c7f88c34a75b35b414152eb86aa4baa9b3c1fd01154d865d38bf5009a2dd29adc63b0c5a2cf298bd31717e14d3e1f5936aa68f172400b5325a2ee2eda972c35526cd417e00a905ea47f113c2248b70a457032c044505fa2ca004c7f05001976e2e7c6138c3920022da26e4cbad1a122f0a456c2830cfa22b21dbc50f076d22c62d08536915f02440dc8e290cd522b614188a38b4214f2276cbf3180618b461c43b78cd606240dc816685070a0c1db84ed11461bfc38290751b9214c42f89325115a22bc735808d141a4a3c3ba876b103a1e8c219932c915f22b42f89075193246ac6bb808d055e10ac21a87a305c6356c4188727103922b62f888ad116222bc3d1843310b122b62f891ab1aee0abc21a87a3115a356a770c89308ea11dc21480710b361e9a6e4cee1038213b41db88a30dfe41d4735905f05064e6491585c9002e28346e4928ea0bf228c37f84ed076e3b8445888af24561e8c32d84331ab53b8627683b711461bfc38291251dc215ec8235049a1c20e12451c4ed20be17c4451889308ea11dc215904900e1228e9a3905f09da4b949a783b705061cfc9928e6b0d2e17c42499061245619a43e885c9247e10dc00b916510ee1e9c50686c90dce45544518a4d1b7a3574914534789da4b941db88b1268d4d3e27683b7061a4d1e830922aa67b2e6c5b28bc9218a2e028a1c87722854cce602863516994b9682f85f120c2198a951c3c910d5417e27683b70506122c98284f51dc2417c91585c9269d48ae3d087a510a610dc334505f861a31940454ee18cc6199c42984370f4d13b6276905f0a620a0c99283b70dfe41d47fc8ee10026283491584d711a64a3e0099298a457) (ReplayFast.packedGroup 6 0x123e29d81f70a6607443568d77105e50320fbc53b03a21bfc9cc8e1883a341a429d87050dfe123c82081f70eda3a9c7e6853303a24a2c39f876d1d4e235c2f8885109b64ca42688a291e02335c63a8ccd28b6447a666c80b0e52421c8e08ccd2479136e42884db1d9647f493d8ee713c6288c4f28a270fa20f343c98c6ea5171cfc75388d70be217f432088590e4e1e8ca0b829d251638bc994939709a228ac5148f0119fa34944c08cd728ae4a646bb8697278e506ca2391c0a83701347688b6ca78f38bc5958bb9170e506c2278de702e651ca94cd42900e251f4452528b89b64a2a943d2991419074629d86ff20d207dc7538fcd0a66235c75385db03a13f3629a91090b3e074446b41f7a0d24104247853b0e0a1bfc141873f0f0a512c29985f103ee51fc7e68d7710ce2164a3a85f110ce216434b8e5128b20d9ca0b80150fa20c04a3e807103ae4f1c27d80cd01da0eec9d38341287a51e49438c3ca8b33b2c945ca0d01164a620fbd47f0be251ac4338859251651d42f8836728b207e40fb941706020b8ca30807101da4832a3fc5f128dd39462c08e50a8fb0aa4193c32705c531e61a583cd18f150fe37b9366a08341a429d87050dfe0a0ca3e944b287e17c4299878528d651bc820947f06be34ec37b81fca8ff00fc020800ea8fb41a429d86ff05061db4432940f0be235c46b7540f90ca3a9c9cc8acd22121e9c1af84d3281e06fc333547b849e0ebc060803f06be3ba4a0b547186be022a7c8cf91179150d6a1a92e6a87f41a446b53c7a892197c0cb807105520c941714ad186aa0fa41bf448fa0d214ec37f873f15a24f1ca38876d1d4e51ec2f8853323ce176c99484d11452335c2478d770d2e50fc30a448f9d4e061c24782db0f46202c0e888a4a8f714d4884859f03a151c69e38ad120d214ec37f873f289614cca38543f9c5e11140668191091e0b6c3d187d128f250fc9b45479a87a07ac5c354779ec231baa38d1e70be251bc433885928e251d605e8614a8e73b1c447859713aa1f141698b9b14d22e02a38d3db1aee1a5c2f8946b0bfa11143208367282e1f44a388a9716462ed461c8c3b18662e7443e8899094e35d452589810f8a4e0c2cb83f2a8e338bc2228615019a31148d183c303d551b67fe89d4a8974e6429a8acd0f421e9ca24806d0032512c048881ca7b7061c70453c795a214ec37f873f1d7a12249e38ea70a6a17c4a36928b90a20d641ad93db251551b62f888590e4e1e8c16d946980e203c490653c789123af456890690a761bfc39f85350be24f1c428835906b64f6c046928aa78f17c495b528b81165162568d0690a761bfc141946915a21db4432928b23ce0d541f3859b07621cac3d0528ba51614d42f88d6fa8da2162568d46920d214ec38286ff05061e146b7928b0a6a17c4a35946f20824f1c428835f15a141061f78013049e4104195811124a551bea3586ad286a19926b7d1e708f20d549db859b28221e9c8e1884f03ea35baa36cf9f06be0d844f1804d140d51ae2c086a90cc54f1e9b386f705b64f1a9b3c7a322564d9c40e41d18d5a0742a34c53b1d7a1224a348d710be214d2a34c48906aa3af4834853b0e0a1bfc29a87850be24edca08819101d2160424682db28764532a33c6650cd21acc7145465883a06940a854618096104c149545390ae213c1dc8e4b28a601028dfc8b32846199a168c2d1105941a68df90690be217e4a3051458636451451953179d064c5aa31cbc522462d82152c423083e0bc415254618a6a4e64036859f2899515641f8d5ca83321f4a0c521f8a961c82834d1bf0d6a1994834859b28aa06c4048921ea8ab1ad4048828314ae213c83486650b3638a43fb940ca37f46fca2a545f8026056ca188070a8bb11645d1545ba8261852a2ccfd7002a47048b29131210e007c4c989d303c9515e4aa8a6695a337cc1b083ef15a1515635594550bf24a9c9cc8666a8ab1aac9cc8662a8a7215c42782550771514642b8ee9265550a6035815b278f022c15c41d383a604e2960cbb516ce30946198bcb1ee62e72884d399159a512400a4d6b8d664422456cbc9092a2e6a35dd429171d14ee6b588ad278e17e42f892c1091614ec036944d0d754c8e9918b5e8d774f1c2f8853b00de01b424585f910a635ac45686bb0f421e9ca2591c2a5af0fa4a0446bba78e17c435d92d6a89f0d2c5ce4ee7a23e3b9c56241eb83d621aaa20d06128214f1e35d93c70ef950ae05c803ea85312545de53c7a85635ac45693c7280e14e2938cb9524e22e626b5d4292882214c2f885f91ad614ec960848b00da01bc3d087a72386512ca26c6ad284d512e0b386f70b92199aa22d44516ee18d4598526fa4de2e52a09d4490af6505c3d182a9282551263d083070f4d511e373880b282e1e8c15494130c2951161e183db1665510e5d68c6f17295106a1486bb28561df2a1fd313113150f69898b10a8770aa40459439849207f2a1bcb9b17020f0c1b64213842607f2a1ac08f103a5032a19c08f103950c640782a90f4550be0b080889fc300547f0542b9d4e1b9ca1590610a6e4d1c3d091cb00da202c0dd88a4a85b50b493fc86124fd50b63738ea70d6a229c53088610f460c0c88f542b8dce3a9c6b5853b091601bc3d3900f0dee470aa14c6bb2541509e33386c70362059a524ca4926bb093c1d883b907ea))) (q (q (ReplayFast.packedGroup 6 0x4b8e763939325ae1354526897726fe01345be8b4f16e2261c5b652a78be24cb26b7c85f1add278e0e888d3126217c40e8876b0eea1bfc7b789e31bc217c480793649bc351247288de093c7074437f87750ed624c4953877913c638a40489364a5af2ee46148c3716d62f3c7b98ba093c717c44368add1d96278a953c5f110be37ca904c4db022d24c60e8876b0eea1c1437f8f6f0506411c6b6944b126138266138c3516d230bc6018bf326622e7a498c59f273235b438286ff11a601b470493350ef21dac3ba873f1d7a4824953885910be24c2953ce090eea1dac40a93350ef21cfc2fc8555131a24c4a13944d24c124c66798930a4c3213ca04945307f23b02904ce091e760e142fc9410a38317c4a0a51858be2418429b85a1282940ae8158c22a2130d541f6936b10b207cc554506996e62ddc3198b309f9b2eec5df8f9f8c662cda4f1c9e513c6007c5138a2f13d23dcc5124f6f917a074279dc38506fe101407a4e0990ae19a48078e089dfb36346164eefa30a3422476cd0911da37fa71fc7d71bfd38ee1fe931699c74824671427184e22e9a671c86b07be01e251dc86b00f23a0c1e683df269e2e2a4c3c23b1c7514ee91f945d16dd07469f081d0858f044c8b842a9911e38fc3d68bb31a122f220e8c53b130e1db43b4906905524cdc0e88893088a1bfc141873f119a28ec2f88533250237ac00681431c5e338c1638bb5185a30cc5ce8edb083e1f54a3b4a3b8eda1da422287050e7e4e6429a806d0b3e391c51d8bb5185a30ec6198b6717961f5418d849b1bfe294c478901909c62e741dd886506aa0ecc9b583b11a7650aa6c7cf331bfd28ee99b8d8f1476198a6c7d3370bf228eca134987a0d20aa40e8873f130e30ec46691c0930f41a4154853b03a2224c14188c9119a1e144c385f12502501c3318e2901224db24c3c815266e1c1439f93990a6a167c7238555131a4c844c38d19188a2b345148cd71ca6410444d4acda5464e024c3c355276e0fa4a08884f0bf24b5c88c8113130d0aa629d906903a21bfc14182a90ed21db45668b671866233461d8bb51106224c2228bcb06363bbc2f88deb1b1e2e72777cbb52732503c3d38b9d053a2a72566c2a90a761db43b4906903a21bfc39f8893088a233456685f10a6600346718deb058d363e80c8a9d132a0a7466b87a30fa2394a163cf0324f621ac51988f11b1e0b1c5a94deb90ca498442c4d8f809a2dc45a7849b1e81338e2f88bb9186e2e1c1a28f3b17423e7c87b4acd9d4e4e6429a8acd221201b42cf801928990b1e5d18b8909423d02154c53b20d2074444984450e0a1bfc141873f1b1e099c3bb944b0be214cc0068ce305522b7c5da8bdf184a30ec6198b831796300444187d7068a126c2a58dff149a292c4b589c51b7a26046ae9383083a21140a186650d2e18a482a80b1019a0dc416388d885534c8415488a5974a18c45d442a98be2224c671946f001a111444188a505522df45e2911f068a0f547778f6f053a29346f548a59882219c435885914524f6c66b86650d2e3bf2154c5f11ca20aa443589b90776415407680e31c9601c4a38943a8553338c0068e5104ce11145158a311452349464e8cd71db21a5c3328a99030e2294a3d80a700e20aa41dd82c30f461f446ff8bbf15762eec5b88d5d11b2389a76cc8831fa63e4444c4d8f91261c1437f8785105e38643d1939905b634f40c8905484e318b45d441d1a0d214ec39f81d11db21da43bb939f1b1e17c41384c799e1236fc9f142719f463f347d189b921ea4b645188a2911d6327466b90e71e1231e46108b9716fa129c1384c7998f23f2c2538c44a3c704147924c7997622d8c63c8b989b1f1cfc0e893350a763b643b4877720d24e7c49891e32732363c46a93351262478c96c8a31193a439c7808a3b1db6199c0a192e2a3c72ed46168b67184a2fc45ce8c010696385c36985df1f69363e39f906903a24cd429d8ed90ed21ddc9cf893123c6235429a9399266a1c1437f873f1d7a28ec06386670bf24a9a498cbb9186230a45b58ba1091e0d2c11d86d31b1e24c29cfd1e303a24d949cf5413a38230eaa06c3b102660ee24dcd403137e26e29f8cba509362eea9dac17909d54e7e29d8ed90a6a4e6483487690eee478c0e887050e7e4e7c46a93b489df004c27753b5a7364e6499a873f23823c0c4358a2919ae4fc434b8b11113a4ed480053f18cce4a9c2fc8662a73f4e7c9738667273623549f84e4b9c9645c41d753f1a66a4f1e51d91c0a76b1f8488f539f86aa507a76cd1e303a23b62063d39f077621ac5148cd709aa1a5c33380c722fd3b669b28962818f21441ac80c692c74cbc3238963212507de76c81f717614ca65da8c2d16ce30e461d8c3317962e743ea8dff1e6636b294ccbb11b1a2eba947d38516214a2e2fc9452a4f72ecc0268b808183030401f51e383a20244714927b23c53e867d08bb8a4f717c480751c1976a47047724d8f993a363a8f1c0911c5214d42cf91e2a3fb213c80751e38d5a3d9c33351c189362f2a88fcbaf09362f1226dc1bf09b541062508ba29f9b2ed49f88ee49f474c8461d44db836e199a247cfa317e907de6d08bb283a314ec37f81f720d207443bb848f11aa17c472884db282e1854a098013199b4a3c50644db8fa21fec8f19131002a470491e8e951fae28346ff83df2769) (ReplayFast.packedGroup 6 0x14e212bc6eb1e12095c00a459f87520d9c09786ff0e0a1da43b6859f250214cc0b1816502ba01c47368d6b10b21cb47aa8c7315113d5615581fc951335ac046910b0d2e2a22736c16519de10bc1b1889326e5167e3b68ebb06ce0ea437f93f50ed21c140978535273201b427a8669201e198c07b859f1ad621643968e6d1126233435f8431082205040fe89eb14f228d2736cd6b0d2e1aa45444d6b90a20d8c8654a89a5524fd439f88590e5a3c247368a23003e286c78087d51621167e67783631ad50ea62f885390be217e41b393990752457454443a98752231442983a90be21c14823859f00de01b4897855527321dd41b3812f05061cfc7aa88bd102a215c429848b131a3c2473c88d3092146fe22c93749eab17e442b884f0bba281c0208a0d007e289484e8a37003e286c1dc854b10f23d548b6c34322d944be3b58538a2470a0418748af915e2da21d4c5f1075214e2865c08b011a02249d24ef79dee1f5444b8ffb179138668e88b9a8acb2f142508b96875317e42f88a890aca448c2f885350b3e4e643b487050bf20d9c141915d0752122c98d8e190d521b1c0ec93168753215c4278853225e0ea473c90cb1e11448e2f885f915120d9c44985f10a6a167c9cc87690e0a17e442b8853050645741d4848b1c321aa4333843103fa1cbc395898c8753215c42788530752110c0fe865d0e5622ca2b2c7050bf217c48df8565151328d45448a0c8acb0d9c2f893990a6a167c037806d0aaa04bc141856522464ae646a8490a247122c42b88531cf23c24417898c8acb17c49cc836722ba122c09785350b3e155439f878522461aa44c692b90fa223048d1932f0aca4e144354565946232749d7936522b2159436993d50e3546fe2f885350b3e15549cc87050bf2214c1b388c91172122c3c2939f102a26349d1912390ae214c8df4e7798562f1c8918b6286f30adc221412f86ce0a0c1ab812f06f2168430791db21c239dc8244379825e0de485380e90be20d9c96a8d4520c24f8c4679352a7c735148ae93db919e4a8296ac3570dfe1c14299885910e2438a95bc35708ce4b52778cef109422f0c3d98bc6a52f1f445884eb38a66412248ad1e500e10de609785f10c2a03a487a83671a8a0a0c94b8379256e41849a3900f122a1aa441b8eb2a56f0a0c1b3812f1a8a0de42f88615252e03a48308787268e403c35493a306ae1bac10a824d1e110de62f88615252e03a487a92b720c21e0c0259347201e1aa49d18357042a00541588249065a10ec1bc8292a56f1df494bc0e901e217c41ab873f0e0a14cc87190e100e20eec21d8ddf055e0aac0b18a23144a286c88588790d2e1aac50f92971622007c3f0876913d104be6b6812ea37f00541248f08825f04bc29c512f82c61ad48df4eb386ae1bac00a825705620c3c22187270cba2162572cc1b16be2f0c956912e9477005412a8f0893c730b45e3808716c5122e0b186ad0ccd0b3e5f5862d17f504be1b38283091613d41ab86ff0e0a04bc3ba876b0ef2411c036806f0b3e0b3c79d43a988620ac48df83a914750b3e75984f51a8a0d5c45e939f13c64d5433484310e7e4c3c167823103fa28bc95b8ae4a4c329346de93ae93c7155445e8815131a3acc27a835713c61ab432e926108860b3c1188f0924d74cac15d49e38e7e3acc45e930f109e155440a898d09ea0d5c3338163086221cca0482cf046207f45178ae509423d52167c73f261e34641c789e324d638348e887ad059d49ae5268dbd275e36348ac49e3a4d62e6a1c7cbc717b630845b18bfd1732152c1e289e2825f1c1437f83670506122c27a8d4506ae04bc7ba853500da37e41c7931a9c331c1437f935f1c314c6e3828f7511ad4ade2508a269e134c6c00a4e6d943e4c6c91e4e19909e3b9ca2893a49bef21dc588438f871e33ba51dc6b500290e3e43084f50d5637dc333927f235a058c00a910c825f0d9c1ab82830916351473684f50e0a14d403688bf0b3e1ddc37f8e19025e1aa435693a3002a0ac422181fd0cba095495b412fa552155427a8df90e7e198c33386c70bba058c0ed882f131a28ec097936525163e8c9ed8c4527c22b343698a311452268464e8cd71b1a0e3c7e54a3b8bba4d3c7d193db1476424c6228a2b146228a464e8cd727c236347e5838f14423c229f0cbd90c622fea9edcb9d17961284772512f87be2c426fcc35708ce37e4897536b8fee4a4a736c3671a8a1e14736936b11ad4e7e8ae808d26db1e84a24881ca6d70d9c29a806d0506122c27a87850e0a0d5c95a8d450dfe1aac33384310f4e258a9b2d093185947066228b9c89170d5c2cd848b21c21c1421d8ddf2092059439d82af05564dba8c2d06123810d9e1b381d123094cc66138c1d186a2da45e68b9f0fae0212971d2d718794a9e12d83b09edf50ac0184d6f8116417a1b3c53903a30d9c46281d092632ee46148c3716d62f3c52a8ba086cf24c433e836693c712844fe436783a2234c4f189310a6607443bc876b0eea1c1437f8f6f0e7e0d9c6b792a718f230f2953d2d724ba013491f8b8116fa2d3c5b88a5516d93ade2f89411250238a46e2c09125cd35be0e88f6f0dfe1dd43bc89310be2278c6b743678be235bc7178e5109121854a1a8d770d2e4a9c05e836703f21e8c40e830105c601c407692e3184e2da461e8bcd173e08ec75b93131b89)) (q (ReplayFast.packedGroup 6 0x84c652865f1126225e21e836526a511b61b38249075211b444b93ed0b3633363348431105e1e92652d15d0cbe0de264bc8550cbe382a236c2130d2e09241d48367025e0a0c39f8a05112e4fb4036806f0b3613d480788931446281c020803f01162894046846d10d628a466b8a89109a21541dc8a27192e1aac50f4c9790ee358c46a8a2e95134dac949923d0fa244ca502c3631cdd225e14487830fef084c1248289075204bc1b382830e7e1bfc3828e510fee1ddc44b88310b3643a4355877f9062197c1bc8e510d2e10b422182af056a01c40c88a050efe39aa502ca23140e27a400f8a1f144a11b43eb8df6885b0d9421689718116453244bc893140a1aac34b936d0cbe10f442883652366288c00f8a1f144a11b464b47f78e0a1bfc109824907520d9c09782830e7e225c44987f712e228161b182b71cf207f24b8c6ab0d2e25c432f843d087e0d9415a8089250d25c627a900f0f4247845118a07143e28943e88a88912f1bfc109824907520d9c09782830e7e1aac418859b0cbe4e641bc90e90d2e225c1b2835d085a288c50f8a251e021e8c43b9296912f20c432f8443055e01c40c88614906319a421887a68fef0a243c2437986c60de23bfc1bf0195109e35a836502ca01a4735421384920a241d48367050632643318665229e32342cd858102c60abc109842727da1dfc21d83631add1dfe1578163193232a4170877f26ce1bbc9a9477f82c6437c82f4427842604bc12483670752453c157866502c6198c2c082890506148439f877f0fee10ec6a6842710620b8a3fbcc99195211a417087f70dde3b8c77480148fef288c50389e713d227949c3820b1949084e12483670752453c1578c9905061bfc38287f7042610ec1b193a28427198c2c0866502c6453c15787a322563264654943b042633323fbc36704920ea48a782af0dfe1e8c38286630b020a243fb82e310620c0440e88c106791fde12483670752198c2c0866502c6453c15786ff0f4644ac382812f191a0b0c64c82890e7e32a42348f55145e288c5129387145628a467e8cd713d2022c4e98033025e281c37f87a30fa21bcc3c4878510421fdc50f93e9094621dc8138899035a165c3e58a05120e40b451b4249912e2324124447796c21f845b1424987520d9c1248f69201e11dc1b1828312e23bde21d82b10d5200524b8c89712e24fb4037812f06ce0ea41248f690cd2057495c424984920ea49a34ae5a70e28ac4f78e2b15ca4b6c45786fc9903309c96f8c148517092c1d8828b03f9292668c889892e309241448782912f0924144877c8b3f218c52442498492232414486ff0e0a11dc12487770b3e0d9c1d4836310b204bc141873f112e3da4807836310ce1aa451d4897a5520d8c0ee84190cc624ec2b18e2905860aac7aa85a5087608c42348c812642225c4b88ee5a1022ff24b8c97127c1320656f8b23185a30ec5e58c251dca1b4c25284a31b1a1f8404089f912be280c1518796912f3c0c4358a3111d632749908c8116fe2c6c56b8c21151e2ff46178bdb178e152c7fd88970e413206781886b146232746c693e08b3f0d9c1d486ab06c6198c49d8e290556024c97d424986ce0ea437f847706c621643828289025e0a0c124859f112611d449d86a90d5a28ec433459f8dfe0d8c42c87050b3e24ec7b4900f19021aa47844c819a76219a49dc6630cca166c0ae80708b3f4aa41b1873f05563d5421d82311a7611a49978c410b3e21ac9658a311452327466b893b1901167e9548c4110d628c451488eb193a335c2cf8d191136159497a8d2d973212845e3459f96562a7c5738c29170e30c461e8ef725e909261b383a90dfe11dc1b18705051204bc141946702c6167c33186b31e12005412487848b3f519c0ae86ff06c62164431873f0b3601c4155843b088a11d4234939923824cbc620886b145628c46928c9d27620d0c7b6447785120ea41b3812f05061cfc88586971ed213d45118a0713d2286c23686ab143e1f8443f8b1088db00fc02083bb07860ebc513437598e601c2144c36705060a2475390bf06ea0d8c15b801502c6110a1bac28908da1b9c1d483670506167c23b8ac90a720dd442c44778dce214439388931d261e8423b859b00e132361d4836718e6453a2cfc2890b3e11b41b390bf0dce3a9c1d4812f0e7e14e48308537268e472c27a900f0f421e9c34b8a23140e010401f8a1f144a1f443938439253637da564c36510b12a2643b83d91621167e75382830aa650b2236c2890dce0ea41b3846d06c63b8c3938d5a88db0ea41448367217e1b9c9fa876d1d763a9c097859f112611b423a84770822453c03886bf0d5a14cc735922921f22b2451a459f87520a241b390bf0dce4fd4646876d0ed23a9c09782830e7e167c34b8a890b36197c6968851087a110c16d807108d6064473681bf245539b634b8e6b1fde48f484391651d2a450c8984d2d9ab60d94511801f143e28947808c97948637da544c4f50f42288c50f8a250fa23c046fb459f86ce32649d142898752167c1b38289268e4184807873f025e1dc427a8a890a6e01bc11783630d52095a544c5211446281c4f38a1b13ca1b3410583d90dfa325c69642898b3e0ea41b3828315124a040b181651fda1e1c14493469ad717142e4873c8513093437583630d52005412b82b105124ff41874a898b3e) (ReplayFast.packedGroup 6 0xa9c526830f1b7a0b7c9d7843b06ae4cf43d68c2116c62e6411d838e874b14c4950439fa5420dd6382852f064f47fc1938070865f233c063429185220cae315862f16710a465e9863916790a3e5ad8bfb1c2e2e42124c8990fc20922063c02b0a1e17dc06386628457479c115838506fe055c1fe80f4850b25ac822422b953245fa063c02b0a1e17dc00d822b018e19a4807933883a7424c32393e117de2f447f88be4818f1aac141802b045617dc287851303f619a400d8ed7018e01b41d1853c8307219480540c7803a006c28785f70cd23b5c03582bf0306403c54c86970a261cfc3828531051e0a143b681d3261e4cd480793d11ae2031c99441d38cd250449878ebb27a235c499781f7251a29340e988eb27f50a1640a87850d52005c46b832b09f60a14187428f8a62007400d850f0bee19a476b806b057e060c8078a990e7e1da43bb86a9002e0a3c99a93c727350a3e3bb8769065e13ec417830f04c20e941cf8288845708ac141802b0a26143c0fd85f70cd205741ba83ad112610c421787f7255e351400d80f7201e1aa400b90150efa1e1c12888590d7e1c9c187828f052218ec0a094028fef224c2968ce4875b232411543758a5e0dd2192c861102508ae355802b0a1e144c0fd85f70cd20574807822b064a0eb495046f1a1c210ea1d6d2a90d2e144c2fb801b0e7e1c14298876d0a5e4fd403883ad06ae43841bf8df907764c3c997879308d90eb6987932f25521a5c96c8a2919ae11b41d68469064d11b644e82491b4238621d6c01d27550c9e1538326864b08ac015850f0a2607ec950802b0a1e144c0fd822b102a17dc334815d201e0a0c29787850d5201c400b832510620a9c187842f049e095e4338288845700ac287851303f617dc80786690506095c1158837105e143c2fb8669086210bc80785130d5211b400b422b84ae1dc43b48837105e057434b85130a1a17dc00e801b05061cfc115835708762794037852d04520aec181873d10ca37e4962934b0de20eae5ce84a117950ea65e18d63172908ae28985f7045614b49fa8ebb11aa1afc20890f9262d08ae00e822b00e224ec1714257906e20bc0ae869705061cfc1d5842f08620eb496883a921c214b4354801721260c3c4fa82310f66095a1d4c73f0a424b1441b882f05060ea48ff852d112d0ea696292d125521a5c57283a90d52005c3c1c24f061d0eb641b882f0bee007400d85310eee14bc14486a921c2005c07b830f04c20e941d69203262d0eae14187830fee4b441ab843b0fee0eac4f249f597ae18c45fc49e580e224ee15393a08f071fdc41b882f05061cfc3c186a9002e20c4038852d258a225e954869711aa4b448498897251e4fe495648a78c6e2e3244bcb7b23022e12418c2a722460b8a3c1c7830fef1c1429786a900e2005c15391ee8de34b14378877f989a1cb61e483cd16a91bc6954933b10d628a466b8ef1179a358c5cf446d861e1cb442c43ab8a5a485c849863717d21ecc5f943a9a58a4b449548c4110d64cec5888a290aca1f8466b8249978e358c5cc42138c5a2fd20fdc5f7201e3944097d449002d00ae10983a906ce0924015812f0cc61994885893b1952166c7148431259a11d417083ab01264a8437f877903f504be10988c5025d10b65c08b9b1c322f241de84e2884f381444c42898dfe2162097c3670752084c01582491ed219a4217812f25421bfc9964257a5524b3a097c24906ce04bc1d4821300563da4334815d075601bc468849083f74d54961402b8492084c1d48367025e0a0c449802b221624ec1b191e480573da427a900f00561acc0fd836322de00520fdca1b144a42843ba933e80573da4807802b03f60d8c77b41fb9ed213d49b9402ba5523da434b84190a421cfc3ba877b0ede14e412b8363087607ec9aa802b0c2a03341448b6116fa30546408b97041627d41a183bf19d50a26144918116f50a2695492c525c20a245268e7116c50a2671592e1149a226495687e104162f6c5cc8bfd0a9632f212bc76f0ef61dd427a873f0de2286c50f89e913ca4d549698a268493084c1d48367050609241448c990cc619948a78c8d1952058c21882e104ae216c45987992659095e2cd83ab0b020d9c21386ef04ae50fa213c59b0756160404584270f461bfc9a94289842623141448249042622f41418367194a10b46fb9061085b0a0c1b38ca504260ea409786ff0ed639444189399085a166c32f84431ab647fc1578f7f0322328a144c24904260ea41b3877520c23332124c21307520d9c1418a050492224c1448c990cc6453c045808d055e353445e8427903a1dac8304289842622f4124828306ce28141448df70cbe225a144c24905060d9c5028213075204bc37f876b0ef239449aa8de10cbe10f421f8365056a02244698e6c84930a0c1b38a050426224c45d82130eea0d9c83084f513ce1dec4f2876f13d214840978a0704163f8c4f68cd7144a0234045803f00820ea49a38697201e0eac037806d05062a24426885507722344736421384920a241d48367025e0a0c39f82130fee32942368d6f084e325c27a86690116023421887a5114e2072213c8310b3643a4652877f084e4d4a6b7c7f708da0a0c1b38249042632946b78c97112637de27a93529adf0a24236824904260ea47288d6f26da229c3d04d6f84921fdc236828306ce)))) (q (q (ReplayFast.packedGroup 6 0x7246424ce38be219f487a433d818e0cf2666cb6316ae1f846eb8b5a997b0f6406a4ca9889e35d2652cc9f238a21dc6138b9f179a1f5c8e44c9f913a226470c87d70ac9323668c889a99030d7492043ab875630ea63ccbe10a96300a626c4c509860052622c23b1c2e0d0c64f8ff698830d9488a4acd8bee295e2c1851f0f42171c9b649e5a2ba0adc0fe85810f460c2c40e49638bee1994331815d0aee01c249dce190f5a34b2451c16519323de41d2489780561c3241cc4691cf23d52141ca5d0506089a417c0131fad13be00a801709dd20163fd903a874b19fc9eb4367a312089a19fc4b324ad0cf69ce82bf8be20afa197c2e123b50b062f8802b057f19f430842899bbe110418282ba850f0b84248428385c210fa0b3c6e30dca00fa015c0c702ce00ac2d0867d1275095e3b592a082cf00ac340802b0b420e9414180c7065e059c93f88611166508c4088a57235a00ac336873f0eda095c1b38531265e230419f42578b42365c1158d6d0be219ac144816306c64432115c5f7002e058c335416780561a0415f8287005619f406387690eda1c1437f832f0056168433682830e7e4e6429a801b003a17dc286866b031201c416081670122023c0d884ed045631f416d82d704ae13ec71d93d084af095c9e1422b90364f349978d71067e49dc428822a858301c49f98962818f0afc0638287914600aa0e8cbcb08b22e0a063c02b0d020a1c45e802b0b420cbc15f8705018e07442fb850f050e225c3bc801d00361bfc336873f0cd606248b9816700e20244047936d04be0b044699337067a0b8c2228489198224c463c82a91a3228fc51c8dbd19ae191c6ff90e6850f00ac34082868d873b6c7d04287818e074428785f700360afc197802b0cda0a0c39f866b028606240b38091011e0a1c361880518fa0a74460873f09da4f0c9c08271105e112443e8d0910c628e4144897f0682108a417d38104e234246228cff1599201699a881911662304431932f09da47049c082a919fe4a8a361c8bf050d11d65ad8bfb17fa2e4411d92f4867f095c2764287818e074428785f7065e19ac00d802b0312059c0d8808f012216840389173057e007438286ff0cda0a0c23a878526da0b047d1932f09da346413888ed27020cc417191e7067e03dc00783ef050e04dc98b4475818e00ac15f87050e7e1ddc74784748caf30ec5da88ed179511d633688d509da504c12bc27119c64e02063c0c7117a095a193c8570cae3de212bc2570d0200aa12bc0c708ea1c1437f82bf065e00ac2d0866d0e7e4e6429a8785003617dc335818900e24fcc12b90e106ae4ad212bc8c123464cbc9c2932f09da4e044358459145633f45369364818f11d438286ff057e0cbc01585a10506031c3bc90472732006c2fb850d26aa19ac0c4816300e24fcc1ba86810312006c07b881500e23aec9468257064e005c2e586c30272200e9ad92bd0f5a2f6c216cbfd0c562fb21bad0e106ae3cea12bd2a9102a0074130801b0cda03dc1ba85cb002e0a9c187831105be10ec1a08e09255240744018a3f148a36f4478864722f21164987842d04ae138a1bacebb0cda1b0c09c935b257a4aa44018a3f147236f466b8647261e346444d825789424992063c02b0d020afc197802b0b420a0c063807102ba0654686843d10ae0d8c1b2866b26de160c2c082b501123f5c00a93a8818f0afc01585a100d611d437f832f0cda0a0c39f93990a6a4fcc00d85f7102a031c954825702c60dd499784ed23464e0440183d51b510dd6286806b06ea005c36085ca9007223c80e91bf153111d615f832f0056168414187750eee11d49cc853514ae0074286886300c2200c130818902c6005c038880506523a6a23ac705057e0cbc01585a1273214d400d85f70a1a19ac0c4816300e2095c41c8475106a20bc4f291ee84af1c148708357278a095a572cb5904762e3a54ccc3116fe409c5e34839857e1bfc9cc802b0b420cbc29a85f70cd6062403893f30eee1c1439f84ed11aa20e43e88ae5153230943168bea95332a6464e8a31270e4f045f84ae5a12a300254cca991bae422c5ef4a999daa30b2544d2f50e42152c5ed4839a55200ac2d0832f0bee19ac0c4807102c6143433682830e7e20e45448017054e0c3c1718231088a223c51f8dbd11d64e1c6128efd18752a262eb898c907320e419493ee8de341241ab82d90de128b63658d5c9007200c41a85ca93cb0a9c9f740c78cd6031c7bc836526dd24ee3b5853c912f1dd429e483785b61e9a418cb6518462e6c11d92ca8a2747fc21f442fa3ea2ffa1d2c67d0a790e3e5d28b5717b22e344c38bba867f219c516432f8d7200aa15fc67d0055031e1b182ab088500ae015801b0bee143c28980c7065e0afc331432f912619a4807932d085e2a6215fc0c7117a0e3c197802b0a1e144c0fd80c705064a841d288130a26143c2fb801d00361de439f876b27364cd44698697149229346de88150cd23b5c03582bf067e0c3c118826125964a6442f8df3009a4bf2050c85f0141204e35486ad002d1c9e1ab88588c8f4c045e343ada42a2f5a1cfcbff0c5e2d1a1c7c02b0bee143c80786a9002e144c0fd8283018e19a40ae832f073e0e941c7877925410e3e2fb850f201e1aa400b88bd0cd2057434b92a12552144c00e873f0ed614bc9aa881527360984038846d1a32) (q (ReplayFast.packedGroup 6 0x37fa8e8c84f1d8e30dc5cd91d118563f2c6a7cd4f149533ce67992e28147028c9e68a8b15a62c5c5be8c2926f22d0a9e7cbe5175229fc5858ac7177e2ddc60293791679409637087070e124e6481240a381464e8c5c78a6b15ee2acc5c48ba116da2ccc9bcc49b26f14e8e9d083c71661028e7178ec727462e9c5dc8b6f1712028c59a53a3a47e4f349e78a6b15ee2acc5d08b6d27462cca9e7c4950bbe4f3c6c489751a4a28846bd8b7ea79f2cc45a68a5f154e2bac5a28a95952a3fea9e6ca7b160e2b0c5fa8b75171e1aec59d81051b0d4f265108a4aa78f1b849e2c7070e124e641108217238528769cc870692af255c50e53c18dc233c294dc97710961b4c94d53b7a7324eaea248a7d0f4d4ea697093909b0f0d2c1de8d86a74b25dc1a58e55109610740d18fd10482464a970c8cf25c14de6224834526f136261a583c71b114e8e24d9378a7430ef41e08b3687e711441f9841ea727295c5f5538590963fea6c3cffb12ee361a9bcc3d301ae41468288ffaa6eb177c7e98f0f9e1e292a9b7c2e100e1390e1aa85f90bee3e9c9698e42a6d702ec0c280f4a6cf103443a531b90be450296fcb8d0c562e4208dc11b118a0cf2967c31b1f513fe63bc804c82370cf445e811a92e725cc7df411b818e0afc96f811b067a3fe43bc936127264f249678779009a4e6a7dacfb51ab93fe698d85f10cfa0afca0e8ff8a5c34c543de92e0a6cb49ec61b53598f7a01345bd534b986a1f5c61e52fd812250ca8f2cbf5180a43f63178b4c9d931b947644e3b8f7a510c60f47d39a321f4c6184e018e0238ea08dc2c10235295e97e8ba6885b00549ac411b823622f419e411ba722046c96f842c90e316e42cc85da885b4c5421687ad17b510b698a87ad0859046e98d80c725be046c566422986b243f208dc33d1ade1b843bc8ebb018e213c428887114ae4814386821d238616042bd91e500e2023c045822901ca056c87c811b01952b36370870d159a089410e91c30b0247949958e010115479640e91e49adf1b843bc80c710be37cc2fc85f70e1a35bc10e933f807e330299dd42b15514ce616e82df07094c6e9c8931b25c14cd65fc93298c562f5a98dd2df0f7a4c565ff8bef0c562f7271bc35510be35bc6608e37037a41d426b530196ca2e6c8f08bc912ea261a97ecbef16b22e3c7b98bbca5f72f645f5862b17f51c2e07784050e154bd63198b2ea5cf217c88452e197ae2fa43158bf8a5bf233c19e52db8d0603da96ac62b26f14b4e0f68040a59f18ac5d2510987da3b2c1aa910910b200c4376942aa5972f6c3f08be2a55b4ab460f52c3877e2e0a95cc3cb07310b8e11082e29f0f041c0698f86a56b086c38652af98464a765e48b9b130e2d9294dcc21178e2e644c38b62a533088c9db4f99978e0f245cc465590a619543d04d4f868a33f44c093cf1f32353a94bc5c70b86147c04648198122023c40c5293874a2514331528f83aa1b1a8f2c6e123c94a1ea0b945f011549de4068ea8a4cb1e8c16d848ca4af2a1c5898c19175a2f0c0f28b94a48306d40de813e9b93372444791770f7a11245e451e1a5e647845cd522b866213ea7f0c01700263f82891d12318494856265903b011147d62ce866a9adb21f46b651ef8dc241d48f2c7a314fa1c32891c98717393fce224887d13023fca443c887224547861a589cca38b18c45eb4ab587b22ad21c8c71f072226828dac863236946fe822808aa36717c433292e70c3134860a88d21063d46ae15791a883f71bb42c181fa9c37214c0b28e1b188146a63d1885508852a162fb8a84a3030abc8c08c7d143d468e0ce81caa32f15ec6f05189933a3f2a8c0c2af188145fe0b2808c9e1f220c78751739b7a36328b7c84b0bbe30028a6c2e105be0a4a8a3c57b21d118ee31d8beea2870f0c6c2463b8c762d1a899c2b703f938fe61a8bcd1c7e2eda114c18b031a0e020f9c22903e607bc8404f5586c63d52487c54d121d44be1b18440a25b0c1421e5123868a2682578caf114553be63fd8ef8a0af198c83090569ce321fc738511589ea28d2886c44707aa138a873c17916112c561af8b14a1bf031c15f40a5814a0bd444d50cb88de087c1ab837e9b2703846c950a18af64572845c4930885228e1b288a3232e004a840d0810af61e9a840c357235201c282dc8530caa4fca82bc5f120b541163778ee2a0770d944514ecd89463b3280ac7eb0a9e1c6a805c4c5098620ba7f6d1db23553f5e15693149f730d5c8708ef69eff026404d84e89d2b004c74a4f6f9dee3a4c94e4f6d801a224a79dcb071e1318b45854ef7887a10ec0ae8ef685d73e5c75a82eb05ea09d2542c6ed15093bf611c87ed01493bde157807080c728cc4788a2b19fa1174031888e8b4715ec2d14ef1863244b276bc461228d2c7616c8b1c9d9b45247664ed5a46e0eca74dc3df07c22cba747cbaf0fc22ec266fccdf0dc650aa737cb9b16a23d045c54e6d976631bc5cd4e2d81221ab47164da98cee19d447d433d867a2f7c0638da91801295e3708a569cd7044401f491196162b1c4884e3b86aa1c341c1884d0dc61b947b74e178daa1c6a628c5f118a135be72e8d6f04aa4f92705c2170e1931766928c5c9c132dcc1e18b8c9bf32dd41e18b8e9b5318ac15f8bf098bb317465f4d6f83ea39726b6c44f068a107267fc6d71f7133ae11c905699cb) (ReplayFast.packedGroup 6 0xc241868cc1282e4d4c088832a9e17028c355930c8bc7178c9218f0b24f94d762ef8f0b267718ac5c65335918a4c4e4678e64a53b4f2c5bb4f0b91060d2c78542658446383414d829705fa0992761d16b06aa0ecc804933b26563b0a7eec4031d45178e61b88831fba327a1f9d29d0bc64efc46983f299e74e643bc8706962f1b2c99a43f3918a211c41f86ab0d521ab434b864107e633cc5458b1722aa30a45e28c2705ca447c777889d0cea19dc525898108a235b4980c90312be3f42679c6410d2e1aac1f988470d920da436586d319e64e6c02693350ef24e3c76c8a4b19fa29344b5844f1bce1c240ff860506e133ce99a877519e64e3297fc62b17b54ad635f90f89c07019c7fb45e38bc64efa2f2c7d71c05178e462929d0d561a5c46983450c820fcc95a8b0b180a29fc5638bbf1806220c777849b088e19d433b8fd3149a292c4b5884b130217942f1860108a210741b888ff03c2238295ac5df068a4ad443e89cd149618ac5dd8fd317c50fce1a28bbd160e29ec5fa8bf3088e220c777849b1fa6165c525898107e54bb65258fd2a5af004c00b92d69e1f3c3c76c52e98026005c00a8a0ca5af005451a4f15877a3a5c1b682051e294ad65e68c0326ea30f2953ca4b1bfd4a7605193c2a52b129c9d2507d8f8a41f2880c8812201323e1a18c8e9c031bfc7004a2d8e8a28b2486c34912191f4e41087d29b3721946cd5183872e04240839294a1a722048c14ecd90ee3b326c3c4a11b0d0e8e1d18610a0fb21f4869446d912a11b2451c1651145019e01c80669dbf026c83e4973877a25ca154cedf0551078e44a81e29c031b7c7004c4587a23112144c357051120e61b1883885170d7c145528b811e4d7282fc01720bd449e15b9126a443064c9104afd8e862bf2001c369000508f636b823c9dfb1d1c77e46f180de1bc275bc60f1d6d305e0e08c16a50b17dc9454a3b86be28ea923c6d3250904ee923813a921b179448651bf901e46fa3e9c7110fa54a6e43292a6a4bf0d14a0c523f90fa4bfa905c86324bd366e3758d9aa39717c48e551ad90c246b2361c4190d85481e26e93a2a3c31b9495a4c4f86d2313a6acc3e71ab126e643489b898bf219462f51d186b2482a8dbc093236d237e36f88dea31b22549894a718a1e29c287ec099013613aa11ec7db047a1c72872c7d918d1409605582a4814723140514fdda3c2292a7cacbe5177a2cec6c48b8e9f0f3e1c3a9874b16c93e1e5ee874d16ad3b6e1118ad09b1717ac6c54e3f8dc237ca706c21d19f1028e46980a2991f035c1e08c8e8fc31f845108a4b1c192b8e714870681474ea408d80a3176e309c5e68ae3117a30f4467934b1bfe29344bb8dfd08362e7a6fec98716d2353e6a78cdc95c7028c6138c03179a2fcc5db811b170a0d1422388cf15c64c6c5a58d7b12ce335c45e8e3f18792b8e5e68bb7170a111c1a28bf30bbe309c5718b9f117a12541de8f87187a4c4c71f8003149a294c4b5884b11e2389c16688d899e74f1c81240a38236028c20d93a9014622f44678ec7023633cc5d78ba317722ecc5c487d70942226c52689771b7a49749e08b530e9a368e11d83c51bfa371a679c11b2752028c45e88cf19e62f145e48bbd177e2e2c5e78f910bbe0d2c6378a4d149625dc6de8a21178e4f045aa874d0476464c6bac6230e4133ce08d93a9014622f44678ec719e61b849e092e327263b6c6ba8b9718462d841a58dad132e26547f98cd71b4535d676d86e11f2a0eec43a884f1aea211c1a5835106a64c045358af715662d443eb874d11da37a43e187c50cee23ec46d8f9b8a9a2e427cacedb0dc211247cd8d750bf217dc7ca8edb089237fc5268a5312ee23c4384929d09c608747ee4f9b9db6211c1a5930116a21f5c18d90e51bfd35d676d8d751f2b1f443eb8ff312ea4a726bac4491f35353e4268cf099e7399c976915b1d8e4c3c68c8dff149a431c1a5884b25361b2467846bb8c662eea051c11b117a028c98d93cf0d762cd43178ba68d7722f408d80a326364f3c46786bb16ea2a563178b308d77217c98d86bb21fa2fd235dcf950099028e46788bd1d8e4ea471780a30d7629bc57d8baf156e4ba45d18bb916de2e242508cf28d773b1c320923f0d762f145e48bbd14e62bfc5df8b8b179e3e442ef8edb1ca635d45268a4b0cee19d44c087c511f624944ac93a48d7748fc370811b1a9e1aec53f8b0b158e2e445bb8c05092a2a526a7d23f0dc22a2c5698b1716fa30a45cb911f152b0ef47fd896b1e623a5a35dd23f0dc238bc763811b0c821aec2ef8a951702299c5578af3170e2db43eb8a551bfe23b45a78a4d0f861f14336867710961c2489288fb0daa1b5c10b918d140d2a5632086bb0bbe48fc7178ec7023618bc54a884f1a9e126c8e887d71f3737fc4768a4b0cda26047cd51d195262b6c58f8cf31735353e08d86e1278a4b5a54acec7152a126c02693671666297c5538aeb19e70ef47fd89771096019c7df4a95a5ae4d9c5a646bba47e29ec5838ac317ea2dd45c786bb17de1f5c6ba83bd1ff6165c4b587c528d9028e71788bd1d8e028c5378afb175e2adc9748ba317722dbc5c48bb109420ef454a40a39c5e233c45e80a3178a2ef45df8b8b179e3e445e385df279231ba051c8cf117a3b1c6799207203a456c08d80a3081a21d44278ec723a21f4c987849b1a9e))) (q (q (ReplayFast.packedGroup 6 0x215c2b891250a6a326437080f5118a199c2c082851147228c4d5d07509b125c60d084e491471b841bc8fb91ef23222142c8571146124c62684c3135649f4506801f006628d44f48a37144a28bc4e98a1f2602290c7f7854b0e960eec1fb83f908b23fec6f48e95050a27aa451c3790cab00fca2940f9a24a3264370946b0cca37c46ad843912e103d6462816301ea213442786650cd619fc1d28061273221b438393e7254103d646280f51cca4e3c07c8eb085cb28fc51c8dbd19ae191c68c8cba81f303d4048808f103a2314115848b05ca433c32a867f0d060e9480882af26a6310445190e101f1433e11581630cca449c60b42e5918a122c11580f51cca4e3c172926f0122023c40e907b0cda19541d29011055e4d4c62088a301c211140668e2ca0f706d4048930520f61b1a716d17d1cca454c7168e8d86860ef48194e2d90ee4e2226dc1ef219d122e115816320760de4044422b811e024411540f5918a136c0b1809123564aa47c98d190916124c0da8fcd113629345258dbd19fa4ebc07a8e2d260903d6336867f0d060e946be888f1b2e03d49d8844506ae08941c2448b918a0b940b1903b248604640e181cd2412215c2fb84431ef202241d2807103de3a3424552098d8a19928d5c091011e20740b18571241207340da91ab00e1136e04881cf24124efc75d84db248206f42028139244203dc64c867f1b2d136e0e78163118a40ec0e192432782215c7bc83a509b638b636385991c594f069df8ebb0cca19ac42c868327320d5c07b870710e605029dfc40d1d454826048808f103a058c37085710bb61b1c1d282af27ce46a2172c163011e0d742628a5708863de481d843d02260e944b1920901120b940fa8e2d01424ea60368490a74b1ecc9d1ca8f15ae2c6c6425393950e2b3c5898c84a71b10247514e4b89ae392a14cc32d049e0a626f8c6e51be144b689684409c3b309c5c28bcd16d238745cf4c45984e2f345b48be10ea631129c2c32d053140461b19010849309242b2889ca6bb4d7402152afa55e2eca820c3971e4a4102132c779080609927c3cf8718462d843b28bd8988b30bc5c28c2716d231145cf537589424c269848d94a6e70ef41e28b4e9b0b0ef46c248a1914215944508e711a594d762868706a67f130c262905ea66b222c43b8ddb19494c3617090dca60300fc02083b4a5e31b846f04dc39b86226a819d033111d4b9e2c093450cd115c685086e10af615c49a2936ca5af0d3c47048a19a32228294ed0a121c14a560b288531c3619ac2bd90e0a4fb217c80f85e500824cfa921c6e50dc64dca90ac0c7219d46fe3708357043a44ca88ac2250e110a261ab90e121c60e04112936b051114be2cd852f0b4244528c9c85f07da0d5c4f39355203e00c42fb803e8ca710148b345718dc215eca24936d1bc2194c2b8866b02ca4e7a8b3c35721c2438c1c0822501d601c28adc6e106ae08744f2513d8e1a00ac3845021a36a2e6a7f9cf7905753c2e42f835d0761385e2a68e169d8708c48104e4390be38fe1fb8ea29c070d0c1de8e03125938de8b286b589961ad26fecdfd06ca059403446b582c60de404786b5242a08ae2c1822a9bfb203c15a91bf0dda160c3d44d6f9b7a25dc1a18fc9109617a42f58fb111c21c6c3ec890a959b0d9426f8f7922d2032a52bc85f06ba0ecc8b383b8930f22643e89044925b21dc1a184a1077a4e122f2c6ed22790c2696b92290c564ba2172c583056e0222051d3bf01461aac3548697253a0c2446285e305ca2f146148c2709363bbc44e866d14a623c44678c2322b61b840fd936d0af6411c1118b611c6e36b45cb42e581461aac35485e50da6233c172885f07da24b4761862b1c7e2ff2496cbe517a24bc46b7931b25a90b962f288cf01461a5c72186ab1db2292c4c08cfd108e178c35486ad0d86295c4968b0b14fe2efc60192291a1211248a4845105ca19d4980841c925b1a5c3558ed9149a25dc36985e30d5218ac5ed8acd125a2f346fe8b9e925b1b0c34b8ed91496260467e8a4d138a25dc4238451125a261a566c779071d261e36b86d514e62aec57f8b8b1792261c08388db11c241f433a867711fd261e42286290e2e464a496c98119fa211c22888450d921a5c3208d09089245247f9866d0cea107420f881d03f64db4384814305ca196c2bd8225043a3f44038808b12be256407280a706b6032c49680fb02a218a4039871711f6464c53545e59c86028c35586a90d2e233c76c8a4d1b7a261c42f85e51d8618ac6018bff0f5a2b345fe4ec397ba2f843d68bdb159b2b34370939926d917965f28bef0bca2f424c3c8cf01461a5c7218ed9149a25dc52b935d177e300c5ff8b910f5a261c5fe8ec316b5295e5f98a571a9f1de46a74e4381461aac9cd4e3f9ade38fc98d8e429d871b844f3c77919e10c26184842f118a309a217cc150f7a233c6114309a53a23141848bf9119e10ba184c0a30d56178c99a86a90d5a1a5c32085df06121b2442386cb0da61b5436b8e2b1786307460f8b13150e2b3c2248eef09363f4c33686750cee293452581fb1302114420e88ff11f6017c14e88e1124a256450587a7014e4a543e5865b13ce2e5441092e706b20854a1f45e390fa220c61e4309a66a177c05186ab0d521ab434b88cf0bc63c2c3158be122fa0fb442f905f1dde3ac43368ec303f6) (ReplayFast.packedGroup 6 0x2fd46028bcf17422e1c5a68459191d11d61b28d4287e708ec3eb8dc280c3233c03043758c562efa193c62b16ed0b9643b8af485132e4499d8b8e81f30e944b140a3820a2cda030c86900c20fcc46980a280c3234c07c86b900c1059e37093f281f3059c14280f902ce018435686a90d2e231482f8e65056a4e3c985828906ae0b94426832721c24362193c06f21010b96030869702ce03e44628e65271e4c2c144924b0c5e03d420283570d5a179429c86bd0d7e21d487c8781051a168c8714289a4de3994652924b10ee29342ef91530686212c58b902a81f3059c07c8285918a4a8207cc35d10be059c03086a90bca231499f80f9192e1bbc6fb416780c21a5c37988c502ce213442f8285255215549cd8d19194a0a2452689e71b7a3e1c41884750f5a4bfc5f642898aaa32942788a4d14a6431c2cb901d111a25ac4bb88f106864ddc25090c51f7e0ef474b81df09ca3dfc4aa911d041e05e4918428582ce217c428884f109a0184356857125e24e6432f88a282cf231403086ad02ce0a244018571050a0d5c8ad8fb91ab64cac26c42899c7e059c14483ed045236dc43a870123250a2603088c505124aa434b8e3f273629245268dbd275e059c35686a91dba0b94439837510a617dc7608707250a14d4626832686eb018471f835d0d5237c442c86e3064e161c27a91a913d50c9e03782270e1e4e6429784f514f10b961ae8875018e0b9442985f70bf23e9c38681ed26010b961ae8df110b200c437190b722e219a4261912d0b0e3de49d442898dc203e20b3c8c500c21ab434b8289277e4aa475d8f8702ce4e6c2aa88a1106229346de864705ca101495a42e5949a36f49d887ad218e43145b141678d5a1aa41fc86bf027e04440b3917126aa130c804932a8513018435688c50dc215c432980f9050b0a146ad901125e20d942c18326850b17dc2fc865d0cb60c9c65a831506f103e603086ad0d520d749aa901f0bca197414240f5a07e2d1a030c8d3118a03d407c828925422144427884d05ca19fc1d282af27ce213403086590f4d0b9664c946b229e0b9400a90dd05c22792144c0f910be2144427884d01ea231414483750036059481d8c990cd6136433f80930b0d0dd646280f501f22134427885110be0a2495483750cc616e449d8815185230142478be3186e30c45d08655170d24ee426821d10da1c2240ad3990aaa4aa4278893b191a431c4468a4d0e1a4ddc4b58dbd03fe3a5c9d845b9918a03e442f80f5109a214414485b906eb1554954866d0cfe1a0c1d2837509e240746148c05091e2f8c61b8c31174219563a5854b22d90dd6112837489e3155495484f1127632322dcc84f109a442c43687068aab300c6138c3d186a2f845e68c2f18822e7a144c9ab0ae240ec77b8fb905120c9c1bc815d050e411a193ca07146a28945138a0d003e264c01989e9146e28bc4e98a1f0e961f5c2a585df09420ef4496806713f90a262c1912503b74fcc1d240f981ea231407c81db254249bc19385f70bf24d4c1448315224d0a262fc85f705110c9e732938f20220b941b281652076326442c84930cda386c94a84451c5a033406580fb261621dc4478a3f147225dc66b91531b0a3e4444d42e5a6a61bb42c191250cfe14f43d08a85252e155a0edc8c501f24a841ae88c501f217940ed88530bf20b9499f8581273d0b962fc93530513214c521837883b70d742f2901126a6059481d866b0b024cfa07cc0f503b60e94193828909b203e4429932b04364c7207cc1db0cfe03e407a8327051213640498d97092619b44628df1219e1b8c42c8357086a0b94679866a8513231407c83270926076c1d2867f0512214c2fb85f914ae1952144c3270926076c33f866d118a03e49548df1051213c4646930e89e329345258dbd19fa191c9d78d7d27610a261f6865305110c9e0ed83a50cda03e4462903b064e37c44f58cbb0dc621641ab82e50ef23a72172d30f188a24ec6228d192552226c863933d05ca136e3d68a9883b7231407c92a901ea32640ed88530bba136c24986550aaa136498e821d042e3e1c2788d19188a226c99e90c7149a1eb44bb8c21151e2b5c58d8bc71c062dfa2aac8c51932124c32a85f70aaa215c4298815189a16e40ae8661131a175452b80708b73199c9cc85b90ae6286c52bc21b208d286e038870d0d8e07bc0c684408cab17dc2ee909d1436283400f8a37144a287c3e987e10a961d2c6f444db83b617dc2aa8857193203e440a80f5118a195465d84db02ba198452b843b05560ac403880150baa263252bc5f710a6295c248828700de411a52bc21d242a33da26dc66708864e6426d46558bee155464c8a5702ba198432a9209131a1754038853523c1482642b940928a60fe485b46558bee4d1432a4a5790ae32643338f79088649ac15881f5002a295c78585b9022e46ae09a86c683b7326407c8df103b64d544f586e32353124c867ca1b141a007c4f48a37143e152c82dc74b2611076e07c8df1221619940ae8663193203d408e8cbb0dc615f42bb88590bb61c1c1ab87790d8e39ec75d81db10e604f265dca1b141a007c4f48a37145e287c5138c418a961d2c9ba49eb9be20d749aa86e302ce496207cc6e101f20e9482d93f3055e4f9c6f885810cb2160c8d4903b0116207207cc6e11932449407c89eb148719849cf49eb81f2)) (q (ReplayFast.packedGroup 6 0x1d6c60a4c51888e15022cfc5eb10920f242cf9182988b4d7c3834b179d5e2f643b08c22861f477c435425584aa0c3a548caf3211a2bba3c1c32d0f0529d68a88b68946f45d45db4a23983a3f8c5b44879983a34e461346b5989e310c5c146b3903206e445946ab99c221aa0b0cc2f0d9a307207cc8bf0cfa28dc35586b30236311407c88bd0be21ad458b91250cc619942bd815702c201c454c8a228d6b03e453a86e124ee03e453a86e1117a311451b882f0aae2a4443c8a370d561acc08d80f9117a3114417880f1d321b842f892870cc91ace62280f9117a37f435986b5105d311645f8b1701f21aac33e912519da28dc2f88c4502363144949816115320222628c6ab188a4d8c6764c458d5603e433e85f118e233b46fe816309dd2c5e35585f101f219f463886630af6176c6768f6714eb1aac2f8867d14ea2c5c07c4a7581f219f42f88c711bfa3f8453a4c4194fa508258bd125268e46ca57ac2251eed29d635580f91fda37f43598a751c6d1ace4068581196a1aca551cd8b139929d63438c7290f350c48ed464795921d3c3a886e119e22d5a309c3eb07650e8e0c88ac481f3230445c88bd01f230b461c87ad117e30ca07cc0f90be219f41d140f9917e03e467189b88b3f127c6364133980618d45a540f99dca2bd490885f1117a1aac33e8ced0cc6058c0998af5117205740b28a370bfa190407c82c30c8d04ce431835d236a131c2e1942322560ec42cf83b9082e04cc309464790f2310c8e091590e9e21ac5158a31146633f46928c9d11e2191c9d88d7d08b21eb41a187b921fa50dc5498c6281f303e424880710ae62a8c53a4af591724c9a566cbbb07aa2dca564c7430e9e2f5a562c07111260b843844aa386c60054158931908752a6610d8cf8946f17c451b867d0d5633b4638912524fe06e42a98d2b14c128de43085f10d560b0451b867d0cc61b7c3298ae294f31d845eb4a578eae306a521cf0303d528de45f93ff254217c4355905691471b7c2988df11146216251ac3331079228e1b288a2945f1d6c3ae8b56944b47fc21d48158dbe21643b5881506ca2892513c6df1ec5289666488a294370d7c9664a0d979a2da460e8bb715462e124f4d3bf16d126ae22c8e8c8d6717c4359880d0b023aa433586ed22fd2636071861692771014628802b10e922865e4917b1799206e20190ca9027154c2b847298e121c1c113806f0a691afe12983f719d2390232fd21b1551197638392a08087202c3d440418086010404588a30e6e1b9c40d465ba646138a024c8bd119e0122115c9771b090126030822b0091168e047808906ca13c229eccb70029147e43b8ddb11310126469804889172f342508b9e8093233c02444758b8a17243994049918a122c024806110ba11d442b85f70cba147c29e808f0382110c1bc81f510363faa29ec85d002a0ac4221830d263d147e23a848b0092018442e932b131a1dac2d1447580c2205403088a10916012423a876b0a7a42fc82f81630a3e02242c187a100561ca454245a38d5a417a29ec47504ae018228fc1bf03822b32278cff3088511d6030848b00922174356857112c6147c29e84f1254211d49ae453d90160ad43d484750b06010a28fc6ad1026004c451430186020bf439a44f186060c1c39a448b8092018442e80931ad617142e487330ee6122c42c93551651122e049809110ae4d1432e8259227d01264678061009208ae37386df050901264678061009223147558257045601840248eab118a21742dc81ed0e124a82115c06100923aac115848b00c108ae0308049268a024c42e85b90ca6198c335867f074a059404685510a3e08ac9aa825c84573a7429e4049919e018411580490917231412b422b80c22174115801d009224ea115c8c500c2012412b804900c221744c686bf1356010c2868707050907ce5ee87d517b50126030885d0456006400e8553009200544058ee68093018411584f1102a1dac3b988c50916313415b8363003a00640b184b70882111489387d10e5601240fe846f03e513c603088c50456122c15b836310ba196c4b184c5096e058c2208445224e1f442d1929d00c221744b1801d003201260da81bd092601840248ebb09e241ec96d813889e34af4278887711364cf43de8be917f22dec5ca8c8f1681168e030885d003a00642d1448b8916197a32dc9e904572314030865b0ed608ac2fb93568457018432d876b118a21741158a0d217e004a506ca0d1016417a506ce1f158908ae115808906ca4cb232dc06110ba196c030885d131a08ac56480888cb7258c32d49ab82ca26ac64c4a0780da3ab24f5d0c5113527a61b192cd00c127962e185bf1b3526ae8fa8d96931b17dc2fc88a292c715c46958caf0e6924ee2a986be91470104021873891430d5c65848319e1a307240ac3632599200e18d89728e032dec1a18b948cb740ec24590bf002e0054021865a8d7f1ce4399830b1035197e822880b0029196e9228ee68cab12846e145718e7244ac39940498ee621742a980490ae1168e36f85530b461c22329c5c30b7e1cca2dcc7350b8e1ce22d1d2d30e7115c62a980410e71018645e80608aab4b2c5ec453981ea2d2a297cc29186e2f3c5d08b8716d6116418d823b12e513d66138c3d186a2f345cf8b851c3a2da49a59373068625e43a6823b193a1c7441f8dc289e3) (ReplayFast.packedGroup 6 0x224a50fc6e10e1207fc0738b6b1c6a2ee47938b4d11a62f3c1e88a1f18cd3c9e5dc844f0dc21c240ff80e716d62f8c1a283d706d625b468388cf11a630dc89a8bce81cf38d437085fd0e0e1c2429985310442085c038808901ce479430a4e358dc23c9c71a85f106d2490e37087070e124eac52e924194e2170c3d1523d90de307c80785f11e4e0adc3708707244229c48ae500f8dc240446ad870706ca14c404447fb8b72311439c47f98ff21fec0094945928a403a91bca990e7548a60da81b307710236048808ca44b0d5c220522190a6486e3d185c30f4d48562d08616951b130c546521181da065430a520986361d6413a51f5880a03bc09e51e58d1e2fd28eec0910126135a84ad095181946ce5ee902f17c146a6220843b037213628c9c40d1d4945fe3eb8aa089970d8c2fd92cc8993132c2648012864f0c9c5b95171a2aa18547e3912581ce022264cd125193202228b6c7bd258e34da8b4c8cf22d24aa45245169a6360d7442f916900c2471c44e8899130e124c3e883b302220224376932d0a361e828b4c35d10be3b148b491c7113a261c249930102220eca8b4c2c1263539ee73d902a84330d549a7838115520864246516590be0d541f68031011e06f412f80a0a25f0adc897515b8fda12a444d4f4b8daa3d2a32bc657187141be8378b4698af14dc62b8088a2b326e49d35155a39a48928a9c1b30d8d45463848707044a14cc038514f81e244fe3478614a2632d343ea8b44a24f4a84890d2350f4242fc2ba80129ef7215c7bd4e6d9cda30da875c85106fd12de25b843aa1b320244058012a19f12dc00945f98bf217dc04450cb8faa30ca861c865246e48b2806c3fb1dea479c80641f79452335c0fb9238a10f1fd4373883d0b321e827face9100253fbe43282530ee209aa799cbf10cde303a788c8010ffe004a135c6e704d53aae59e8bd30c722f92725cc390a3e30ea668cc23173633445b24df783da0972670c0ef21390816102800500220dac0bd8f10942300dc01c8a111565274e44c82f91139264e2f38fb492df2e845508b90920b2d8c1fb8b9891eb209c27544cf899e004a046c09309b1022e1f683808113023404580890025222692084d88b633c7c28b873889df33845eb446586de0dac0bd82d508c910b66a587eb0b621c82184c847068e0d244708f4912161fb438e41a9945231d411d83cd146232743a8871d108e0e641ca81a90daa1c8411a8d070c6204140838fb111b623d467541af90c21db436f8738829708142f689cc8207163432740ff87aa3fea017c771005d020e11d889b1b8601065268847010500f644d8f33217500ce444814b038e126434e81031bee06ba00bc3450bce053407f80cf195624144b7401586863aaa009c4ef0026233c216401389de48a497480410c663fd445e88c511a648f48b291311c96421c1848017002a004c4e9803d132600cc8b8813d01de033474a8fee9c97005c00a801310be4c041ae8e4a9d2b12841de83431f71200e0b3807080834ba491486331fea13bc45e923d10de21cc00a80171042004c020915511a644c446291652636101420690871fde3a5411d84a108b2200a84ec68d0c2920be346889289df13bc417442791021a6c3eb8426a12b1ef4608508d82561852680cd0110d520de0ca86ed0b42143c41b8070a1032c3c07c8b2aa0fb21ec5d080f9172541ee2d086148f1b28e466b84d48cbf1e3432440b9955202e432f448f891e03e47314fa1971643ac5cf4f67888210ec0dc83149cc7398c7b38be48d873e8436192a4a0bf2e4c2508bc0a0af08747ba4e639ece398a828cbcd0cde2ef27c2c3431f0940ee11d85490fb21c82815cf7922d210f280fc877111e16340b891dc8457358c250822b14993e162238f851b01394e72992a511354036a1280709923469c906498d8bea26323dfc7bf1921287e33686150c22038c07685330a62287c54c80709fe708940384fed83fe0dca7f5c5450a9231aa7f0c8db08ae23ea7dcc45920a13e9e3b986be8b0f194c2c34ce589c613941898ce4995f1b7c6988c5f097a32ba7bbc62d24953d9e2f085df17ed3c9e2f985f5143d3c367868f271f253c3642689e71e1a3e4a793d3bf1e1b3aec0c7c0f1080a063c0a04ef78c663012773c33705f60bfc21d4cad878a08ec6568dc69dbb3b7475280609dbb10348f24eaf90ae3f1a3c5c45906361e2c2714ead88b212848138ffb21862912755c3d30942205c74cc9771ff53a362509121254506760cf819d072d33669518cd9239103e645e80f8878f0f1c5a4442d802e10b271fc19b02da403207cce3f01f24f0a71fc0f9212a03e47344e378f721eec47f4e2d96aa0f8c59b4e1f863608dc80684e89c3b18c45d24e1b94f62c1c5d38b8f189207926fec5150aa5036e79380da9bef260496e4ddb8dbe1da43994db782a207842114da98f8a36a483e4d9783ea09726b5cb9107862dda6a1c151084534e63758aa899f30b6415d461386aa184a659c86118be094c67b924f196533de12992668c27044c3094cf38dbe49d2177c2ef083933b610e913c99c71d843b18b5699c31eac5ed4a7994ae30cc60c875b17b9295e53c8a5717bd29e63aa8a7899930f245e14cbb8e1208840384c4b8792312a647c6df1fd531ce3b586df0ae131c62228f4098db1dac72d4897912e3552631cac917b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a2ffc8991db217fa6c9c01f168d0fce5ae83f31811315e550854b1bc9122e2458c3c85bb0b745b647298e5214443834119948a03344789289038a13aa061c0c302312be6347917095d33ae459b8b5507962e2a56ecb9118062fec5d48b5b1ee62efa556c21d03f9263656e8ec50111251634d8b9109422efa385cc0d16ba304c59f8bab1782254c5ea46c5874a25120adc15b0111183670680e50701178e2f18ec7176d0e3610b943886cb496459840e781ce2e1a1adc379247632d20d9c36306c9031e2228fec803f4c540638b9b003e2e044698bc90366303407c8c37163e2b6c54990a7019a3a5436241b3803e2e040638b9b11a62f245568c23163e2b6c54988bd186e22045ff85e70d36327c5268977118a380c61a411d917a30da00fc0c701de046c08e81b30c2e215c2f98c53003d06ce063811b023a03bc20281b310ae21441ac90f519ba02242d0835b070e224441b8c3518561ecc7518c1886b7087c146818f00e106ce07784051b563ecc629821f01121444296921100e1047600c801b06b617d44c68d9321ea088c2d08c56823703bc2028ebb031e37748fa81b302360474385835b0a663ecc9b78382823747d42028ddd0366263408e40c7955a217c1fc8875018e263408d8b8101de0d5408886170be6007c10e8c530f01046e5ff88d3117a30dc5ee8aad1846152c1b480c7131a217c1fc88750e7e2f2446282bf181a1a6c08d8a4d1b7a36546158fbf15f21de493d411b918a2f2461b83f9155a45a492140c7917a217c1fc887502361c140888b810ef230dc02680c717650446077934e818f2314556885f07f221d408d80c7181a2ffc61b869b0ef2308c39f8bdd06ba45a40888a4d15f236f46158d191bad046e46288bd25422ab442f83f910ea1e04469860d179230dc61a906118322ffc5749355071a1a5c34d811a95d32ba488280e320f50e365ee8c230a961d145d9849b1dde0e34336941518190e362f386cb005a44045268341138a36f4314838d22d9183661b8c3507f2217c5568c2318321b2c5ee87450bba215c2fa85f10be618345ff8c0d0a6e007c629854b0d3601b45038b1504962e042498d9f1e1e4c240899177185605a48974fbf955a4c6c3c083f9117a30dc61a8bdd18460afc4c68c0d15d22ffc2a5869b0bce3efc42b85f3003e2c5412584931b3e00b407d9037a06e29327dfc6110cda3bbc9aa91769d333a647df5009878a0d0c9564af986ba0fe442f8aad15f131ee325864902de140463d411b823630326e0cdc119252be67628af882230064088803095f30d7442f8ae901124cb415b92210f4620746269008955b0864362c8c51869086698a888b11a6464c75d92b5170210148f280ef155a1c2c8fa818f1bba4a5408982190d8a449c57c52b5a32622f44698c3710ee2f245ff8369257a49ec60c92b50ed6303498d869b258d1fbe03d807d0fdd4af65e49193117a30dc1b4927b17fe21dc95a8c0d0d364af4963cb9b267a358a95ec6f310ba0fe41ae8eb10dce3b149aa85f50112096415b83b12442313295ac8bd186e2c7c56d8a930be2429c06680e31d2a4a549aa8b9aa55b082c75052a58d8a37726a0cd4106d53a867fd84591d41258e0e08962a53b0b0443a52078f664ab26b9c8cf05090cbe20185f1127603bc87a8851269a0cbc1c1422d8ee60fdc1164cc5a40e2ccc5b683d317150b765b884a1170d08b66628d7305ba08b276ec0f91db9435642e90d4a52f0fdc75252958dd21bac0444c538806314a949c19105c20df424351f7a3ee1842927d24f01f2231495451f78a6647da943cbc710fe2f3a927c8c51da73b4c9278c2ea50b1eb4605527d856e488232ac7d70ca9020e3888b71169e2e1c7d684a101053ab61a183d11d5949de1a184a11f51381e4e48e06a4eb265c8144fa790ae214c7d3526b8cde319a92cc04d1669493e4428c10901f20344078012a49b05542215207a40e4e845b8524597b22d0c3198bfaa45f2e448fdc633166546ee5ab92f516b515665ea8633167d09e64bc8c9d1a0e25d44f786cb047646ec10582790ab23f8a8cbceab06570cac9be51219782126c5d540cb819602220fcc1891a1a10f40fc82ba822b2ee41a28b86807f045401f4b2f969e0f6c5978f031e020eec0ec88cd11aa23045b48b65248a2dac0268b5316b60b5c222846b23fe11a4890884d109e21945b087d70f7a2d7c8cb8b5d0d36147c337915516b1465e5b283a50f5a465c5b15121969e3c0c1dd8f0107b623345b488d516ca23045b5804d16a64914597835d03b20b5c23491ff08d636e48fd83b1022244840b4922f249a0d742f29408a49b0e942ea86a90d8d448622181f50606097c27883398dce448216bc35d09f60ce416b843a86730d7419c82fb0875491625f84b316d601345a94fe18fa20b92008c01121623f841b95243986e2ecc6068bff0d363f4a87bc6e721ed294652886489d9317ec764523385ba0cda358c35906b60222075c0eb07d60e02072c0e501111abe35786b0a43b17ec6f851e5880a2c82797c84d13cd33d67f9837e92a71d941ee831b0892126c4a98cf49e4f1b8479746b18d62004a1b2c365011138d612987711c8247c40de8ce9246648743758737022216ec0258a35045a0a5a50fc3f524990e8e00e86eb1e3d039e07386e106d21c1c2998a1f187a490c34390550746) (q (ReplayFast.packedGroup 6 0xffe1ff88748fa707cc3198bfe873f007c1cf4257918a095a277c4ef17b9095e12b8d19182e22f43e98c289bb305d47a84c179a3204722f2c85f06ba179460b4c99a696309a64bc0ed0c35305e2f8885f26aa404c64c8165151a19a47e08013182e325a64dcb9b173237645cb47e98fea1e8a2e0c7e9225a199433485c100251fa60b18c9a8627215c308403d87a20c4c25187e900791b7695a89070fce1b729a6d00720554d1e31a8b36a68b0e0c1128ca30c2e0e0429886b087074cb41c1502581ba0014812533f8d321a74485533b8ada192287fc04910ba43fa99bc8810fba1a7c58853358a962eea045c3550115316e3718c5aa6571a4c241932aa4c71b94931532b8d2608949958385265b215462d86b0a6571a4c112860f0e1a4784931408396fa2d3c44a8b810e9a020a53aca7516bd020e5b88b7d16da4dcc04144f5891613d298fc8bb0bc64b8c0268b7d01062db298cc67311fd4bd698c8d92a1cb4bd45ab47db8fb6439298ec5e7220548661d68c1c9ef732c45548f7b017e48648014d67a6be359a98cc63317b931ce79a8093011e31ca79acf350ff531ce6228c72a62b49ec45d889526b24e5a978c04d16e14b46373835d26aa42fc07b915d056e279462680132522134a509ca13154104f606280bf02790bde38f82f70e3525c625289709f670fac7d94a819502223a6cac7bb1ce23f2c7088d949d1719cc7454f07863e13a21d6cf0711160eb497892d0a60b223427153018ee2094c39b52ff88b2147a695cf111a561cda941c04b25054bc64678eb0a5df1eec3d99392897b12ec25e80129dab0d5476a52d18c624b42974d3bb17e54b6e9ed92d0a5a74b4c0db8018a5a703040db81689e2f213c3084d4b909a3c5a46ecd4b0fd62372966cce907614b2e3b6833ca58f0f0c1a190ae9d0b0d0c1e184611d0a340295ec4a101fd4ad635084a511394ab622c8f3c8d7f1dcc35f931b06be0d54116c04b0459496e3b586df1f6f1c245d5d151044a087457c44f987da0d548c981111f6e3aec170818f1bba01c427c88c51d792ade1f6835510ba09641d88cc1146f06f408b48bb97524dfc55b88bb119e2ecc98d88c50ed628da55bd3bd174e22ec5378afb156e2e2446288bd11a62edc5dc86c31746496c5b78e95077a03347fd90a712ee2eac5d48d85005a4ecc862919316a54a563b586df22a14a267658088a4b72ea445d93bd174e435494a518d8a1e184277fc1ed044d345e3518d169a1f1d3459acc93108e371a45dcba5175222ec3158ba69177234c8c688bb119e2ecc4628bb717462ebc45e8bb90fae3bfc5a98b3516de1f0c18d87c507a214ec68786e114de2bec5d28ba90a96496c944913d1756179c34d917f0c66147c5268a530ce627144788c830c5213ac49a91a2a5131c1498d92eea4b72ea45d28eff16a62e8c59a8b6f07a223145db853b231a343c3708baf119e2ecc45e8bb90fae1d3415f870d175607fc8bf8a4d12d636f479f8d5c966b22f45dc88bb119e2ecc77f8baf08362e9475d82c117562ea42a585e70d3645fc3198a4d166a27148fa80fb0c51343e46788c524b522ee77f92ad175e3bfc5a98b8911762ecc5b788bd1772343c4698ba29a1f1f5c3a68d0e917722ec9448b6f1dfe4ab65d49295974a046c977528991862edc5d78eff16a62e2411d88d117722e245378afb156e2e8c3618e989dff2ea45d288d31dfe4bba93bccf125323834931c6e3011146364679177231941563bc87089dff3bfc5d58baf20aa46364628bb6a0ab222c4678bb717662b645d18a6f15f62adc45e8bb922ee1f5c72193bf1ca62e247978a4d17522dbc4bb85e71c053bfe5378afb156e03e4030832f17722dbc4698ba3118a2edc46790a722ee03347218e9517110cbe19780608e2f211c38b83989a1f0f441a184a10476324c6e18979107e343a56cceff176e178c07c8ad89dff3bfc45c8bb89dff23145da88c904e2225e4418bb3112a4cdc77f918d108617c434388cd1126415437088972526427282ac687112611144668ba30be22eb43aa9055282249dc2bd83d524c549de066941103d615ec931cf6d16dd49662da82ed120d1216242821d01ed494e8a487b911f63b343f3889aa4871fb49084c858f8e2bf46424e4f894a393a91ec7df2423128c44d5181972a1d545cd5171a39a18428b6d09d0d1a03b41b091551532038a8b4c61506c2038a392c72504b2456e07b88589c3f0f1470f4c7b804a31ea672c3dd19c93a661de8e988b3f17a42cf5127912a4cd2889c87f2225327e44a8c9ea21703a49314cff908e33fa394c0f70e5141ee1de927694870da45214fed81f246026f0c0f91bc109e63af82789f8f03dc8b8478b87a21e2a7c2c3bd1f093efe43481e28d6706ec3594af981ee2be27b9c88322b5168e0af85a29beb17e48854aad86b22ab2629c35918a503ae1aa80ea9b7737d40d94a8d86ba2a322fac8071b750d862f98fc681ef17cc1b040e986be03da044c0e9011105660ac808882a7054c044415f82be022206fc0df0111038e071808881c30384044416582ca022205ec0bd011103260648088817f02fc04443618bea022205dc0bb011103de1b08088818b031404440a7814e022200dc01b01ed05a600d8168803300640b441178032045a787cb5d0cde2d6276cd05117813b1e10b92529d7306cc6ad4de5a47a) (ReplayFast.packedGroup 6 0x1b7c370861500c232b43d688bd01cd3cae32187791cfb22f408a4aa38c863494426885b022a2e843bc870903fe3c8c4698bce8c87234c4678aa30c86349467e887d089e0da45e4888f0f5a1ef43368bc717860d843708e7d077601343bc8ea31c861c244278cc5042e14ba73ec369197e07fc384877925e135ee03d81509637289c9db913c9547234c551864316361ef44678bc896370184388841917863d6436f88cf17921eb45e38a27276e1c22551c6430c3a190c2838cfd089e3cf244fc8750c2a0eec73e46bf8dce1fa233cccfd204e260424d923f02e6165c43e8345139a191433c4643919e33f48138981093648fc0b985971ada0d1422884e71a4a21f422786bf004a02ac48188ff11f6250c4af891d124a2a8c44f87bd0c86389c1e980dd233a18040a8807b1fa22732321c1e10c86083a44fcbef1af6364a321d02702e6126c1b4841904ce49ec3d68f2b0a06265403d87df19ae0544321889e954733f481385971302126c91f8173068a1144273844f10fa34946b686bf004a23fc48e8903128623ec05585fd01ba0f4c65f81e10006083c0c087bd15b62a8c5ff46bf86da0dc41e883d3004e07846c989030f7a3fb2273cd25089e0d1404c809b0d7e2c1c7848b2325fe2bfc98f849b26c6139c58f89950f7a1eb466b8b1316364d6437080cd06da0dc41e881ff20aa2bba9b1cf0926bb233c5915359961600b48538b0ea63f22f459552ff9e12234c59152e38f7a2c7a7efc0cd06e207fc89e870f0dc23ada7c2cd251fbd3c265818de78c622c2a35fccfd1bce17f4692866f161e42047848b2300c2217435f80d715d63e1458988cf277e01327c2c8cf0f7a086235fc5fd00c201dc03a807300a602640278051089e0d141b6837107762c849c9820b15de35cc35f88d315ee3e1457f46bf8dce1afa0c0c6f90301411e8238d7ca51b19cc68049dd8f8627746d8524981f2045433e8edca48319f40305147a17e004a883c11516d60f6461d4df58bf237d47b48668867b1dc419e50478cda186a58cc48526562c621a8c6d106a226827f6c943041d0b1e432929b058e0eca6bbc67d02c61ab46bb4fa9803a1bbc9a54d958f7236527c9c2e1032201c27bdc5f902ca19a48a385c08f1b1e346e44f0d894200b24a2c899128a226a77ecefd0fda128c8834ee38c7e1a6c84a4e9fa38e01242f14e7b8c5e2e426d2c69b25fd33b6337869b1ddd32c65a38bc9173636245ff4945928a417a656cc0b0cde2fb260bc6e119da305a644ce9f17c931763708d5514ba1c1c92087a6982f01842fc8cb094b7214c77180f6926f06cc42c45f3843601c226bc5f30c2a184407687f685b303bc9a24119a7e6322208ac01b01cf233c61b401ba736208477b8a5b183e231461e88d3179e04645c3845916d60f4400d831b0dc2135c16c81ff14ba07b40f88937022a4b8c0738fa910be21cc685493783e245743d185c3103a0c3486e8f8f06f1135e60f876b1bca2c8216cc01b003a208477b8a5b183e1b8489e870d0a660b6415b934a85b3296c60f88211dee1b8438685330e1221cc436876b227a006c00e88d3118a4b8c1af934b056607d41d883b5037a135a08cc01b11a6208477b8a5b183e23143708be3043a0d64384887323a20dfc08c80ef182d0466370870d003a411c9cc915d1d79006e4108ef714b6307c370801b273603dc7868fb722aa21cc11293450e1a14c4044401b91a62f3c5b58b8707a20c6c4108ef714b6307c4628c3d0dc23e4c00d811905b224dc609804918ba429a16cc8211dee296c60f86e1118a2dac4698bcf06362e1c1e88f930036046461e84591d760b640668c5d238e1e2c4d5903309262e841a0897b1cf53176024867d03f6038a16cc2d9238e429c02442d988b20f4418d878b1afa124c52288f109d607140a0813910e60fe494682830e11046661e88d3179e2e1c22c85e3022a0b64384913d10da21cc60989371afa046481949378cda19bc5fa80f70a6214be071861485b307fc3828fa926361b0a00dc82114b6307c7c98c05023e3bdc4628c3d11a62f3c5c3845916d60f4418d86e117c61d9475d8707144e3224386886d10e630a403582e105b207fc2a5852f1176045498f8c5d18ce3ea44a789970cda124c13a84eb046207141d8814101d23abc00d452f80d630a45c38bcf187a2dac54f8ae71fda1e8c8e38c131b4a1f445d0852f195a08ec24f89370e4125ee42f935506ba3b1407b82b726964884924493788b20efc4fc8a0119fa25ec4788d7d19fe13ac33989370395296e3de8a5a956f0fb41aa8ab71ef54d5e5168c28a6a706e400c534f86ae3b8c4c6534b8f461e9c2e18584a493281c7c551318cde3e3634d851e9427284c4164f8b887613146e0c4c300250b7644a838916fa2ddc5bc82dd169e37040164ef7918a4c3a60bcef7169904763e9811d117a30c43d68c169e3b024c9af4c17917a1f4c52dc8c51879291e07080ca91df102c43a411d8fa604723eac98114b51f4e3ea87d31b251f563ea88c5185e1ef47c688ef04ae234c7c587d5118a30bc58d8a8f15ae346442e88950fa21b7c8f28a4726363eac1188b991a5a3a62477c2571a32217443a88d31f1622544779130838f12940e3924891df1f544628c2f1a32217412b87d11d6220944118f1d0dbe289c29f8a470e1207cc290827f03fe2d8c89a804511dd))) (q (q (ReplayFast.packedGroup 6 0x223c3028d25068a113c1b8887d13020b2c2118143015e033c4ae80cd1c4e0eec1b4812d07b235fc1e183db139a2cbc364829911aa2e2a14cc29911aa2ef214cc77705e21c2438382170a6203a40658e6b11aa2cda096cd25068a113c1b8887d130233f4165842301561144447817d1c4e04a40738c3b17e2129c24d812d01ba246c4be81e307c904b64ae80cf01ce1eec61686e1068a260422881291876126c5e584a7173a12a4692844f06e221f416584230156050c0d280af019a389c1dd84e7023e0f5c0258b67066a1ddc7f782f1042e1c1c14c8c250a62273436b86d501d231ac06585a5007e004a057cd25068a113c1b88cfd10fa223c0be866d019a389c07384e713021804057812d0596114421181a50c8a0544494891d01ba0f6c7e78c0e825b02bc30085dd02fa19b42cb80cd004a239448f80dd07b618545f840cf9a4a0d14227837119fa21f4447817d004a389c0678601015e238c09680dc91c733f443e844f111e165c09484e713020d1448c891f124a23943e482cb08a2307c21184ab0c8a0542067cd25068a113c1b88cfd10fa223c0be8597004a389c07384e7139a238c1ed80cf15be38f460d48e390fa0d144e68cfd075a1e24692844f06e2223c0be859712ba009471381810252039c273898106d2272c60d8acf183e41941ec93f7059611445978fef0846305405586d70daa238c005892b123e257c6a18c139e7a03724e5ccfd10fa113c447817d0b2e00942738981068a1f2479b88e5120624ac48f895f204a0a943378d7a92bb06045ff80e7030241c2178c853109e215c07b8217195a4aea0c0c4e71302349467e887d089e0d1444787ad0f8a165c4e585fd12ba19cc0c08e2706e200944728903123e257c0969024830325744c08cfd089e039c09488210f5a21f43e2888f0b2e139c33980271206257c17886451286239448f89cb0bfa34941a289cd0302099c001910706da40944df8be292bb272c2fe8cfd10fa113c44785970f8a139c6928e411826009c4ae83d928d925767208c1319fa1ef443e844f111e1f143d6898112b93cce370913c9c8310641b48cfd01ce04a441087bd10fa113c447866d139617f46928345181e306c26892cb1fbe3f3a4e5ccfd09ce039c7998a97025220845f88da912b2249443e8ed71876272c227888f130234941a280031c820dc430080d31af627346a1841e9e67272c67e812910421ef443e87c5089e1eb4447898118263ccc5fa800312bb39040b9925f05e207844f0895c9c83009c67e87bd10fa113c44785970f8a1eb42738981068a23944818e7d1256250c4af89cd041e0bc405a8e409e67304c0138cfd0f7a21f4227888f0b2e1f143d684e7130234941a28ed71b52240c492895912860bc46bd836d07b2083c0028e4183c251926bdccfd10fa3b5c227888f13020d1430080d3139a05440d28d7a982733f443e844f0252222c410888f0cda165c3e287ad09ce2604692834506d2389c1b883bb07b20f6c012817d165e239448188ff1256247c4af90250c02034c4e68d7b0926350c573930f18264da40fd80e91c823e246144d43895212ac7e88d429af735b491f8d7b1fa1272e67e887d089e039c0948821111e165c3e287ad09ce260469283450c823cf43398f3317ea29ec56188e5120623fc48f895f00061b6c713837107b6409236dccfd10fa113c44786730b2e139c4c083451eb2406a094c4e71302349467e887d089e222c1a280f9117e2304447859713963fb44aa8cbf06da3ff416988e5120624ac48f895f02523b640a587ad05e202ac36d81511e7a360c82a8be48db701ec24c85038a0635b20a5cc0d1e7a2fba094cd25068a33f445f88c113963fb44aa887d089e223c7fe84e70b2e32fc169805f141623fc2fe89d502522b6c5e486db02961f2a094ccfd10fa113c460888f1a4a272c7f68ffd09ce0d144aa8597197e0b4c2fe89d51206257c4a188e5123e0db44c087ad204a0bc432289cd0c7a04a40c08bbb228a2af2178c87d089e0d1420f925f05e2140a82ac63513953fb61ea908493973fb467e887d089e22fc073888f0b2e2a5c07c8c0f0ce6139c61987c51206257c472891f0f5a3cf44c08d25068a0db44e590249fdb039c4608bcb19fa21f422788bf111e03e460786730b2e139c54b8c330f8a240c4af88e5123e1eb479e89811a4a0d1483b83d3204a0dc47f6901b9cfa27327c2c62d17ed1b6e2738cfd10fa113c44786730db638da76eccfd089e21f4447866d1f091b6e2cb84e7130221f422783450db63d644e646db90fa1b6c3dd8edc9fdb03e40738fed19fa21f4227888f0b2e139c4c08d25068a0f546bf89551ffa0b4c4ea88ff0bce2b1c7ac4feda036303a635cadf152e31aa510ca710e190fbe5108c24866b1ddc19a83ef05353cae0668f2a9dbb26047a687911db93d6632285ed03c2497a795c5dd0c293b7678984228297349443e844f068a0f546bf90230295039e45e80e69cfb0b4c918818081cf2a8c3218c1f0f7a039a685c89f0c8633f422788bd18263cf45fa489f8c8603e408a8edd0c8603e408a8d0b0ee621749248d25089e0d142f8889e9a172a8c3219249083201842f891850c21258e23a89629547190c5518e431cf932b614e81f51a161072551c6431a4a33f443e844f068a2a8c79588750776223c65f836d0cda07fc066870910a6) (ReplayFast.packedGroup 6 0x14403b805300ea013c039808727460ffc59388c304f50ffe028807700a601d40278073010e4e8c03b807500e6014c0278ded25dd09ee58f87ab1bda2c4a043c267095219e4043827b16462c0c75d86370c7a2c1c57583fd067b07646ee427b90ba0ffa043c4a90dce2bfc28a8b2307be021c589827b163e3dd40ff86810ece2c0a13dcf310c09021e19e8b2725c6026c57f851516460f7c04b875d0952021c5188d0704f608c413586f910c22caa28ac85d0952233c58f89690a2a1d9458145158cf2233c58f88bd1656217457f84a9067a2c9c373851521fa3dfc22284490926128457d8a0515ee43b44c6808b26364dac6ef4679867a2c9c03b807500e6014c02780510fd22c7c33c87bd272519e633c84a90dce1c223f4c6790fd23dd458947e995e6099c37987e910ba2c8c3ae83d91016332c54847e9867a2c9c254826b04621fa445b8aff08b2228a45bc4a904d608c43f48d071462202c4688b229147341c4cd83d121f9202e1ec8ab88fd3082c04d809704ee1d7c58146798dce099c03b807500e6014c027805114ba202c9c986790fd22c7a33cc33d0cf1202e579826714ba202c254886d8dce1c1a405c1ff0d7e2c7c4058b2310ba1b9c13388a301f2078c63e87a710da17c49cc486d926e21b2451c6e70f461e9c4048a7090db013457d480b87b218163b1860515791e4657983d90d0321ac302cccb1f390cf619e8b130dce12a44628b230c0a1a046a2932b1e751a066aa91150e0e4eac2cd93990d263db2302c26709520cf458986e70e0e35545798c5d14ba190475387a30f4e42043fa880b0b36000c0098afb0d021ab46dd8ee11edd0cf619e86da8a2b12a4373809b012e26644cd8951143209ec5929096867b0cf44668afe867b21a43c88b1f0eb21bcc25486e704ce026c04b84dd07be31643028a31088a2864683909715223e7413d87d103fe08c43d087a311261cd439b859d109e214443290eb0a2a46e42df8385082a0cf4070479191862c8c3ae88b711962cac57f86f987be12a404d8097013221ac5188a331a0e23c413d84e904621284135886515ed1b6e4628b2289533c24591876f163e0144029807300ea01dc02784a927261ef44628b268cf31ef4593460598b2347c87e45038a062c2a300cf091645140e3168635160e03bc57544e78dce1cf491a83b489532c0c3b58de71645112e5658aa1158d108e86b831c87df30f49a8887887cb50bc3568664867b3e0c36286f6866b1b8488a42f1815e0f6422542cb8112185214cc35521dd078e08a8fa283c31ac480641db855e11020d2c6ed0b06076c0fd4129825219cc33889028253223c22e87c7120504569cd8115119e30dc4628c3d02522134436905d03031c1c3848533042e088457c80708253231461e88cf1dee30dc08a812919ba21d43de8de5183d04a64628c3d119e30dc08a877920b9033e10b82211f8d02d64518a26815f04a400580e71f45002e67e887d015e099c0058ed7016902be0d28cfd10fa113c178888f1a4a0da478180cf03c5002e0d28cfd10fa113c07382f1111e02bc0c089811a4a0d1420c8267016a05cc7fe8673083e497c1ea8bc103c22f245de8abb067a2efc00582cb275902d667e82f110fa113c4478597015e0b4c01384e713020d144728e7d1256273419a84ab09362aec14c80b5000a36da19accfd10fa113c44780af130235b491f81e10c8a02d20d2ccfd01ce0bc443e844f111e165c05782d3004e06042738981068a2b7c5e5849b1ada48fc0f081731206239447d8a0913ae06944e68f5b0cf1069616986f90f221f2a05ac0af19fa0b4c43e844f111e165c27380271206257c47f894111ca24ac4c08345041e1ecc15280b502a201ec0d2850285e3235467e887d089e223c2cb80af004e0604273834515b6000c14c82f10bfa3b5c73e92f313990bc60c08c0d15b6039c20c812906d24d9467e887d089e223c2cb80af05a6009c27389811a4a0d145f789d502e6497c5ff81e10016306496582cb9fbe429a005c2d3004e260443e87b30df20a944e6895f0bd617a400541e39ffa21f41a284e7015e009c67e844f111e165c73e89cd0bba0b4c692836d0c02275414c8edd1585033e0578cfd05a621f4227888f0b2e009c0c084e7130234941a28ab51f7e0f6491f836d1ffa41940f18601019d0a660578cfd05a621f4227888f0b2e009c27386db263104b607b920c819f19144ea40af9a4a0d142278371004a389c0c084e7130233f443e888f0b2e05f406786f3015e04b447290651256247c14c83db139a1e4420e8423034a02ac60981508533139c0c08cfd10fa113c44785971a4a0d141b88025019e1bcc0be812d20ca02bc09480e7130230ec1658b9d139a129c14c42cb868a039c05784e7030233f443e844f111e165c6928371004a033c379817d025a41941f7871112ba389c1dd82f117960b2c5a483d716ce444494142f18252039c61d8adf09ce060467e887d089e223c2cb8d25068a0dc401280cf0de605f4096906511f602bc4ae8e271302126c1e88d6d247e1f845b382a101563094888877711b6219436f84fd1e3d0b2e08f83890252039c61d8cfd10fa113c44785971a4a0d141b8802502fa139c0968c8312fa060406786f320ca02bc71383e503c7039c4c0887d068a27340f182998f2235b2096cd25068a113c1b88cfd10fa)) (q (ReplayFast.packedGroup 6 0x13c4ea48ff8036013c49148e18036238246dc01b11b523ee00d804f18d1239e00d804f12152396027801b120d238e00d804f11cd236600d804f1201020600d804f0101232e02788e4916f013c481405f809e017a451c04f11fd227e0278c829083013c47d480b809e3d22362c01b11b10f9642e8061057e49041f29281214e0b046b98185109e0d848aa8a9901750f9642e8061057e4904427884d07ca1b141f2885d2482213ca358061057e429c462885b022a217c428884d058214cc0c08f331f6e29747c987a3103a437445d85e3009a234c04143e590ba018415f9241109a202c16083610a663c9c0c08fb714ba0f92405c85d00c20afc920884d20c247f43f4c7f90f411b168308de08c1b217c30688c5173d0f9642e884f109a4d2c3d192410ff20f9454c86c48c1b217c30686db919e2e6a306c60d1116217c5c8884d104249bc5c686db16da279c08d91fa8db7183442f885b022a40c4445882124de1f5c43b885d109e1b6c5c99241214e0afc16083610a661fa444c86970cca48dc05d47e990be222c818882124de18345c88b8d0db62e4c15f8533214e2174920874b0a962144427884d149a292c6de889f193622ec7998f9321b51b6e306885f10b604545c89031111620849378b8d0e96152c43b885d109a190434d85e722fe18cc5268a4b166636f44e48aa30d02326c45d806f27e60abc2b1934b0c9219b41b0460d90be2e3442f8b910c562e3a2dac7531ab914ae5a78b5501ce4a9a28fc04f003629fc5bb8b5b177e300c7568b908a2b013c00d8b7317c229dc5ab8bbb1d5a2e32225ca2f1e9e2d7a213d15d0b3a3ea2204c3b5146e0ec21ffc6331b250cbea278bb4859338ec736427780da4d2a0d1ccd1183105568f980708167013c00d8981069631bc76884a71e4a40f485785b51246020405980b112be273472a842505923ef20a9c23704822d8204ecc0d0cde2fba04cc41d084a05c40d1403b80762d6c55e8bfe807718b44358b590ec62fba01cc87720f900de358860c806b44940a9819680372afc00d8adf0c622b1a00dcabf158e006c5698039006a026404e8633154e234c0aa919315762aac18d8037129a36c413b83d1078a07fc5578111156500de5638633154e026400d8ad310ba234c55d88bd15ce00e463a80370d362b2c49d8aaf188e2acc1fc929c806f270466b809d117a2b9c563801b15a6234c55d8037007636847e9862915ae22ec42085dd0dce358c9aa8ab282ab026404e801b15a61cfc3ab8765159e2aac36f818081332b1c3158ac28037006c56340878f460adc932401b80362b9c45e8adf0132021a00dc08700362b7c04cc74f157d006e01d801b1596179c01b869b0c52271452681550895021e00d8acb0bce00e401b803b010e2b7c04c8629138e327439088bd15ce05563eb809d919e2b6a04dd03722fd006e00d808715bd006e07c8ae70e2201842f8867d119e2b6c04d87d7003600e401d90f52636234c5578ab315760ef450883430caa25e441f8c9d0e45026e5538633157d006e3888abf0c562b0c00d90df1595006e0438adf007600e439f801b159e34dc4ff89a3006e179c31480998d36025e45e81148037021c56f8abf0eea2b6c3bc873f007200dc01d88bd00361f5c39089ff134618ac56182c11596179c34d8628810f18c455f4077869a4b5a03ac501134a26bc2b687b30a5501ce15b82af02be05542bc807080a7023c0488f8b235101463d090872371013e58183ff013a2c9c039807500a201dc027805308123d445858f091646021c5778aeb081a025c5838061161e19bc04c8b2b0d36233c58f87bd0fae2c4c28f8ea31e5e234c28a40999e1222f459140979e122c8c98f80971e122c8c04c88cf163d0266039807500a201dc02780530812026c7a840979e122c8c46984091e122c8c0438aef161e0cbc57985f121022c2c57f809915ee4c6c467873f1606025c58f4099813a2c9c22c887701320ef425084271fca2a02213c09d164e11641de90fd1a4e31fa04ecf090db5026e04d874b1605026e585807300ea014403b804f00a610247a8809b013a109a204c08715de3c245918ea50fd2021c5778f091646026c04c83bb0806103420483f715e62bac57f8af709420d0c274899912ee205c58547e99e124c7c591479189264aca2d8c8530b611d9e93186188df305640384681909e483433cc0ed22a9140e30085028c0b1ddc93b46019b56085407b450381de36ac10f920c89530d748ec40878c022c2c4678b1f00e601d40288077009e014c0438f510e9a2c0c04bc07300ea014403b804f00a63d442a5809b012e027445e8b2b0fae425c5098a17161e26a403082bf0a4215821ffc633161509ee1ab8d91014207b412f809306063e2a043c05100a601cc03a8077009e0ffc9c984a916461d7413d81ff0f22021c59383ff09522c8c13d81ff00a2014c039807500ee013c9c9875d0d020f341ef8af715fe140c6ac408780a2014c039807500ee013c1ff9393010e4e92254c08700a2014c039807500ee013c1ff84a92725145657f845915e512a6028807700a601d4027807327461ecc59388c30f562c7a1ffc27b03fe021c58184a9164621743b58515163e04743b283ff12d23e7228ad35d09532c0c3b3827b0dbe07fc34083d9079a2bcc57b821d10ca37cc07b8f3a87ff255c84b427b8c02) (ReplayFast.packedGroup 6 0x2cfc5c98a83002a2fda6bcc0c51d7135be1ab904e8273239c4a48242821f073c08781389adb383c299900c9ab32bac4204817a54a43d235dc977102e1aea4a9cb7112a62dca204c3ed044a43841bf435f86be10226a1c06706ae0adc8ad45cb899e22a445585ca9a4f101416c4d1fa81a186a67fc0ef0d2622446684cf781ee1862672c6e122a133761aa8fb299a310049394cc7846238e216cc0ef198e0b62665c0ef1ae20fac663d1d101ed204e049808f102532b620e829d0f4d326e0c888929563186c30b869323c203da300c8570c011d6664d87591561326e5b287471845321643280f704b216c2641c0ef0802088c1c14c69909e31a407b4c7d8a661c3a63dcbd30ea62fea635cb4f16e61d945c04c69849a0e8a484c90910793176432873498273fcc97544cf899a133a5e0c24b22992cd611190a8965f2acc2724b2b8e1a41643874b2781e2498c902807088ff214c23f80f6964b03a442c4b23a5261c3258fc75116ad2c4e42b83e107be2d043008b5e961f1bbc3d34b0b82ca37d24fdc11d13f52c1e37186e501c12ad64328cf693fb0d744fe80129423438489649fd898a13c24fdd0cb185927562f885311d724a024a2c5f902ca19a2491c7bb0f722102479cf0116ce4b0c5ce43cd908e28a463a83cd0352248c74488e690df0ab4038485f91c2239a42ecb770bce2de242dc9f718ea2cd2306c9d1147e293432586491da22ad21f2d24b0c5646ca033c8d300cd0cae1de897d12ee2752080c8db1081019e1f2810100ce0caa1f2c10100ce3aaa080c8cf02020f94462924a87cb216c08a860d02022efc250885f119e007c42e87d707ca2fdc440889b149a25dc53f80671cc621344f388c516ee27549c8410190be233c00f885b022a21743eb83e500ce398c306884d10de29ec5de8be717a21284550874b0a9629346f48977020223144f3939113aa2dd2437c85f119e216c08a83e500ce1834426862b17762f54250886f13ce23145b98fe9272121be46291b290bb019c42e92fa90bf019c1f2860d10b6045442e88cf008119563158be684af23944204041803e3e1c97d862309421f5c12b8bf716b6220411d83c50caa010444d425784ae206e3eb823b078a27f48f591c9149a25dc6de8d0e8c472efc5dd862b1779095e5ab862b16b10406880862b1cfd019e467806681fb29fc6018ac316ed019e1f2860d10b6045442f885d10d2213c4698067118a471c9258129114232942508a4b19fa095c8c58101068608ac1de866d04e618540668abf01f9095e46280672496213c12b90f50a7218cc8d9425784ae234c42d88c510ba045442f83e500ce04a46528a4b19fa29344bb88a12496471c306866d239a183c43785391b1222ec311881b266121be42f88510e2f140c08d462387ca216c42f884d1b921bc41d6808d14e24fca12bc8d310b6231442e811510be0f940338129194a292c67e8a4d12ee2284925860d10a2213c4268f170c2e19b48e6810101de14e46c488bb103611bc99883ad055e054e86e91a8820312848c58343204e03f66138c1d18221b2c8804067918a213403387790301019e469885b07ca471c306811510be21747c3806717f62ffc5df8b5b0fae12841e2823b128a370c041ca4d108e27ea033c85d1f0e234c42d83e5238e183408a885f10de095c04184f50ab203f400f87d7128a29344bb8dbd1ce604040a9823b16aa298c0338a108203311c99a872081fb21747c3885b07ca471c08a91bb020203f212bc8d310b60f948e3860d022a217c428884f109a453c08d934522aa2ba40379205044a14c4871837f0112454445d86c305b62ab41a5934b0462095c6e145598aca2f145b08c09218a00b21e5d2f517fd040634d855881fb183442d811501fa1f5c9ad40fd8476226452689771b7a1c747398721108e188c53f8bd3167a0f2c6e181010e2e12b407e8ac68c4708ec2a58b390c464ae2094cee3249501de8e38c270b1e326463c88f310f1006e00d8076809f013c0944b03809e31aa57fc04f1cf92bee027906493bb013c4ee4af98036013c95e4af78036013c99f4af3809e3652577c01b009e428a36ec01b009e1b723edc01b009e1f6a575c04f003649624c8c01b009e2642573c04f0036321256fc01b009e31ea56dc04f0036402256bc01b009e3a62569c04f00363a82567c01b009e494a3dfc04f0f7d081602782048023013c00d80109597013c00d8fc4958f006c0278fea8353006c02781a88613013c00d83088fe7013c00d87f281ff013c00d80fe8a4f006c02785269587006c0278e94957f006c0278fb89577006c0278ce4956b013c80f4465809e119200ac04f00360052559c01b009e38fa2cfc04f0b3d2abe027801b1c3d2aae0278da8954f013c71b4a91809e460a540c01b1b1528de00d8f1491fb013c47e4a2f809e3d4a508c01b009e35ba4ffc01b009e361a496c04f003624b24eac01b009e380a4e5c01b009e4de24e3c04f20fd26be00d804f1d99019e0278066934b013c00d8d789347006c0278f1292fb013c00d8ffa92d3006c7ed47e78036013c3f341e5809e07924a3c04f0036251a0a2c04f003605124aec01b009e434a4abc01b009e3c122f6c01b0bd9253600d8ede8043006c02780208b57006c2d54923803633fa48dc04f0036331a485c04f1f61241e0278e109207013c00d8f189203)))) (q (q (ReplayFast.packedGroup 6 0x19bc45e811511161de4193862b11a61452193c3f30cde222c45e811511a6147a11bc327117a0dec3b587790eea1cfc13183f3111617f474f811500ce08dc45d835d0a56364c1b283f911a60dd49568a3919ae15c45e9917f1e5115c69568a41143228fc6de866f0c562d6c5fd878b06361f5c249882d0762156c6b0437586ea2eea295c11f05210dee98d829086cb2cf496a8b3884c717f4030876b0ae24c6c4698263009222ec36f837b117a0454467870924f60474026836503fe254c29545718bfa018413186df0ed6019c6394263919e17f40248067271a22ec1bd888b117a3a7c08a811d04c6292c7218e5284c717f44458d0b2561035e06b8a9516ed035e06b8b3d166e2ccc2508fe881af19bc06b8263135639ea131c62f177d0986130826306164112294c029004a181a1bdc0610dbe0dea27ac0ab02de053a0a8c151124e23ea207ce5d01410dee0248b1a84f3231401542379ff204520afc15f0879067695a89d311f5054e0a981ca80572f8401592e8831f1f7c11b8dc282a7236449c40b78a521bf203bc5d300be26ea015d2c9117a00ac8c98067016e1dec39f840d06f630f494e80768057054c015806722820dec467878082a700ac1fc806722820dec3b78ebb02a624ec1aa840f01de04448fa818f102e2aa458e92d30886313491090f082a70dec45e8c3d262a4b44878402b91a600ac08d8bcd16d22e7c613823b117a30f41bd8c1d170a311c13c8be0805713d445e8c3d173e2da41bd8c1d02361dbc5c288af186a00ac429885701ee20c461788d3179a0c6c9ca907b056e11140a9402b91a62e7c08d8b8506862da41df84f50ede30d41bd8c1d115e22f461e811f179a122c18d907b08ae00ac4a78975132e292c90484e9033a300c8268aae80571dbc61a873f06f6307445e8c3d153634944e48c8706de20fc42280cd0c2a185c33687bf005625a41f9858f0156192a27acc0300ce21d420283bb11de13d44678c3489eb2e7c5c2834306f6307445788bd09162f3461e8b691536208418d8a0d21e213d483d84570ae20fcc2c791c7217a440411582330d9e041c46d87be8ae31b9c03382bf0cfa17c46bb946b126e14342b8437b917a30f40338c0311a62f341bd876b0dbe4e444678c3516420eec96491e526364efc5c287fb0e0e2e7c2458b69068608c4298831b217a25cc4098c11088e2ca487f8bb690371b7c3b5818086f7234c45e8c271616122c1bd8c2f119e2fca1bdd3910dc222f403388cf1036490485385f1058207ec799929d06f621640c081b3272d206e5f08c27119e30d43a588d3117a2c2c2458b9f179a300c61e80672592206c4f44b0b917a2c2c9c888cf1c864e5c69392c897e731e45f088bd187a416c61a4b0b984e234c6018be1117a30f458583f30c5618cc4678bf3169630d4693917f1b0e4982585c06700c20afc92085f10a6217946538b0a9af7204c79a4d55a53200c2687c3031b2d33060f6825e981b1dfc01d4c0b8dc6143c383435986b244e240ac0671029301e3e1889e96f339844474b3f830e4b4a069c0d301b20402578c06710e92ac65e483c91735182e55880cd10a6182c386889303fe1114578886a8d570f643554a8390a6185250dc3f513d739ac1da499b81ee18523aec8b712c91aae3ae820b0d55195622c83731e7e0dac06686fd1086148482346398fae343a043c6ef010d06161ab838106fe2c74912805326d6061400c816901c1187646291c68b5b41148ad440f89f2046a116cfa7143608b21f9c083180e233c4629094816f019c9b34097895a423a041c61d012e020c4678c0c81070fcc6bd8b5d016e16b4604874d01060f445bc8bd51a4e19545fb40b789ba231441083f31822019c54187d1023a1f5c3708c090ed6479439a931b16f208c45c9905f15ad020e26e88c5112a0fcc6bd91c7081e36f42d68c0901060fe45ea8bf70a961c8411880b709263c2c89040b7918a30446bd8b5d0636137444a85ad1812103c6de83f3238e020c5ea8bf70b6a1f142a58721047208c442388451c2e08d408f8a831136293c5298a1911e220b485d84e309d205dc2c985cf16f2111455988411982022c46d80fb019a02da2d6c3f31af62d744628c11112a471c26e876b23ca4c6c5bc8b9320be27aa207c4dd118a35ec5ae831b07e630444cc8a17147e293441687c50f5a164c605840f18121dac8f2931b16f2417c85d440f87e635ec4628c11112a471c26e8a830e22020c6ff889b0b5a22ec4d78be71a4e361a1f9cd7b16ba23146088895238e2a0c59f83dd119e303418d840f18121d343eb83f3247a226c44c86391a0e25444cd8a171e8a20b43e287c30e17227c2d54639967e35ec5ae84dd112a103c5ea8045119e303460487d7118a471c1f9889b092637fc45d83dd01061d3460891351b6207fc1188f0b10e61eb46aa8c0a87e723146bd8b5d167e0f744678c0d081e30243eb874d063630445418a4d149e294c4a88dbd143223c411a882d0f8a3d143e18841116e250c1f981c72176128c47285cf17a90fce4678c0d0de6084489a8bd4810730243eb8b5d0e9a2e4c82f823b07e6020c44d440f881e2f9c59f863917a9103e3b586df119e30346bd88c51822225426e8b210e123edc0ff840f0e1625ec942436794ba0d9a6c3c6e112f535ee7218067277e012c4628c111af62de486a82649af7) (q (ReplayFast.packedGroup 6 0xa344b68d251432341c515882d18b23e5c3de85970f8230946138893223622d42228c2928c61f7425281791ea10a36141820118463054133875904160f44133866d09ba1ef42cb87c1184e0a3450b89512412224c222839f824a0e7a146c31b04160f44133866d09ba20b42cb87c1051a30944358a311a0e48247cb8d9d073f2a2ca31837303ce05d4123894911450a3626e8893223622d422282f91852518c1b987dd094a3762141cc23182a0f4426e899911d6316400f8c2484030dec1c483690cda308c1338c250ec64b645158d250402305410587bd051a3a5a100c369184630943b1838904ce4b6451988f1146228645158d250cda1bcc1cf82831e823a5c250849d093e07fc1d4859104010ea661480f90dc21e2418d882d0fa21fcc2d28a210f410e7e1b48c230ec60e2413392d91462286418d8c210f5a309c1cf882d1a3222e4614439f98461d8c61087ad184e209445c8e8d18510806612834306d2308c3b1838904ce4b645158d251c2a28cc4788a2919ae27241e884dd15161e241418f4128c6406474b8a43093a127c0ba8201116e228c465889f1ea2282449585a709ea1f3c2d58a8b073e03e460485ed10f61942141c44508b20a0a1cfcc23071213746148ca5094231c4449437b89ba007a146c4450507224c613401f803e09e2140cb070e11039e5148c7519ae28ac88782330165035e00f88bd022a233c06b80e711162284721804d11760da41938d8726ed039e467801f1716039c5aa83bf178a08ec1a188bd022a035c43b836900ce222c4508f91009a370c45d8493064e4ddc370827301ee456c75c8eaf0a621a3c8e6870d055e0a0c3d192fd02d109ce15b8a05140e3ea20c0cc551d71039e00f80d71116233c5e488a103024be2041c96b12f9007e041842f119e007c45e81150106035c44580e724de45e4140867d04e5039e041801f1116492c8d98781263618cc07a401f81ae233c45e8115051a020c033888b2366492c00f926f07ee21d439f837b07e604a4073839f22fe0ffa1cfc35d07e6179c2a5836900ce222c52689c51b7a18a431980fb1b26367c4bd87d71d85039e43b88bb0bfe039c525437b8cfa0afc85385f10bca510200fc8bd022a0da4139867d154a0464669801e84e70454250888b249621dc43483f30252179c115827306550a361d6808381ae020c14681818ef21b840c0428d917a020c7218067277e233c22c811510ee0dec5a38b9b1c320a321bdc8bd022a21dc22c88cf0106099c03393bf1c863a8c3d689051a5a2d14146ccb91919020e06b88cf08b222f408a887706d2222c146837b009a22ec19380831b0e1f4c1cf87ad151e2d8c1e8831b0e9a1f143e183a91496293c5298cfd1392286447884db105a39dc85d8673094a128c46588a3274624ac49c869f0b4e072c526896b1b7a08d42f6865123aa053a1d4caa117f90e7e46783ca872f21dc51f8a4d204e09ec339892286f70a3406b88cf117a04541b4888b18462d841ba88bb064e361c4c44375954649d2146c0d7119e22f408a804d11760c9c1468b970ab22fea193c0670cfa0afc2f889d506c237c40b2428d917a045406b88cf08b20da44458083051a19b4893869b0a3d0a3608a804d117645e41b4806711160d840d9828117361eb45cc86e122b60adc7d487a3140e3d9a140c4590686128408c802715264b3c531411989422b0c795832a81af22f408a8041177a29ec0308beb01ae4b841408119171e2b9409ec4a115ad04660208bbd050222f41b48067064e1dd404e93611d761eb4146835d17da0fe46ad86e1243a04f4288851b02310c9e98d828c8523233c5f7428d80824df2140c041117a04541408e43171d0a060208a7b0942398c195427ba56a1b6447240d78082035c5de40e18a460c2206bc041117a04548138a3919ae2fac0308be7119e2fbc8bf8be4814312845c7408b8ca637f2020c5fd00ce035c467808b10aa0a444698405003e21d402083ad0dde1bb437380e100c21e0493c80a10502286a020c0670522035c202887511a6022c36f8d4f1c0201020c2c6eb0dd2038469c408b91a6022c467915f119e0e7c04587bd26510286467888b0142492a054c0a9072d02861f9866f00ce035c2028875117a233c44585fd1d3e045434d878d0142292c3de832681430d5c33785fd19fa272479e85a9088a050c0c2837f225a377c14688888117022c02080d723ca0a42020c0d70bfa233c6a788bd022a0184148804125bd022e44580d70bfa233c6a78ebb117a3a7c08a83ed0522479400f931b04c601847c383f31cc619bc1ba808b0d363bbc45d91670b160284525802d1492261c249840e814319bc06b8355111617f445e8e9f022a26f467e85291e7a1eb48a4862b0f8a111402f8b571e522f6c86e89bb06361f5c0098a130b4a174a045c8bd022a035c14891e5119e007c2fe806107e60dd43378e631116353c7c38e9f17f62f4c5ad87d7063623b445d80a1137a33f479e8445011609ec06684930c0e226c2af8e04814322f408a85fd00c20fcc1ba866f17f61f5c47688bb01ae222c74f8a4b0f5a226c5fe849326aa02842fd8e5c86cb0ad484543278c7e0ea2131c1cf022604fa06bc0d71116233c1f24237919e462a06bc327046e098c1f9866f111617f445e8e9f022a019c43a88d301ae103428f862b0a290c9e11b826307e6) (ReplayFast.packedGroup 6 0xc9c0284195832a124205cc8bd01710fb60fa877b1cf108b68c9822c817302e413c43638dde0d8a143c9871491069e1ae90f681730fcc05c83f900a2234c44588cf252e0454033876b0dbe2c848a0841b190a403c08e87fb04b20e843838531050e185433681a717922e046d28bfe850f401c892870914ba0a1c21f41a7a5f21eb480e8da517f902e602888d31116035c05c88cf034e361c80e41a780a2390c033835d07da351c70081a7239a3f1c10e837d06fd069e1ae806f081102e602888d301ae02e4445835d16f6233c1ff805100ce0eb4884885301ee350c8229221034e20721ffcb7b119e46cc2818b410c66492a1fcc05125a20eb205cc88b0f7a1bcc4678bdd07fe492a028c52700560104283805101721ca45ba40b980a20fe4033804912f61cbc4a6835d07da459427091af1af202e2394c02b09ba035a028c3f90a4e141c26e8067009225ec397894d06ba43dc37387290fea469c3b7918f0e660cdc0284729805601045f787e907da1ca23f4c02b00822fbc578876b156e1ca21fcc527005601041fc87e920d62fbc636931a8e5301043de8be90ed61ca23f4c3f9117a0454293802b0a0e019c024897b0e5e01045f28c891cc625341f9835d006203ec0898e6b0dda216428d87e9005601045f5811516b22fbc18d917f0fae1d345268a1317a227142ad86288a0f149c01580410a0d262606b8b7492f7149c0158973808225be4678e6692db024404789fc8997012426541a78986069a397c5fb2025145e28b872f018a0ee24a9ce9100e125467708706929b149c467894c929f1b640ce494d805601047218e589293009401383728ad722ec5da4567822a30ea080c56b0ace04023c6c78d2119170e86e87a70f4646a42e18f8a8bd7082c355836b02f61efa270c355076a2c14018442192160d242f540a9815a02a2162c49b129a1384493889f058a108249dc3eb06aa00340758cf4816734741a580b3000a23fa381d2630e063aca482c853265614cc3b348ef8dca1b7c4268b071cd60fac6aa48b586922382101c20b05d50266101809891131ebc4204873895a44da41fc6ed0f4101ce03987a090630f9c1aa83b0904b28141bc81bb1037061c00c481790c227ac43086e924a2154439e47f38fae28a466b8a31193a51543f9437da1c214cc386821d06fa33da409c6df27ea1db464247f38fae345c2a58d5d0fbb1c8436b81388fb70fac16c47d3958e1c7a145c86506ba1b9c87b80f7190a457415b878713ca3134145412d86b204b23e7c7c71201174e105865487e70fcc2e98c0e8f1b135c071478b865a1af635e883c8ef72cfc22144c188b22b5c1a184c08bd717ac4e6477987e20d74163477580de01b48e686c70b3245548ae80f68eb30c3437cc1c10b92004a36dc343207901ce15a82af00e6004c2ba91b70df1194e25a90ce8c7f1f0c12b462f8f8e227a307c68b109e18442cd8b0e88f303bc2818857241a11e4668460981ee34141654215842a0df44cd42f3a122239455542e78d962374573426f847627720d3c35d060e0c2c546843b167e0ee20a8c447068a26644cb896b13020db420e92dd05e6069c055816f02a1066e223834507aa29345258a5312d623ac4c088f11afe0db4435841d25ba139416684e304de05d4173819b015634822e9cbd50c622fda2d3c961063d164636b88e086c70d8c899458f809a2d3a2b8c1bf22a50b2e07b82ca821f038c087455f9aee07ec0d9816508863f0415a8012880b1a1c20281b31ef515663a78dd6881b1ac44c6440b8d9634dc17b8138820719c40814039971a00e491744058d0e07ea08dc279119e2e6c866811b04f2010440d8b8e8237019c13c88cf111649bc9c68fdd01ae2db201cc03916da102c4698b8a8073101408d84051a4e2e5407780390ef6314c5cd80f721ea33fc936440b89ba00e4439840b1642007a205cb95118a2e7c3de86da80731014033803910e910165c78181808209e201cc40d16a2102c5c5840516da149c5cf803901f22e844678b9b0f7a2e541ba8327117500e62068b51080a2db42058b8b0a4e2e7c4678b9b0f7a2e5422c8b93003e1b7c45e8ba106ea22ec01c836100ce35ea01cc8bd174200e403388690cda223c3838a390c1e182466b818113f625ba295c3610c2a184407180ed0a661b945624527911609e228fc35521ed1456373872689b714cc58c449f9d3638b224ecb5d01f22daa081c87b13a2040a217ccc30bd9103e120849d07290fde41387db033f138c0cf84ea87cb1f1438e83d19146077c4f0439b87be1d4411d886b18ee0e6a1cfc3df157a0c6c51988f1073e4c121d4c45d27690e7e1ef8abd063628cc478839f033e2234275439f873e3e145f3439f87be2af451988f10cde0e7c08f8e82873f29ec5f386710ce60c6c3e2889f111a24d41bdc1cb09d50a36339867122fe1f5c5268a4b1b7a260470b82350f8a21044d1895911b60d4c790888d05490a0e5839278840308041bd8c248403099c8ef8201182a0a0c4648c2685070f4455c8a2b1a4a27bc105866d151611643e4836b1e7e0dcc1a383490dfa03340be85270a42186c5f54201982a099c611875904020a0c1bd8c2504ce0f44105859110d628ac6928a3311e21f045188d0724120e7c3de828c873f13741cf428da0ce309a141cc2306363054133875904160f4433684dd0506))) (q (q (ReplayFast.packedGroup 6 0x138c1dd8b211f5a05645be411d823203cc061818b023a4bd20c5cd2721c9047669388bd022a00ac45d82790892126c43e8067063604746a3873f0ed60b041f9869b0bce00b452988f109c60f7452f8b4303031f5c0acc28d11d90476693802b117609e422488bd022a126c01c8ae9069640644cc897724b63df208cc119005622f408a927b16b600ac45d827901e622f408a80c306ea2dda08cc02b117609e40798449117a045424d80c300ce349c08c8d4716b62ffc59e876b06360f745fd84e30fae363a08ccbff16b600ac45d88bd022a00e4240914f018609e4079844914aa4a545fd40f39776030c45e8115177e00ac45d92f11a4e3e7a061c27922fa0f2c061802b117609e445e811501e60fcc7ab8449093600b452987bd11e2196a079c02b01af17c4853867d28820afa061c0d701862f2206bc27922f609e44458a75005609e445e811500ce0eec43a878111160f141ee8039262a13e481f40c39b260f745b240518b2e2aea024c2791116035c8c5402b809200ac13c88d301ad0126024805104f201044698b71177a0d5c38b804911a63f32051c1ef19f1012606186f30092028c06186f300920a12061c869018622f42b340c384f2014401c84a10092493c0618a4d1496294c4b58cfd11e20564079811d068635f41de8955098219b408c411d8092233c80e40f380a200e425080c3149a056402483ad1a4e00ac0258265119e04747c380f282b301244b940f39b7a25dc0288039094200ac02480671a4e3f749228da31999030e0158049249e233c64640b998f62d6a051c8c327b500ae0288067014600ac05c876b144e14c436f8d7a817301246b940b5868628da015c8c5005601241d680a30ee631a43b980a300ce02d2051c18104f225bc024c0a304f2010474380a304f201045de80b901e6014401c80a300920fcc59083bb117a0454250827900ce1dac85f87110de6010453d8be5099600b45268a5312d623c42608b750a2a100c06140f380a200e445e811504f2010405180490c3a2fac0798b591912234c5de84a1078a358c52689771b7a18e414840f381721b8413c804101463a1c4f38988818709742d840b984f201044629313014706d405180f706f217c45028187003206c41898825118a1b1c469827321c216648ae40a382b206d403390110146030c0d98eb9126e02ec373879b087603cc46291cd08d21bc405c40f380ce404405180c3041224da061c0a3036a019c76286ed08721e9c28780c31a1a4012061c0a300ce3b1421c86ed0f4e143c1ab80c30c2d028e03381b502b208dc76280a301e6185c29681b900e103ce03381b502b208dc0518ec506ae030e06680f300ce3b141ab81590fa2014401c88bd118a0694469811501fa0fcc46288bd238e045434d8d0300ce23141ab80510072030c0c59373077a064a0c5c0c3117a045403388d3118a09e41ab834100a200e463f818b05ba064e46793bf2315062e13c88cf0432205456a40c391a609e41ab834100a200e45b880d7232620545aa8bc3077e378a051c067036a056411b8ec506ae0d0437690110fa2014401c913f019a06440c980ed031610fc2af889301860ad43ce83f3005621ec57085310a1a22f408a82770026070c34b88cf26da234c44c8cc5149a25ac4bb80a304621ce43b99069267a3d5c63f86bb166d028e7fb839901462efa13bc5c90b7a1b1a11bc1b31b9a24da0dcc8550366143c9f94159837205640d98855208a0abc07b87a118ca15e4570807081fb03f45df415980ce06d482280f71d8a456c6ad8159087a08dc1658611220a23144698a06846f06e415791cc82b306e4033904501ee3b141578159017601c490a8067208a456c762820981762a0a0dcc1b5208a019c0dc82091d8a02ec22142098412411407b8855036646343d44209837206d411b90451a9a1e8c87090e923fe215437680bb205506e610481b9046f16743d241b9836a082468681b923fe3532104d045133506e682280f700ce06e449b8c650c2d06e60da80710de2215437386e11d2602e20dac051046e06d445e808c836b08dc02881b5086e019c21a8ec5041203dc0b280bb03720c543d2858514e2167430c423780ce06d421a820922b61b24762816507e603dc6ad80bb0856124c0288039118e12e471288d1022a462c92583432201082603381b5086a3b1421b90110dde17c413b9352836b019c11b820920221bbc15b83131f52457482290752442166491d8013036a1b1a189c2b7084d08264628067064e3b1421986ed0f4e00ac03383271d8a1bb446980f7041208dc24980510072143c2bf84c9022a0c4c30b866d019a158c1f9887b07f22ddc42e869b14a200b21fcc87b01ae26ac4678f6322f90c9e46288d300ce03dc49b86e71d72082405cc0b90055082603383571d8a08242338e25225e02fc9444209846e019c028820910a603dc6a1912f21c24d3c91d8315036a109c8ae85990d8d082603383571d8a0144808872719164a2406581bd064e0c543d282af0852082218ac80f06290c9e3cf922521c216742cd8618846f014403380f90be235dc808832709b208dc182922521c215ec8e543278be2194c97385810d0a476c33591ff055e1d6422088551d5108de03385f120221014015867d0cd2160c75c89370dce02e606b823680a3014405c83270cfa1792193cd730172) (ReplayFast.packedGroup 6 0x56600f877c8297007c60d4147803e1e1a09ac01f187d04ce07b8089059622c430b412fa23a3c1a094c01f18722edc60e8c5116d1022e04587328243427c5304119803e4f84612411590d602bc5154101803e470207cc01f079e2e741e38bca8193007c8ac40c186ba50349a640198032027645f92a08033131c1ae886300320ee404e8e791e7234bc18180a30182097c36f8cef0e1a144406440c1803e00641ae84c710c603041d9409d86ba131c4318019077202740fa8303086213c204ec019013a03e4431835d098e0ee4395825b01e503e600f8019117e0d742638863013a44643c2409d803e0d74263886300320ecc04e80c187ea456204ec01f117e0d742638443030e1114431801907660eec1dc811901f2030408086b3022a05a4895809d017646d427b86b90e122a0c090410186ba131c43180190766134c36f809d0e110306263835d10c603e40488093022a097c40886df08ea46d204ec37706cd0066263835d01f200643bd843a803322fc00f886306ba03e4263801902020c1c181809d087a39242228def236a0a9c08c86b9018245ac1fa902b1d82328c98b40c1803e0eec07c80c11cd60d84090d32f010e00ec5158cfd111e04840a540c1803e023c8d7841705964c5a04ec01901f24b4c0c480c102860d742638101060637bc1dd8307236a1a5c08c886307e6225404388bf11820d84945848f023600ec51589c90c960274090cf0f073e3b6208ec6e30a221c32080c4f1057601ac9694019898e0d7407c810105620062080d291022900661ae80f9098e1b9443182ab003204740db8101087904761ae80f9098e0fb46f7801907d6045a00cc6af118246d4155835d01f2131c1f68def023a044c09a80190025047645f86af118246d408e8819022d047600f835d01f2131c1f68def082e00744088553035d046e00f8e5e8233007c83c41158876206c221401984ee06540fc80191a5d040676491cd06f9021e0438ed301f24aa207ec1b302bd01ce03987a2810f007c04383f310f641e2079c6af1165035e357927e819f08c41b1408781f2178c04380d702ca0adc37787a3010e03e42f180d702ca06cc0b1815d019e457433086ef214239440388013261a3ba206bc087019e07ea043c0d701f2178c0d98087088244bc15785f9074a1702043c0f9010e21dc0f14087803e03cc07c85e3036630e408d8bcd010e0f841ea83c916962e145cf8115023217e4523408781f2046c07985e3020211bc87084710af6021c07e411b81e603e42f1846923fe15ec65a80fc8233007c07c85e301e6045461c8e6b0265045665a83790b023132080c0f301f2178c0d98101003e30e485393028203007c5c28c39088a210c066902b03d610a43d186e70dc22b2461340f381f2178c0d980f30b021e643ce844320ea004c6bb801f01f213b443b939a81e703e42f180f30cd645742fc40f381f2178c0d980f306b603f61d2894481e70abc7bc830d0f4e214c37c866a81af03e42f185830bee19a41d286ed27e5033e07c85e30cb2035c0b286ed0f4203e42f180d702ca1bb432c8163025e03e42f180d702ca1bb432c815d0b8e033a06bc65901f245742f140cf950a16849f9807081870ad42618782817b007c54b8bb5185a05340a3810080cf007c5e78bc517922e2c5e58bcd114221dc66d83cf18861cb4641938080c326fc00fc8d3003d014605792ec809303e41f9404190aa061201cc6df0ff500ae4cc8a4d02ee13a468e92b502a5007e13c8041009200e400f8b7504f201044458067119e3f74732401f807209e4020804914f62ef4033801f119e2fbc0158b3b277e396a015c279005622ec45e81150c86265c4ba844909360f4c2728051252e046a028c3d31e4a0484561403984f20104024802b11762ef45ac803916ea22f408a8643132e40a41484039809209e40208b5914f62ef401588bb10fa22f408a8be500a20f141ee803916764c6c39f88cf17de02f40308beb07e632247318180817b09e40208049119e2fbc8f28e5a80a309e4020804917ca2d645de805100724dec1aa827900822f9445e802b1176112408a849b119e2fbc3de831b0f5a2fa42718bed23ca305c4ca8beb07e6335c8bf4051809209e402088bd005622ec5de8449022a01444678bef0f7a29545f491e517d501461a5838917ca2ef4224849b14f621f47ca8b3b12ea25dc67e89811332293468484511a3a393c0284049919e02f406180cf005622f40248e430d8600e403393bf198a035a024c0bd0186033c01588bd009208b4752919300721b0c1dd80d784f200ac29d888b117a045445d8bbf14fe2ddc59e80fd0c8627fc0908d28819f09e444580671fba492a061c0bd0056019c0618fdd01ae00ac45d8279111622f408a8067017a030c7ee90d5114211248d981290c6614e428180ef10ae0d5430a866d224d030e05e88bd022a09e401588bb018601241168ea5232600e43618e2f0776033c8c98aa51ae5030e05e88bd022a09e401588bb00ce390c9df80390d8638bc66280c3019f0fcc0168a4d149625dc3218c951661030e01590a70cfa0afc0678f331d6d02f613c88bd022a00ac45d8067018603cc08c804d023a49ec2c78c6b0f5a2dfc37081590be2429c33e8f3306c221640f880bc82b30c6c53388bd022a00ac45d82790892126c43e83f310ba1a6c0168a5311e2)) (q (ReplayFast.packedGroup 6 0x16740a28341065e077c112821d239a0d8416541df8baa09cc870846f08e21a2c2998d3d08fe1d9a0a2c1b902be1b4c08281b10b3a198405e88c9034a1ee43dd8087038606540f783830ad6112424a83d10eee320c111925518fa344c0c2804b01f2077c053814504620a54199807102d6064c4918a812205051624a86d31c7225d44bc8981193a107c20e878f053e1c8c2a4854502890f460d8849502be07c41e283030ea608ec4ba87d519410e0e0af81c3032a06c42ea81f1078a1d4c11d88bf02be06c40dc85670582007c65041df892a077411f82a1011210741c18983077625dc71c41058372167433080bd119206940e1818903a20edc082816d917e159a082c1b106861eec37981ef094204f45618ad312fa07fc0ef89771eea057c8c48c9302ea083c4a08aa6817b19840e1859d036206e408d81af034a22e43468567058238cc5268977017a12146a290f50ad606146c48192817b1674330811b034a1a340dc88b90ace06bc1608e33149a25ac0d881c312ee031c2998a5311e2292c4c08a4f13f621fc3d787b10de606540c483b7188e361405e909d019a224c0c481ef088a43a427284e305560dcc18d816d07a102f60dc88b90ace21fc34687b109ee03dc44981dd0326111487481050d3613942718125055620ac55980bd0a8e16da063c61b0c22033442984850e1a224c0c483b7018d198646a811b119a069232fc1930cb718cc0ca46598d36064a2ced2db119205522c3c3cf0b4216742c346578eda1b7c4008251065a1cdc41e83ed0e0d191e3bb8d128c871d4c0ca46418dbe1db474e45d58eee175231cc44508b2224c0d2461d89ee4fd22fdc9af1f9517561118ce70e061c3a2e5c223090a4cac5689223001916fe0b283f289b7136c49d451b8f62222228bcc5b0111133e4cf865e899b023c0518052828b23840a243cb8c2a13dc25f83cb0c2112fe2d8940507e50f2e7b48e291b8a16821d3c581074b13dc30a43a18dd61ba407142bf86ba11cc7d942bd83120eec15f8219079607c2159c0c904b71f6c9ce418399c642b45b24155837206bc3d5814a813b22e40c180190bca096c064809d07d622a426784bf06aa01246b88cf3199616f440b83a7240602fc28d8551023a172c11292930baa0552020c6eb0dd20d541f58e6b23e2010212dc18304b61b7c04e425b8bca060c45f82b304b61abc1598259254235c407b8863116620448958613232d0ace916801910c60d541598859281603dc45991ad0ffa4a84218821d074a0af46a842b386aa218c1d883eb232d060e43185e506aa1b9c40387a3074210e426681830566145c87b43a18dce201c3d185f510c60d5490586af01ae004c8da85bf13ca46f453e873d05b60e841bf45f98da604943f245f78da61f8c66745f18cde178470345e596ee46840c443cd82120f322f1c5e11f863cf21e2cc4b03620f140f840418dbe01022e4c8650dd6096496645938b2620b22e3ca3d1b7e45fa211c4f70a5a16c2191c4230645013e43d804e80030d1c00042d789660b5a039d04500e512e637184b88b83190435b45bd8c8217ea2c2c6410b091626320858887e719a41f945b18cc60fca2d0c66507e505960b283f282b7056c1f9457d8afa0fca2ccc68507e5163e34483f28b0719641f9415782ae0fca0aec15d07e5058e0b183f28b031a1c1f945778aee0fca2bdc6ad07e515e635483f28ae71a0c1f9455f8cfe0fca296c67d07e5149e2c083f28a3315cc1f9450f8b060fca283c57b07e513e62fc83f289ef17c41f944f19116021c44743e59116021c6be432b804e0f92102c4a1065500060008204872327dc1c843c387861b6a0cec8810339063e256818e8347068c0d744ed90fe1b7216bc3f105ad13a6440894e84f7220413d44e790ca139a0e3c3d3038d1386432872489b3495c0a544d19cde06c225bc7771975034e01280d280eb165403a4053896e014a265c881256913260138aca89831d3481d44bb8976464225cc6b111dd120625e8778877b0ef463f4475804e2bfa233c84f0b6111061ae8f8a887f0f9c76a438d8dca0e3221cc865231d10de3b68cae886b1cfc32340438dce010a219cab1035d10c63728aac885346040d84427917e078a20dcd6b0325105e7cc81b8882b38240ca4413a7ee052a208cdf9031510269b48566880b2c040dc4403a1a206921ffceeb0acd0fe6624818a87db14346d343d58cce0fca1e7c66b07e50f2e3b8825310ca4c049338d310a32215471a43c78e921c721dfc8831139002e768800b1495007e00f8fd48517007c14543b7803e1ad21d5c01f11e50e9600f8b2a865f007c197439f803e2c0a1bac01f202d0d9e00f865686b7007c7254327803e29e218ac01f14ad0c4e00f900a8607007c89142dd803e45ba160c01f0755074600f81d0857f007c62742bb803e4a7a155c01f27050a9e00f932e8523007c1db428d803e278a142c01f27bd09e600f92c084e7007c6e74265803e442a12fc01f09a1097600f9268846f007c69d422d803e444210cc01f20ed082600f841483f7007c20b41f9803e235a0f8c01f16cd07be00f8a968387007c5e541b9803e30b20dbc01f082506d600f84108363007c5ce41af803e30ca0d2c01f1871065600f8bde8327007c600418b803e2fc20c4c01f1705061600f8b488303007c4334169803e1e120afc01f1849) (ReplayFast.packedGroup 6 0x344c92a81f481a700d40dc80bd11aa0cdc01e80a3119206943dc87bb010e057c0e188bf0ace007c13f81f1056215ac1ae80d304aa062a069c56b032606542a587532612034c24980c90c2218541b0853301da2454071425583e2159c0c981a50f721eec043815f0da607bc12a8c9d1b7a293c81685fa8563064c0af86d31bfe0a8e5268dbd04a909fe2b38193034a070c0ca854b04fe15ac3bb8193034a344c15181d105624954605818b226216c2158c193038244c40fa818a85471ddc6898cf10c0a3b6c371818b088a44c40e0427f8eee37fc5268a4b1b7a02bc6918189046233c494c8d5f1a26337a12ac5b5032907d629780c8838305942d040d38ad61b4c0f7871b261227e464e8dbd094612945018a4f205a2a842fd88fb0b6216840c5895b0ac6061c3cb82a303ba05942bb936f18b5031687a80c88147232496d40538c66061201ec8c925b606e446481a50f721eec01a80bd117e159c00f88d5007a0954029403d91aa02f445f81b9119206943dc87bb006a159c00f885302be1b4c0e180c5007a1c243bb819503e2028c27b8193154236fc2da40a3832a16940f7818b07da17ea01ec0bd11aa00d40dc88c9034a1eec3dc80c5012622fc2b3801f10fe17740af81c3014600f407b84f9031619bc0c9862b06ce3e3434d8aa10312111452592251392374a01ec1ff117e159c43f86d3038607bc0ee8217043a07c40c481d1043200f4069818b09ee06540c983971b7a16d2069c5a50da607bc2fd896b1b7a0dcc38d80d30a9a064a062c8bf119206942b3801f037221fc429815f0e7e1c1c28881c1018a344c0fa41c190a61cfc3848093117e159c42b884f02be070c0e08cc103da064c13f8ce701ee13e41d981890316124c7f441c190a61cfc38488bf0ace215c42781c30772124c44d8a4b19fa07040fac64303e107064298ce7042e062407b84f9255a062a029c0bd117e159c42b884f10a600d40af81b90382014a0e6c2ff061a1af20e0c697002607040df83b3077208c495f873f0e1209fc6604053806a02f445f8567003e06e443f8857109e057c369833711aa070c0f788c9034a1eec3dc825500260bf4158873f106a1ddc0ca81f1039a15ac0298189007a07d494884430772058c1189173072d014e42b884f10a6184c02981f58146047418381f50b450c1e42b884f24521b1a029c05306fa465a158c1a5117e159c42b884f10a606e4369870901460ac42b584cd25220b84332848885630ac40e142fd917e159c0e1831305f9095646481a5117e159c0af86d30386095426182fd8ad60ac60e6819484ab23240d288bf0ace21fc0af86d3038607bc0ca81cd0ad6064c2a582550e7e133c38d42559192215c42788530e120954183830b06ee110212ac8530e0e144446482fd0bb220ec29a80f70562095217ec8530e12215c427883d12120cb417d82fd1dce0dde22183b106ee3e3a267cc9d1b7a293c550902d09ee17ec0c541cd90a607346ff43ed9b7a198a0e6ca4d149602bc6de818919ce151c0f8403591924b6c2b8803500de086c0e680f71bf6144429a41cd91924b6c05e81cd0dbe19ac6fd41cd91924b6c2b886df0ed202f446a8667012206944328ddb0ffa159c0e6818b07da133c2bd43ed817a235419b88c925b61da42b886df0cce00d488a8221034a154404780a3012237ec71481cd031607c40c4821903fe11042d8926b0ad5073636f886524aa2c9201ac571017a235446492db0dbe1da43338551066e37ec1f688df190a01c433581cd1b3200d21f6c8c925b602f446a86df0ed215c433385b70ffa37ec334856710ca0cdc33e88570cfe1cc491483ed12c61b1a33fc18b017a235446492db0dbe1da42b88667012206946cc84cf09f119f605e88c925b61b7c3b485711bf621943358c5f0e7235c477f466b90ca14345924669817a235446492db0ae220cc2db4035a4aa00d22dbc6df0ed2199c04885b68ccf3c4485984390026175c919883c8ae323247ba92da899f133c0c9455191924b6c2a88f7487db21941f687310ae20ee22a8c8c925b602f446a82e10cce15446fd4667817a235446492db03260b8432f818b034a024404780a309120da46b8821d013a13e42b384cf8cde133a244c091091212441ae8313249919961bb83b28aa31da436f88651e2242cc6ed843926be1544726465f8ed2175636f886524aa32145924337866e1a341e843378baa175c46a80bd25b6197c04987ff0dbe1da455a883d12120cda32fc0bd11aa22fc96d8567003e197a331cdd7032519861f591668cbf06942b3865f07a117ee51f8a4d0bf5197e33681c30a5a064c5508a4b19fa409c06487db0311133e0dc8885031623540e180bd099e06922eac5d507a1133e2ef81ef0d363bbc2b583130c560624267844508ba248c32f8a4b1392192c0a18dde8cbf274c27644cf8d363e342678a6c8c571a6c22c90271f1a133e2678a388bab19b446a80bd0a5a1a3496d81a50326175406487db03a23e340b645d58fa216dc00f816c8b6f21946fd935f1bb516762af857300e11526315818a8a8f16d40c945458cbe061221ec1630af610f442b85a087a3062c082c10503290f060c583838c560652199c0ab0c0d0a7e1e08184852b1a5c2d040bd832a02f40a2c18b020b18ac0c940bd8b3a02f4082814503bf1b7c3b48bab1ee9051608280bd0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c127833a843f0a3420a83550776003466e838106fe03c4038821f093d0a6e025815905350d7e427835e851b10540e1828d09b606141ee85cb03e10a3645c828c874f140c064435f81ee180415fc24b06bd0a360c985670296070c20a835507760e9c34d80c90d1a140c08880ef057e186c5548b1d0ad641847e988c9149a2c3c0d788eb0f560a321d3c3a709ee160430890611a8a12fa20ac0f9078a104e3008ce0878b0f143bf81c28823307c3c492c50f56232461b440997c6159c318812a87db09641af43d78d1a224c4668bc70d1a00d422288c918560f5c3b08bda87af21ac0f58a291466210c6ea43ab815203721cbc0710d26326c30a438b8f5606e21c3c8cb13ad0cc629385b0822f00740d984b310ca09641d883b907e2045a196d3ab097e0e1a18ec5070f4d0c46111932d1ad90a864c08f4d0ce217bc32288a311c20a8421242e9856241140b2405f876e235402f42b18a1e20fa14fc6eb1b9509b6057919480bf017c46683b680870c2c28391c307e616c40dd8042845b0abc9f986530b06144a02fc05f11820eda0e4c5ed04da2382082c7bd035d017e11681a5035e0a7c1d5840900be1f444fd87d702be0724373876d0f4221b49cc8255014f19048e6405f845a06540d7805f0cda029c39f874b064e057c1d5829f04aa1044116810484ab31a430a86410cf1090636f832d061a043650e85b0814f017c11681a5032a06bc05387c50cda0a7c1db81d9081208b40d2810103120d0c0f783ab04ce13741dd8241149a292c5278977015e28642b58255021a20b401a87c3062223f437080df05c612b4174866f073a062c07d836105621a0490084fb126e038c93e865284ab08b40d281890812090452580af0ad619b414f83b703b20eac2e682550cde062c1b086c7036600d437082e305621a0426f89370b8203dc13b904484ab08b418e42418cda0a7c1db81d9045a0694043810107560eec04b8899113631bc34b84af0ad609042e686c684831a5c249825503de047c13384dd021a090212ac66d03b2162c33a867123fe062c915868106c213dc6f881c0821b19cc086424191fa241c44f882d11ee23ec50b80470d3e26a42b086031201029e11682ba80f7025c44c85ab1135017e11681a5032a06bc03d81c9045a06bc414822d035e102419885d10b9e0694043810103120d0c0f7829f07560edc1dd824111321eb41ad8a4d149606e422f84611b7a272405388a300be39cc7a589b30bda4cea120c22d035e102419885d10b9e04040c481a5053e0edc04381ef07560eec3508397014e090412a89f9193a33f452787c51d16025c385889a84830e2c12082e511f61f14230889e814f1bcc0534397845a00d2198c22d020206240d28ca90ad60c7614f83b707560eec086c0df006901ee116810103120694204829f076e021c0ca81af07560eec03d874b064e1d5c01a80a7834a32a42b58087068607bc3c480df0cb222641ad8a4d1496117c23087c31392232c02f892b136619640c985e70c92192c42585090ada245c03e8005800a053a03dcca90ad607640f7811f04ce137401a87bd0296037c171807b014e292c5278cfd143241b444740a7812e2264350869f063901ee01a87bd02961b84654856b0f5a1f143e1834303de1374249865311360b942d28a4d1496293c23089771b7a272450c889f1196228c02f882d124224ac4d988fd05d201ec1ce921b056e029c3d0880902be08f47a585ed11c215b4058864e814f158c8db80a7029e043432786250c990b8e1988469055e0b8a06fc6e103b20c1c32980df08d248aa06fc1d90b3a0e3428391ff01be01c21c6d44922ba004c27c857b0b610c1e293816722ba0c1a18ec7c50f86020447d8965113e0c742308b7910590dde03f86a681fb42fc37390450f42149c28785070ca6004c8ff80fc86171b9c404830a866f1e848d3850700e10cb627b92551a26070214fc101288a0a7c0c4404380261bdc02140d183de23941cf80d11081037e0ae912f032e13e406f850f07e5034e0698192861b344c27c409b8d36179c2a5809a8617149c3d0422d845a1052183c59d09f20bfe29382fd8af216c2158d1ff04fe14cc70580f684ff11a4235915484ab156c390422d8c62106a0e4c7bd082505b60ae83f282ab1d343a481f0817b064c1ed8b3c807b2e7c00c8bb6806b02f401a815502360694082818b0d1a22e42b3889302da00f40af88cd038627ec0dc887f0d1a06bc0c980d3032a1d2c6eb854b193a416c527849b14922a842b5869706ba43a42d885a10a3215dc0b190fb02ca0e34009403d817a00d40aa811b034a04140c581b9035e05b40af868d1126111445c88cd0386159c4fd8193007a034e27b80d3154100f60d781f10636057c3a688b90ace21fc34681ef032a05a46eb854b22da280464e905b030a23c452784a3094a00f42758d1711ca072428d416d917223340e1868d0ace27ec0d786df10ca1c442b3819302da07c4116876d014716e4051416d832a224c1338765063605b407b848509ee321400e81890d36284c84185cd0ad647e48748ac113ca16220b6c6df10ca37ac6b88ca71eca316a069ca4d1b7a3fc40ca40a38dbe317c3b68c44807b0f741eb81c308fa062201ac337006a00f405180d3020a062c0b6819302be065434b81b90da6007c7388a4d1b7a16d46eb81f10e7e) (q (ReplayFast.packedGroup 6 0x292c0f8896b1302092c155841d029a0a740fe81ff042e052c8808e2706e225a41e989191b0507ce07b84f710ae213c4298193001a06240d78195038602d434681f3149a294c6de88f103ee032412e81f104321d9418d822b02be05a43eb854b01363fc439080fb037208c44a883b8845703dc42b884f190a096431c91f909c61c142498d1e83ef13dc0c981af032a052c06481f702be152c2e341f7829613dc07b81f3149a271434d88570bba06bc6428259028e0fd472b91f1098a03ec314853f09ce0e2a0f9c69b11022a844c389fa83db003406381890ace070c05a868d03da15ac1a28883088e126c0f980c906c24274295861101d2038c07686ff046e1c148aa81fd053a0ab420e83cb1ec20bf20f9c1c30ad6126c0068189088e220c1a281930d1a42743089061097e00b48808a4b0d920dd44c08cac83db1a348fb8193035e159c0ca868d0296032484e861101da09dc0af854b006a171c44987f703da43a2063c0b5001a031c0f98853109e215c27b80f7025603240fb828704562934475821f07ea092c10b83b5076207f408991dd060a004a143c1f3280204aa115c89704561a6c17e87d10bfe1e8484f8d9a83ef03240f9812b018e02d4346800d04ba087c5148cd703ee078a12ec0f7042e47e210fc183270d07de27b869b110203dc00e8857109e0a1c0168aa11026321427084930fa2097426983b1191e16ec2e291aa83e7031c05a868d01920d8484e852b0c2203a407180ed0e0a1bfc11b915503fa0b6c44941c58dbe4fd2063c0b5001a0c9c06481c509ee04ac1778a311452327466b80c7280200b431893f0818f04ac07b8853018e0adc0fb87a317c6307c14587d126ad031e09584f7018e18c40f98aa0838b0324346800d213a18440769061038a12fc1c088931c8e121c16d821e87030e5c5268380872f0c9c47590a505df21ac3188acc838b1a34064861120c2427417784d703890bbe852863109dd09de1d093f48457225c550889b177e126c5d44141883600b44408cdb17f5031e2088c30816b22e44648141032600340a0818903860324160856700be06c401a80b50ad6111c4418343035e031c370822b10ae13dc07b802d217a1a6c5258231210626040f8841d042e3dc2115c00d0d1a224c72386e106c2111c441834300be42741cb80cd01c60ab43d187d11ba2394a063c1890ad6111c1a1814b018e13dc0169101149a25ac81140c78d1a427430880cd20c20db425f919f12cd02d60c981b10386003402f868d016a224c8fb90e909ee14cc0168cfb018d02d634684d703120d0c0f7811f0bfa052c449844521d207b4440802d0d3644045268a5304561b3c4b588f1020e02d41b6817509c9087e83091050f4d0506006805f0d1a050410f8893088a09dc71782ef170e2f8c61b876103d60334204861485df1a340648141043e09dc361800d1c5e224c22286f300be225c1d184f7025600b45268a4b14a625ac4bb88eb130223c40808631072a2eec5b98bdd174a3d041b591d705dd0e8e006868d112638bc222805f213a14ac066873f03d6466213bc893001a017c8fb90e909ee03dc09591f90a66411410b87d10306182c5c38b7116da1a6c66c421f8282032408f800d00be17f4193886b145228cc63a88f1043e2e1c5e78ba1068609dc3618bb91b0a111c6c081eb02ea468c7ec83aa84ef1a34449844503d6033430a861b150603dc8308e20843f0c9c006805f10d628a463a8cd714560504064811f0d1a07dc361889709aa226c34b8215005a1a845c880b31751085627b90630b6107de34684d7112643a40f6888103ee1a6c4c380f701c642720fbc68d112643a4095878d056e183c80841ed8a0e0e940e2d15d01c50506064868d02824c84006805f038a14ac8fb873f07961e4c12741c580be13dc0958881049e29344bb863102022eec5b98bdd17b607cc2508c4719b63a341188bd90e7e119a0a0c00d00be0c9c4358a2919ae48e4006805f0d1a093c27b909d0c220334830919b0b621a5c938846d250e21fc25083d6813f13dc0c88187051a1862006c8b9042a4214417800d0d22085406480ef043e120c2398445013e338420983dd0c12186c8468a83109e215c4648ebb20c207dc08883eb03da4eac0a083b124720714249899d05f907de0a386c303ee1e8458787d11f4a0e8c9b6893104ee225c72981c5133907de91c869b0c6207dc5eb8c5917b9106e61b802d17fd10565e78b4d082a2e821e5c4f7079510565dc8d8918090f7634883a4851b0fcc7b485a0849f0a341278bbe87030bf491c433b9086212432742fd85fa2f1c5df90b517910bf617e8bfd17fe44a45d442fd8d3600b47e99001216a2eca14dc57d05f90a5e6588bb2851b220434d846c849f2ff45c88bff094238ca10ac215006a20bc2398891043e032408880ef0c362a0c83093aa843f003423984850a6624145918618842b070c04f88c9035e1a3445c856705821514670841309ee07c40c9802d0636294c478904282b317d4403808a813f087c037828d082a0d541dd868d119220bc2398159022203bc3ed850319c207fc04f8d65211a2a0c30d884f09ee0ec4290859b2756124c45c8147190a38ac10a8b131785085637e81e3233e27b20acc82f0d1a0a3424f8215043e01b403783bb082a0a3424f835f009620bc46483551c62455402581590536) (ReplayFast.packedGroup 6 0x3f4c68e8151221a01fc27282ed15d6258418f805900ba0b344ec82c4823b00340438bcd1806047407ec77110ca42cc980829f0dd2427c2df40118002466422080111832003460e83ad16be14b407e844b05e22eb2008c00d01aa466422080111aca30d45b28bc910d6082c51589ef19fa349432a401181aa00040084129801a04a45e64011a332004404384410a5a13dc2fe83ad0f921f1c37387f501fa0ac429d81611c5e112c6808a43084a0094480416190ca2c92008c00d179a466409484410a5a03f4008411d973e122c1a18d6327d6450a07ec7f506160ac485f904505de0702008c00d115e100c4358a2b13de2f842918bcd1a4a2a6c2208161185e1bf43da85210c3603341b7834900210356000919911aa0354220852d09ee047451580af01fa2eca08ec32710d503f61d680fd217e43642bd8330800327d40008029884e30da000c02910d60c9c0b7802910d61d6c08e800123322f4c53b8bbb0bce0eb437a8fef125a0402014c11d0002466451588eb015e05bc0148a9317662f244be84931c32395c1fa906e80530034014875b14ee05fc7f79216805334944f7802908c205fc318841082ff2eec57c8b8c82df2354825411d8002466406a800d023a1d6c5f0411d801a2f3461a871110d628ac5148d2519ae132c08e816f02ea300a0b7c59702dd05d651485e70d36444c4ae411d801a1edc08e8c2f1fde2e7a0b7c00d146623c45148cd7179a30d4133817f08ae05e42728b090916128c4b08fef09da30ba06ac00d11aa30d2000c00113e9002602c8207063238541b984eb0692072c7ec80dc80034664220800907fe003461e8b6b157228ac67e89ef1a4a082c00080b78caa2f3a000c087001a30f45b58ab914561ecc61886e7186e1fd43d0856319fa1f1c3e48a9f1d1622dc4b28a311a0e082c2fe84dd1ffe2f8c0438ab9145627bc67e87c70f923a2c465892b1146272469282f10416148c022824d00021aac1b585ed111a42aa004d199088217f405b80d50896021c3e387c90e2221ac5158a29146623ac4f78cfd1a4a27240578cd711e23a2c01488b7113e21044b28935124a002422c897d0996128c47d869f162216bc0b78b09039632ac0a786510bce2d6a0b7c087041636d41b584f510921942004c0870f921f1c4358a2b19fa3a2c45189a7116e25944a58a2918ea335c5188d071a4a27bc5aa8009078608ca06ac00d016e466422085fd153630d42018b69115e2f344358129145628c4519841913de34944e48d0711e205bc056800d179a447406a848a82df021c02d85950b2e163437e90f3108a1b4436790ab0c9e24a405588e081ab00344328bcd16d2100c16187b7223a40e41178c2f092608c41b186e70fea29947408264815b0034043886b1452335c2658a3311e228ac4e48d2513de2a6c06a817f08ae408c6da836b0dfa02b40b7817510920d1c19d84e50c961404251869f10bd05fe006808709962a6c51788410fce484427640d5801a2a6c0bf8386816f466438884410bfa1374225886b016e28ac5188a2913de34946838cd718ea00a4235820301aa08ce04387c910d628ac67e8e8b0f8e22dc4b283211146269c4a5889f0f6628a463a8cd71462341c69289ef0416002413a8a69258e08cc44688fb0bda1a7c4ae40b7810e0e2426e91990e2211042fe886b145628c451489ef19fa34946838cd7005211ac74587c90f8e22dc451894b12ca269c06a800984160bac1908275048e002400086d11dda02da235c00d264d05fe0be817f06e50e1e1c3867a88d3038c30d44619fde0eb2082c105029501fe043897080ef021c03f90d700ed117e0068f7685cf021c1734441a73a0f4206cc08708c219dc06c9032814b021c3f680a4885f021c79b8afd19fa1f243e380af13921a6c745802d10822b9c4ab88db0a0a461a212c08708c234040be81ea883700349c84413801a06c42b381a503de0b0456d81c28407021c1e1820316a110465df8af9172110262d8850f0381021e006808687bb3d7c51743d78a62056a116c6e1045a149c0b343cb97b22e347ae8ba4858f12f4163409991063d748878f250696129c04c43b58a1e0f3a198c3310b42058c00942458006091488743b18d362f4a006c8cd00190eae7a585911399047610684551d2d02fe94c8223023a02fa1d2c6e1100e17d467981218f46343c09040298052009401390f314cd0e8e1ef89de847f220466b8c750742394c68e84cb248641041ca88e7047e1c6438a8713085e0e421d0ccd718ea132c81e89a4872f058c2bd85a087170f245d04375a3da0dd4311438190160f1a1bac3df21310c5e0e58aec85170c5c092845700ed09160f4824480ef164c03b41f798b228ac69288e50bd604e40fb81e6801b0a2c00683d086e30f2471c430584ce05a217eca8d00250bbe2bd801280ef01dc41642ab92220aac57742e9982a1e2452c8a6504a6051a155cfd315b10a2e006939c850f2fb45f790b517c9070627c81c084ef1b8440387a30bea21840ac909f0eda298452e8d0f18b603a4270425d86ba4a441dc424d868e22d2115c497213507de22b87be83e7141c1f981ed85d2058c3fc40c784960fd458a884d03f902d63b8824d0e6d003645c88c9016a00342fe80c703de070c2b381af0312064c0f6885310ae13dc07b88810d3607cc2b58345088e126c7e99083149a))) (q (q (ReplayFast.packedGroup 6 0x226a0fcc00d03f10806043864a83f7021c32441f7810e193a0f9c0870ca10706043841e8367003461741ab810e22720d2c00d173d068600681a4833b00345e6419b801a2d2a0bfc00d186905f60068c2682df003461e416b801a2f820b0c087083905460068490825f00342464129801a3072061c00d16d103060068bb6816f1f2431740ad833e0dea052c52d08460cc42878507056a02da02cc0e3150500f60438cfd07ca165c5148a3319ae23c48168e4f248623ec47289cf12661f2c02c8aed0c6a072a001c9f5010e00042208003009217940618743025e05444358a2b13de33f469289f3007a3a2c3de87c91792013c4a587c7114602b40528bfe815b1d0c2e9403d8002000c2f280c30e8604bc0a8886b145627bc5188d070182021c00682670e8621ac51589ef179a30d43e089f3146623c45188c9d14321b2c0248c030bce414c4e6803d1e6e2edc1a08343173e218c26380690d5e03cc73a880f145a0f1c43c81990a9e0a2c0564069898e218c94580688183003461a8bcd0bca11045b488af0252482451192a1046208ec2908b9f10c6131c1ae8def01820ee40fd81130c36203c35c88b282a32304001412f917e000a061c00d184e22fc8ab40038006019205bc1b314490196006924b0c6246ca001c00d010e11ac0018001088217f446a80b70e8621ac51589ef19fa34944f987c900ca2e1c5e780af258a0f945dc87c70cda04bc27b81ed12020e5c2d08e850ff215e45d080c3002504be043874310d628ac67e87c70f92099c745804f1146252c0528c04824f1fe406140a5810e1d0c4358a31193a28ac36585e71e6e27341a1824d0a9a391417b824280cb021c3a1886b1452335c515882104ce019427b852d014a2dc405787b317462f1c1cb81ed0b420fcc34b85790a1e227400981b306c90296043874310d628a466b8a31193a02943e387c9146623c409381a1094a018c3ae812e824f021c3a186cb11ba0294173808108ba25948738d0080cb021c3a1886b1452335c5188c9d0d9623740528a2b0f8e1f244e0800916e201945df40b791aa11ac0008c29024e28ac05b412780022df45e28a8b088217f467e80af0f661f248138baf18421f1c336812709ee24041cb81ed03e605ac0be87f90b420cdc0388ac30af221547bc8dc1172d049e0008b7d178a2a2c41084410bfa2fec0438cfd0f921f1c74588cb123e24ac0278a0f1146227c692845920461ecc05789c90d36179c4e68349049a049c37d83730c6a0372093c08710d62c4451487ef19ae053c0ce85690ca10386043874310d628a466b8a31193a0384229928c81c3021c3e487430d9623743e38ae7120640d205bcc6310d502b6043874310d628a463a8a31193a28ac36584211c8a102c1a1859f1399000e8cc80030002477c220830f145627bc67e8d25015a2dac10580b701af1ef446a8c36815b0034220800123be000c8cc830f145602b48ab87bd16ca28a44e08cd71462327492580870d9623744f789f300ca13dc296820b136d02b6000830f145633f48ef89ef13e628cc4788a291382335c5188c9d0882235406b80870d9623740528821015a021c67e87c916b62d54727902715ce23942d383a8815b349467e89ef04163f8c32a8521015a2efa06bcbc516c2080481340ad80ca14b427b861080cb021c36585e7139a0d242174009810e21ac5148cd704f6210422e928c800700340438001184e1b2c61e88af16d22e1454d91df088217f41878a2b146228a451989ef1a4a341c64e8cd7138223c47f180a511ba02b40048c35000632643a08cdb1a6a344458884ff035a0c240fb89908013021c0068789184e2da44578fe30b2a1b2c46e80a5170a17f44108065179a00247278c028013238c50587cd08aa0c6457690b10012049c13e4065801a2e145b48c27115e3f8c2ca87891042019454d84dd08ca00340438849184e1b2c46e8b691536300c63c8be1230e0382032c00d153601941ee40ad801a021c61389ef1fc616543658c3d11ba029454d935107de30bc588889b1b8e08d43db87ab035a3efc4c88421015a2442000c1510002058445f8c1901ae0c5443540d7801a307440386e7117e17943888a2b145202bc63a8bad22c642fc84f80d714c20ba42498231172a1c041ca4161801a48640a8c1510f7a054462c8a2918ea28c46838821000205bc0b0403d810e003401e8c2e82df00342f292a10bea427c00686e714c20c94118825301ae1e445cf4161801a20844308b69115e1eac61788c10dce201c5e692090462051c39a415182a200040b08327117e00020b0c0870bca01244358a2b1a4a02bc3d988bf18562ecc4608807179211645ff90230bce42fc4e686af068640820a8c00d000222fc61a403d945628a44e68887068600f2032c44d0a8100a6043806480230034601400188d600043de89f4800300a44fa8011001a30d48cc8441000213dc296832710d628ac0578eb1176604761cb80d58616451a02ec00d25410046008800101aa017207eccd7010e12846b1889b1a3a06ac31088fe81ab1dc422083ad0fea03542bd85790f16004a06ac52d04290176006919900020354008826700ba110427b852d072e3c445f0875b10d628ac5148cd718ea00340438bcd0e22300c07e811d1c9e2e7c24586cd0786269202ec00d010e2f3454d8bb725ee0d14223819b1bfe) (ReplayFast.packedGroup 6 0x1cca06cc1c70ad600f478881c70342062405789750ace020c3b486df0126061407f81b10872036400940ffa3c6064a06cc1a1031202bc4ba80830ed21b7c2eb819323c606c462e8ab504b2242411387088127071c0ca803d010603640a2408b85f61da4788809f011614b42ce824101260bf4009409f8ed2213c27c8cb705d5022e0258f1111aa1da436f810d0026073421c81b7060203fc186815102ba05b404f808b10a244b2186cae30b610c061289384821b1da436f85d70af204342d088df02ba242403842fb8ed21b7c06c82fb011e15ec0b182eb143a0f3a175c30d05d50bee06c87691e220904049801305f607342ce82fd86521b0441e42fb909e14f427c41cd9e221b7c3b480130872090446a810d02a205740b6808b213e214439b8d2b1a1e110a0a8c7690dbe1af40e6830106520bec42881510875024e3b486df0126175c2bc82eb021a24242ce42eb8dbe213c27c846704b23cd2086c6df0219090678882eb0ed2175c2bc8241146a1672120c76904810bae32b8012838f00f404180c9273a036646f84f70a5a18547ba916901da17ca01ec083007a03640e381a103de06242b3815f031623540e181930bbe08140d88035045b0d7437081ed060e201418980131ef20de42ce84f9072d054e116859c81b300f49cd803d038e06240af818b0ad623540d080af1496265c227834503de070c06c89cb093637fc03f84e505161fb40a941c7807a4e720d9cba3175e0e8c5a9403d8106235401e856703660bf401a41b38342070c0c481ef0a5a13dc2b5834509363dac55f403da642235404181c705d6080c5188c9d05fa06cc01e8b7d16ee2dcc8d2855916fd06ce0be816b00220c842ac81b2807b0bf4175852d09ee00f4064421b8ea21d3c5ab403d84061bcc41091690dca37c43408a9904361cfc7aa82311462327451590850232363401e8bfc85fb14b427b8397041a1b843fc8181056224da175c52d05d5071e46a80830de6208417e8203233211ac0e38789145602bc5d18baf007a2ea217ec52d01060bae27b826b8192082e3239168840721ac05cc0b9023218c458f41c7945628c40578c9d175e2e945d48e8f0ab22ec2093cf3115a50076432816312da00742c340ff8d7e29747ba40dd96fe34b407f8bc6816f163c0384083917e02dc041873f000606240a581a1088223540e880dd038e049a06ec1ef0342052c2b381c31042080c2b580dd0361071e00184de824f07c43af8194816f000c26d808380060aec2738003034207440e185670312052c0f784411042080c2b580b7010606c420981f10ee2037601a81ef03422b0c066813d04621b9c3fa826b234e213c9064083816e000c0f781a1029606242b384e70386074441082030ad611041ae80dd03e200d437387f50f42469c0399061239a186c066841f1b6a124c04140dd8006137c05bc00309ce070c2b38189029606840f7815f0d96064c05b81b105820d0c102897d0bd225dc6de9015152102de001856709ce07bc0d0814b0312070c0e8882104060bf40c9815f0d9615ac22085fd041a1a6c2f381ab024e07c4105848b0f921f1c1a38673016e228c274891d149a294c4b58dbd048e23c46da9015069203740e388fa835715ac2b381a10cda4734278835b055e28fc51c87d10fd61fb43d2824719ae267c2b1834905d606aa093c0c9000607bc0d0814b0312070c0e88821040615ac17e805987ea0d742208059098a044c0e78d4b0276107c0dd807310661b1a02cc7f9024e411400980590f420dcc8308c9680b31bb402c4373a34e254a1a3c4f108fa28fc51c8347069225ac864899f08ca0dca276c6ed0b09083627b852d04190bf60018034841b0e5c0f682ff05f9080e1a280af0936265c52583bf2176080c569807f15d60bb4105820d0b4d139e00188d50575138635083be89bf3fbc01a44db8296057c3a2819487571ecc0dc4087810e0eaa1d0c087074101ee043807a812f021c04b41c9810e0722150c0870541135e0438e8a89ab021c2f144d3810e17c2006c00d241d0066006801880cf0034033402b810e00aa059c0870165133e043931c831f021c0c740e7810e039a266c0871a2d130e043860c86a3021c1a84323810e0c8a257c08719b51296043903c892f021c9634491810e2bba246c08711b9122e0438efc891300348e74487810e490a242c00d1931120e0438e8488fb021c6a04473810e393a236c087247911960438ade88c3003429c4457801a2b7222ac087159d113600688a0888f021c7a54367801a0d9a1adc00d06b510b6043842c885f021c6804421801a414220fc00d2055107604389928723021c1c84411801a3e82201c0871ca50ffe006932487df003492543dd801a281a124c08704910f0e006926e8773003432e43a9801a45821cac0871f690e1e0068e6486cb021c4c342dd810e0b721b1c0871b910cee006926480c7021c0314337810e327a198c0871dad0c960438a48864300349a842bb801a0aea153c00d054d0a460068290863f021c58842a5810e0a9218ac00d25ed0c260068ebc85ef021c4d242f1810e42aa175c08712ad0ba60438a9c859b021c8a442c5810e42ba161c08720590a7e04385a88517021c68e4265810e189a123c0871095090e04389a0846b021c4e64233810e3b3a117c08709a908560438d62840f021c44c4203810e)) (q (ReplayFast.packedGroup 6 0x466499080a702764e7400a818310d628ac69281011d7601340ec802900021b7c27b852d0c2a18448b480cd01da14cc6a4807103fe22941cb883909e643e209dc015014e013401488a507e221940ec8d3309020b5c25491ff04b2157c73584f90535029e05380c8801f1db436f886504a610dc62f8f1f001e119c84f90b7235e15ec1e740a7a73a00a400080a70eda095209cc097020104363b686df0147219412980a2812f0d0c4358425145628a46928cd718ea1f140138097092e01da052c27717f901f636f861c80ef4cdc31f4065847628ac51481a9046a31d43ec83cd073100a62358119233200a402f807707b632f404183bb00ca500c3d684b306ba0764052863117b639a437080bd109e01f205ecb1522b502960ec87ad17fa4e740958d5b00fb09fc915868080cb0054032407780ee01f401483d901061d2402f838909ba1f5c08689f9142a292c103917f0db21a845d48f7317a623944b080bd0ab6029205ec2d1064620b203ec02900be01f465e80830f5a1ef409c80bd096618c43168e8709ee14b413f836117b632045028164817b02f406c8bfc827300548e283ee80fb0124990802907b2020c3a4805f07121eb43eb8139027e1a94351861f027627e452587210e363ad417a807c827f1f5c1038a4b027702bc70e4139802a02f45d48bfd03b202bc5e98a4b0c6e081c5f2869709ee14b421186c705fe141c2ed40a58e421c6c03ec1e9027100a68cc8029023101662878f1a804f00940138d528053016409d84dd0106000c3798419005201de460932080e7179c03e869d029215b40f9402998c228ac67e84d70e921f0c3e28a2919ae28c464e8d071432272469287ad0fae12bc8bf9337040e06b453f889f108222dc451898f11f624944d68943227608f417a80290bda0f1c10788470daa0dac1b7856d111a0bc202cc15100e6020c6308a2919ae28ac692813b0832000c26e80150f5a1f5c257820709261a5c03b8389068625540528079035201645f240a589ee02947724077883213740ae807911d228a466b87d7040e06b45188c9d145633f43a48077066210945f2884706920b0c70b838080ef28a466b87c51462327450c8c070fae081c0d6898f027e12c417a921f00ed057606f80c880e7020c09d807302a301240f1407384ce318451587c51452335c5188a191a4a1d2426e87d7095e05441a188730906255403941519452335c3eb82070f5a099c5158cfd0e92106426e815d1d0e0e4c0a8862d027d05765148cd70fae081c0d68697092628c464e84f7014a2ff45ed8a8905ea1fca02cc4af0e921f5c18f81ad18c228ac67e87c51452335c5188c9d143234943e1833102ba0d0c25689551222016411d842c82bb29ac09f81518f8a1f0c198889e827f06b44c789db06ee12c209dd19901060464630810f9456043605788a480531d243eb84af063e1a842588029047201dc675855d0e4101663a487d72276016207fc39705fe004a06fc1d9009213dc296827f22d20b5c0c08df081b3101c06f408f8d4a12ac1df4083802a412a03dc863165a0062039c7c300b3227c47e807b10590146257817e802b005402888d500e60af43fa803480a322fc06480730326062400a88d5043207c402883c1006a1ddc37092550c8e1c2407b80e304424832028c0730342052c1d5807302be064c00a805f0312235410c81f1088206542a5814b0e8a1b2c0d081d10386159c1c480510ad608342f3869b03560162028c6cb09360d140578051220227e434b86a50d4614b4211840b20c2143c0ee846880e7466400a88d51fd900f61258ec6802b22fc00a844080730c540168010802b00f446a8083002a01cc75d81b5019200e446f87690dbe3c4487c81d500e22a6448480f70d8245a2039c083002a237c3b486df18d212dc347826a807b020c32f80148073023c3b48ebb1eea37dc01c868124aa2a640874015802a020c01e80ff034206242b3815f11aa070c0e880350dc2064c34d85e700e6062c3379131255a1f4451c87a1133e158c0fd407383de070c0d081890ace064c2f3820503621a6c06c80c9098a02441ae86e1034207440e78113027603b420f81bb00e61dd43e8807106b6059c33683610b090366370880501b21fe400991cd208a1e8407b857f03e903fe00a808311aa11ac8cc939d2642046484280c9023e043407f8202821b421422c811f01fe21ac3a78bd3027e0434105413f8cda1a2c3478f8d096e1b842aa410d8c8e03da07fc459145628a45198cfd1a4a335c47884d707ca2524265848704f619c449983171081036637087f9234d027e00488fb0b2a163449382f10c0d00f600a803d034206242b3856b015e292c04f81c3093600b40c9409f832a05140418015031206540d080af138625d41a2815f0ace064c34d85e70a9618a406480fb03b2027c3bb864724024954071409f83e23aec09f83f11e5a06c2049cbaf0e9e2e92045c86b085e28c45148453193a335c7b98af2807b00548cc932108d6229405781191456292c43588d5210a3f4c3a783b0803b18f40cd4015810600f436f8769038e06840f781890ace024c46a82fb0116064c0e181850af600540d8822d013e0072049c03d038e06840c4856b015e25d42b38093030a03640c991e303622194041809114960d140f787690dbe23540e1849b1bfe2b4c3e881ff1ace) (ReplayFast.packedGroup 6 0x1b5c470810700663a5c4b38c751382246c34c8628806707fc10783050e11005e12383951332017a003c46b27c2020c04a85e5000e1164000800b076e000c37980490e92475c3e1842f145628c451986731a4a327447887c5004e227c451805f126a005c223836b00660c6c26484eb033e47540e5403388ea0caa00bc847068609347cd871a801702542f280870066005c1dd8001043207c40e183d3030a01a42b583450326057c0d081d10092002c0c584d5255a19bc51f8a39148a25ac4cf8073029a2434310829e80e7068400a81af0f8a1b5c36a81ef11b61b147dd87c3108101a643184c706ba01a41d980f30226203a005c087012a179400080330f1201240c985e702be00540d781a103a207bc2b58345001628fc51c824712fe267c36a86d70f8a02643e189a3054a08040fb895f0d3226c42b6400b810e02542f280010386005c1e98185034208640f88015035e1ef40a580330dc20f9433683610102002c074824b042e22ac45491ef03fa1e8429982ad10e24a3c0384017810e057c00a81af018e00cc00b84408067021c05e4017812a021c00a81af0342005c06980ce802f025402480870326179c0af8015035e068400081d1038607bc2f2856b068a02bc4cb89c313f208ac0398185002e00cc0538a3f12d6091c1b686d70392242c57b90c0814f021c0c9815f002a06bc0d0800103a2070c0f780950bca01243e283e509ae1f0c02f889f1082385c47d88db0a9e1b5c38d4073810e06840008015035e057c04a80490326179c2b585e5068a1ef40a586e103a21e240f78073147e28e4123897f0daa1b5c3e280a7013319c4339884113460262039c11f010e068400081c3002a06bc0af80950092064c2f385e5068a1ef40a580af13f2265c0e881ef0f8a0f9426b87c300be19b444f88411c2e020449a8959135a07744d188db054a260c4c2896b048e26d465f807308e9021e06f841b01be03641678015012a01242f28f43112a123c22c80011fda1d248eb87c3085e28ac5188a330cde19cc69289c9193a23c45f28a7b0f8a1eb444f88411146017c49a89ad1c2e093411a836b010e11d48ea807380e60c6c1bd40df88d6025400085e51fda000c06980d901be04642f2810f23ad037e04a80010bca3fb400180d3002a2ecc0578a2b0135036600080950bca3fb40018015033a2f145e48c61145602bc5d1862301a70d740008019098e218c0248ec500f603dc8228a0506f220341ee81870b0a200a063c74b0329026e58b886a812b000400a81f880bf23d41fb8179113d002e000801507ea0d8404080e90496085c06383af162a025442781310525001e84280019182032406980010326005404d800700be043412f81010015026e460809a800f230400340a7834206242b5844f068a1bcc0af8015050a319c51f8a3903fe091c4bf87090dae05a413386c5041e053449e809992b20a92007c0cf0341001e0008193000e002e0c580010705001e00780010ace002c069809b002a068404c811b000206840c481931542292c67e84d7002a06bc3e289c9149a27140ca869b0bce10643888789014e06c41a18061048e061400381fb0ac6059c8ae91cd0101001e2f386f303de06843368671010221040ee8925125e001c2a185090c5207cc084814e814f219425980a70baa071486c872b01ee0adc12e409981a6026c000856700161b7c00a87d113f6469c8e680c9208a020607b9168800b1e2433785e10e22081c3e187c5149a292c45b88cb048e2724269892b053e07ec86c850903320014489400b801e034c04d80150002159c0c481a104be15ac0578a4b03261a6c550800b0fa22ad40d8400f8002005415380d30136003c06691ff060e035432981530879003e000819301a6026c38880150ace06bc0c481a104be15ac1338345015e25d4525808f2122133404088d9129624ac00781b100163c9412280990c4a091c4c1400f956a10dc129800f143e4362069c0010342005408240cf8f7a052a04dc00101360f42066c55f0dc2141c183838c817b0054153409b8002159c00a82bb0326033405e809b0002196c0c2409b802a00040d7815f02aa07c40c980df032a45fc5268dbd0fae152c04d872101f608c411d833f036102f60008193019a005415d81af03120654029815f0e96064c2b387d7017a06c40c08343019e06e436980d3083a14b46f89168819f152c3a587d701b20b8c8bf809b239a293407d83611b7a48040718721042e033a05ec1a1017a1eb40dc40bd89660d7420386e105c61a0405e40cd8ace00540d7815f0fae06240d0825f0ad6099c057826d032a27e4525874b0a9635740479091099a1f72053ca5b03890006460800080532f4c5d487610229000623591990002017c00a8029197a043482580a70c6240ba053c0151eae412a026c4ab09c1000606480a70052000436f801509ba03340268a6717022e1c5bb8b4f0bce1a6c55e8763063e28ac51488eb128e1f447d58cd716de0d942698b7501da03dc8b48b6d0cda130a026c04d264104060ec886507e20b5c254827f04b203da026c0cd014e020c0268015030604e2026c015014e013406681d9005221941f880ed007628ac5148cfd19ae04041ae8d3305ae36e422291ff1e7a0ce41434101802a013445240ed87e207640148001002a3aec13188a505ae045c07b827e819b)))) (q (q (ReplayFast.packedGroup 6 0x2d8405c90b917f5015603f800b000e015404a808b014600cc43583a30e7e029423b8b590cde23b2052c00104464a64140919681470004003800b00fe015404a808b174e015c11192990eee0a04988408b974629cc5e3842101161d3c5dd40958002015403f80070c0a025404b8033043621aa019c49b145628a4519803319fa335c4788d090db23f2c0268f73223a165c9d1409780fe002c5378bb103662d4c5188751193a1eec3dc92470011009e24d8449145628cc0198cfd11e23cf46848a7b004d015e03f800b14de2e9c0d98b530cde17845158a2911d61d4421789bd19ae116c22e86d90996121c00488d9020616544958333029d015600080070f12208403f86f3086a21ac5148cd70db20254265848711c6282c452801d00aa015c3e5409580164212048c001011f1f6c06440878932445a040ccd718ea100c7e58d3f0e263a3c1b88b9880ff4e74036c00109ee14b4062401d893600a2005c00b02fa05bc00e88d5090a05fc3a4831f0d36004200ec00b0836000400584f70a5a05ac87a801c8017001c0058bb900da23549838faf185230dc6308a9f00d22dac0398ba1069630142f3806480e700041aa83e71dea0164609406d82a2002e45288d5001601b404d8a2900fa335c253814080db001c035c2b30001016629986e10101002e00388a511aa01ac0c0939d00b22c5c68c886b146228a464e8cd700164aac63783cb172e15645cc406b8002235400383e700fe01cc036806b08f615cc07582991db608a439d80e5007613e45148cd7010e143c25f4087852a0c92041c0010a1e0cb2039c001000e235403f8c130abe2c5c4358a31193a074c37080730a0e4db4048857922960f5203fc00109ee14b403f8c130a661864931808180024544386822302d100e600085330a621c1401c407f800214b427b81d708f603c40cb861906b20f5a02cc0010a5a13dc3708ecb05fe10342ab805880fb29ac4a38b9a80e701bc3708507238501a6188800080731ac4044938a802b00041fe82d8800f0054003817d018205bc094819d0e8621ac5148cd71fa637fc01c86970fa20c8420d8047800213dc29684230a1e141ca34861525123e040444007a64200540038c1517862eb454393ad18c600a6257886b1b5e28a4519803319ae23c47e58027a23a00962cb8afa800f00540128a8b175e2f1488f8bfb18c621ac6d78007145200cc66b87c9005a1f3a012c0150d961d0c4358a2b146228a451989ef19fa327466b88f113e61f2457e848d004a09c40708029011e0b9c01380331779009600080150e8621ac5148cd70d9628c464e848d15fa28ac4f787c913e628cc478802501c213dc014808f05ce114c217866d21ea4d1c019c49b00c500a65df8449093601fc1554025800200543a1886b1452335c5188c9d15fa28ac4f787c913e61f1c5d48ba308e6002417384f708ba10bc33690f52681005600a846a8017002c5c8401593ea4f8406b80150f7a009446a8f42804f19dc22984f0804b00043a1886b145627bc4f980e10f7a13dc29690f511aa41ba00ac8d507fd002e253834b19ae31d476884a505160b144884007889221ac6d78a291466018c33a8cd711e21f247e98dff00fe3564271400386d2000600083d10002068400a811b0006001c000800b04ee159a005c8950129000e00a82bb00031794235939d0016001c04180011fda000c00a87ad014a09dc318921280174c840008fed0006001c014800b0dbe00cc012873f0ec22e3453b83430942049a012c025006600a4005845900023fb4003886b085e011c51588eb0cda13dc69287ad004e047406e4025806600a40128761171a2e94411826c80bf30dc54f8be317422ee43b081e480672254014800b08b200047f680030de6001c3888015152638645cd897d06862b0c09e896b12ee079c1348d850152265409180fc804b00a47178001112a1b0c00584591fda21ac0f588eb004a25f2014d39d0066001c43280011fda000c36f801500be00a41ae80d31f5e069c76280f7056e45744f285c307ba1612014c08300be00047f68003000e00540148069145618c410f80c919662f8a034c0011fda000c00380af0f5a2ee413b8bb080bf00047f68003000e00cc36f80150106011c39f80a30305011e005845900023fb4435842f145628a451986731a4a335c47887c5129201fc236807680674e7400380011fda000c00a84f7006604340c14033800e00047f6800300fa17f4024800b08b20054435842f145623ac69280af12922ecc5dc87c30f8a1eb44be900121ee24041a08424801700540008bc900161d845dd400b8002188c0008fed002a2f24019800b1716025c5e792f9000609dc003400b80023fb44358a2b015e002c5d140338002005400bc04903f1002e000886b1452335c001800701a601f45e7800b034e04ac07b869b06c9002e00a800126ed001e003815f002a06bc06380950bca002c00381b10686057c00a81af0002070c0d083b70092064c2f387bd002e28fc4b58977135236f41238f23077a103c7e486c90daa1b5c0ca854b0c6606540ff814b02be06bc0d087c30f8a1c3401980d10a42250c26085cf11f2011c2b04017800e02542f2800b034200040e18015035e057c0d883430092064c2f387bd029607440f783b70f8a0f9426b811b0f861b844518841128206542a580170daa) (q (ReplayFast.packedGroup 6 0x40238027002e013400980071f5e49740178cf30f5a060c5e48b6521720032023c789005d00fe2658076805f00040138013000e33cc0c1886b146623c45148c7519ae23ac5158017009a032408f82d907d61b0c02f802f011600b4201822f2276209c350802b01662e8a013c001000e077c00940178002001c00984f7002e009c0268cf3030621ac5158cfd055219b4019c0c50001009e00b84f7009a001c04086c300be000400384f70026020400b804d0dbe33cc01f830b0306009c435853114521ac466b8eb5045e154c3e886970f46343c39b870504e6011c16d83a90b41005e00084f7000e004c3b48055002e237c03880f10b1e1864298905700650136026939c81070e94000407d800211fc57a917080af1f0c3dc8c2a80a317d44038120809b004c021c0150191009e00084f715ea2c9c05b8618802f1da402a87f50d7e3dd47098fa514fa3c7439b4013875a001c0098027002e0c9c4358a2b19fa26041b1866f0086014472d8043000e218400b86e7009a051c0ac404d802e0c9c003886b1456009c67e89810086201c1b186e7009a00041f4835f27b10146001880706c61b9c60c809d010d013604384d88087005c193886b0026010c8254017a73a22fc9908027117e004c02b844b10d628a44108789000e1c44452804d00a21b0c00b404d90d628a466b804d145633f40ba93d280af000445f88210f12001c7f78771084e31a436180171472421406488a51c4643d200bc0070e22335c63a802d002e2ea2013d39d11aa009c0a380070dce015c430815880af2354193886b145231d466b80130f12015c00088d5004e051c003835507ce172497280ef0191009e9ce88c1000e009c46a832710d628a463a8cd700261e24017930b064e21ac5148cd722ea01f44a384a7005a29fa013c00110ca0d5486184bb201a202403785750f4a29f415c8111004d015e01780438f7a2a1c02b402f800e1c4461b80431765005e0498b90802700bc009801680bf017c5e7401380264e72021c0931735004e0038013009200bc193886b1452335c04180430129020e0008007007e479c27b86e707f607842968082805f00bc9ce404780020ac435887a10a0e1e8c023807106760ab405d8384808f0ac40ab941702b500be00088d5005e112c4358a2918ea335c00387f5009213dc040852d008e43d434b822f082900be003939d00021fd437387a10f460ac484f86b1016a00bc044825118823e9204ac0010dce00fc3d182b1163a1ac49c580f110de0222049c34b094e129416282f6802700041f3835500260c2c163408f99e60002045c41109a1021e8bb888d0f7a1e8c4568b9b053a0d2c0b040818a3e000203fc0030139010e3e882c8807f13dc373806f0b32010a009c00107ce0d54432830b097a10fc418929b216e096400984f9007e06fc1da406b90ca0fb202bd1770f7a251c60f405580021b7c88a403382b60a32003c00708d500c670d8bbc8013227c40f4007a73a032400080330012001c58b886b145231d40188c83071e4abc31884568067000404780318012001c09a886b145628a467e8c7506c619b402a84d90066000487a8601006101560048007026a21ac5158cfd06c6014633680c9008b00040778cdd21ea186c18485110a6d00ce3de829680631ef49574029a0de40fc31a8f56804f00041f482be800f2304003401190c6004200ec00104461ddc20082830e11004600083eb06aa044466e80ef043a122401880f7001718642988e6a801322fc003c00b001205f40b7831500a2002420d8001001205bc00580c1000e01ac0d282911aae320c190819b080629344bb91e300210026000800b000e01fc013800918522a7c5dc8bcf186e1d240f28daf174219bc5fa87db26650026013807f00122a2c5d78c23128e026a004c02700fe002c00386f30052002424d84af15262c5c00e400994de2ecc3a484af0f861f14251800880532e8c5398bc9128e3182013c00100fe002c003802718522ee45e7844900522e84361834b27ba2dac6ab8c310da613545fa8c83169a133c6024029979e00a45fa866f1b5e1cfc3a880a516d500a60008449153e2084379860516d61d441d18daf146228cc33886731a0e327447887db169a2f8c022808700522bec44f85f90bee23ea014c31905a609f2013c82100fe002c00380550d86009c5d78bc5172e11241a5802917d619bc79e84d511da28e44bf83a10f2a08ca014c00117b218c431e8b4319062d840738f46804f002c02a86c300fe001c014808b00ae1124013803310d6020451c89951e7a342453d8b8f17da4ee488e86730696292c15087e0804f0004045844910421bcc3c48d57004e0e8c5a88b5906963cf411f8a3880af0004003800b00fe0154361802901162e2402b8d571d1e2ec40498e8c811700045d18b8b177a0d2c2f093dd0fc22d546ab8bc68053000400580550d8601fc003808b012a00a4019886b0e7e020451c8d090cda495470682ca805300043798d57017221ac0148a3114d629dc5318d071a350256000808b000e025404b8c8326e102560008055171229bc045800b0d8601fc0038d5703662d4c05c8ba514524f741cd885b19ae211c424834d069e0e443f684cb158d022e000800b00aa1b0c0038ba317160d2c9ee8b55190641cc59b405580fe002c0038055175e0b3c0008bc50c0a) (ReplayFast.packedGroup 6 0x8ec032802304ea0d3447b893f0005006e66a8cfd00ba1e2460c8bc916ca308c5cd8bff03461f243e3804f04ca1b2c11d8a0f0e3e16cc2a687f100360bb417c81771145009e02b80f1003a0174005800700ea0fbc98580f30d36009c4358093063e28a43e88cd7208a0cdc014809e80af0074019805681eb00747a140f1803a001c03a80d101e103ce00e80f188be396201fc86b1452335c01f40ef85aa2ef453d8bef171e2d645f5845d04dd00260048db2815b002c3bf801d023e19bc33886730842223453d8bef171e2d641fc92a30f8a0c6c51988cb11e224e405640ed90ca03ac00e80d500b903ae26280b6803b22fc00e400188fe0002074c66100010106020800081cf263400040e58a2a0002071cd570001038625c800081bf0df400040dd825a000206dc7db00010366641800081af334400040d39ade000201bc037000103462818000819f0cd400040c78c020002062d2630001030e66e800081831c9c00040bf99ca0002044c089000102f6218800081771ac400040b9a2a2000205bc613000102d68df800081671bc400040afa1ea0002055d049000102a61398000814f474400040a5a1c20002051ce0d0001028677a8000813f2aa4000409d9ae2000204dcddf0001025e1f38000812b03c4000409381de0002045c3550001021e1bf80008007000c108407586ae0002033c46f0001017e238800080b70894000402f843a0002014c3eb000100762359321000e00bc00e802900b602e2014c007005e00a402dd39d00a3000436f8769222a03bc46f90e1025900a60268007005e0074379800b104201443bf886b146228a464e8cd70052060401e8ee504921a6c147403d80020d5c3708261237e2632014c00b0efe21ac5148c7519ae28c464e8029177a29ec5ac8bd1171e2fac01e84cb10e608ec8f48c93108e0d3c3e940298c6e00a2028c00104b600ba026c033273900f60508bbc8053000c4358a2919ae28ac4e48cfd137a23ac005811f000e10642f0866f0a523cf416a802909960b3401e828b08aa2bec08185950b1a181c17880ab01b500f64358a2b19fa0b345148cd709963cf416a85e10cde26f429489c9000e106425185650db2027a014c003145633f479e82d50bc219bc4de85291452335c4e488eb000e10645c58bc50052130c43986d900b61a8447d898b08c500462ce8010805f11ac9ce8001001600bc00380ef007a00041ab91cd075a11bc99c82af1fae46a42e181330a3a3be201ec00101de001c87a861b01ee41848ae83ac8067000429684f721e900be017939d006300041f5800706ae03bc0888cdd15522c7417091cd0c36418458783ac8053000c16a800708322ef45e28b8b138e178443986d9098605ec0b886a10c0e07dc03a88fa802300041ab81ed002200a2017c001000e0d5c019402989f20fcc07f85071421004600081ed056e44bc377831d21c1002e0008007256e4e72003c001000e0eec005802f0022127c07c835510c600c4014822325323b6c0c8812f05be00f405f8d5b080a013402887ad0c75014600092991db6064480183090a6a2cd2026c517000100a60088031009a00a2018c011005e001c0ce83e1033500460288007005e0dd40018007005e01443bf8031001602740084051800200c4641805f00a200bc003863727020f245c6405f80020acc0184051805e4d0c0034031805e001c028837500020144003802f00610146003802f010e017c033804d917e002a017c8c10017001c028802f00160dd2025c04d177901165e483df16c9009e013844d07be042a005c001000e0144017877f093e0eec077811119ba0b84244812f031a01148e88ebb01ee002a022c001000e0144017849f00631dfc088804519b900be01891970002001c028803101f20eec017822325323b6c62d80f1009602245e0812e805f001c0288031005e11341f08460806300040188cf3000e0144043805f005e019e2198067086610a43aa8cc880cf1ef426c40318002001c028808700be1b0c017843300ce0f241e18c83114e00c2043d39d00020d5428140718abe15e428c83d480a34e740008051000e0eec0438ef306aa3bd40388c13011601ac07b8d7081170004017868b0a6605a402c8e0d01ee186493183b880e301440038087005e01c407a83e30215021e00383bb00a23aec040c33d000101de31b902e80a301449ce405788be0e1a028c9b908f20002017c00711aa014401786c300ae1dfc07c805f0ee24d24000850301de180487a88510d62483430b866d19a214342228fe11d7d014600388d5077600bc028800106aa1dc4129922d244e477467481bd1a5601048d8407181860f8c0cd402f800e235401786c300e24d2400340718002017c02b80f90efe140c3008c8301de1ac487a920d0c2e19b46688445106e0b94903841680bf06741e481a480af0e2c5e7402f91aa001c0178051893e011c1ba404d87be2d62023c00119ba04443ed804589120112019c503273900be9ce800106aa0e9a013c19d07be030a005c00b026d005e2bc82ee800f001c23540138ed2015446f84f700e2163c0194007800600040138007002e012402680130dbe02746798051218e060c02b925d26ee12541a5886b089236bc0318a2b145228cc4c08c7511e211440b081c1161a3bec3228d15024a090c42089591fa1009e45f8017a73a))) (q (q (ReplayFast.packedGroup 6 0x495401b401f800206540a28091001d000e4608002801f004c000800e8007001c00080110236001c0098001004206c4001815f032a1d2c2b387d70576007c0f8823b18ae064a00fc001003d00860088001000e009408d4015812e022c05080be8007000400380110236001c009800102be06543a582bb0ace00840f88169019e00940d8823b03261674051801509f2000c07f4025800e000415d8195032601cc2a44021800e00040ca82bb003f01a40a240158002004c0d887d70ad60cbc7ae84a7149a25dc6de8d750739004e0038001035d001e000800707a100260008011031608542698a4a800f22fc0008015000e1da402a8193002623540e181950012159c00f81b11e1a29344bb8061030a03649068051078a119c663856a803f005432f8006802700540098006802b032445f8001006a005401988d5000e1fd401440158002004400c803311aa159c0e1814b0ad6112424d801503620cbc0c9869b22023c3477786cd0d9e1b4452587c91302026200ac8d5008d001e45f800107a2000401a8001002a001c3708195032618cc00d8184802b00040c983c1000215ac003856702be007c00a81c3093637fc5268a4b1b7a33f44c0801d0042064a00fc0010ad600940038567003e038c0f880150386126c0c9802d149a03244bb80db060500560008007032600040ca801500a50096000806d07a1008600080110032112437988210f12038c0f881950b6a211c6848451038205cc012400780020f440008007004223540af80350002064c2b3814b0d9600ac0f8803105462a82018c7d1019200a60498031239a1a2c03391a7055e02cc06180288063296c057402b80ea034406440078002001c01040298f4a0234276402181920004008802703e215ac46a81c30296159c08f80290326011c0c58ced0022006400081930bbe057c36585670f8e070c245856b003a1e2401083671dde34243f586a5147e290451c88e305ba0d444d9835312160e7c2b785250a15008600080110032057c2b387c70326122c3e48677113e008435286a311f5008600c80110002057c3a386cb0ace1f1c3e48677108226b40c985df003a1e247e98a4d1496180c4f88dbd05ba3f8c80a8353004215bc4874029802200040e1815f03e2122c24d844903620f14181808512ea25dc3f5898113322cbc72a402780020f44011c01d0192024c06380d1015e483405d8617106e035a003c007006900760008034803300040f7401180020682004c09500110036052805f00b1002e04e84f904b202d2004c0c50171001e008806700ea07b40ed8010800300040644003896a0ad4069400188d60004001801d064e023c0c140018006001c00087ad0032002400686df0036002c04190928017007400187bd0426002a00dc093003601bc02d80aa803703748e680de801b001c00e800300021ef400c800900160174985801b0061002e5fc800d01063012004c01900021f1400480030016007444a802b004e00a46b4869b0076023c3bf8c0d063e28ac01187df19fa0b3401f403b805200ac00e80318c5a3962014c02b004e006400087bd0012000c005811f17f22e44047872d254628a44758cd7005100ae00c80010012000c005801d023e001c03a809301a21dfc4358a2911d6335c12786e700521a6c55083650fa203dc6484029977e2d6c5c8846d0636128401540198032001c001886501d6010400087ad005203a484990bf21b23fd2014c01900021ef400e90891cb1009e005862280030024001800b003a001c03a8bc917fe03d404980d1008a21ac5148cd700322e6c7868c3710c2006c02e86df018203dc000802f0a6602aa00dc86100ea1b9c40385ac8033001c03a80d101b600c2004c00900ae00cc00e800b0032006c6068a2b11d228cc4788cfd0efe001c0248003023e1f0c3e28023004e2f3c24e8faf059a0c6c06680d5119602940cc81631272026c0e58694804f002c00e80490066006c00c877f181a0024011862d0012007400580330032006c6068a2919ae000c0038bbf001a2e44250846d01aa066424840238f8a1f0c4748a2919ae2ef45f28bf5171e128423684cd08e6018c12b401b800e000c03a802900822194075801b013a03a427c802f014e096451d8087281a10ac038401b800e03b400140198006023c019801d1cb201dc004c01d00663d0a001c003003a2c5a001c00b003a047c00d802300061dfc6068a2b146233f468388e901ea1f0c3e2807900320a2431182cf0c6e0b3400440198016007400d80030efe008c00c80ad085e30345188d07023e2f9431880ee8033008c00e800b0036000c606877f009203d403c93070016007400c862d17222efc5fd84a1095d00664748b8f17ca2fac7f381a88007008c00d8003000e00a407080e90b16013407a87c5004e00646f7807b0b7a3972013c02723a6002c1ba802701ea002c00e803b266e28ac5148cfd19ae23a40a089af0c45009e07a800b00962f945f58bf50d361f5c18f40238036000c00e800701b605a401187ad1dca00f4067868080470074825401b800603649ce4003803a001c03a805d01e2009c00180291bde131c43183b3016e203c8228e5d0dda39aa001c027112a015c078800b003a047c3bf830f145628c45148a331a0e327463a88f119aa006c3de87c526462f0c5fc8b95182a2d7c2f386311b66) (ReplayFast.packedGroup 3 0x39c11b80b48017000c00780150016007c03a80d5217e058c0668017014a46a489782af09f2003200ac003001e0054010c07f010500560098011003200042b5800f004e07c42b3801503620cbc253801f03860f14224831b1b5a063c1748999132e265414e897719fa260466b91e9161a3fdc72a828b058a03ec118814301620bcc05e839f031603dc27e80bb0112032a00fc00107a2010c0074015800e07e400080271d7606540a28003012e003c040801500d600e403e401b8006219464280e4801b16742044003800206540a280110002001c08d80010022001c00786e1003e000c0118279003600340b48209017e)) (q (ReplayFast.packedGroup 2 0x292c52989c911e205dc778800d0316002433787c30fa2436414f88cb000a0664495834f029d003600180010026159c00f81c3000e0b0401383c503e20c6c0c9800b03623c3452988f109c6111400a8075001e1b9c054819500b600bc03080e70d020612003c00107a2000c0038865002a01d400786e70036) (ReplayFast.packedGroup 1 0x74001800f0042000400880030032004c00a8419001e1bcc01381f10dce159c00f81c30636064c005869b000e06c416083c51e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h112 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3792,Z847,Z847⟩,⟨Z1415,(R Z4129 u107 107),Z1415,Z1415⟩,Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3117 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,(R Z3920 u107 107),Z981,Z981⟩,Z1523,(R u112 Z2358 112)⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u71 Z1146 71),Z3990,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),Z2571⟩,⟨⟨Z656,Z3591,Z656,Z656⟩,⟨(R Z1318 u122 122),Z4059,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,(R Z2696 u100 100)⟩⟩,⟨⟨⟨Z35,Z2859,Z35,Z35⟩,⟨Z884,Z3835,Z884,Z884⟩,⟨Z1452,Z4153,Z1452,Z1452⟩,(R u44 Z2177 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z3938,Z1022,Z1022⟩,Z1541,Z2398⟩,⟨⟨Z528,Z3424,Z528,Z528⟩,⟨Z1187,Z4008,Z1187,Z1187⟩,Z1693,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3623,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1353,Z4076,Z1353,Z1353⟩,(R u70 Z1949 70),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2924 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3877,Z916,Z916⟩,(R Z1479 u125 125),Z2276⟩,⟨⟨(R u65 Z405 65),(R u128 (R u112 Z3300 112) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R Z3956 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1569,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R Z579 u108 108),Z3491,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1216,Z4025,Z1216,Z1216⟩,Z1747,Z2648⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1378,Z4093,Z1378,Z1378⟩,(R u71 Z1999 71),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3036 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3904,Z948,Z948⟩,Z1500,Z2320⟩,⟨⟨Z450,Z3321,Z450,Z450⟩,⟨(R u70 Z1100 70),Z3974,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1601,(R u121 Z2519 121)⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨(R u121 Z1258 121),Z4042,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1822,Z2664⟩,⟨⟨(R u1 Z798 1),Z3763,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1394,(R Z4111 u100 100),Z1394,Z1394⟩,(R u57 Z2070 57),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2844,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3816,Z858,Z858⟩,⟨Z1419,Z4134,Z1419,Z1419⟩,Z2148⟩,⟨⟨(R u71 Z308 71),(R u57 Z3124 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3926,Z990,Z990⟩,Z1529,Z2362⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,⟨(R u71 Z1153 71),Z3994,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1659 1),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3598,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,(R Z1904 u69 69),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2871 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3858,Z894,Z894⟩,⟨Z1456,Z4157,Z1456,Z1456⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3246 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3944,Z1034,Z1034⟩,Z1549,(R u112 Z2410 112)⟩,⟨⟨(R u44 Z540 44),Z3445,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1193,Z4012,Z1193,Z1193⟩,Z1715,Z2626⟩,⟨⟨(R u7 Z703 7),Z3654,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1366,(R Z4080 u107 107),Z1366,Z1366⟩,(R u7 Z1965 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z163,(R u57 Z2928 57),Z163,Z163⟩,⟨Z925,Z3881,Z925,Z925⟩,Z1485,Z2297⟩,⟨⟨(R u65 Z412 65),(R u128 (R u112 Z3304 112) 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1065 6),(R Z3960 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1575,Z2488⟩,⟨⟨Z593,Z3501,Z593,Z593⟩,⟨(R u57 Z1226 57),Z4029,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1752,Z2652⟩,⟨⟨Z751,Z3722,Z751,Z751⟩,⟨Z1382,Z4098,Z1382,Z1382⟩,(R u71 Z2004 71),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3052,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3908,Z952,Z952⟩,Z1509,(R Z2327 u125 125)⟩,⟨⟨Z457,Z3331,Z457,Z457⟩,⟨(R u7 Z1116 7),Z3978,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1612 u64 64),(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3564,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,Z1863,Z2674⟩,⟨⟨(R u1 Z808 1),Z3773,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1403,Z4116,Z1403,Z1403⟩,(R u57 Z2078 57),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3825,Z870,Z870⟩,⟨Z1423,Z4138,Z1423,Z1423⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 Z312 71),(R u128 Z3200 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z3930,Z996,Z996⟩,Z1533,Z2372⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,(R u65 Z1675 65),Z2594⟩,⟨⟨(R u70 Z676 70),Z3610,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1336,(R Z4067 u107 107),Z1336,Z1336⟩,(R u6 Z1920 6),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2892,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3862,Z898,Z898⟩,⟨Z1462,Z4161,Z1462,Z1462⟩,(R u44 Z2231 44)⟩,⟨⟨(R u1 Z379 1),Z3257,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3948,Z1041,Z1041⟩,Z1555,(R u112 Z2418 112)⟩,⟨⟨Z555,Z3462,Z555,Z555⟩,⟨Z1200,Z4016,Z1200,Z1200⟩,Z1727,Z2639⟩,⟨⟨(R u71 Z714 71),Z3668,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1370,Z4085,Z1370,Z1370⟩,(R u7 Z1976 7),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2938 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3885,Z931,Z931⟩,Z1490,Z2302⟩,⟨⟨Z427,(R u128 Z3308 128),Z427,Z427⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3966,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1581,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z4033,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1784,Z2656⟩,⟨⟨(R u112 Z775 112),Z3737,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1386,(R Z4102 u100 100),Z1386,Z1386⟩,Z2023,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3087,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z966,Z3912,Z966,Z966⟩,Z1513,Z2337⟩,⟨⟨Z466,Z3339,Z466,Z466⟩,⟨(R u7 Z1124 7),Z3982,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1618,Z2537⟩,⟨⟨(R u6 Z641 6),Z3570,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1294 u58 58),Z4050,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2680⟩,⟨⟨(R u65 Z826 65),Z3778,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,(R u121 Z2096 121),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3829,Z876,Z876⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3232 u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3934,Z1002,Z1002⟩,Z1537,Z2393⟩,⟨⟨(R Z524 u107 107),Z3412,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1174,Z4004,Z1174,Z1174⟩,(R u65 Z1682 65),Z2613⟩,⟨⟨Z686,Z3616,Z686,Z686⟩,⟨(R Z1346 u59 59),Z4072,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3873,Z905,Z905⟩,⟨Z1471,Z4165,Z1471,Z1471⟩,(R u44 Z2238 44)⟩,⟨⟨(R u65 Z396 65),(R u128 (R u112 Z3293 112) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1564,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R Z575 u108 108),Z3472,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1212,(R Z4020 u100 100),Z1212,Z1212⟩,(R Z1743 u100 100),Z2644⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1374,Z4089,Z1374,Z1374⟩,(R u71 Z1988 71),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3900,Z939,Z939⟩,Z1494,Z2311⟩,⟨⟨Z440,Z3317,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3970,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1585,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨(R u121 Z1251 121),Z4037,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1803,Z2660⟩,⟨⟨(R u112 Z784 112),Z3749,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1390,(R Z4107 u100 100),Z1390,Z1390⟩,(R u112 Z2051 112),Z2812⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z3110 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z975,(R Z3916 u100 100),Z975,Z975⟩,Z1518,(R Z2351 u48 48)⟩,⟨⟨Z473,Z3357,Z473,Z473⟩,⟨(R u7 Z1130 7),Z3986,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u128 Z1629 128),(R u54 Z2548 54)⟩,⟨⟨(R u6 Z648 6),Z3577,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1307,Z4054,Z1307,Z1307⟩,Z1884,Z2688⟩,⟨⟨(R u65 Z835 65),Z3786,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1411,(R Z4125 u107 107),Z1411,Z1411⟩,(R u121 Z2109 121),Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3803,Z849,Z849⟩,⟨Z1416,(R Z4130 u107 107),Z1416,Z1416⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z301 71),(R u57 Z3118 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z3921,Z984,Z984⟩,Z1525,(R u112 Z2359 112)⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u71 Z1148 71),(R Z3991 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1650 1),Z2577⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),Z4060,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1895,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z2860 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3837,Z886,Z886⟩,⟨Z1453,Z4154,Z1453,Z1453⟩,(R u44 Z2179 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3237 u59 59),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z3941,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1543,Z2399⟩,⟨⟨(R u44 Z531 44),Z3425,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1189,Z4009,Z1189,Z1189⟩,Z1696,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3627,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1355,Z4077,Z1355,Z1355⟩,(R Z1952 u118 118),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2925 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3878,Z919,Z919⟩,(R Z1480 u125 125),Z2280⟩,⟨⟨(R u65 Z408 65),(R u128 Z3301 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,Z1571,(R u112 Z2476 112)⟩,⟨⟨Z580,Z3495,Z580,Z580⟩,⟨(R u57 Z1220 57),Z4026,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1748,Z2649⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1379,Z4095,Z1379,Z1379⟩,(R u71 Z2000 71),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3038 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z3905,Z949,Z949⟩,Z1502,(R Z2323 u125 125)⟩,⟨⟨Z451,Z3323,Z451,Z451⟩,⟨(R Z1105 u118 118),Z3975,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1609 u64 64),(R u121 Z2522 121)⟩,⟨⟨Z622,Z3546,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4043,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,Z2665⟩,⟨⟨(R u1 Z802 1),Z3765,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1395,(R Z4112 u100 100),Z1395,Z1395⟩,(R u57 Z2072 57),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2845,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3817,Z860,Z860⟩,⟨Z1420,Z4135,Z1420,Z1420⟩,Z2150⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3927,Z992,Z992⟩,Z1530,(R u112 Z2366 112)⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,⟨(R u71 Z1155 71),(R Z3995 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1661,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3599,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1327,Z4064,Z1327,Z1327⟩,Z1905,(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u54 Z2875 54),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3859,Z895,Z895⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,(R u44 Z2225 44)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3247 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3945,Z1035,Z1035⟩,Z1550,(R u112 Z2411 112)⟩,⟨⟨(R u44 Z542 44),Z3446,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1194,Z4013,Z1194,Z1194⟩,Z1716,Z2627⟩,⟨⟨(R u7 Z704 7),Z3658,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1367,Z4081,Z1367,Z1367⟩,(R u7 Z1967 7),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z926,Z3882,Z926,Z926⟩,Z1486,Z2299⟩,⟨⟨Z417,(R u128 Z3305 128),Z417,Z417⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3961,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1576,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,⟨(R u57 Z1229 57),Z4030,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1754,Z2653⟩,⟨⟨(R Z761 u48 48),Z3730,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1383,Z4099,Z1383,Z1383⟩,Z2005,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3909,Z953,Z953⟩,Z1510,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3333,Z459,Z459⟩,⟨(R u7 Z1118 7),Z3979,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1613 u64 64),(R u121 Z2529 121)⟩,⟨⟨Z633,Z3566,Z633,Z633⟩,⟨(R Z1291 u58 58),Z4047,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,Z2675⟩,⟨⟨(R u1 Z811 1),Z3774,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1404,Z4117,Z1404,Z1404⟩,(R u57 Z2080 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3826,Z872,Z872⟩,⟨Z1424,Z4139,Z1424,Z1424⟩,(R Z2165 u108 108)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3931,Z998,Z998⟩,Z1534,Z2374⟩,⟨⟨Z506,Z3405,Z506,Z506⟩,⟨Z1168,Z4001,Z1168,Z1168⟩,(R u65 Z1676 65),Z2601⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1339,Z4068,Z1339,Z1339⟩,(R u54 (R u6 Z1921 6) 54),Z2712⟩⟩,⟨⟨⟨Z88,(R u128 Z2893 128),Z88,Z88⟩,⟨Z900,Z3864,Z900,Z900⟩,⟨Z1465,Z4162,Z1465,Z1465⟩,(R u44 Z2232 44)⟩,⟨⟨(R u1 Z383 1),(R Z3263 u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3949,Z1043,Z1043⟩,Z1561,Z2422⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,⟨Z1202,Z4017,Z1202,Z1202⟩,Z1736,Z2641⟩,⟨⟨(R u71 Z717 71),Z3670,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1371,Z4086,Z1371,Z1371⟩,(R u7 Z1977 7),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2942 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3886,Z933,Z933⟩,Z1491,Z2304⟩,⟨⟨Z431,(R u128 (R u112 Z3309 112) 128),Z431,Z431⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3967,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1582,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3512,Z607,Z607⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1794 u100 100) u107 107),Z2657⟩,⟨⟨Z777,Z3739,Z777,Z777⟩,⟨Z1387,(R (R Z4103 u100 100) u107 107),Z1387,Z1387⟩,(R Z2033 u48 48),Z2807⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3096 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3913,Z972,Z972⟩,Z1514,Z2339⟩,⟨⟨Z468,Z3341,Z468,Z468⟩,⟨(R u7 Z1126 7),Z3983,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u128 Z1620 128),Z2541⟩,⟨⟨(R u6 Z642 6),Z3572,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1295 u58 58),(R Z4051 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2682⟩,⟨⟨(R u65 Z828 65),Z3780,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,(R u121 Z2098 121),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3830,Z878,Z878⟩,⟨Z1440,Z4150,Z1440,Z1440⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3935,Z1003,Z1003⟩,Z1538,Z2394⟩,⟨⟨(R Z525 u107 107),Z3413,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1181,Z4005,Z1181,Z1181⟩,(R u65 Z1684 65),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3617,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1347 u59 59),Z4073,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z2905 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3874,Z907,Z907⟩,⟨(R Z1476 u125 125),Z4166,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2239 44)⟩,⟨⟨(R u65 Z399 65),(R u128 Z3295 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3953,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1565,(R u112 Z2465 112)⟩,⟨⟨(R Z576 u108 108),Z3473,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1213,Z4021,Z1213,Z1213⟩,Z1744,Z2645⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1375,(R Z4090 u100 100),Z1375,Z1375⟩,(R u71 Z1991 71),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3026 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3901,Z942,Z942⟩,Z1496,Z2313⟩,⟨⟨Z442,Z3318,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3971,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1586,(R u57 Z2506 57)⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨(R u121 Z1252 121),(R Z4038 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u44 Z1804 44),Z2661⟩,⟨⟨Z786,Z3752,Z786,Z786⟩,⟨Z1391,(R Z4108 u100 100),Z1391,Z1391⟩,(R Z2060 u100 100),Z2813⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3111 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z976,Z3917,Z976,Z976⟩,Z1519,(R Z2355 u48 48)⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨(R u71 Z1139 71),Z3987,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1634,(R u54 Z2554 54)⟩,⟨⟨(R u6 Z650 6),Z3579,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1309,Z4056,Z1309,Z1309⟩,Z1886,Z2691⟩,⟨⟨(R u65 Z837 65),Z3787,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1412,(R Z4126 u107 107),Z1412,Z1412⟩,(R Z2112 u107 107),Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3810,Z854,Z854⟩,⟨Z1417,(R Z4131 u107 107),Z1417,Z1417⟩,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z302 71),(R u57 Z3122 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3922,Z986,Z986⟩,Z1526,Z2360⟩,⟨⟨Z484,Z3380,Z484,Z484⟩,⟨(R u71 Z1150 71),(R Z3992 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨(R u70 Z664 70),Z3595,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1900 u69 69),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2862 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3839,Z889,Z889⟩,⟨Z1454,Z4155,Z1454,Z1454⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3244 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1544,Z2401⟩,⟨⟨(R u44 Z534 44),Z3441,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1190,Z4010,Z1190,Z1190⟩,Z1701,Z2624⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1357,(R Z4078 u100 100),Z1357,Z1357⟩,Z1958,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z921,Z3879,Z921,Z921⟩,Z1481,Z2283⟩,⟨⟨(R u65 Z409 65),(R u128 (R u112 Z3302 112) 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z3958,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1572,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z583,Z3498,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1749,Z2650⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1380,Z4096,Z1380,Z1380⟩,(R u71 Z2002 71),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3040 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3906,Z950,Z950⟩,Z1505,(R Z2325 u125 125)⟩,⟨⟨Z453,Z3325,Z453,Z453⟩,⟨Z1110,Z3976,Z1110,Z1110⟩,(R Z1610 u64 64),(R u121 Z2523 121)⟩,⟨⟨Z625,Z3550,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4044,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1857,Z2666⟩,⟨⟨(R u1 Z804 1),Z3767,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1400,(R Z4113 u107 107),Z1400,Z1400⟩,(R u57 Z2074 57),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3823,Z863,Z863⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,Z2152⟩,⟨⟨(R u71 Z310 71),(R u54 Z3178 54),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3928,Z993,Z993⟩,Z1531,(R u112 Z2367 112)⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,⟨(R u71 Z1156 71),(R Z3996 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1670 65),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1330,(R Z4065 u100 100),Z1330,Z1330⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3860,Z896,Z896⟩,⟨Z1459,Z4159,Z1459,Z1459⟩,(R u44 Z2226 44)⟩,⟨⟨(R u1 Z376 1),Z3255,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3946,Z1037,Z1037⟩,Z1552,(R u112 Z2412 112)⟩,⟨⟨(R u44 Z543 44),Z3447,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1196,Z4014,Z1196,Z1196⟩,Z1724,Z2629⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1368,Z4083,Z1368,Z1368⟩,(R u7 Z1968 7),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u121 Z2936 121),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,Z3883,Z928,Z928⟩,Z1487,Z2300⟩,⟨⟨Z421,(R u128 (R u112 Z3306 112) 128),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3962,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1578,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3508,Z599,Z599⟩,⟨(R u57 Z1231 57),Z4031,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1760,Z2654⟩,⟨⟨(R u112 Z769 112),Z3733,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1384,Z4100,Z1384,Z1384⟩,Z2011,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3083 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3910,Z962,Z962⟩,Z1511,Z2329⟩,⟨⟨Z460,Z3335,Z460,Z460⟩,⟨(R u7 Z1120 7),Z3980,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1614,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z635 6),Z3568,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1292 u58 58),Z4048,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1875 u5 5),Z2677⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1405,Z4118,Z1405,Z1405⟩,(R u57 Z2081 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2853,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3827,Z873,Z873⟩,⟨Z1426,Z4147,Z1426,Z1426⟩,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3932,Z1000,Z1000⟩,Z1535,Z2380⟩,⟨⟨Z512,Z3408,Z512,Z512⟩,⟨Z1170,Z4002,Z1170,Z1170⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨(R u70 Z679 70),Z3614,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1344 u59 59),Z4070,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u54 (R u6 Z1924 6) 54),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z2902 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3866,Z902,Z902⟩,⟨Z1466,Z4163,Z1466,Z1466⟩,(R u44 Z2233 44)⟩,⟨⟨(R u1 Z386 1),(R u128 Z3291 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3950,Z1045,Z1045⟩,Z1562,Z2424⟩,⟨⟨Z559,Z3470,Z559,Z559⟩,⟨Z1207,Z4018,Z1207,Z1207⟩,(R Z1741 u100 100),Z2642⟩,⟨⟨(R u71 Z720 71),Z3684,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1372,Z4087,Z1372,Z1372⟩,(R u7 Z1978 7),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2943 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3896,Z935,Z935⟩,Z1492,Z2307⟩,⟨⟨Z433,(R u128 (R u112 Z3310 112) 128),Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3968,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1583,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3514,Z609,Z609⟩,⟨(R u121 Z1246 121),Z4035,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R Z1796 u100 100) u107 107),Z2658⟩,⟨⟨(R u112 Z778 112),Z3742,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1388,(R Z4104 u100 100),Z1388,Z1388⟩,(R u112 Z2039 112),Z2808⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3102 u108 108) u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z973,Z3914,Z973,Z973⟩,Z1516,Z2346⟩,⟨⟨Z469,Z3351,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3984,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u128 Z1623 128),(R u54 Z2542 54)⟩,⟨⟨(R u6 Z644 6),Z3574,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1301,Z4052,Z1301,Z1301⟩,Z1881,Z2684⟩,⟨⟨(R u65 Z830 65),Z3783,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1409,Z4122,Z1409,Z1409⟩,(R u121 Z2100 121),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2857,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3832,Z880,Z880⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R u44 Z2171 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3936,Z1004,Z1004⟩,Z1539,Z2395⟩,⟨⟨(R Z526 u107 107),Z3415,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1184,Z4006,Z1184,Z1184⟩,(R u65 Z1685 65),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3619,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1348 u59 59),Z4074,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2908 u118 118),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3875,Z911,Z911⟩,⟨(R Z1477 u125 125),Z4167,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2243 44)⟩,⟨⟨(R u65 Z402 65),(R u128 (R u112 Z3296 112) 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z3954,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1566,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R Z577 u108 108),Z3488,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1214,(R Z4022 u107 107),Z1214,Z1214⟩,(R Z1745 u100 100),Z2646⟩,⟨⟨(R u71 Z729 71),Z3708,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1376,Z4091,Z1376,Z1376⟩,(R u71 Z1994 71),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z3027 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3902,Z945,Z945⟩,Z1497,Z2315⟩,⟨⟨Z443,Z3319,Z443,Z443⟩,⟨(R u70 Z1095 70),Z3972,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1587,Z2511⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨(R u121 Z1255 121),Z4039,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1806,Z2662⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,⟨Z1392,(R Z4109 u100 100),Z1392,Z1392⟩,Z2064,Z2814⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z3112 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z977,Z3918,Z977,Z977⟩,Z1520,(R u112 Z2356 112)⟩,⟨⟨Z477,Z3373,Z477,Z477⟩,⟨(R u71 Z1142 71),Z3988,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3582,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,Z1889,(R Z2694 u100 100)⟩,⟨⟨Z840,Z3789,Z840,Z840⟩,⟨Z1413,(R Z4127 u107 107),Z1413,Z1413⟩,Z2117,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2843,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3811,Z856,Z856⟩,⟨Z1418,Z4133,Z1418,Z1418⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z303 71),(R u57 Z3123 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3925,Z987,Z987⟩,Z1528,Z2361⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,⟨(R u71 Z1152 71),Z3993,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1656 1),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2863 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3854,Z892,Z892⟩,⟨Z1455,Z4156,Z1455,Z1455⟩,Z2185⟩,⟨⟨Z368,(R u128 Z3245 128),Z368,Z368⟩,⟨Z1032,Z3943,Z1032,Z1032⟩,Z1547,(R Z2404 u48 48)⟩,⟨⟨Z538,Z3443,Z538,Z538⟩,⟨Z1191,Z4011,Z1191,Z1191⟩,Z1710,Z2625⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,Z4079,Z1365,Z1365⟩,(R u7 Z1962 7),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z2927 57),Z162,Z162⟩,⟨Z924,Z3880,Z924,Z924⟩,Z1482,Z2289⟩,⟨⟨(R u65 Z411 65),(R u128 Z3303 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),(R Z3959 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1573,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4028,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1751,Z2651⟩,⟨⟨Z745,Z3721,Z745,Z745⟩,⟨Z1381,Z4097,Z1381,Z1381⟩,(R u71 Z2003 71),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3050 u107 107),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3907,Z951,Z951⟩,Z1508,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨(R u7 Z1113 7),Z3977,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1611 u64 64),(R u121 Z2525 121)⟩,⟨⟨(R Z627 u69 69),Z3563,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4045,Z1263,Z1263⟩,Z1860,Z2667⟩,⟨⟨(R u1 Z806 1),Z3771,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1402,Z4114,Z1402,Z1402⟩,(R u57 Z2076 57),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3824,Z868,Z868⟩,⟨Z1422,Z4137,Z1422,Z1422⟩,Z2161⟩,⟨⟨(R u71 Z311 71),(R (R Z3181 u58 58) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z3929,Z995,Z995⟩,Z1532,(R u112 Z2368 112)⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,(R u65 Z1673 65),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3608,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1333,Z4066,Z1333,Z1333⟩,(R u6 Z1918 6),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z2890 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3861,Z897,Z897⟩,⟨Z1460,Z4160,Z1460,Z1460⟩,(R u44 Z2227 44)⟩,⟨⟨(R u1 Z377 1),Z3256,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z3947,Z1039,Z1039⟩,Z1553,(R u112 Z2416 112)⟩,⟨⟨Z554,Z3456,Z554,Z554⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,Z1725,Z2630⟩,⟨⟨Z709,Z3663,Z709,Z709⟩,⟨Z1369,Z4084,Z1369,Z1369⟩,(R u7 Z1974 7),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2937 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3884,Z929,Z929⟩,Z1488,Z2301⟩,⟨⟨Z424,(R u128 (R u112 Z3307 112) 128),Z424,Z424⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1579,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1232 57),Z4032,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1763,Z2655⟩,⟨⟨(R u112 Z772 112),Z3735,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1385,Z4101,Z1385,Z1385⟩,Z2017,(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3085 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z3911,Z964,Z964⟩,Z1512,Z2335⟩,⟨⟨Z463,Z3337,Z463,Z463⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u128 Z1617 128),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z638 6),Z3569,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1293 u58 58),Z4049,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1876 u5 5),Z2678⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1406,Z4119,Z1406,Z1406⟩,(R u57 Z2083 57),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3828,Z875,Z875⟩,⟨Z1427,Z4148,Z1427,Z1427⟩,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3933,Z1001,Z1001⟩,Z1536,Z2382⟩,⟨⟨(R Z522 u107 107),Z3410,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1172,Z4003,Z1172,Z1172⟩,(R u65 Z1681 65),Z2610⟩,⟨⟨Z682,Z3615,Z682,Z682⟩,⟨(R Z1345 u59 59),Z4071,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u54 (R u6 Z1925 6) 54),Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z2903 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3868,Z903,Z903⟩,⟨Z1468,Z4164,Z1468,Z1468⟩,(R u44 Z2237 44)⟩,⟨⟨Z391,(R u128 Z3292 128),Z391,Z391⟩,⟨Z1048,Z3951,Z1048,Z1048⟩,Z1563,(R Z2434 u107 107)⟩,⟨⟨Z574,Z3471,Z574,Z574⟩,⟨Z1210,Z4019,Z1210,Z1210⟩,(R Z1742 u100 100),Z2643⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1373,Z4088,Z1373,Z1373⟩,Z1979,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2944 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z937,Z3897,Z937,Z937⟩,Z1493,Z2309⟩,⟨⟨Z437,(R u128 Z3312 128),Z437,Z437⟩,⟨(R u70 Z1086 70),Z3969,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1584,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨(R u121 Z1249 121),(R Z4036 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1797 u100 100) u107 107),Z2659⟩,⟨⟨(R u112 Z781 112),Z3746,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1389,(R Z4106 u100 100),Z1389,Z1389⟩,(R u112 Z2045 112),Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3106 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z974,(R Z3915 u100 100),Z974,Z974⟩,Z1517,Z2348⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3985,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u128 Z1626 128),Z2545⟩,⟨⟨(R u6 Z647 6),Z3575,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,(R Z4053 u107 107),Z1306,Z1306⟩,Z1883,Z2686⟩,⟨⟨(R u65 Z832 65),Z3784,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1410,(R Z4123 u107 107),Z1410,Z1410⟩,(R u121 Z2107 121),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3833,Z882,Z882⟩,⟨Z1451,Z4152,Z1451,Z1451⟩,(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3235 u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z3937,Z1019,Z1019⟩,Z1540,Z2396⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,⟨Z1186,Z4007,Z1186,Z1186⟩,Z1687,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3620,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1350,Z4075,Z1350,Z1350⟩,(R u70 Z1944 70),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3876,Z913,Z913⟩,(R Z1478 u125 125),(R (R u44 Z2249 44) u48 48)⟩,⟨⟨(R u65 Z403 65),(R u128 (R u112 Z3298 112) 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1055 u69 69),(R Z3955 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1567,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R Z578 u108 108),Z3489,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1215,Z4023,Z1215,Z1215⟩,Z1746,Z2647⟩,⟨⟨(R u71 Z730 71),Z3710,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1377,(R Z4092 u107 107),Z1377,Z1377⟩,(R u71 Z1997 71),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3029 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3903,Z947,Z947⟩,Z1499,Z2317⟩,⟨⟨Z448,Z3320,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1589,(R u121 Z2516 121)⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨(R u121 Z1257 121),Z4041,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u44 Z1810 44),Z2663⟩,⟨⟨(R u1 Z795 1),Z3757,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1393,(R Z4110 u100 100),Z1393,Z1393⟩,(R u57 Z2067 57),Z2815⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3116 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,(R Z3919 u107 107),Z979,Z979⟩,Z1522,(R u112 Z2357 112)⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨(R u71 Z1144 71),Z3989,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),Z2570⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1317 u122 122),Z4058,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1890,Z2695⟩,⟨⟨Z845,Z3791,Z845,Z845⟩,⟨Z1414,(R Z4128 u107 107),Z1414,Z1414⟩,(R u44 Z2118 44),Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
