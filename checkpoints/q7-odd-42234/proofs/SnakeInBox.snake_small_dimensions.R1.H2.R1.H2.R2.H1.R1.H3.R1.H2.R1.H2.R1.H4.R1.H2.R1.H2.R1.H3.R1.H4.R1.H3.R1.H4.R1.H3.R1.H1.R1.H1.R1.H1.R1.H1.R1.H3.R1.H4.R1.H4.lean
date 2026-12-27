import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203706269886) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 1576329145188204574)) (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 1062977070778040484)) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (lf 1466515) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 14899789974) (lf 141303419363565))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 783718705347707014) (lf 15301640209) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624729795) (lf 17114587295)) (node (node (lf 663569) (lf 3195187) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 88520954912905) (lf 3408231) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 14027432137) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 12765570287955625001034) (lf 811091))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 13355938164705535475754)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 1728707) (lf 69826572574799)) (node (node (lf 6644097059) (lf 16912449541) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 999919527894007962) (lf 2072701))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 12027628456416746422278) (lf 55531981545509)) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833321) (lf 136355146301546) (lf 132503030833321) (lf 132503030833321)) (lf 15906611405) (lf 62129722712165)) (node (node (lf 6241394717) (lf 3473785) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 55528894275619) (lf 14227767303) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 139103053766869) (lf 1153060608667254972)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 14967070879)) (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 56631493189671)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 31339638579237) (lf 16040714439) (lf 139104396091627)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 8120868889) (lf 141303419363537))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 15704342545) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15235375299) (lf 17248805073)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 1117024664621449416)) (node (node (lf 828746454143238280) (lf 3359083) (lf 828746454143238280) (lf 828746454143238280)) (lf 846776247694688404) (lf 8855378520966094717072) (lf 9298240007368016167084)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 122610379350227) (lf 1859795))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 15301656676) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 1744981) (lf 61030076833839)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 51133398294557) (lf 208915598639164))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 927851487757353094) (lf 1603336999258325028)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 68726792478821)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 120960574963860) (lf 1144046262788145326)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 12819325087) (lf 14832804045) (lf 210015244632126)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 17114587343)) (node (node (lf 1433759) (lf 3260715) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782372) (lf 62127843434573) (lf 130307900350669)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 52233044189259) (lf 141303419314385))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 16643981329) (lf 97318121824421) (lf 97318121824421)) (lf 55531042021443) (lf 140752388325584)) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 1117024664621220008)) (node (node (lf 32437673631771) (lf 3506539) (lf 32437673631771) (lf 32437673631771)) (lf 12819308711) (lf 5704933395) (lf 1957999)) (node (node (lf 10805813401) (lf 835589) (lf 10805813401) (lf 10805813401)) (lf 4094074909) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 136349643374616) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 15772459235)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703087) (lf 138553766936676) (lf 7583703087) (lf 7583703087)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 51132995624981) (lf 69826438291503)) (node (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 68725718556701) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 109963242962996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5436416069) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 6375989323) (lf 68726792478765)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 14967005383) (lf 62129856946225)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 17114325167) (lf 16980353181) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 14227767313) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 14967070879)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 84626873552489231146975240) (lf 3457381) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608667668) (lf 14027448525) (lf 139104396091621)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 52232909905995) (lf 8892402629997261095088))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 17046683665) (lf 97318121808009) (lf 97318121808009)) (lf 97926090784102505085681668) (lf 140752388227232)) (node (node (lf 10403094675) (lf 3506491) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 59930565173323)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 12819161239) (lf 14698586323) (lf 62129856929839)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 8191345281055680184474) (lf 140754200363192))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 15772442787)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703081) (lf 16643981414) (lf 7583703081) (lf 7583703081)) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 5704818709) (lf 132507192090799)) (node (node (lf 8338730055520019054755) (lf 12482723847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 14832853197) (lf 140754468831452))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 12080431156) (lf 4094009387) (lf 4094009387)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 14027448523) (lf 68727060930637)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 14899888326) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 16643981319) (lf 125906229436579) (lf 125906229436579)) (lf 4228259873) (lf 1826911) (lf 140754603065566))))) (node (node (node (node (node (lf 286727) (lf 141304359002361) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 1827035)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 128106595131529) (lf 1044961022799544484)) (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (lf 12550824099) (lf 14966972619) (lf 110016824881924623630434348)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 122059885166742) (lf 141303419363561))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 15302008932) (lf 1384489) (lf 1384489)) (lf 14161600707) (lf 14967087313)) (node (node (lf 1187977) (lf 3227955) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 101715631349909) (lf 3424615) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571364) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 1318945) (lf 13422862408) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 12765570287955625000986) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 12013756563) (lf 3408193) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 13355929156955920744490)) (node (node (lf 120407060603027) (lf 3408241) (lf 120407060603027) (lf 120407060603027)) (lf 104465551376534) (lf 1728659) (lf 69826572574767)) (node (node (lf 3422904355) (lf 16912523388) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 1810525) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 11275124776) (lf 102816082649251) (lf 102816082649251)) (lf 13490512067) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3244363) (lf 117108257235091) (lf 117108257235091)) (node (lf 797232803100295312) (lf 138554169589866) (lf 797232803100295312) (lf 797232803100295312)) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 117112149942421) (lf 1144046262788374734)) (node (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 121510733455517) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4765294659) (lf 1827023)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 1044945627757707400) (lf 1612349146651181126)) (node (node (lf 1237139) (lf 3277151) (lf 1237139) (lf 1237139)) (lf 33538661834789) (lf 16040845519) (lf 132507057873101)) (node (node (lf 6375858207) (lf 1106053) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 8120770585) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 15704662122) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8338874188302428700867) (lf 17248805025)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 1117024664621449384)) (node (node (lf 828750302635278472) (lf 3391851) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163456660) (lf 1728595) (lf 8855504637150434525356)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 122610379350219) (lf 1859763))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 10201382936) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 128658162139236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 3539313) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 5704933445) (lf 69826438324303)) (node (node (lf 12013838499) (lf 1187975) (lf 12013838499) (lf 12013838499)) (lf 851282596235411612) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3244321) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 59930565189709)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 117112082825364) (lf 1144045712696787118)) (node (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325179) (lf 16980353237) (lf 210015244501054)))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 12483436602) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 17114587295)) (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 2214797333) (lf 3375461) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 62127843434569) (lf 130307900350637)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 52233044189211) (lf 141303419314353))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 16644186232) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 122060556337312)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 50029859676187) (lf 3178861) (lf 50029859676187) (lf 50029859676187)) (lf 12819308695) (lf 6107586627) (lf 62129856929895)) (node (node (lf 725166411895472272) (lf 1089638) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 122610245066955) (lf 25233924152))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 138548666662936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670170696942895236) (lf 15369789635)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 129207851638955)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825541145) (lf 46734814781461) (lf 110620845065368920025317422)) (node (node (lf 15235080355) (lf 11275395112) (lf 15235080355) (lf 15235080355)) (lf 1135011022027194524) (lf 12839352759550854397980) (lf 141304224653501))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 128108474425509)) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11289668610479358230546) (lf 6375989319) (lf 68727060930661)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 14967005335) (lf 1657386792662171728)) (node (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 17114325151) (lf 139103053717709) (lf 141304358887647)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 14228267092) (lf 11342766243) (lf 11342766243)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 136904835899593)) (node (node (lf 88520954929301) (lf 3506533) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447603) (lf 14027448521) (lf 132507057823949)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 52232909905947) (lf 9445818464107209818288))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 140752254009504)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 59930565173291)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128038) (lf 14295916739) (lf 69826572574823)) (node (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 999920078253867162) (lf 17181909176))) (node (node (node (lf 630813) (lf 3424537) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 1053967672365564066)) (node (node (lf 83417800140907063963435012) (lf 3293511) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 16912449638) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 51132995510293) (lf 140203907735759)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 16980353243) (lf 140754468831420))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 128654940913716) (lf 7315234859) (lf 7315234859)) (lf 128107132035271) (lf 130307766132901)) (node (node (lf 1237015) (lf 3178841) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14027448519) (lf 68727060930605)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 122059885166742) (lf 1657386792661942320)) (node (node (lf 99517413531813) (lf 16644104312) (lf 99517413531813) (lf 99517413531813)) (lf 4094107697) (lf 69825364451407) (lf 140754603065534))))) (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969377509408) (lf 14967070927)) (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 1044949476249747652) (lf 1062975421309026468)) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (lf 12550824083) (lf 16040714443) (lf 110016824868412175078228012)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 8120868937) (lf 132507192074449))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 835601) (lf 26940786663461) (lf 26940786663461)) (lf 15235342531) (lf 17248805085)) (node (node (lf 1319057) (lf 3277107) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 720660063086346376) (lf 3457383) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571348) (lf 16174948557) (lf 139104127590573)) (node (node (lf 2214846493) (lf 14227767301) (lf 2214846493) (lf 2214846493)) (lf 33539064504365) (lf 12765561280206010400794) (lf 679987))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 14161240211) (lf 3440961) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 3441009) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 14698569923) (lf 69826438324327)) (node (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 51133398294605) (lf 208915598770268))) (node (node (node (lf 1679505) (lf 3490077) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 13893181639) (lf 1603340847750594628)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 139653681234026) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1695823) (lf 62129722712141)) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 121510330671253) (lf 1144046262788374702)) (node (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832476190) (lf 139103053766861) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 2089183)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 12483084346) (lf 12684992683) (lf 12684992683)) (lf 1044949476249747592) (lf 1612349146651181094)) (node (node (lf 1302679) (lf 3318163) (lf 1302679) (lf 1302679)) (lf 33538661834773) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 189124053631000) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 16107044881) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 17248788689)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 1080992018976014504)) (node (node (lf 828750302635262088) (lf 3441003) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819308723) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 122610379350171) (lf 1728691))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 128653061865496) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 46730922074131) (lf 3490115) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 131956697071716) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 131407411962059)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 5704933397) (lf 69826438324271)) (node (node (lf 15235063971) (lf 10200743943) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913260) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3244369) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 59930565189677)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 990909030104334484) (lf 1974385)) (node (node (lf 88255274378863047984037892) (lf 835591) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 14832803997) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 13422362641) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570617411) (lf 14967070927)) (node (node (lf 1695919) (lf 3440943) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 50033081278531) (lf 136905372803301)) (node (node (lf 3825410069) (lf 3391845) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 62127843418185) (lf 139104127639757)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 51133398278219) (lf 9445818464107210014928))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 16912449553) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 140752388325536)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943850287122169894) (lf 136353669906516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 50031738724379) (lf 3195245) (lf 50031738724379) (lf 50031738724379)) (lf 12416508055) (lf 6107586579) (lf 69826572574827)) (node (node (lf 1335331) (lf 15704342533) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 368645) (lf 3227925) (lf 368645) (lf 368645)) (node (lf 10994736874783114616866) (lf 139648178307096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172895966150788) (lf 15369789603)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 15704342630) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 981886983818403986) (lf 3539315) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 6241820741) (lf 140203907735787)) (node (node (lf 12013887651) (lf 12080021511) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 12839492372788570325020) (lf 141304224522429))) (node (node (node (lf 253969) (lf 3326245) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 119858847760436) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 130307497681093)) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482931) (lf 7449731143) (lf 62129722662989)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 14161600663) (lf 1657386792662171696)) (node (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 139103053717661) (lf 141304358887615)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 14630469649) (lf 11745435815) (lf 11745435815)) (lf 14161584323) (lf 140202699612319)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 101715094462613) (lf 3539301) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447589) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 52232909840411) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 117111478853827) (lf 1859683)) (node (node (lf 14161191059) (lf 3162431) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 14630568026) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954128022) (lf 14295916691) (lf 62129856897103)) (node (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 999920078253801626) (lf 16712007864))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 17046683750) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 12544200348022960848916) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 13422362631) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 14832853149) (lf 140754468700348))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 131953475846196) (lf 3288703013) (lf 3288703013)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 1252017190627065862) (lf 3359067) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1532083) (lf 14966989007) (lf 68726792429645)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 14899888278) (lf 1657386792527724592)) (node (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 4094042145) (lf 69825364451359) (lf 140754602934462))))) (node (node (node (node (node (lf 548883) (lf 17249067261) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441184869865881632) (lf 17114587355)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 936859236700815496) (lf 1062977070777794724)) (node (node (lf 1253527) (lf 3277149) (lf 1253527) (lf 1253527)) (lf 1482805) (lf 14966972615) (lf 132507057873125)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 5704851481) (lf 132507192074417))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 1187942) (lf 31339370061863) (lf 31339370061863)) (lf 14161633475) (lf 14967087265)) (node (node (lf 1450129) (lf 3309875) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 828750302635278484) (lf 3539303) (lf 828750302635278484) (lf 828750302635278484)) (lf 828761849185206420) (lf 16174948553) (lf 9298240007368016167116)) (node (node (lf 2214846489) (lf 14228168788) (lf 2214846489) (lf 2214846489)) (lf 33539064504349) (lf 12765570287405265141786) (lf 203416228479026))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 7748434236364146507923) (lf 3473729) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 14698569875) (lf 61030076833871)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 68725718605909) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3522845) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 13893165251) (lf 1603340847750594596)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (lf 5436465227) (lf 62129722712109)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 120960574963908) (lf 1080995317913600174)) (node (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 12819325103) (lf 139103053766813) (lf 210015244632158)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 1826975)) (node (node (lf 1695879) (lf 3244331) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 1044949476249731208) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 1712209) (lf 139104127639781)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 1794139) (lf 132507057660081))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 16107315312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530236715075) (lf 17248788641)) (node (node (lf 3422724115) (lf 3473717) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 14227914836) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 1117020815994978472)) (node (node (lf 1269787) (lf 3457387) (lf 1269787) (lf 1269787)) (lf 12416606359) (lf 5704933443) (lf 9298240007367613317292)) (node (node (lf 10805829785) (lf 15301910628) (lf 10805829785) (lf 10805829785)) (lf 4094074925) (lf 121510733439131) (lf 15168323762))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 131951596797976) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 136354743648356) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 131407411962027)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 51132995625029) (lf 69826438291535)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5436416071) (lf 130307766132963)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 5302214727) (lf 68726792478797)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 120960574849172) (lf 62129856946257)) (node (node (lf 88255274414894044026257412) (lf 1106022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866527) (lf 16980353229) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 1157564759124410608) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 13422960712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 97322144410151951708749891) (lf 17114587355)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 132506789388489)) (node (node (lf 2214797321) (lf 3424613) (lf 2214797321) (lf 2214797321)) (lf 11363464594523139899412) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 51133398278171) (lf 9445818464107210014896))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 16912621692) (lf 128104447402121) (lf 128104447402121)) (lf 55531042086981) (lf 1153043565163184288)) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 1053962173263995074) (lf 61030211084331)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 12819259543) (lf 1745107) (lf 62129856929871)) (node (node (lf 2617548835) (lf 15704563818) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 999920078253867210) (lf 17181909224))) (node (node (node (lf 630789) (lf 3277077) (lf 630789) (lf 630789)) (node (lf 96218878664867) (lf 98967321215016) (lf 96218878664867) (lf 96218878664867)) (lf 8412670172896167501956) (lf 15772442819)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703085) (lf 16107044966) (lf 7583703085) (lf 7583703085)) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 6241820693) (lf 132507192090831)) (node (node (lf 15235113123) (lf 12080701492) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 14832853205) (lf 139104127525053))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 128106595147973) (lf 125909316706469)) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 7449862223) (lf 62129722662957)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 14966907031) (lf 13577312605488510795824)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 4228358193) (lf 9298154428528259072156) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 14630920282) (lf 11745419427) (lf 11745419427)) (lf 15235326147) (lf 17114587343)) (node (node (lf 401425) (lf 3162419) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 13422608456) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 101715631349911) (lf 3359079) (lf 101715631349911) (lf 101715631349911)) (lf 103916265447573) (lf 16174948559) (lf 139104396091597)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 50033349713947) (lf 9445818463007429755056))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 101167016493206) (lf 1794259) (lf 62129856897071)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 990912328639266970) (lf 140754200363192))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 1941613)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 121510330785989) (lf 140203773485263)) (node (node (lf 55528088969251) (lf 13422878792) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 136351522422836) (lf 4094042157) (lf 4094042157)) (lf 128106595147913) (lf 1062977070778040516)) (node (node (lf 10268893331) (lf 3391835) (lf 10268893331) (lf 10268893331)) (lf 1466531) (lf 16040730831) (lf 68726792429613)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 14094483606) (lf 132507192107241)) (node (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 1576312102422429726) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338e6718a1a99d303242ae4ce3814a028c671858919cf281c672c1070255338e1ae8ce18b12281a66fc0611322041c08580f499bb019403086030bed336e1cf837a99b320d44a687a699af006400d865a99ab0294051834506ae04ac5034cd387aa1faa668c1e70631333e16c822c999b10b422c8486999702140308cc9818a0542663c2d90ee9331639a87e69987151c0a74cc186c60cfa65fc39d0fbd32f61b487b899772cec3334cb98bb61f7265bc72b0fbd32d63208666996712cc2e04cb1900a1f6a657c8050fb132b632d87ae99572614464c401106720cc4644ca98e8a1a2a653c82d122e199a652cafd1925328e112877495fb2bf448b4ca186be0bd41914c9f8e8a1a3264ec4330cc9326e2fc85b69933204c3f04c978dbe1f7a64ac6410dd610dc3324c938dd21f1a648c6410dc2199240ec969103920ee41d8082961b1dcc5868940991f1ba45824c8d86960ba41cf831099170ba45094c899072017a643c799145d2bfe57f895c990b10d43324b1b87aa0e4a40dc81b1635320e37487c499030ecc3e44c7f81ae0c4a63ec66518f72bfc48b4bbf8a7e2efa63cc0830ea62134486893c98ef093412885a30b4204d409c849909262c5263acb9b0ccd1fb61ed87ec91bf259c46f43cf8836134422a43cd879e01b41e64c738a7216ea638c7dd0fb617d45fb4c6f8a7e14dc2fb4c6d968a12c2635c4dd089d31a626e845498cf0294054863898cb00f402085829647179c59149298f9a25ac41a8929129a1afc2cc87a68c4f189c0924c638c1618c2630c9610f65317e10c824498bb086c19f4c5b8f5a0cf262cc60b189f11942c048ab989e22aa62bc62b025531562f58c53889615ba628c9b50dd226b2627c82b189b256c3d94c4b86d61eea624c3450f75311e62187c4988b0d143de4c43972a25aa620c73b175d30fe0138023187b0b641174c3b96da244a61cc919186f1fa44178980986b08343484c3383fe1a643404c318ca21eba617c1ff0d322ffe32887070d01213e2758bfe9053020c414884e985b0ea41bd4c2b8f561b5a614c14d0b812fe629f8bf8984f26c460c89ac984b0d7c3de4c23883211a2610c71b00e522264198888983f1d3c3f3488592be221260ecb951225306e60a87c8983300a40138b8a982f112c33f4bf78e3e2fda60acafd1159304e39d8c118c7e1a2a607c63f0d1d303631f873b0d19302e17e83eb07293026014802700461eec3db83630d421a6c4cb89b9136226b416c863f045e19a448a888297531fec5d487fc980f0b1404b4c058d2a1eda601c35f0f7530065fe88c297ff13b43f34ba7974e1eca5fec96f11552fee5f287e697f3180c2be491592de24525fbc72100e52fd63d9873b17312fce5be87e897e32f943f54bef8d421eda5f6c7450d252fae223856697d320b44ae485d92ce21725f3c7e917cb25e441a8be392b21eca5f0c95d12be23125efc8c517bb20b44ae87b297b71a9c5d04bd98fd613dc3f44847810604f4423885f92d2217a5ebc6f316cd2f565e888a897a72e5c3f54bd1906a25e43f54bcf87820e525e6c979106a25043ba4887910e0ffc41788c69797147c3cd4bc9889a01ca5e3c2f506be0cf25e2c3a30f912f0e417888697831e9c454897b12992efe30a84ad0b812ef630185ba977711042b34bb98e4a01ca5dbc96f12d92ed6405860d0c7215f42c0854109f61edc23d8468976714dc5d8c60d0af92e265c48886975714e45d54baf906a25e43f44bad873e0de25d5c5d70b7522c641988b0975318843ae8096974f256c4b788ab062923e617a835b067d20c641888f8974b20ac48a8668974720443dd48f392de23ca5d0c3690f792e7e31f8315173b19a45cdcb29115d2e663f48b9792b22e564bd897897272db44ac4b9192ba257c4a24b8f8c2e160a5c6c45d0d152e2e31f8668971325244b0487b92ae21ea5c3c379116720d44594b8585d22e0e013802506292e06225848e96ff1c3c3ed4b7d92be25fa5bdc60f0c7123664ab88d896f3191c3d34b7788b21a2a5bac5370afd2ce659c88aa96e70bd41af833e96e320543db489190c624ec4484b6f85d20ea41884b6d92f6247a5b5c4dd00e52da621a866896cf18fc3334b6590161eea5b1c52d0f4d2d162698b4496c314dc2be4b5f8542094a5aec6830d02137c38e807296b71a0c34084df089d2d362848b4c96b309a436e4b578c821b843604b558c821ba435f4b538c821ba458286bf16a325ac5a7c97b12512d361648096969720243fc4b498c821b125a3c91f12f622025a2c4d50fb12d0e3d683890b752d061f783ed012d2cfe32a87ae967b1d6c40287f89677245459cc96f12b52cde4a48924966b0c44599c1db0d092cc61f78b2f8c422002596c14d0b752cae3328b29905e2462593c6850cfe1a741014b0d906a2c32589c00b03d22c4a592c5470a8a007a591c5e500e52c861e28b0a963f1b5c36e829b09aa01ca41dc847103f017c40f883a963b1ccc3464b1b9032002a58cc657095e1b6a58bc6570cb2007a58ac00b1627017c40c896710712c460418517161f21144b388e8961b247c3454b0b8e2e1c540394b09895a186c2db4b078de62c161d987c69607002c041881d12d2211a580c84701052bfe3e28afd905a25c257dc7a70f6625344bd895895f3107c20d86d495ef0d840954af5820e15fa579c0ef0ad5) (q (ReplayFast.packedGroup 6 0x23d64af88f4922f257c48b4c37925e0f6c61b4d5786661eea58bc0990bb62c5a42dc95f10b524964928980962f355c51980990a7e1f5c2e185d718ce286c2be85791a1e2054405810b19be281c5178a3b08b228dc4c889cb1ab6283c1af82f5064e1ef43d78b17084a19cc0e6865a9ab70ecc06b8349190225c44af88ad12460c4c17388390f5d356634a87bc906b1bcc41a8c129aaf026429f87d70afa041c50385890bae286a6a9c08700c626444e58d529aab006c05f8cb28da71b4c1cd4d5383ae2c5c1364d518186053a6a7c7330d15353617a87ae9a7f18fc3798c8499d70bf43d74ccb8e621b5a41cc63d1072289a4aec3d50fd102663eb80a9014a028c03080650132286c2fb8639102634fc6a287d5145e28ec5198ccb19d61fa44bf895f12ba16243d98a07068a335466f812c813317ac04c4d4b92be248c3458d3988b234da5f1ca270e8a28aa5c0c63f0e762df63d387e716fa25424e4ca0b0d4e1232416ccf1182502664168a230fae02a405285c3146e18e404c898d145e1bcc3e2897112be248c5c08a33101628ec29b89c89703341404c49c98af225e622c8978931b20546828a32813314dc3eb80a9014a18e451b882d1446170c04c8a33102a202c5178a3b0af21bcc22c87c512e2257c49189799826289a41cc73b0d1502663eb882d144628dc2e180a9014a18e450f89c9013226343d98aff12b62574517896f12be20344b6897f14761f143e486ff0dfa0e741db805f1072259c66588450fd21fac27b85fd01061d44513482d8fae02a405285c31a7228dc31c89791476202c4168a3314263414592cd15178925e669c806100ca17dc51b87d70b8625e45198b81141e2f8c5924d499056256a5c0c7d714661f8c29b80a9014a18e44e580890af2205c6a484690d2e2e026a4c5370832118c2b58a1701de162c50349798a6e02a40528639102a15e422c89789a0f0f5419d4979945e25e45098d07190234bc5078a2b05ee30c2683ca2f05fa289c6838c311455341e39d897112be248c683497987b62f144b5897b12f233ac3f44cf787aa0f6c67b4d398fae02a40528d491a7228ba6a4cd4b0faa35245198a1f0fae170c6a68a171a9e28ec2f58a1b0a5a332c6a8869f144e282c39d835517cd354605480a50146123c2168a270e76162450387e912fe257c47a895d0aba1ecc06483450259353e3eb80a9014a34fa6a6cd49146617ac2c28a1a99970f54042806107b6284c17e839502a2332c05f857c9a971f5c6334d498fae02a40528d449a8f26043bd89479292251a6a2c8110c71350e40887b69a830bdc3d74d3f900e18e269ec4b10db534ee34b8c169a73204c31c4d378a6e15e269ac3db0fd134ce3708cb490932124041492592922494345482d87d620b2697c6e30f8934b621085789a57006c0a68cb2905b20344164b5196a21b02416c82d0fae021c042806300c2200417e8393072a34b40a88ccb003234ac3d74d2d8b5e053469687ae964b3454640482d80c601843ea882d05ee0f4a416c7d500c601841e987d5073a20343eb808900ca0184400882d0bee34bc03280610bee022404389cb13222c942d7839b04d21d9a416ca370b86019403087c912e220b448b8c6f0112021c3d78d2d01d215ac21687670c7a28bc3288a231a631bcc3324d2f8f5e34b400d814d0b820e6c36884b29a5b022404389cb13222c5c3b34d2b8d9e09b2694c1db0ccd349e2e187c89a4b0ea43e44d2386961eca415c82b12da32025c0c0a901462e02690c6a30f6d20d648f883512d61f1257fc7b30de62bfa68fc39d1a3b34543e44d1b96da25aa68cc9791a2f25ec4a04d1185ee0e523ebcd11146634143eb48f198861f223ebc7d71a2223c2685cc430fcd1f5e3eb8a2f0c1a342c51b8a3b0bf2170c05480a712b2256c41a882b12f225b43f387c50e621b7c312879a9a272bfc3d947d78c1a342c51b8a3b0fae17e42e18d129a2b2f744b84cef8f6633bc4ac4d138a6e344c677896a9a271f1437986e3144628ac3288c810f5e0bd45074d119a2218943dd4d118c1a28ec6858a370bf2170c1af8363141e282c1d987c912d625c441a882d12f2245c3f3873119d628bc40a80a9014e1edc3cd8695144e1b7c67d8a229a1f02940518d0d820e0d940954d0b8bd61f5a684c7331a0f191c3454b598cb22d62682c0a501460d141ab8ce69a07041c5ba4d0188b22bd267fc0ef140d33f666b87ae99f7079c5b347d78c1a1f5a67cc1e70cd133de50982fd072933d639887e699e728ec2fc8ccc99e3248c416897f0fcd33be41a8979199b33ac3f349198ed21b5247bc6df0cc923c63d98a32905f035c18a47d79476286c2fc85c30c4a180c50f852d0fae28cc3dd87b71806283c678882f14160db43538cef140d20be5138a230c7e079c4788a2f0d42285c21a8b69123220bc47b855d01ae0d9450348f18446289c511863f0eda1ab439d80a901460d9450380d70fce25e44bf8835105a23c4491855d199a1a2a678c69b142e0d942c38a0699df161c50b4ced92fe338e4af892299bb079c1888b9b16d11f5e51d8ce30fae283a4a6c7a7129a20d44548913062a15643344be3814a028c1a2835119cd1f5e3018a1f143614b43128cdd0bf2170c05480a706962f8c41a88fd12f2168c3f387eb025e1cc41ea83db14260bf41ca87d70f3628bc675c73b144d) (ReplayFast.packedGroup 6 0xfe01f801e807700ec00f408f811e007a01ec03d003d017e45f805e801722fc0054875917e21d243fc8bf10fd020e4868082904b243441248e1921a239246dc90d11b520fe49d883e904f24ec41348239276208a426c957109920864ab882090e3255c438485592ae2152433c96910cd23364b48934919725a4470488d92d22232429c96910a521964b38864917b259c45e488b92ce222a43bc96710ed227e4af889e917725bc63248b592de23fa453c96f116922964bd88fc82d3232c0b448a3919622ea20bc911082d210e48888429143244448147a792aa1e9a44fc9510f4d22564a987a6882f233420b42f3914a0bca433c8a105e5219644f82f2909b228c179484b914e0bca15ac895056905a64338168908721940b44083909a020a41fc84b0105017e421805e907b20f402f4827907e017a005c82700152096412800a9047208c00548219042002a61dc63f187533f60618cfc9aab151c6aa4d2b8a8e34aa40cc02710312e4e31f8b9297db191c5f64bcf8082363a16dc2f7179d07be04f82da835702740d540dd804a03720f6c02703dd07ae01381ea81fb009c0f64035806a03f210ac0370429085e01b821688c300e4230443b805210ea21cc0290871145e0508516808b008c02240db804a036a705c69b0f7937161458dc49c13029c7044c238082308a635c03118d531a60188c6888d3010423444538062114a026c03b009914a6054852881e700b407940f5805a03d207bc02d01ed0b8e05382e2836702940d9404980760122025c03b00952d7e13a8b5e969b01045a6444f8062113a07cc02d01f10b9605382e4841700bc1054221807e088222ac03108a91146018845088af00c422b4209805e0822102c02f0409081e0178206840700bc1014dc7805a371a6b6c4d11ad90f3e01883ce903318fc324864b001607b440c896710dd382614482e49c0f01c41e94e05895a16da701c4ad0db5380630a85b696f334643f4494f92de253c5bc4dff8a1613f43ce4dfd8f2e13fc3cf446d88da1dca6fdc0470919252629f8578925f25244974df98bf218ca6fbc047025937d634084490e5937ce18888ad92be22b2495c96f125537c621f842a9bdf11243434ded92da256a6f5c199072937a6385870d00e5379e58587da9bcb09841c94845908a020a6f1c28f04d9378630687fc9bbf0eec3e44ddd82ca0c4a6edc1c90725210602f890d1081376636f86849baf1b8c3e34dd588b215e26cecd9d0ee5374e6218d2e9ba31a743de4dcf9b2e2aca6e6c63f1559207640e800a985730ac1c948d192ae23426e5c0c90625233e4b488ce9b931b845584dc7817205b407b4dc5839208220e8c1d1039e0e4a6e1c7ab0ca2195413683929b83310c3e3496d92de25b43e34dbf85160e4a6dec731100136ee290863299932fe4664857c9b731d143f34b0f961e020a6dbc269072536d617b83929b6710fc33f4db188c615e26d7c617100136b629f87ae9b5311646d44dab84962d5a6d4c50f090d369e34e87b89b4b1bcc3e34d178de6367a48fcd17123d368e35387bc9b43143c2464d9f8eea36763e38d9b976e250a6ccc4490cfd30861cd839302de2c7a394c71d18411c9e39380710e5133f60628cfc91ab259c46a4d978e762aba6cac06f00da1caa6c9c5390bc21f746398d918b6e0a6c0b78b4500e52fce0cd819f16c1248e5f989229b1f0fa45a64d87858609b26c1cb39062135f62fa85f300e535ee2f785f100e535e60378071079535d60cf83f497271ecc5c9868e99630c9c191817901e932be1d18a8e96b72d6c5a0c0310d050e0e1c18b41007a00fc5b989d697531a8c65e4b419b1632bc4048ba907e22d02632c94f0f4d2d066578d8b10122fbc04b862103362d042a084690b012ed60f98680968318843bfc19b0af90e0e6c58809195e0e0c30b853f0ffa1fe4632875d07e6025a1c1c80907062ed46c18d8b195e20245d48d8b195e2d043bf4c07807e301a1c1cd8b195e2024384875519621fec6bc838316821b6400b8c6c976b362c4048bef195e35c45da87b718e21dfc351839d1b1a35ec6be8d74976b35c46c5880917de32bc6c386df19620e745da8d8d1af635d46908d7c9b0f362c4048bef195e1dfc6c68d869ab70fac6ad4d8d8eba0fb43fd4d879af6361c6ba4d8b8c3e2cf26c3cd711b0d362616f875d0f39361e4ef89e71656278a3bfc80917de2ed465887b70efe361630687f898e314dc6388d7f805a00c42b54bb59afe20246578d790eb61d746bd8755073a2ed44f789f30c8e35f46c1cc0513d52ed604b86210ffa06440cd8bb49afb00f402089df1afa274a6c0c6950d0d35fe4048d209af70b9c1748d7a9af320243db8809195e1fec3fc861f0c420e7434a86a10d460fc46bc809705d200f402089ef13be27ac4e9863f1afb0d1c66e8b7513c52d8e29b8568965710d45958b62995f20240308063162e1f746578c03079532be4048b17195e35f43bf87b69afb20241f587fa9af735e46ba803d007e358a6bac097168235d26bcc9db012e35de1f98d758c421ff26b7c1e71ade33ea6b9c19b0b0535c631f864115a921164b3884496572cac4a94d6f97360c426b6c41b096530ee3458c3b0cc935ae016817917ed35a601680310ad9359e16b877c9acb0ba41884d6387d60d0a6b0c6df1abf0b643be4d5d8c7e34c26adc2fd0685))) (q (q (ReplayFast.packedGroup 6 0x3dae34086850d36113a60acc151a493da61a68c7e9ecf305418949258e9e11744928c1e9ecb112c2b54f6385aa1bec3ba4f61813e1dea789c0c91e253a1e4d88e869ebf3b4451e4f5d86ca1ef27adc8d708c13d661ed8e5f873e397a7abc3db0fd53d5631e8b7691ab23542304e199c3216fa7a9cb8b15a13d467688a529e9f2d8c7978c729e9b14042594f359e6a16da7a5c7070cfd3d2614686d69e8f1a144c586da9e8b2b843208ace9e87145437287729e830bfc79fc6590f5d3cf679785689e770bfc59f4f398b4612fc2d34f378332031a79ac1990b7d3cce41f886c9e63087c19d4f2f82da02e40794f2d9d0a291a6eec2e91bb9316e0838c5b1d05211e174831306f60de40688189108d3cae38787de9bbb0e9c6ee4f29899a207a793c88d04a93c96210850108d13c8e38786849e431cec5314f1f92c22cdc3484f1d87561f1c13d83789e371bfc4b74f1986f20df4178813c9e2f283c0098017002a24d278acbb71a493c4e2e18b629e23112c787c5370ad53c361b28e0a9d430ba47504f0b85d20ea469287c7099a2e1c782815b02ca0dec784c3131e0f22b445b4f058ba6209c4834f0382ca3c0645583129dff005447f4efd802a25525c3c2e9170d3bee3598e149df32bf43e34e539ca62b8277bc107067a2dd41a082ff0602159c20c803e9deb03245b14ef38d760952778c7b314613bbe22586869ddb041c0944eeb956a3ba629c85689dcf112c2b34ee59aca0e94771c1dd16293b8622285669dbf0ba41d4883f108a218c76f8d250f8e173c2e88c89170f0e9413d8b8711513b7e174897112d622b4459837b05d23adc18980d102793b7631f8cdc9db729f439d8a789db31f743ed87251645243e3228643103917fe414890f0bfd3b5e297853110393b5632886809da7073c1354ed18a7e3a0a767c2ff0602254a766c09b013e08ba765c2a7056208a2208c41111753b2675f82549d8f343c5034ec58a7e16ea448c13d11220952761cacd0e6a2b2a760c69b0f6d3afe2978ebd8c9a227a75dc6591d73097c36b4eb785d20e9c75ac0d906253ace00b8013007d3ac6021822c9d5f1b0426086c49d5b22345804eab841a08a2754c6510e261a12753c74515b53a9632086eb0d81395e320874d1cad3a8e0f388ab1ac919b60f3866c9d430c4c0648568908f0ab44234d918fba1f646c885ba9b27140c6b64d698bc21f743ec829b0a7235a46c98e9f02f201cc5a285bf0172386274fc5390bc215a274ec8a313093a6e1a783a585d20e922a9c3150f42154c3344e9983921a1274bc52f0a62206a74ace8111763a4e29a88209d230f6c747c35517e13a36381805f12713a2e71b87b29d13392c51e4e87944a27b441d4e858a6e3a0e083857c9d03193473fc533117539f6108820f160539ee3a28bfa9cf31a0c33f8299040539de38c87949ceb29a472f8ae69ce70b641ff4e71820e0cf21d2c3a51cdf078c1884e698e1e39a46be87d89cdb14d42998137160539ae16c877a9cd31c9432887db052e0a3434286d70db611142828c6c9ccf237c6444e658a6e2d8c2b380c90cf20c4c1ce87e09cc720cc4c24e618d2a1a0272fc2d9068e0ffa5bec6470e8a2df272ec53b088a10aa727ce4f157d396e56586471591396656587451591395e3338b010dd6207a72ac3e307c220ea729c74515b139461a787b29c9f1d1455e4e4d8c7e2b72725c3650f7539263a28a78943f04e458a48e5943e005c009801511c9391e31f8a789c8b0ba445d4e438dda25ba720c2ff044138fe45d897c9c7b20844714e3b87b62f544e14e3990be2c0271bc3550696295a4e1c39f138538d612d86d89c67187c31080169c633884212857e9c5f09a46104e2d8e5201cc715c44d0d0938a616182c703b1389e1348de90dad38966f486d49c47025428186dd132209aa710c041007a15fa64fc647193d385e70b8e1f95ca1ba45694e1d95ca2bac56e8e1b8e661afa70cc199029d385e5728e1315a538566b886e90cc9384e320866493ff27fc56f86e915992d060178b409c2302443b44e0f805e00b41934e0d8cb2382617c87ae9b8b1e0c3c586d49b1f14ec32b87ae98cb10f42434a0385f21ebc0e68322809b028c02649ff8dc61bcc56549fb803a075425886dc93ef195c32c801e93e715ac0bd856693df0bec29e87ae93d7042c19e49e7982a1f1a4f1c03d007e0d024efc06f029d276e36a89910e5d275e4aa81cf0675262e0e4898a93a7079c5b749cf864e0c9414b8204939714e425784a70b5611442b349c385d20d1c4d5c1e70621264636a828f0db9262e145820292f72be4328844d09621b524b7c1e516cd007e4dd801e92bf269c4af49579386255a4aac9bf12a9254e4e3895292a326dc4a8493b934624ea49ac99d126924464ca8910921b26cc4864903935e240a47fc99911fd23f64d088fc91cb26ac47240979322025a45fc991117d00ee015803a92d300bc6e24967856e3822026c02b009901260158048809700ac0254045813600cc02240979316025a00bc017012d005600a80968027004c04b401f93ee007a4afc9e3003d255e4ff801e92ab27ec00f49539406007a4a8c9f3003d24ee4ef801e926b275c00f4911939e007a486c9ef003d240e4f5801e91ff274c00f48fd93b6007a472c9e7003d22fe4e5801e811b023400f408b8116007a020c041003d) (ReplayFast.packedGroup 6 0x25c45f48e8a914717e44e8899714120ea41748d251f2a228c2e785d114be207c78488ad1eda0d447af4f09916e25fc1bd8fc517b206245804b3996720c4a76fc1c50fd625fc4be8be9176e34942e38a5f0f6631061a88e95147907164e8899714120714620897d1e413b260dc827704a907164cb8a0907520ba43f5897f12fa22b45db88a71a4a1f1c7ca837906f6056c37c86f31e0a209c420859710ae21cc44f81c501fa2dbc18b8115175d3af67e689729d2b180c76843a5837603f2001c6bd1d2a0e941ed8347000531061d482e9176e229c69287c71f2a228c1bd86f902b63c12001cf091d923af4620800311523c2a001cd250ba23e542e7884111260ea43e386e30b8e0ba44598b951dbe0de47e2800304a93c2e75e8fa91a493af66208f091d7931061748c4117053c26512873b16f23d8275ecebd1d933eac4bb4ebd8752349478588a31e1227825c3c15716c62d8405b8e8501e50e9674a83db145a26e44fa8ebd068e0ea41748b8712e225ac45688b3172a2dbc18983a506f20dec3f48bd903ba03440c482ad1092020c41088931d912e1e1d482e91a4a1f1c2e785d1170e210440f89371faa1c044e988a911662e541bc837b0fd22f647f5c189055a2c027eac2e91f4a22b475f831301a23b927d2c8b712fe3f5275ec347156628b44dc89f507520ba47d2897112d622b44598b9516de0c4c1d2837906f61fa45ec81dd019202b40c482ad1092020c4108fdb11262b0412a859b1d793e965598a2d13720ea46928f091e153a567d28e949fd3192444f4e9587520ba44fa89b9145a0f6c3f5897f12fa2edc4538d250f8e3c741bc837b068e056c2668841126e20f445683a905d2274c5b783130e02077405686bb10423a5475f8f04914717f42fd83a905d234947ca85930b9617341bd881f11462c044c28fc49dbf0ea417488b3172a0dec7e28bd903123b7a7f2c6f30ee53f561bc86b70fd13ea617483a91edb155c1894f278b96173472a4e8992d622942d04e75914625da624c7b3171208b25d7c139026a037235ece750d7a29ac5338f6d0bf220444e88a0905d20dc47f283db073e312452f85fb0bfa2ebc52e852d1d1222a45fe88b3172a336446183791f8a1fa40e283ff16021cd416b8f269d130e7c1748e8906253e7616883fe98ff0d2463f4f6d873e0f6c17487eb12fe22b44088c49062603247da8a5d1d13035c7444ead902217ac2b7863b0c6a13f426b87b7090214a235ece7505d23f5435e89fd146a2ba41ed839f068e3db2732c39f068e3ea46008f688d7b3fa440885f906e23f9462486bd18832ff44618fa8975f20442f58fb516c22ebc08d8634975f20442f58fb516c218d405b817301e51af640882e918821af45d78f9d073e270c7b48e4b14912ebe174839f062603247da46bd8bfa17ec1d282e91cca2ebc29683db073e3e846b288c5118623040ee889f114e2e541bc8fc50fd21af439d825513da28947564baf955e0f6c7d0873b175e2302732c2e9102239943db4c4187b63e844608c4115793fa61a3839f07b628b44fa88110bf20ba41b88fe5158217ec2fe8fe911522ff44598b9511860de41bd87e907fe166c15682d319b22c0435e81c51e4d3fa640887b7068e0e7c17489c3159a39945598f691c96293a7f3c64911753f962ed86350fb21f740ba8fe385360f2a7f0cb630ad617a47efc4771fbb10642284fdb8a72175c2b44fd9915e2ca46994fd59cea3f547d28ae89fab3e947ea4fd78c6a18ec27e85289f4b0d1c7d24e658bd639927eac81105d20dc41ed839f068e38ec3f58acd12fe26144568ce31066359418983ff044a26ec5178e4b149e035c56b8ab3193e35a47348ade9a67079c6994e759cea29a45338e3707b62f947904fd391d2145a7e8c60f0c163aca60ecc91183a331273ac34705d239d27b6cf6d1f413f3e59488949f9b251c3b94fcb821603ca7e4c585155d3d860508f609f8f2a842c28ab09f8b0f847e1c7430fd12ee63918bb89f8310d46484fbf9d9a079c5104fbd82e618ea7ddc6510e1e00bc01886848faf1f5c6334fb9805a00c44d385eb0add1f5e05280a90fae18ea7dbc58515653ed62f58b629f6717ac3ee4fb18e6a1fa27d7c51700be23ba7d6c4370dea19b27d3c34f18993a462c48ab29ceb3a447d38fad13f228c41ed8e749f5b1ecc4b28fab90663ea61ed8fa09f4f0d1c1748ae713ea26e451683db073e1ecc4ad895917fa229c5ca83a5191a0c4c1bd837917b21fa40ee8189015a05641568083107e2c0440e889310c60954740813c9d230d1c7488fa587b63e847d1ce630fd53a467488ae69ceb39d41cf8f6d918a230c46088ad114e2e541d28d6506f63db41bc4fa1873e39ca7cfc5eb1ef13e764e18aac9f37270c55d4f998b122ada7cbc5d70a723b9a73ac39f1ce93cc617f8f309f2b0eac7c9c6fb0f8d328e60686f319462d9a7c8c2850f8d3e3e37887c69f1b170c65f4f8b85e20dea7c4c45918693e1e325820f0d193e162b38f8388363e0626884509eff3d7452a4f7d8bc2159a7bdc04d19c93de62258f749eef03242b64f758a6e159a7b9c0ed0ad13cce79981aa9ee3218c449865116321b6c2538f6b03b60c5c0688551027a227c03e8ef3838a3bca784c2e90b86164c5b1837b01923c227b7c8ad06253db65ec87e903ba06241568b010e6a3c9a790cf210fd1)) (q (ReplayFast.packedGroup 6 0x10040b085cf103e3faa847d08b12b22e546b989c70022003c00687eb07b6419a846c011001e003418d89550696417a83cc56b12bd413613386d69ae72034196d0791ae641344e3832d0ff54136008800f001a1eac4c78031004200bc845895b12c225645db892b166e2e5482689af0d061a1434c86df0e0e1c6447f890d136e255c64f86470e8a1afc3e387c5076a1f9c1088ca90fd20edc25f9000a09b41e4008800f001a422c4ac8b9512b6229c5fe834505ce263c4c4890d0c7e0bd417e8935134241341cf83db1a6a269c3f58bd911763adc2968846a11741e41a290898022003c006831b0f6625526b9d079068a0044007800d063625543d98011001e00346b989c70e6225645ca8d3520cd35ce3989079068a0044007800d063625543d6875d0eb61d544868097136e191c3d98961166e1a2c22c86211ae61ff2843c56b091e269c2c289a2a10b153c45d50838ab60c5283cc011001e00343d6907920ed42063e38956a0ff149c247507d83ce32ee65d87b2a0f7067c0cc8396a0f30044007800d063625542c49068a0ef35fc4af49ab8eba1d6c04b431ba0be0044007800d1356255c408831aa0eb190c322881aa0e701a4015802f048a092415c82e4973f079c5cf431b8f6e41344d3831b1346161c7258994a0e3251c3ba506785fa23f276ec36d0f750c6e006800f002226ac4ab869b0d4e1eec4d788ff121a079c76e891d19f61b7c18d87daa0cb0b641144edd868a41344d382e71162419c18a49ab85ce0044007800d135641ac76e893b0d361a9c35089af11fe243400f86f3076635ba76ed071135e3b7482dc011001e0034405881520b53b763dd83b3209a269c83889af20d626ac1738edd20e211ac4d590650d5941c64d5904d0f560044007806b001a00bc7b5869d0d2a1b7c48688ff003e41c43dd8011001e003447f83b305b241b44e3832d1bc141c640589c720df0ecc16c906d8e76367a835c345069241a64ca9061805a00ac7764b41a0c2007a4d5cc45006200ac4d5848f0f6e2d043de506781ae0d944ca4b418f5a0cbc314857c9357268c4d588af16522d044cc87bd20cb41344d38011001e00341b6858712212d063d58b41135e41344d389a3086a079c5c589b293571eac5a089af209a269c1738011001e003483280d7132a1ef41b688ff076626aa832c2e707660c4a831c1a30c65279e4f38312a0c310cc486431b863601a403382fd0795417e17a899ca0bb1bcc00f505b938e007c21989b29dbb0044007800d0d461a8448688ff1dba268a82cc943176e1f3a82bc0d920ab10dc2188b14a0a71b7c3798685135d414666c896aa09f140c2df504d8f5a35fa825c1e919694126389871100e5411e0778324a08b0f1c1e4807296d71f6c3ec83c707922daa821c3c3078a35f403984df0fb135a66b485e10fba1f641e183c509be01ca81cc297207141064b887c6a07f1c1c3ca503d8a4e123281dc971122e199281cc16f07a540de1478398a06b079c5365033872a0a341cd50318ee640be5c887b2a05b0634319502b855206f412950299a220e641608de2a04f07fc340502587660d1c0f390169f5318f43d48fa90cc9408e3d780bb06060102810c6410e6a199480fccc7203b24544a14fcf8c823f3c699501b876e06a420350198f8e1f141db83b5098a3eba80bc917115a405633390138f460c424e5c5391fb6175c79785bb139616fa756c5eb0fb21f7414d8ead00e6404626d81938c6218ec0c981b29d5b05d40bc8eaca01f0fac1c9500d9f9e1992805c1ff0e261c44191832702f201ca804c64505d6227a589c1e11625247e1068d06906b0ee4238c6ff0f8d11b632282eb117510ce379863f0e7611b4219868b187620d44908ce30052132448a8bb7128a2d9c3e38f610ee6059c141805f109e23bc238851688671cec23687e70c7e1bcc21984f3123e25144a18917176e19943e2840b1eb6132446785550871400e1af833aa00300e4801491f8e7611b43f384f3086600e43f4891f031618fc3798f610ee6211441488e911ba40043328b2912e61f14803c4c50a2d40062798ca388161182236c73b0c7e1bcc4bf897d1302245c6718bb7128e2d9c3328c19181a328c3e287c71ec20a0c0db84c902ce21044398b0503d510ce39d863f0de610cc3f3897f1302245c4a3846d0cc910ce39d90010e761bcc219900588de1dca219c0390e7618fc37989451286250448b8bb7172a2d9c3328c190f8a1f1c3f482830866059c48f9003903e3ffa800c63f0de63d844a28943122e2edc3328d3f0f8a10b450c85c31ee9247e39d86f3055e0a94606891f0ee93ffe2798ffd83162c027fdc0cb05da0c4a7fcc3b3069222b448b83190622034c06587a305d6199c33486fd0dfe10bc58a4bc98ad215ac0be8bc8963b191c58e4ff7888e3dd27fac015002e00f27f9c5fb183d3fc62c38aa49d470d3c7514fef85d23bd27f6c2e907523bd677a831298c7147c6314fd58afe3f362838c229f57162c54c4fa9885a159a7b8c5fb0fcd3db638c8f2190261f62785c58914913c2629685a29dbf204c3ee46bd8bd6175c56241c58d7a000c53383db0389228e7648378838b07144518a691e4215244cb8a0907520ba44bf897d115a2edc4538d250f8e3e541bc837b0b8e173c2e886df0de61b8c1258a5f104e21045308f7114c9228e0e28edf1146) (ReplayFast.packedGroup 6 0xecc4ab88110fb5008601589af131e2624010891b123a20c44588315063242043d282ed05d60ec485585c320aa1572852c6a316e1305660a8b6ea12320143fd508f832a05424dbc02b135e42045b38319136e0c52840c3af03d20c6282dc02b135e079c48a8bfd19f62e2c18c8315050e26de1d889b69f7706a406a81689adf0e7c1748d6e9f730edc2e687c8936f00ac4d7898f0042132c21889b71911383e2fe87ea9bff04341a14d818776034c18c4d738866007a5a5c221058e42da18dc31b1339271e3a287e8937f0b343cc49bb885e190c33449b79312008417682eb103526ae1068b92934f11645c949a3a0b6255a4d0c3df1075220640287fc86370c6c70747b98e8a24320c2c6490c96208204bc5b70a161b52034c75f0c362002033c183030a1faa018c73b121900be40087830ff900b60d98638805700c4017802b137e019c01689bb0e323602016c011001a003c48680671f7626dc018802f0eda1ccc03486870dbe025c839802c812f00bc01880690d0e1b7c0338fbb136e0044006800f005626fc486873306c600b647f82d9005a1dd2034c02b137e019c008800d001e1a6c4d1806906ca24442c38fb880d300ac4df8ba300cd00b6007800d002200ac4df802d126a0d1c03483d500ce3eec4db890d0e6625044a58b9510663e8447e83eb219d01ae162822080d3019c01589bf1a86019c7dd89b700220034007890d005626fc18d869d0d3623fc4d1806904420cec1b28011001a003c0354069801e003400889a3063601a419d836500d724448478587134d01a6007800d002200b449a834705b2083416388110f760d944888043045a22045b68c9f0ff6271a033c00f001a004401589bf005a24d44ab806b138e019c00f90911ae61a7447f906f1219019e03589c7001a003c0088957005626fc0168935063601a40338031005e360434a83d30dbe1c1c3418b05136e18f4486897312d61d144978b951a6a1b043f490a511f901ae01589bf00d201ac4dd88090d2a1ee41b190d307e20fcc1718097135637fc5a5406b80d60f544d0406b80220034007802b137e1db4486908111fe255c6b9802d126a00c4017806b0d0a19444db909b8e6616ce16c83b31b3d00b618d802d005e0d7c193406ba122420418d806900d619bc39687af0b660cec1a187b50ae61ff22d9c011001e01ac1108095058e0afc40085b30db94246034803100d600bc34386830ca21cb24d0c00d001e00444ab8d730eda00ac4df831b00d2019c016802f07d60f444d08329126a2c144bb88331cbe2664840c3630d3a41ca015c02b136541de1ff8ded8f8e36a65db88c28b6716cc2584d7f841a0d0a015c011001e00346f688ff20ee1ec4018802b005e35fc00f82d90f6625844a38b3721021b7c34286870c7a194435889b70e661dec6d4868aa1030044007800d1bda23fc83b87b312c2251c4ad8bb71afe007c16c90910eea1ccc4a88fbb21014246008800f001a37b447f8d7f003e0b6483b831b005a00bc1ce8329126a0ecc3d9895712c23eec4a390909aff0044007800d1bda23fc83b831b006200b40178d7f0d0a1b7c38c89570f66256c5db87c7160a0e74194899c9aff0044007800d0f5235fc4d3858512761a5c84d50d585da22ea869c31b001e1fec3fe89ab0eba0674868c2210685433e3f489c6a0ef0c6c1a2834f20ed425e2e187c4a12326dc843c7330ee937b6007800d002237b41b09079a12224426f6c031005a00ac0178ded212e1a6434182490f521e3c8434ded801e003400890d1126a0d2c83c89570766007c6b98ded0f6541e6008800f001a433c83c90730d3e24ea868c31b005a00bc1ad8326a19f1c6484b50cb855e432a866c1bf036e0c42865c2a307fd3c8e3288f22a19314c445d4d738022003c0068d7281b715742c480da9d8b052c76250c787820ca26b9c6e30de635cc4a88651135d42462c49090a18b171c3e44e6f875e39ba861c3ed072543061d78311217f09f41ff50bd84ce0e6a85dc87101f942e6279868a905720ac46150b7857e1b5a85ac26707da0e6a859c3b307fd3b8e0f18ee29d6b0ec475a507f806200ac352907ea1631fac5ec85fea15f175c2b650ad85860e6a855c011001e00341ce83b312ae20443ee50a98022003c0068587127642a44dd86a1213542a637987ce9a4f0e7469350a78e962112852c24b1635428e37e866d214313243e2509f815a04ea84ec2bf04d93e4e1dc8f92a13700c4015907ea1331b7c6895097806200bc34c8686a12b14e42b65093801e0034008909192be423e29b8d7ea11b173c3e24847908e3c12845c40d0935422659b8c60a0f316147dc50779c1e2672313c77308de1a2a196c345047d0c6e31382fd05ea0cb40348067005a00ac18d8995020e417c1e581250c561f72313c02d00560c6c4ca81070c4e417a0afc40502be0ffa833c8070ff1417e3d6857c865b0034008800f12ae0cb483350538c0e1ff2196d08d065a25c45f49088865b0cb43e383a920bd0c6e008800f001a0c6c4aa87ad006200b42c49078865b0044007800d065a007c3d58d73806200bc829432d8022003c006832d1ae6204c4ab4feb83d20ebc1884d738f5a0044007800d20ee423c8458965106625645ca895b114e2edc8468d73138e0044007800d05ce419c4c7898900420f6c1d18d35178a3c745ec837b06f2)))) (q (q (ReplayFast.packedGroup 6 0x2a4053808701121c643cc879f100a1daa645c1a70801321e642897f0cde263451b80a9014a2c5c66687d90d2e28bc319880719e532165138651145618f405480a319c632143388b17199a1a5c2438a2f08b2353a642cce3144e1944515863d0152029c0518b17199a123c246867508b21a2c3988733190d263658b898c97c705341cc498d815202944c6863297a31ba4333498d991628bc5e88a170c1a28ec2fc87a90c7a02244c6895b12b224545ca87e70e62334c2b38a1b17c6288c64286e91456196432b8469221222fa5f1c65117c5334e05480a700ca440433886750f31333650b883914661ea403285850b16286c50385670ad2038c20f91010caa22fa4c6c83914661ecc4c687d699172f4450b88391466183451d85f9014a028c666897f17d21ecc2c5834519cd2f465e88a2b107228cc3068a3b0bf21ea404380850112180c3eb88e51916159c773842d14461ba460e8a2f131a1ecc59d8fa8991720e45198a2b143614b42e387ab0b12281c6458d53144e1d143f3897d176e1f245e2839d21be284a645ca2b0f821eac05280a3010e02140318061011200641368101024a03846e38f1707a6289c1cc8c8b16f92f4641c8a330c1a28ec2fc87ab0152028c04380650ca2196432b8a27144622fc2198a2f17a24434243848f0aee1a9466a82210f6625645ca8cd297a31f5c3068a3b107228cc2fc87c10f52018c0308569131a02e407487b307a6256467b8bd098fb1bcc63e4e158b8e1f124e4c39d063120e603287a9162e440c50d8567083e44542288a23222628bc2b480c9085a1f5c31e80a90146021c0428089144e20e432c88bf01c603a45038f171c2a28ec8858ccd12fe245c4568ce3069243e460981e7139138564018a370de619945948973160d20e688a8a23222628bc51380650f522c5c8818a1b0ace107c228842d0fae28ac3708733107228ec4018a371c2a2ca448a897312862c1c6638a0f17b6282a41cd113145e1ccc88a8a230dc201943d48b172206286c2b3841f08a202a4051910b198a25fc4c08ce3128e20e466389c988b2272288ac7a9162e440c50d8567083e15a404486551dce11a445f80b70afd444e40a87d6a20f36a420051038fae441c8818a230fae4446513910f9022202c51b8433147525e68858979166e2604666510d883e11524bcc0a9014625e4243510b815202946fc5109821615fa881c7d72206441e40a8a2ea207195432988bf00ca022432884b314561f5c58b87a9015202940438085220628dc3718633101617e451d8cc512fa2edc3e287c70b8e0e8c4728a13220b05342df510390221f5a880c41f08a1388620f8e20a1ff183463350fd90460bca669ccd3068543ee0778568a1f319a43d1831498eb079c63a89c29b6b0f046da50f78dc21afa7c0caf91f0143d641983fe8023004419f50f382f631ac878c01b01e943be13486daa1cf0c9c191817921cd43b617b832321d70ef41df8072a1d30be432a832706461a04341817909be439e14d8072a1cb1d8440050e384ce0e4c16486d69f870a947e150e18f8a1f2437c83ad1911437e1c9839907aa04bc3f88f091142260a86ec2d90f662e443ba50db8caa1a1286cc4e102fa01ca749c5331d25435e0b5814ea1a7433c2f88d7b17ee0f0c3ed50cf8fba1f641e28bf6a16f2c2c1e487dca157245c45690130cd142a62938630a1271bf464e507f85f20bec4ca50798fd22f6403382a7160141ce02f89390e0141ae32f901299231ecc59d8c90a09f14e48278c72a0d3281c00a801700262442830c17901e5416e3998a7a817b0c9c05e8cb096d70b5c41d400d801a2daa6b4c00d1ad1410e0069042a08b00348224fd1801a3f427fac00d1fe92ee60068bb8a09300348244de7801a379a805c00d20152f260068bc8a04700348114ead801a3ab26c8c00d1b213b660068ed89def003477b4eb3801a3aca716c00d1c5939a60068e689c4f00347134e2f801a38ba046c00d011938960068e2481170034045403d801a00f24f1c00d13c5023e006808e807f003401f4041801a0102718c00d1c6135f60068d7c8e5300343944d7b801a35ea610c00d184137a60068de8996300346584bf7801a2fda591c00d16452d760068b5c964f00345934073801a01ca58fc00d163d2c2e0068b0a964300345904ffd82fa05c41cb4e2189be11426c1c4d10961358e0b7814e962b0a2c1354b138e421f6a4dbc17102a126ce6c187b2935f13ac7fe49a3868a0d024cec8070fb92666192832906d208124cac7ad131f00347104989900e1f6248dc43708622c4a08bc63f0636045c418891a822f2d9c4b78116923739f458082290502207a418c2111d961a3218dc1e5022f077c58a402b801a00fc01e82e705d2358c47e402183c20bac18a401180d60cf2007c10d06790036008800f001a00844ce802b06be0d7483c895480570c6c010d06b136600ac4d78011001e00340108955212616244ca906106c223fc0f387b312b6245482d8559171500868498011001e0034010899906c620c449d907f0d4e41ca010c021022d20c62c39068822f00ac4d78011001e00343dd88111345008601589af03ce424c008800f001a0d94488858701ae24ec486905b1106230c0108cfb17161b7c2aa89b7115a25c441890a912ae20445f7801f05b208bc08b840690630044007800d073a) (q (ReplayFast.packedGroup 6 0x461e3718a7aa30b067c0cb85baa307271c53c518184c21b5a8bfc1730c6545f62328578a2f716242c58a7314e245e6305917788ca34da8bac3a3218945ce1da82d707fd427e2d285a10312427a8b8c6110eb61fe28b7c6a50f3d45b616e879a9e2f182c3078f16a2d7042404550d7832a02fc86b51698a5218c28b3c43314f94596059813aa2c7092c36051619a6a310c673515f88b232a28aec4351875456e45d915992fa1fc2685cd0b1905455e2838c06a2ab070c12a5153950639267248a7aa2a3339c8a7cc431ead453626984b2a29741443e251499516079c52c51478b8216dc0b8814ea28b2a443798a8aa28702fc0a7512980c21ff489487f8a2831bcc6408a76a27f320453e513d80c2004c7fa513b8c7e199282dca7d20b629e289cc21d067544de0bc83d2a2670fc489951358c3e1d7c3fc51338ec21fea898c77107fd44be1648766a25b018400a80170026255a245c48b091a135c22a512b8dbe1b544ff512983362d32893c42d091544961638eb2a1ef04342be4eb380c23aca812d02514c5000e1118002a0431b848104cd38a6e334a825c6ed209527ae18089ea8ecb01840b680728ec71d8c04a87648637009c18d491b804e246a0e2c307038939f601b8e7ca0fb0d3c83e49fb8f5627ea877c64121ed35be1a38d6e9cdf0d1c7374ef78a6e3bda711c50b1c4532a63238ca89c631ea471849af814226ba7ffc0391ffd403e32c90ee9de70bf48074ed384f63bca72ec6531cb9388615f8ed28ceb19d47104b1583922c52891c061002a004c00b890c980f01846034eb3802a3aca890c2030d09447e4b887c8a23b042c008511b803207e46585119883a14dc227511786061eba88ac5370f5d444e188831905da0372888c2fd07d60cea887c2f5020e0d7419f510b803203ca884c2f51962335400c8010a2070ea44f350ff86d61ef287cc69d04fd437e0778367064d3ea61d487c684ff0db43de4229850609fc1144ec785fa30c2102c1c9040939061e087de96ef2ddc2434df981de15b26e3c2690dad343e0778b62971f14fc5c74d05876640948204c619652318267fc21b06752f761b187ba96f3100420382a503dd2cce00c81c719612c5e21e856694770ed43e34a378c8a06dc33344718ea21fa4157897a87570eac2384a33922a1992517c01b01e528ae47887e8944f1a8c3de4a2397fa0c6250dc281050e101a509c27f03dd282e1ef87ea92f718fc34647f385ea400a3ebc53f19d50cb637486411926199c1ce81db064502a60e38204814f0d543d940a58dee322204cc73516f2331a044c7090fb1021e36f8b3280c705842004061813228dc6878a1307461f5c58b806114360cb405480a5010e018c04486330bf2029c4b8897f0f8e1b7c7ab8a3b101a1fcc3038a2f0dc61bcc5158a230dae25ec74c826a814f029c5198d0517b9029e6878a130fae202c51d83db014a2c5c05486330bf220545178099146e0e8c5138ec71416029c16c8fa307fd289e3eb8815145e0d8c5138dd119fd343e0308a1b0a6e0cb46754cffa21e288a67bc5cd0b96207a66fc3b7014717443e440659066101a030ccff14760264032854901520294051806300c22c5c31985f919be343c3f5810706ba04941e98dc719ed343e6878a331a0a2f9266fc549014a028c0968cdf0255343e687806496d70b445b54d538df60b5c3ba4d4f867a39041a04cff8152029458b8cf38c1a18ca677c5a10f8a12446794ce1839e0e6a507c5450f5d029e05380a3068a0d4c1a48a0b141e289c2198a2303fe1a741244c3d81ae0c62596c6fb0f8e09fc3ba4a178a8e2cb2503c1f9065123961ee87510fd102160218353187901965038099146e0cb405480a50146021c042808900ca2c5c6708a330fae18cc40588150bf2180c51d8a2f11ca171c6778a230b0e285c34d8a270ed2123c39d843f0fce12c44be8bb71a5e1f145158cf38dbe1b52677c7d7102a44445174ce787461f1a669c7ad0a8603d4194497989d613dc3b940998152029404c87d71022204c4038a331bf225e2666c4af0b6d325e16c840698cf1da436b40998bb602624bcca3b12f228ba4c6c3c1192d25e66828cee865b319c5118065065a44344c68a37162e334c3eb860d102628ec51789791999335619380b71961334e58b80a9014a18ca642c42508d122fe14083fe90731b7c3b887df073a0ffa196cb170f52321420f8569065a196445f80b710722dd211ac343046a0cf241ccc671446022404380850f522c5c2b48c85083e0cb432c88bf01d23c5c31e88391466289c21680e3140e0d443d9895b122a19a40f38a0b00c608240329101014e028c22c847717260834121432d945601946338c85220210b451180a901460cb42468459144e334c51787330dc230ea669cc67107228cc0328c85220202a4051848d144e11646698b3712c234143d94cd3931a28dc31e80a9014e32a43458a3b0e6220143ce432d94561ea46338b170ad201946429101083e10b441c8a3308ee2dd405b88bf039a074c19686a51416334c59489610f660d3c1ac8cff141d334e642842d18ce288c4c68a37162e18f43328c878dbe3c82196cc67144620e451980a7014628bc355832d1921321658b87a90acd319e642897f131a28dc3288c8719a628bc58b86511456263451b8c67100e28ec8858cc498cf319c87f8cf299a7) (ReplayFast.packedGroup 6 0xda41914d719ae2396a959caf115c633c456d52b1a5664ac295bc7630a194ace32a87d6a5634ac429c904f256614042da8578a56b190483e52b3a56214e470052b1879e14fc70052af86460ca41b380f4a55b0f3c955c53f0b6d4aa61e28072a54f135c22752a5868a0cfa951c2f71e5d35ce6b98902a54301cc2538e24a53f066c0ca839aa53b178c5b1529b95b6171c55e5299825a3744026529783ce0d1c1155295a11225ea666c54519994a4e3d4857f0afa141c642529184221d263a4868ca51f183c3059243802a490a946c4d709ba18ea589c3c71625431e17b90c6a51714e48278d6d0b7d4a262f085391db21f643878bb902de05e482785bf1ada15b2943c7570eb244f2942c79b0f2a0adc144869905c54a0e1a58d15160d4a0604880930ecd49fe2938638a4fb1a64813527b85e2336293cc6e30d7d49de3d58326a4eb07cc5ad52739e1e03bc2b484dd1afa4114938c1fb06553c3e0778f0e943f04d450f526f86aa39ca936c16f02a549ae310926aa3ef20148fb526b8c3e3aca934c0ff06dd3cce0c18f32965f0fcc59752678dc616ca932cd330dc2407a6f5c19905fa0e6c6f5828d04d9498e01f8342a4c30ea47d48e7506f5497e17f808aa4bb041c2c08de10ff20fcc5a650918eba424292dc41f0acd49661d48dd6a4af22745bc5255843a0d0a929c56b13e603ca928c21d0681493e3128566a49b18448335229a33a15a491480f29c67005c2338e32a4970c041f8821d231949262c48585148537fe1f98dfea48f0ecc200524585761e6a921c013002e254a920c50b033e0b2400a523f8216150c2c1523d90e220f28b1d163072543d687a8976a4770b646cf523982ea06ca838c6e320e148de0bd80f4a46b1b7c76a5233a27a0fc4892880085cb091c122829105c948c63af8800a45f0bd41ad9138a45b01cc915c44d0acd48a603781730a5218ca913d19d0ad148960fc8326a447080487386849c6738cc2a08582a4430fac400518f8c12463a90fc75905be1e6290ec2fb05f2254a90dc6d90daa075c13550a78e9a429a90bc7b30b0a2a7490b835514c1486662c8c06a42f011c672910f020e06bc10e8c591d6548563d983511d2a2922909c5c70b4948463c9878b05393ca62dd85b7028a129c0394281876623144b8897f216610045828c81050241e40b08f28a41f15142a3890ca41b0ffc60083109bcb0f0c6f2499d8bd62672905c8071bc14826353920786c61ef2902c35b05ea439a901c357149947de63891f724031f6c3ec85f3208947fe0d783f3020606828fec1f30d0533c63a28cf1193d47ee0f88322a3f31f743ec91f78e3e41128fac9c30c7e2f02793c1f90d0933de4ad8959176e2e547e28cf71e4e1d047b84f2787c63e54793884521c133de4ac8b951f8a256c5db8f950fd62f642fe8845160233dc87051f38b9a20ea8f8c265002947be2f5898891570d2c4558c8ca3db1eb40fa83c7065147ae3238afaa3d3191c8de51e784361ac2715d1e7078e0f2471551e78f5a0ca48ee856123cb2ee43ef51e38c661e4431a51e18732065c0a851df8a3e18ca8eec7ad01e20ca28edc7df23b30f141e18072a3af124c41d4e2b8f5201cc5dc8e2aa3ab024c70851d3819215ba8e8c42d0add434e40990d2a39f190464986e916a131e63f48bd918f122fe14388bea17f0a0c85f51cd84ba0e4a8e5c735187147263d98b971a6943663ab87590025018603090d8a1cf018487350ed80c243b2869c06121a5433e03090cea1d30184874400d80c200326b4c0611ad1410e0309042a08b01848224fd180c23f427fac0611fe92ee60308bb8a09301848244de780c2379a805c06120152f260308bc89d5b01847564d9180c2364276cc0611db138b60308e2c9cd301847344e2780c2389a717c0611c5d38960308e24802b018400a401380c2004a00bc061002d38ce0308e329afb01846be472980c21ca25e7c061179d35ee0308d7a984301846104de980c237a26b5c0611ad531c60308c7097ef01845fb4b2380c22c8a5aec06116b901260308048809701840254b4d80c22d32039c06100e52c7e0308b1e961701845854b2180c22c824dbc3990726065c4db51c783d22d9c143831099cb0d8467251c58e121b628e1c0610bc6177c03951c18f5a14ec29e832703e200f28dfc0ef02ea05dc82387ad0ad146f6174834b15f546ee41e813110912f463208bd0a33f14dc17e8bb30c1a042c08688010af2142489e919f058646e61cd91b782de05428dac3611ce13fee1a48ffaa36720346f051b18ca619544aa51af80c241143ed91ad85320ca277ec061002e3bf28d5c0612356188430f8012a3570184310861f002a38cc4aa51a98ff644941a1502780c207fc813868309be439a8d3c6350c72136429451a5902a2fba875c06121d523b614b817d07a1214e4298868819f23a447588ed108a207c10980cf1041468e0308b0b0dad3bfe03080171dfd4686282853f0b822e3c2db81712285467e1f68393058620026f5c19f1bd5467603085e90bda01ca8cdc6db0daa0b0c135519980c20054009801711f9465e36a86d90cb24656160826aa16f018485b87d8a32701842258ee70cfe1a0c4f984e1053201ca79bc7ab0f52067479b51918a021084258518f80c2129c03985dd028216ea8c6c10b0685450e0ca9142a317046c8c4c1730365))) (q (q (ReplayFast.packedGroup 6 0xe3c29f87af265a4d3c8e1857d03360304701803ca65b006c25793388b534434338838f267a4cb420c85a926694cbe2ee8072a65b4cf41c785a9221a19c4997844b0c2a1ebc234932ca6274d7498987c4a65f4cf41c785a9221a19c46358477265d4d4630a801485f70be417d898ea67b0e3c9a8801b0a8a4cf29abcab126ae2ae29aecd2526b729f46978a7aa6b30ca4191835d01e94d5e4e38aaea6ab05ec0be8328a6a70d6c9854be78e8a0d3c5f35351871e4d442f1910d089614e43389337129214e479291151aa217029a8c38f269f4c74635534d83b202329a5ca8715720714539534986ba0c8a9a3c35d26154cc65678ad90c7e4cc2701c25f002a19647015345818e022a9a1cbc5151544361c785d7221949161649244a6830d8c356533f86d21ab299ec41b26714cee17f8301011d4ce699585c0a66f024c0cb8d6d0b814cc65678aed18fa2b9a886c38f09ba4aac634910d26614cd62bf9333866e1eba998c545265f36b4996c3370afd4cae0b88197029d0e3e301838e9c3301045c74957a1d60ca21c7c957071e3864994cccd142e4c9e01e80410b014b9e36a86d90f520e442df495792ae4b9c3018f80a613185c7c04957871e255c33892df1c324c240cf931ea6130e3c4ab867125be386466689df08ee4bd4702803d0b0138162a38e0500254bd60cb808b0a8e16ea4efd31b264e113a4abce19071e277c9738f8112ae38641c789df25ce4c227c0c53925b616ea4abce19071e277c29c82c912ae2be47c0808d08ee15a405b8b74a5a73dbc4bf4b39952e2a0c3d982e91671465e5678aef15da4bd456c49df879e4b4c4ab89df260a16dc711850b221a01c48cb49df879e277c00b85bf08aa1ea4993c0712335255e1648e35232d0e3e1c7932112ad4c9667689c6a647285c98785b6a64319c43eb51058a8e441292cca9315c22bb4573925914fd3e964e38a8d05d20ea47d28fa8a5c32a4c57792e114d14c7e29f9306a63b11dc4a4531b89a2106c22752f78afa4bdc4a45319951a1cec5485317952629fc174837aa62b2a5457881c51501255e30189569dd30bd466a833e92af3ba44ab83f5012a35b470c92fb0b6d4c4e54786e315214c4657286e315d5255e1c786711c32255c29c86070185255e30b89569dd3024c6b692d299b70ba466d4e3f8c8e38fc4e34b85970a267a4abc38f0cfa19c470c83f301861eb42a28547007e00ec01e930f067e16f4980814f00de05bc0b5844f1ed60ca434f812506dd030e3d785bb0b6e030c987438f92ae3ba470c928b029a0e3c29c87af083e263a987cd6d0836023a986d3011d3d4c2e17a8326a293452453753098a724c1e30a92ff802e004c4c752fd8afa34dc89e92f78216119c02052dd8a7215a4980928aa5b74c042b44ea79d4e2b8a96bc9ff15be2a4456692f717a14af65478a8b152632445484ee992ae4a2c0cb93011dd1255e96d83cf12ae386495e854525b94af61e7853f183b16fc0a6898e92af4bfc96d8e19183a255a956c013003d255e96b82fd12ae151497e49578cb633ac2a3920f12ae35cc4a94b4192ae254c5a08902983b386496d92ff183a0f3c96986a108a615147008016983b4b5c1e792d307aa10b495692bd0bf218549218017002625444818c1d003d4af617e8a170b6e151401e8955007e2544481801f067e0d1464852ad885a4ab42fc8615002e004c77e84530d4a4af41aa8efea5af0f3c96992ab260e44f45c752bda5ae385c3f5897f17d21ecc95e52db9c324bfc1e792d325b6277c9828e00a5b70f3c96d53078c3616dc982c5450a8e023a4efc0170026277c22a530382de450a97fce1925fd4c0605c92caa5ff4bec1e785bf255615fc05f8337007a4bf620f87aea5f715142a3808ca5f327fc3e352f795fa339a97ac43315cd385e70b8af0a5e72a5454089c314d54ac6037807107a14aae23b841908a5386695592b11c324b9c97452f1876629da975c7b514054aae9588e1925ce4aac00a52e7833e065c63952cd93fe4b9c56852aba556196496f52ab8122386429c8019259a4a2a70cd2b1003a386495586550cfa4bac97780150296067c2de8d6d094e09a422786d70d2e1da2977c303058a4bb613181d8a5d70fb41f78014a557386495883cf2556067c974c3e700294b9e57186e115d14b763ef83850b7d4b561a28322a5772bc495d92d1814e29b270cc01d00324b443d4867108aa0f3c0378e190b6d4b4695892d508ee4b7433e92d11ada4b7c00a819f25be00540cd8580a5cb2a1c971c58914814b7e16482c10dad4b4696892df033e005460382c105fe0762970c00314fd4b7e2de8141002a301c16081d90f5a16da96ec01d08aa0f3c969806f0032053c96dc53f0b7d4b665368af115a62b7454b8ae515d60b6439983a31a2d4b5e4898b29172a25843f587b315dd4b5600e8453089e195433e806f09a24b4696892d3833e065c2de52d180320054603814f058216fc3d681d8a59f0fcc1f88014a59b15a4965c16d029d4b165ca89c6a5634b1495880930032413c0a7816d1dd130b61748c2ca58b4b142808503129103de094812b02e603da964c6470d194b1e5588647155d4b169588615012616e600e80190a7e16e40a7806f089e4b0e23b8578a583186c2de52bf8cd23bec53d81e714c94af65708acf1df62bb295dcb3b1c2d4ae640686309cb7) (ReplayFast.packedGroup 6 0x30c24094011fb64c349b292ab071e4d8407381730c7618cc3da86050c1235cc798808ca6c34c34a008fdb26ca4fec955930d01861a9ca019401088e12047ed93650a720e3c9df8e011ae64d849fc8f310f5650169d48010a6f729b49bd8a82a80750047ed80e90a724c349b2844725564fec9df8e011c1a02346b95401a61a0f3c63493aaa7ff0bfc4ca53fd8e761a429fdc539270a4a2c6b693db81264c02986c0c3255619c434a869d261a14e49ed93f99d9e1eba48cd3a7012e24629edc671261a14e46a653618f6a0d940c952aba5564f6c9b085391f06114426e938ea7ef2b2453189c314f14fd617a835f26161ebc9f9c1cd139d4f6e061838f0d363712955d30d25554dee3798d6e973b18fc0f38b9d13854c36061869b0ce231ac98d867d1ed601bc96e8daca6130ca4191836b01e94b763d685bf1e6a35428a7d14f178940b68af85789c9b2f146218d348187030c9ed85d718d538b639d8d349b8b4cb46d7850908d116e63e4847787460ecc537426b8f921f1465786e3178a2a4212dce631a69030e13580c30fbe096c23b853925164dec2db8d6d01264c3223bd31b275509ae726930901861f7c12d867104d61a648168539012e11a4981426b8fb21f7c12d867d0ce21ac43c18dc50dae4c6c1468e2d02f23a7a12dc4772605030e72680c30d321a5c135825b071e4b74301844f00de4c6c29f85b90b7a450c6a88583068611a49f8c09504414fbe3a28ca9193e1f9c01c93ed855e13cc0c585fe823b0cec08e8342a7d70f6c54253e982c2101a9f3c7eb26da1d148cc53e58afa4f8e2838468a75714fc9d553e18dc61dd29cdd1430b75030e135825b26123934338838f27b64e6c358853f102e030c0838fdb0c064f7e8c48634a7bb162c52a40c3846a0bfc30180c2a7374c6c22784d700de180c74a939b0b794f6e29f860325854f669af8bfaa7af2a3c64f8a8ca7ab2a440e28a7ca79f2a3c0e28a7aa79702fc01e5187a30e29f29c1c3db152546661ed8a8c84d7096c13549df833a277a86cca9715e24c4467349df832a16f2135c0931ada4f2a12dce4d0ce2277c98493830d3219f49e78539012e436436b939104b6180c639425b84d638b412d9366a1b31cc43ac90d92332490c77f8efd27a734d49e8c35517c94f3e726867113be14e492f87aea79b18246399381031a1e0c3c2863693bf39349c186970ce24c6c4ef86d50db61d5c8f893cb8a7e3cd29e4c0ed244d025e2568096a78747c49a65383a7864c247268671071e40b422685390ad24e142568f25270631cc2bf9377065e4e1a9e3c34b15054e0e9c19300a78b0bd41ad8322a7874c2424088170c0618c2816d31b089e277c36a86db274e01bc00c902d01261da2981c6030a7e16ec9818580a78314fc9dfce010c124e0c2dd4ecf9d9e0bfc18088fd038a24d2700c4ad1c014d3636b9125269a1da29dec379030e04f29ddc88b27614ee63d683431d664ed401f53098a7e4c22032c2d900ca25929dbcc9714c54ec61bf837b05560952984d3090c3a16ec726819501264ec42258469171d4c26984853f27614ed63d6821f06854ece9648ae284d701b40a1808d04d54ec630b85b725864c6a9d7d23d03d54eb616c8a60a757180c2db53a9816e00f2726c53f1c9940b60a791f10a1616f2726d3651c9a18249b885bb090240b2726c6031c994e9e36a82c30db539369b285b71f020f3a6b9c0131ae534c65698e4d1a6135ce8969123002a35cc92153a5843207626aec0131ab94e8e9c8808c9abb44b489180151206357400f538381221da49c04e118b6e12b42b48f811c224e0a9d0c76104b61b5a92fc30124bd4e7e2fc8948a73b07ec191539b902e18dc0c681b2a5574aac9965363a6c64a2c9bc8568a73314146b65397a70a3a7a9cac3a906fd4e4e2bf80b7131d4e4632c91f10dad4e3e9c28568a70305040a4938100e549a61a1833b24d200f29c6d1430b014e2e71b8bfaa71333b469a4b3b96762e2a9c3c57f0f5e042c32c803ca70b16dc9bc85bea70716ec7c0876501724e0675d808aa6ff4c04194537d867a0cec01e821f22794dee9458e9f26f3066498053778c2a18642bf89eb227a3cc44c74e1795a62b945788e1715fa320a9bac4810c614dce1ed8a8aa6e33e0c22884dd0b6d4dbe1ed8a94a6db0f6c547536b83ce2a029b4c5e118d14d9e009814ea6cb175c63453638b6e3e040498d6ca6c311dc9965343a6861f246418caea6bf4d7c39d873515a94d7e56b874515bd4d3e29c8d37269e15fa103c2f7040d4c1e34a86a108a1443616082bb053916a613086da871f16a41c7841f0fad0e3e2d49321071e443426e85a91fbe4c1a698cad315d634c457853078a720f9c983535d8d321a94228534f8c2a44f299bc19f266d4d164e386ef0e9a3a1a103c303040d4cf63d5865926894c1e1f489490c2a005498353398c2e4cb45a687f8a65b185c4a4495785ee255a886c38f0b524c84634509ba5be098436b86db095a1da2701ce0315d90e461c885c09db3066c89e4e2396460f0c76c4e0395c229a456c8ae714fe1fde371909a8b530e3c88686710b524b7c3fb801d265a388c0cf80168fef0e3c2eb838f0fee16a4886867125be31ac34b934f0b561b5428587688fef16a48868671071e380c2d587f70da94cd65498d2514fd4cb62a2932c9c0716a4886867125be)) (q (ReplayFast.packedGroup 6 0x1ebaa0ac07309464c9aa09cf250af14d160339344a7cf0a5c1e953c38a7e1a5c9c6c57917f23c942e0814d26fe1f5a614cf25185201029c1c53f0b82053412e82590082119c73d537f8ca6195401e530d95b232a45704e7b8a8a005c0a585c08187180c73d80c309ba4c3422b84550a8a4b0a9b4cca526bb0ecc53f4d1b9a364b22990c84f0ef54c36990930d0836151430180c308324d729b1caef1c9a2a4a9aec5c102e24e329a8c7c907664d6a9a6cc8114f54c8e7ef8d36871f255c17b828b071d0e1e2d482610b6212b46339033070e0e5a983c28d0db54ae65338ae9159a2a4453e8a4f03ce0d3460a52a194ba2ac4556926514e547367db8aa2a0c30bd46d64fc99f922a7a73dc5d7018536de2d691c31abb0bf48194cf586962fea633c30304ba0e6a630ccc714d530ae6158e1314f530ae709866d14c9307654e8aad0b0e29225a1cd6326fd2cee9b98efb26dd24d69b69199193e2cdc4b08e8b2705030e061841b275516d69f387e688a729cc0f38a5c871f43ac1c940f3843a0b2a061c53f0186114c1c785b5167603cc50b85b726462d0c61583cf0ad233ac73d906081e72cec2da80f30a7e030c1c78d93220a16fc1c489350fb21ed43d7898f03a60cea49ac0c3167614fc2da8d930b7e0e240a2910501e6114c1c7893525721ebc0e98c1d1c0e115260ec569023a418249ac617126a318259dc5b501e614fc061838f0fbe2cec99194150606473259dc6171b263cd460e8b3b18c3364c8828b41185719c46754c1d9b263cd449a8b3b86064d4249ac69511ff196c67545b581e614fc061838f0b6a23fc50b85b70b763ca4a098b4302960e2c14b893510021b343d7493589a24c1c25689350cb24f0a49ac4d1260e12b404687690dae19c45a048ff8b6a14fc061838f167623fc1e283c300e6134460e48ff871e030c59d88ff0b6a185c1c780c3167624d4615838f01862cec29f85030da60e1c3d74935871e030c59d853f0ce2025c1c38c308b6b14fc061838f0f0e1f7c2da8a172841244602085828b6b185c488838f01861e1c49a85b5185744145a045b58b6a0e541828b40926b24441c780c30f0e14fc33889190b6a0e54182899492230e3c061878711ff03cc34a80c30d423e0c88289030d4623fc486842d08a624d40f38b8b12262e54047808d007a00fc29f93710bf23cd4983807100de0e3c4884b3ba01e16d410346d38f5616d4369491192221eac1a14911a6d24a8467a92428f0f0c0c6db4387860a0e1c0468c6681e7180c079420786062442079c0f30a7e030c1c7842d142e16dc2dd8f2928261344256814b04c24d8c7ef820726ba2cec1c9830312aa02344d18786967709840a58a1716860a5c996934d0cb22d023c3cc611ab9081e9b1845301e6030c29f8f2904c216ec0a585b7095a0e3c21686ab16760e4c61582070f0e0a7259dca1716860a5c59d86591c5e38a400a4b3b92aa24d4481890d11fe3a2c0f38b3aa6c7030c079853f1e52098450b838f26c60e4c1819421808200f42c1536381e6030c29f8b43186139ee0e9811c81e7030c29f838f08a64d8c73d860301e54d461c9826326a1507e9af87e681e70c0c2db85bb079e051400c87af0ad2074c08e80f2994b2b845768ca5159d502e181940aa83b2ac4a0dc5891499506655c94178b122952a0ac5b70b7613440a280729cf714fc061838f264617e46c9910512aa24344a889a30c2e39ec4a949a3807a00fc4d154138a7e030c79483c30fbd2f36662873517994dae12e81d896a31b8c5a88dd6a41f4dac535402b8a8e1eb42958955126a00fc01e920f0056254495291eaa82324ac3604dbf8766375a64bc7ad0f5250424efcadf192e2992488c2690735114e061838f05ee114c48884dd0aca470c8758dbf12ad244622985390ad203a4061891128260bdc1c794151f064dc430a89dea82b03c4a0982f7088e43ac03983930f5e0974130865aa8270bdc95cc6710f5d384622689569223114c0618e41071e14e42b48e1112223e0c9d549118a7215a4a0980e901e243ec17b8481088e1a9495c90eb00e60e4c130825d12aa25449918911121a23fc4a985f906b239eaa09ce1101d203c429c82f70d52111c87580730726098412e8b410c0e4c8a708c0e901e214e417b867d089a43b48758073068a0e4c130825d12aa254499185f90c0e254c3dcc7b917f5114e061838f08a613746348c6b21d634440a68e10a823005410c92eca81f1ccc663540d976e4be2652cca51df54dde5768a6b15b61d149bb540b802a087c976540995c2029c532540788e220ea95dd2bb15dd277e5e3835f13be4df2a01cd1b1bad4fce5729311272f1ccc91d52eda5da0052229c0c3071e114c9d5537786aa2fea95cc60725714da63aa92a0a6c74c840615361a01e023c987c6d5274e1da2955c585154d384633e82f7089243ac688814526b1114e17b84d1079e43ac33e83931a22255c0a6876504c2097498740c3871e030c955930d26c24da43ec87df0f6a203c2298d791fbe115429c936326ee3842229d361261a4da43ef904509a2114c29c939688a74d84986936901861f7c1e4904509a24b743ec87b508a61a9c29f87af270a4fcc93b538f8a724e3aa00c43315154d960e28a76a6c3030ca008fdb261a4d9429c93610d424fe29b0d4011fb64c349b2853926c24fe67c19384a6c3) (ReplayFast.packedGroup 6 0x211c3288ccb20c22bc454b86990e0e19445f38a8305d20ea43428aef14da2a0c1a781db1365332e6658847258b194483050af8a7203c4a0a4ccba136211c383869917ce4b146658aec9ed314e4a164ccb94fe2a4c17483a914d219441ed8ccb115a14fc74a8a51069a3da41898ab5019242ba665c8b712fe0de43f4824b19954b1684d88470e0e1944a1a86970d324b129cfc3a905d20de2962d39f154e3a54962539f8a7e19449cf86031d2a50fc9f787310daa12bc792923f0b0604349c8803ca87f295c51e83a905d20d44780858901923f6c52e53efa3924f761a78359147d4f0e2c58a3ea73f2a1474a91b18b162902423c84723622bbc34b8aa90d324e7c1ae93dca6c306a441d51b1908e1a5c34c91b115da2a9c9cf835d258b162c52951b1908e426c34b8699258a2a945498ad915c21d145348a31137a14fc9cf8d4d068a0d748d88a51015634d41d183db12fe26146718833261a327c200845d08b6069c73e52c58d324b149a2c7b3068a4e7a962c69726c225944198959172a256c5db8699258a2b549a2939f85ea14fc6a686530caa19cca029276a68b0d141ae9199149634d41d18ce7080206a445f8bd926894b164ac8b9512c22cdc962853f1a9a194c32a895102164a4a9b0c959172a258459b8a8d151e4b163a28ca90fce11642fc853f28563532620c5d71a1d2f9e33c80c2908f426c34c86970b1e211c51c89c515ba2bbc54b8af115ca29b454182e907520d3c78087b312b62edc5fe894f1a4a3ea474d85511bba133478248478b1e211c51a8adb15da2b8c5358a81069e31043d9484797ce211c56c8ae114fe2a4c1ed83a9138e14fc301897d0b76229c0979316908f163c4238a0d14f629e452b8c410f660d647d2ce95147d31064b08959166e2e549f74847908e1ecc1a78c40908f163c4ad896112b22fa45db8bfd114e2cdc5ca92c51a4a3ea42668fa5108e28249f78a64908f0ea417483db1d360d3c4e387e90fd62f645c18ddd145227c442352c592c22cdc5468a59151e0d3c3a28ca917f6441622c939e9f4b3e9456a4be78b862f9c5778a9715e229b45418d25069e34525f3d10515b62bb454a8ae314d62a041ed8be6a20b170c8828ad915c24cd4549896b07b64b12882c5c30b1e44143d99361069e296c2c285d714b94d8653885850bae29ca882c95b12c225645f48bb7166e2e543e4910515aa29e45468fa587b63e92882d105141a4fbc53d5105875228449f78a8ea13b3ca42de87ad0d960e6284dc3870cde1f5a711c7b3172f2e5c70ed35f0fd1374e29c8566977b24ac35f47b9a38631ca302c5c11e4a4cb22d8c14507a5133e3ad87fe870f030c26786050ca21a142d887b9177a10ac1c38b231e560f1403984a7220a4d821c3c651052e426c1c38f2a977b194434c878313161b5a3dcce230fb1181626787b90fae194c32a89530c0a1a7c84e8aa915de17844d1c585157118163eb86550f72194c4a9814d0f56133c2ed8e410fbe285c1e186050c12374c70e47b9899e1f5c3dc91b10bb642723dcc7d70f52133c2ed87df0f720e145de47b9a13a195432989a30f7217e448852e987d24ba284ec603142d38761cd909d24d11ee63dc89509ba70f9c9214c2986060e6c165814b00292f8e1828be28b6339041008b228857151421544cf899e19443eb442b895e10ac36a8509261d133e3018c2927862bbc5788e1d1506133c3d486530caa19cc6e9895312b616c43d98071068a43b2267cc2927862bbc5788e1d1506030c26786849c3b2b9456e8aeb0e66191c9888e1d28532edc6df4e1d9242250c4ad868b0ee61ecc237834f15521a7c5364dd395ba2b94323931115d62edc4958d2f24c63872614d3c30b1e4d7c61494290c7a374c2fc941f12fe25f44c08ce31256251ca1f89bd13f22b645738aed15c246c49868cf10dc602ac35f86c10ee6139c25d8413093606f471e543f8bf219cc32a865305ee4d7c5fd8345064e4ea4a1f869f252550fe329865527520d140084dd385ee4d7ca1f8dd2988f311c3f4543f8ce619543d482f7287e0d1487680710b622442a1fd35f0f6625645ca89110fd20f54a1d5429985214fc6a044cf83fe1ac40fc82010a7e16c42675415a38615b22d8c2f7029a50a450b44cf8b6216ec2db814500e6128c26780410076121a2d8c2f7285216c49938e0388c610aa614ce030d3e50543018c289ba72b9c5768ae1236250ec50b83d50b86374c3f44c298f5230a2488c6550ca61ea49bf8910a82b380c0618603287e1a140f9853f265e285c2dd85b7028a5052a22c545288716ec2db8145094601caa20cae31a122ba2a1fc1fd0d09498e2e184910b6d380e9e1935f1c061f5c31e87ab0caa498c0a6943b073640cc1ca85f9049609b41ce82bf287e2b9c5768b5115c150fe5fd8345067550ee0a68a1720664cba931c6550ca61eac9bf92629c0750ec701543da386159aa1dc3d528493bf60098efca8734cbc79454378eb24132997c5d9265d50d625687570da93e3e1dc8f8ea787180c9e154338402255a614c6530caa30a4a15d23f285550c681991c2a85f14e4061942d8bae159a9acd35526b150ae9bf8582a84b38dc745895917d22e54a1254298b82134c87594279a220e64160826ca7df4fbc4e354258fd23924a1289c7144a27b44d8828115b5509651489f1136a0a045715423a6fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc4b2883312b22e542c787e5220a019c200839d0bb632628ddd1bb17f5488e0c6920582d606ca8ddc5f90bb6461640990a8a20b27b451285fe90cf219c003849b0d7e1b14376902aa15f3a2c4b08b37215d233e3d98959172a258459b8bfb0d161fa47ff840b119e10e27bbcbfb220a1a2a647d32f0c612d260f38bd09677025c6b8858f284a3a2c4ad8961122a24ac59b8b3b146a2b6c5688ae326de29ac9bb8ea71502327c654920f06e20f74825907d09e63ffc33486eb111a232c205902b09362d2259dc0971d16256c5fe8bb7122a38dc6b88b3b0a72323c5658a7b14ca4d3495f83b303ce170c2168f770631323e04b8e8b12c22cdc4ad8bb7191e42be3a28ca9220a4e2a838c92b176e320c9318b549677025c7458959172a256c5fe8bb7122a38dc8388c8f0e8a34d404b8e8b12b62edc71b891517fa41c46479425215e2edc48a82e705fa253c9a18b3b0a9e2a1a857c0971c6e3a2c4ad8915176e2ff48388961166e323c64f820d284a0f5419d83432137041c1b750719ae22b2c53d8a6515624d3495f83b303ce156e2ad8318991f29e46478ac892331ccc48c50618216118c0204fab9a6a0b648388980967f49247d58a4493c72b5c64f8ade926b01c491148aba40a4ac49e248478f660e1e1aa83571479033e5468745151d025e49a8aef012e2f9c06786510e1e0e1c3428a9703b62cfc4558a82819f24d4577809717ce033c34f8aa9108e07fc4f18bb90e4a42bc4d149e395de278c34290450ca619542f289531eaa3e8607490949eab268c5544847926a033c34f8aa904462b745728647108e2bac5778a01138a2a0c9e38d2312b625844b28bfd166e20cc6848b1d08b6426c54b8c8d237a0ba41cf81b71e02432c0588b0f903a21e410a40cf926a2b940678b0f0cde4182587c935108e2bac56e873314da3d5454b86b108d6191c5778a011472025c4f1839d208a12e49a2896112ca251c59b88331cd64a44684926f09d2145c1ec8b0e9eab24d4577809717ce0e1c5dc87230cf61c948578957157203aca0b40cf926a211c5758a6d05b22bbc1aa86b108d62b7457286470e6628044e28a39012e2a0c691896112ca251c59b88331cd61dd46848b1d098e13a436f86e7070e278c54b839d237a0ba47d08f97082a3c041ec8517019e2ae259fcb3f230924d684d943f17ce025c49a870f0ca21a1484d8f54a30b08045918f2a9eab1c3c32889e3052e2cfc1018f4385fe36b259fc2970e1e19440fc9045094e466a49ac93515c2426c549884715ce2b649af83db1a6a25fc4be8981130a338c453894710664c3464f820d1e8629fc17a8f5503fe4d4c29f9061167e23e432993a89eab2b9c04b8be714d20b643ba877b0dbe143c4f1839d208a0ffc20185e509c60d141a981a30946513452881f90642049c07f89549e8728c44fc89bd05d2336c1cf8e5f06f229a415481bd049a1a7c10a8aa510f63d0c22e91ba926b426c04b8be7126a0bd47aa835b03fe0c9c9e283c9208a2ee42f286850f52194c32a93852752127c11a88f9230a301a7aac9351eaa25fc5f493449eab426c4238e1d0b6a24d49af8f54a00b34d45434f55a3324d142fc8961166e3d527bec5391ef924d649a869f28593f9e69a8a6e926b211c84d86b108d64d7c9e78e8b27aa4e2c4b08959128e2cdc5ca8f611c3a34d40c5893523320abc4ec8a590c8e1a2c16c8e6b09e61dd42638b1093c7176c3ef49b3925e2602423c0970e32176c7904097a13650fc04b909b108e2b7435889b3258a29b45788a9715d62bbc50089c514722a0c174834f07523c047cb87b32696256c06c80d1176e2ff43e38d250df215447f38ee4936729b45788a9715d62b7457293110e6648ea48cc97112e6338c4a390051a1115ee2e885cf191110ae29f86030af5025e5f393d72806025c17a835b2895025e4d993d70ca22b644238ae70e76426c5498aed17ce29fc04b83451a6a021c4be40978a7e26cc53f93d70ca2426c5498aed108e2f9ca28897d176e3ea499a86df0b8610ac48c8097094e4f0477e92df1e6227ac4f1545193662b644238ae70e76426c69a8a92a8074f5c32889b3108e426c54981c520c229fa9ebc9b315b2211c573873b15da426c2c78ae127ae1a7c301945103fe0bd41ad8323073a500c7aa5451954a2b64573873b152628c44fc925912e225ac6718b95261a507c3f48fc508ba0f8c2ff53d7908e26cc576909b152629a45738ae10dc62b6439d923b874648ea4d9c9b327ae1a7c29f90612526194c32a810b131d512e0ff865120161a129ebd3d71366211ca259344a89f03fc01e544d85ea1a1419386530caa5012a25d2c512b22e549af8d349eab14fc8308f5528554f5e84d943f21362a544d9884714b24d145468a910e76163c4ad896112b22edc4958b37172a1fa43f392c5151a1cec50893d7151e084432386e3195234bc35f8fff288e104c25f88cb0935512633d871121cd2bce29c8af2a88f25e4279894519c632a2665ca850b0a2a1a4d9d09b108e26cc328942d0d3e332aa16d09b2859021e5fe8bb71f52021c5b749b3a136211c4d9943f8d3e50b630194298a7e25242be8f25282b16dc2e085dd22854fbe2e193aa93671ac498a89b3038a3e5c9a58e951d9f162451f4ccb8a7e180c4a487af08c63b3a4d9d3cf27aa2964537834f0f6650a44ad4847a136) (q (ReplayFast.packedGroup 6 0x4b443528aa915e6268a70bcaef1c2e51642168f69157138ee2ee932f1bd2515c1308e3b0eae1d645f1924312a6052ca2dc303073151665788ad31c3e385c3e2843512e22aa45f486a525a1515e1308e3b1d762f8c4a9545585820e52a29c2e919b1330e2db8cc30b7935ae2f08c7101121f645fb8d6b02de4a2c84a54519446256aa1fc24b0d8938d66f487591c69154e48a8bfd0aa622eaa1dccd7060a1ebaa16c39f06960ffa67fc16116f11abe17f8cfe822f1abc04b81170d4a175c9d58f831ed12bce48b8af2a4af0ecc92b46af822e1a94357942d1569495e64083df1e0a020c0b09256a86b07ec9e2542d954a161c74a8a50a84b0ef40fd82f706454f368668214a6b314e48e187b90b6e129c3b29094a61b20d464452e78cb250d496dc0150eb24e42943c53900e2175c5d58ccd279a4b6a8e3ca71238b161453951638cae12bc4c85105978a332a838cde9028a4cbc84e81750c6d399e0bd80729c77195c2579435286e39ea357c11707231a9474a8b3e822f399c1c8872116461c243c58117012e433c71d4391822e025c73383910d5e38ee5498a69159e2b6457087451a6a25fc45689c322091abe8698e668723045c04b86af1cce41c45348acf07222a4c71d91059dae29fa1c8c0970d5e045c73380c3238e0e4417e9163033e0f9c77e84ad0eae4714973826116450e4608b8e67012e1abc06191c705fa458c1c883e707d21ea4a1a8efca0e317e429f91049ccf045c04b8acf0b1e2bb49ac907115b22b843a28a31137a399c3f38ced2619247e490897d193e247c4e35071812e2b3c57685f915b22b843a2853f20e22524490845926190e461f483e71dfa12b43ab83910db144162be810d250e4412717c659060638baa01c30528754f5e4b8828113430f744d05359812e4d643575377841a0cea9acc603191d4d161f483e71df92bf678d8afd147545561be915506f5380e32b84af1c054cd68e1853901e215a2965c70b094e148c22385df09c54b1604e809f080931ce6398ccd1f4242549c092ca8ab7156c33452a98e121f7a77fc0131dfd498e274868aa38f1c2425385230bca138a8b1d1631bca4aa28ddd0450fbd045e3018097022e323c3575163872a0e4c0a28f5e94771bfc51d4c8f8a4e2fe40869287220a1c343c58c8ea20b14fc4a4857d08ca118c0859391264d435623d8948a15f08443a8897aa14313343324f778b12294a7afc26100e5018e4b2883312b62edc1db80630f913bee5db89150dfa428489d4ea5807200dc3474e5796463ca2361c4a709c5028e1dd80a2822f025c6b8811715961b0ca04895b122a2bce7b488f7885a23dc061420585160812361cab10c06162436149a199be2682361ced114990dce21b86fd0cc9045e08b809706e6298c56486c31cae2bcc56d8ea51d1d395e4ad897d0f661fac1a2835907aa292c17a8e7095e726c44f68a25122a2edc5e88efb1906324c0f2842d0992059c72b897f17d21ecc2aa8359155e2bcc5254e5799121f9c3f583df214d1b0e5648d710b1e395c4ad86c315b63b5e2ed881323f13a961ea919905ea0f046da82db029a05145fb8e411646178414593589caf17e43d983591da2292a361c6e91362289448a8bb712562f4477d8c8319260a0c0ef84c902ce210402f889311ce27245aa86c30e9a0e8c12949c989e2422a1b9c117012e35c4357846b0e8a27241b98e5717f633c41068357221e28f2733c7e712fa24ac5db897f122e342c5e88efb19262d54264828302ce13bc733908a9caf28244e885f916760d5c7af4b3b8e8a1ecc94a895b12c2256459b8b951952271c27983dd0316020c424887d11b2085472b81bf1175233e22c894890cf0cb43d6907086e735c4235835506e50cb648a8bb706590dce3a283070b1e1ecc94a8bfb12b625844ac8b37172a32a41b988671a6a434c5084867938e062c279892b041e084401b87451ffe212444688d91a6a395c43388ba86e71ecc4ac8b95138e258459b8ca912b625944198745252a083c1088bfb060e2cec46785390bf2163c1b9907114690dce0c584f312562edc01b8fff1092223446c8e5711760dcc433c86700ba094c7524e5789e610542304b3b938e062c27989151832083c1088745192a0f544958037060e163c59d8b01013a027c51a840705ea34d4374839d22c6284259dc92b176e00dc76b88bb10ce0dce1b8837319264dba433c8cb111a219a467c7b312b62edc48a8745156e286477d8c830992233a4e4c09714c21d146b883550f66258459b8f7690632cdc4b092168e97001c2304117812e35c43b68b3b0f821d2c51489f1136a2b2c56a8a7b14ca41f40f3834f0dbe1ecc061895b17fa272455881e7069e1ecc4ad89150cd210c483e84cb12c22cdc5e1883112ca20cc4ac8b9517fa395c3a7811707be42ba08bc34f108a24cc3818059238e0bb408b50af917e1c0c4998937108a210403383b10801395e0f3834f0f66256c48a86690862258459b8bc310620d3c3d98961166e3e1c345868d12b22e544ad8bfb0fd213cc0c58fff1cfa3b5c86a474b812e2cec6b886af215e298c53c8ac920fa079c1a786df0dda1ecc061895b17fa27245578a7914c60d3c56481e70e9527262f090950fbe03244e4474b8f6625645ca895b17fa24544d889ed144a46ec3a591050fd60f7c72b80d907620c62882c74b0e9a) (ReplayFast.packedGroup 6 0x1b8429f93ab0c0612442dd90ef029624ac0d989431c5a18ca59dc63f16ce246c33242a993462b6408b8ae71a6210ac04b86ab04462cec38b8a7f0a7e180c72b8a93073e0aa259dc42b0bb6268c56c811715ce34c404b86ab04461aa406186c30fbe0e748ec82a89347268c6988e95149616245578fdb1e5e180c5d549a3822e025c354842b1a623a54355846b1346176c5bb935f1c7a1b7c1118b3b1a46256c4b08c19122a251c59b805b22761dcc60990d589d23a4628b840b11ab23544744b3b8c7e11ac59d4e3da42a3f6c7b48f2f25152dde08b80970d5210ac6988e9513461b7c585815716ee11ac7488d2318331cec4ad8961122a251c59b8c1916ce44ec7b08773182607a42618e3c9d2318fc52783510f66256c48a88f71ed23a425bbca7d147e16245398f6909062ddc838c3570f6538f62748fae9937484452549a39d2a34c404b81170d56088c354858f018643546b8935f20e2268c4f689b115ae29e45258ad506a21b843d98c91206232ec5fd895b1936130c27581e1125614ac87788bb211610341768e3c934711ac7b489a32429490e2c48ab09347348c647935f134548567678a72934725844ac8947166e2e547b08ea5242a0d442c489a315614856526834b134548462c48aaea1ab025c08b86a920e23a5486a52058a7e16ec2be80bf1ac54356061853f1c061b0c30193bf0b76481486a8632a27f17948ec87da9937256c4ac892b172a43bc66284911935435e0a6808e961f338c64f4415843608fa154c73b0c7e29fc4fc89bd15260f6c1748d3512fe25f4671889f114e30346098415262e0de405a81bd05522c3a672c04719c9427614b8293047d425e22c930296ef1cec4ad8961122a251c59b87730a1e18fc39d88f716ed42560a286032139421658587dea0e3176c2154f29869629e276bc53f2756180c26a82fb273a1caa762cdf71b63176c58580c31b621f7a6fbc36701d606c46fb4db18bb642dc82287d30d8714843614d318856025c08b86a91a621aaa59dd35f145a27d456b8a4f15be0d5c59d8bfa9a6334c4301931d1ed134c629f860305f6176c9d583cf1d2a34c4658cdad06b6252466b84250cb607346584d318a7e180c17d85db0b764eac70184a7208a46ec38b8b0b0eca050c19481f1264d323e6478ab293472cec6dc442b822e025c8cb842b13461ecc1ab8e9514a9268e04b842b15a62b7431f895b122a2bc408b8aeb17ae34c437989c51472163c4d18a8303d22edc3e387c507760c2c26490851e09268e04b81170d52180c2158ad315e22bac5db86f30d56205c6738db1152e425c4d14e3b9e162ab2716c50f0ee51b4655785890da133d62c48a4a890318cc2408f68991f16245274a3b84d2076223dc65903b110ae08b8817012e465c35486ab085611ec2fc8db1191e28ec5668cf514ed28ee2a482230b1e28ec5748a8119eb1cec67a4a3b886628b44dc89f514fa0d2c3d98bfb12b625945f4874f0ea22edc77d8833050228ec92b4db18bae14e46208fdb0ace03c4240819288f7175c9ba8f688857180c08b8097232e10ac23d8c8f95ae2b2456d928314f111ee2158117102e025c8cb86a908f62b4453b921512b62edc64085c3191d11ee2158117119e025c08b86a908f6205c647d0d50c6111ee2e1919708f61ecc2c48e9515e70d2c51f447b8c7e163c4ad896112b22edc59b8b951d4a11ec5748a350e76304c60687e927da1f9a23dc433227d10ae08b8817012e465c35486ab08f62b5c5648adb191e170c21589a3942e0bdc29f8af30b76268c0a290eb255d323e57f83570da33a54525447b822e205c04b86a90da211ec5668ad115161cec72685c3085531ce5748e2d152911ee08b88cf0da2205c04b91970d5210ac2c48c72885714fc31a863108f610ac86b85ba85f736c417d4c73822e31cc4be8e95148238b45274c738b862edc74a8be394822f1452946d1822e205c04b91970d521aac3688aad0a7e2bcc4d190ed06ce3c2a368c097022e465c35586a9102e1b443d9853f068a268c8768af383f607c49979443142e2d024d1c5d90a4218c2467cab308662ada368c63f12b6245447b8961166e1b449af88cf0d151b4629f8e030da2285c31a85bb1e5238045a0818d077a07ec6b9865925de1e1a368c2f70bba176499790eb03f609845f192ae822f180c08b43919d2e49ec40d4117822e025c5698add0c7e0e4436889a30bb62a5c1ce8aef15e62a0c9e382e91d461ecc7808a6d12b6032448a88f7212a1a947aa4af39dae0e424d1d0d307211b461c8881319711b3612e81f524210e4608b809715a62bbc56e8af1134625c41c8839d19262b9464792b115e60f343e487c70a72170c36f8ccd0b6e030c90e8c73212a3e8439886d10d9a03bc190895314aa07641ab8e17841a4a52693c30326d5323e578839d19262b946478d270f161e3414d90709a4f2bc41ce8c9315ca333450b89531d8a4b9a647cd2715e10e464d18971022e2bc404b8391152e339c36f8e1f15e6030c943935895e7025c08b8af1134625c454b8ce71c3e2bbc55c8c8f0b0a2aa21c8c097022e268c4b88af31c760e443c5878d0c610e4604b81170186374c70b8ab924860e4457752438aaa4aea71dca17199a254c13483030f0e0e640cb81451bd24b9a579caf10b86385c5e28e3b152d268e04b811715a62b7431f8aef17d2))) (q (q (ReplayFast.packedGroup 6 0x24462dd85b70a0a2442655d1a119652d0e1e39434922315f48a1806f0af2118c25948fd8b7615f43bf9143240a36543ef489187e220023bfc77f1b5d12a6049801b0952053c2e046cb82de01ca363c02b012e201c2ed863520ce1d7c3b08e570b7a1b1c4c446058afa1814084913c8cf70ffc20082a103022242302ce032841132626490a08903391c53b4203873e29f2015cb390cf600ac358846b04062ba44e089fd146a2b6c54a8a6b15c61ccc323835505b21ecc4b08965128e2cdc4198e6b0eea342494884c70dce13a428b88e911d6211440f83d902bd080e2408b3900561ac433d82030a7e1b2a19bd2b10965080e3028481167200ac33d8be7066e38dc745820312b61ea45db8087230e339a101d2811d16256c5db931319ce170c36f85b70b761414897912511fa1ebc34282ff1aa201b410148fd8f56194c32a92688c0b14fc04b8b39090219ec01586b10c0a1b2e762857d05f63554a11460597ce0cdc30287a9074638dc745895b176e021c53d8dd714f91816762857d1b5e35540cd83f11fe90cde5468a9114b22a3c3fb8a6e84df3b5c684402b8a7e025c59c867b00564a0413787af09021a7c302426f8cf6120434f8097005624448d083368057025c400802b0a7e1dfc04b402b89021a7c04b826f0d9619ec60388fd0f5a00ac16092fb03e60762015c545180e44f400a88f9005523f6240869f012e09bc36587af0c0b32ac2ee86048d97120433d87a912220cde6428d550b0509be04b848117ce19ec04a86cb066e1eb498281f304361a140ec828f04dd0cde04980950f5e4cec19b8e328d9712043d4865525ed19ee04b867b0ec212043288b39242a1ac484a92568cf7025c2408651167248543589095165e19ec65788008cf7025c240865116724854358909517ce20041ea8e2d1ea2301c36f867b0bba33349378d4d0f5a151ca248b43068a16f43d986cb12b607645db8ce711f949be745895b12ca2edc4198ce71522296453783b324dd42563af84ad13224cbc84a518fa65e463c2db5215812e12045f392150d3e4cbc66692bb08d24cb295dc53f1c01355605f8d550b82134c2dd46059aa218128d0c5092341495e5f386510a7e380c2be87af227a0654084803d0b82072c3638684a42b07f4754512d88ca4cb270dc6471c35264625689909ea341247164ed788b24cb246ac7fd05922352368c7fd0ff20b2429f877f0afa2d348d0913c890312043688ab70b123d42657cb2f07e244b2368c4811dae2ce492b92cd012e2ce435586a9195e1ecc1a28d710da2485440087310ece0af4163932d08b211fc345823f1242076c48a8bb725ae2f5c97c83a3151532be6b886d112b62edc657826b09224fba92bc0971dae495c3b092af8a7e15f4943c10d227949ee58f828d07a1495e04b8ed7242a200290bc191033604aa90ac0970a7e1dfc2be83f1227948463e287c90746451286ac1950af94326205868aa0bb004c00a905d1205425e393942e996715f4996914308c632ca240cb390d52175c2408baa9f032ca44b08d2289033e040c684809f03175c7c050958a36024c9608cc302d618ca657cbb712561f1c65786bf0e66339c5484ed796721aa4762c53f22f920164028d6a9caf06340b593669c7b134c2e04e2d8ca24b7c36b8b150d0937de26f85668d9b0ef43664b39812e203459c4db187e23bf2698c34f13a500be30b802e8b5b16b4a184cb18a7e32aea0985b6805f14fc0174c19a6ce005c6594b7787e21fea59cd32d0a7e185c47bd1290af923561f9912c805f00bc99c877f8c2e1dfa361c3ed1c5e0232271c3eb005d10ae30b87f885532cdc4a3873f12f60a8c3ba411781a2246a04bc09705522b4c56e811715d62bbc21586a908d61aac3618ae50dc21ccc27188d515064f1c6918c91206225842618b3721aa342246acae50bb62bac5698aef11aa14e47b490fb085a29541ab8c9091ab14fc30188d505f632c246ac3670bb64eac76b84d52089138e57287330dc211ac0618f691572138c54193c71a4632448188961086e10c459b8d0909d2235428b44e395ca1ccc2ed8e4123761f7c29084e3092243bc4968ce3212e3422361c2a9012e2b4c56e863f022e2bbc5008a3908561aa436186df1616055c59c8a831a46256c48a88f71ed22ae459d82ed21912ce62158097022e1aa41548aef0d861c5c58586ab1d8a4cd4a0c49a38b122ae2361c5db01863da43618ab923762a0c9e38e9514aa2ddc06b8831952e0e7c59c42a98856025c08b86a90d560aa45678ac9159a1cec4f48a210b1e268c56588311492306453b83510f662fec4b08959166e2e546548b1d27da271a60cc3570f6625844ac8b37172a2c74106835b183120c639d89e91442163c4188a771a460d2c4b0895917f62cdc5ca8ca9138e13cc0c583dd0bfd20c61b38c41155a20c458e820d183225fc5f492169833271c1ea937305ee0cea4d1cacd1592268c53b85db0e76348c4ac8b951a6a2a2c5bb8b0b0e2e2c8484a4b778bb6030c36191da934736c40368df7266a38ea154ce95134610ac2ed8117012e0aa460c8d9515ce2b8456c873b16ed30de65589c696ef4eac5bb8491152630dc8774c19822e268c57382a91d2a34c453f842b018629447b48ab501ae2b6439d834918322a4c174839f25a634d260cc5db15c22b6439d853f0c062ddc0a285ba96ef) (ReplayFast.packedGroup 6 0x4a3e306928ea44b0be491250f38aca43ca6c1c41b1b05018614d8060a55b027404f8406a4df1c3c76a42e58d5e086c1f882e484271cfc109868ca4d31cfc865868ca0bb1cf45804e9d815a4ec266bc6510e1e19fc82e8680805700ac4088cd69b230f6c69a8e9d19b535563e98def208924362be90610af100aea148d910a7e2434015857d0af2119423194151aaa1944930c32f0f5d35566aa8d6d09664dfc26a867ea4af07fc9e252058ca23532874c1f921d142561ed9094a2ab07e45ad505da6362c569d38b150db538061af8e0a921b24347a8853f0af211645688adb152a00ac5b88cb395e22ba476b9389182524367a892050a7e15e42be9257121a26b45648acd14422ab41d18ad31d8a4dcc72691611a6a170c2e885cf0dbe27fc37186fb12fa33347008cb31082229c9e0905d0b76224c14f812f22a93d4629f857d1ea215e292bca8d194a3d464059128921b50a429f857d0af2481401584631ea22b5c55786f30f6e202c56e91991da2042c525890d144a27b44d89161212a4d7c7068a789ea348140158cd710163d4284ac3a305d242527a8cf510f79492e40587b6a47f063c0d952158f3e1e74386876aa40b205466b4f5186be0d8c7a8518f919e2ab284ac34901ae3dbe7b782809b2300ac3de4cfd8f3e0af43b540f5817205b407a4cdd869a295266bc02b0f6d32be53b86e114f52c8e67e8b2297cf331c52b4b238036151c65785c08bcb0d7c884402b805614fc2be810b282a15e4210850100820bfc6d68659096601bc2f2939a8ce7204460140998dc2026219bcae50dc2331c80e8b66805700ac66e802b0ce62b6c5918ad7151a2b24379833714f236447d44337866e2f9c66e802a97cf2c8c3398add151a00ac5f3909514f12f9e5f3867315b62b245918ad70de62b745468a6319ae4d7c91d511b85b248326c8c971115a36449fb50a18d3a071284acd910389422e28790628ce700ac66e8673005614fca14857d021604342bc846508c644a489e93270f6a0fc47985059a0b210cc4338ab922ba2aa282ccaeb15662a8c9af915c8ce72f9c339500392d61f327fac583247e00f2339c67316463d467d09315194a3d449bd8ad29f434f545754f5188664d9276bcae90e762bc2762cacd0e762b4a704c6551c113af6045808f011a30625f3cd910055219e9af873315c919ce433853900560d7c17a8ebd17ce1a743378935287919be339866f28993af6015886716460cdc84b82f506be14e470689911b1e1a9c9b88b411f4203a48e181fb2615395e00a92ac9c8f161c5294e3396e62f1c10683d5264a2c72433c02b10ce337634d942892ab0be488d491186d603ac0d8929890cf2c8c015853f066e219c5788ae915a22adc39d89550d4e2a9c66e92cd1221337619b8cdc92ab219c568863f16462ba419b8af10e7614fc0158cd7259a15e422c8c111242245433381db06be2552433c337164632944338acd15a61cec0158d9116460cdc5698cd7259a458219bc02b1b2214fc0158b230d5a15f42bc82fb282a119423191290f5e1ed46d88659066e4baa6d8d3a9139d219e01588671b231a9ca144d17886a2aa266ec02b0a7e38343538b2305ea1ebc32b8b41247e042c792846916e61704049823326024d4a433cb2319ae00ac43392d899af14fc4c8802a99870a441498328996701bc03884a70bb2463c6614cab9d7a1f12652ca9728022a42433c35f0866219c56f4bf9838e00fa591c02b0d4250a24c8c35f1c1a0bd49fa87af0022195c9d448678e8a0bd4433892112fa327c4e3820d07aa400a4aaced1221124466ea915c91fb0ba41cf8cdc8eff2a843a28aa88c0b396456944a995621d1455c40ab8a7217846c8402b967200ac05584a915ce2b8457686e315b21ccc323853f1526339c4b9892f0d7e12442f3d41517f116f61d19059198d12a60558b390b7a025a055c53f012e00ac055875f0ec23bf40868bf8815700ac04b8605015600ac32880970efe4cbc389899127423bf2055c53f167212a405586a91222163c0158b3915ce2a4c3558223095225542f385e5012e02ac65586a8895314fc01580ab012e1d843af90f71df902ae29f80aa822f036408b40ab812e2ce40158a930b1e2b9c35582230156255447e802b012e163c59c8ae715261aac11180ab12aa1aa42f285e7196600ac2c78b3915ce2a4c3558223015625542f38acf15c21b8456c8097095238cc591873319ae196c3fc88012656075c0e687d10faa170414e8491059a386c3ba8b4f128125565678ae10dc22b64399863f146227e44de8aed19ce0e8c68b897112e632945a88e0305ae245c4a3892f04a22f5c3b98e1b09861034273908b11ce21d402f8829001607ac1ec813105da4982055c0ab20ce025a055c53f0056025c055860596122cbc6d88800815700ac59c8a930b864cc40558d4d085a1aac35486590cae255404b8ec524961812055caed159e2b6459c8ae70de6170c3e28971122e2f5c4b588b3085a1aa404b8a7f03c23da455a84311d8a1dfc77e829f0156025c719cdaf266615f2701c2d10e7e345a055c6b313f226f432c8657100225541ea80ab273e20844478ec89ac71c940fb86849aa308043424caf8a0a12ca363c1ff26a500ae04b8b3900561b1c2dec8070bb6419c9408caf0a8e32e43fe8d630b7a44ba657c5db100e36422dec5050b79)) (q (ReplayFast.packedGroup 6 0x3f644e14069a82a12cc8a6806f228500be29c802f1006202430b8ed116c2042c0868dc522fa243490492cf246644f479d8f411b5e1fcc1618d71259a1cc40348f4f24a63bcca3785c3085a0e7430e87cf12e2245c95f4dc58c2e34dc29c942907d633ac2128dc49e7b0ba49064b23868e28f2368cad71abe298a30ed2f1272d186e1ea8dbc885719448c9406980d201c429c92811646451c9cc925280d314e43dc91c31e7900be017861b0d86187421580691ab510ae215875f07d9186e30b86d0805f00bc04980950c361ff43fc8b4d269d00be7be802f0ece10aa9fbd3f71519414e33a80c29efb10ac16490529ad335a47be5481a4ce2b52a3fca9114b22a3c54a926714dd51f6048808b060a4d62478c8f10fcd51ee39a8b56a6b34d641cd54798c521edaa38cab915d62b945698fc1155150ee31287b68bcb17945684cc199822aca9d0caeb198e29b29cdc2610e1a1b5a761cec315a534ae23a8632942f05346958a169c0f01bc703538d8c821cd44d94e3d84ba0e62695ce3d1a554e0e7398a6ca2bb1cd4370864113671afc4d987e8a23b005c00a9420a0b32ae45548f518b0e2952660c735156132e622491d880573d440154cb186d62d921f6c3ef07da356a614c4fb0c712d065a08c288eff1dfc54f4c29a27a33025a0c36322710cde28084848057180c015853f0af22d0419b82f70f5e10946148bdb223930a6301802b05ee14fc2bc8cb11e4a17642ee932f0b8243ac0a6930903ea01025a0c6030a7e15e48d28f250b8220543eb939b190a488c28f86388b6337a436c43378c0600ac65c853f0afa15e49c6833708ca118c5a087632876010418187af03ae074c94f913d07ce0c0c614839307360a4c2d84b418a7e2d0219bc603005632e49c6918f0a7e15e422c8cb10b8651e4966833707aa4574a38947a866f180c0158cb90a7e15e422c938d1962170ca3c939b05fa4b3479285c1029a4cbc9c1916727420e4c19b839d26be4e5ca3787c512e24164812547b95ba4164569515d95e23a9c8ae53a185fa1f5c1b186af084a4e82a3cc603005614fc65c938d168145765538adb22ba2b429c6c53f0c06445c486853f0c064e32a3bd3fb14a551d632386c0a8e72bc45688ae914d6026457154719c3a25f45db9350a8df2b6c5688ae91502407c535546d956e391c553546b85c60a241498392a88b285c1318259288a0232a34ca8b151a2a5c54884331529519e3718bcca8cb194413090490db5518e76e86ad0f6d330617e83631982301c19e54619dba1ab2a01d45d0cfe135403945158df2145465553fb9496293c2198a4896830bf45078f3f16820534a0185c1095a4feaa2fc0670801517634182990cfd39ee04880931cf542d61008328997320442ed8cb9216a476426d8630a72f4b349cb8acc805f00bc3db54598ca635328b3ca7915062a048b38a76a8af12a45575455936a27c4514883aa89b26b44f48a211075510e270872ca7eb041c1b293bf1ce1091e16f821d048d4fb6351827ea22f195488b5395a8aa0e6288ec53f05ee1ebc9f6835f223a44240e693a10ca64fd410280f5272950f62c38aa6a8631ba453d4f3f86063cfaa15c54d0625509e5b98c07178d369e1b18da6a29b17048a685ba8bcb2b8c5408ae924ca29aa19bcadd15a62bac5368ae510ce499419b8a8303b61792a11c1d306854a2630a8619002a4a2289cc2fd07ce44e2992d3251951504e3708cc6995f32bc53e540186c637429fdc3e707d235ca9f7ceb3067d31760838c5ca7db0bf4768810706ca39c430a92e900214f0635387b6a77f301c19f53a1807a00fc19f539b8a7e3b4408387d70c2a32142bf4f679ece1f2272dc1ff1cb54e5e5648a6115a24e5c5654c6198c22ba29cac32107311fbe9af87eea31f463c557537b8e3636629bac06f00da1cb29b8c65105ee07e451d536b85ee43ac8768325040203ac03953658d0a030c3404d5b9d6644f46ad5359a06609b299ec2fd0675187630e933b87de1ff2660c2fd1981407e80f8cfaa27f0b443ba50b5a27e1f62361c6c3060a053485a53398d4e09fa73dc4af1cf51b0e3b082670d86195c25786dca66b1fac3f383d50e6238ba507c657141d463e8c78ab8a6671dec37a85169e9719447a5533186d23742996c22103fe3352995c20d0fe54c7e1b09250a63b2b4c3878ae4a62f31fc524531392fa3d5a49dc013002e005449d53038ca21c1c96f52fd873e0ba463f89c314794bee149879aa5ef203c6024dfb8a4e37ea97acc89107a206c43880d106260c5c1a380fca5df0f6466d52d78dee07a45b350e19f2a43827d5c7351f5548ce0869232a1bb0d5486e4ead90223ab288ec019223919be338866ea513186498f4deb833e37aa939c65725ad484e1b39272a3f314b490948678eda219a8c6c301231939a69448e689627204c5898d7b23f140660509018a0f3027c83c511d86024472976c2f7284d4bae29b92fc9ae7005c6b94deb812237aa94cce0b253146be03891aea0530bdc8144003860e000a109c64b04250e3e038838ea5cf15949fd52d9833e4bd296bc7a926794b4e18192eca523191c94852738a6e49ca8cfc3eb233d440e174910285f71eb417d4e3580da38d2361c7610d854b063d4942aa5770ba49ca51ff8c2647fa92ec60d24b9389e32c8e269ea3180c7a84d638caa358a4e4c4bd1391) (ReplayFast.packedGroup 6 0x9f411293aea6c31eb42a08bf9064511fe23f804ca66f2044984c7db0fb20f0c6bd51bf820e0bf41ae83c11c821f6c88783250646189407081c7237d4c165fe88bb08da0c6417692af90360ec46444f6f87663dba92fc0612401449e22c9126a4a3111c2b7521d87fe10041679360a37f16042319326a3432af455d918d88662b028bec107025200fe070803f221d45365738ad9163a2b8204bc02f012d122e00e81f121d2317c00a8465091509160f8821b0489412e48a8bd103c2412c5db86411906324c264830b077622ec41e8e931e09136e3ec84db0c7544b627f850b0c71440e078806d220644b419481f9233a45328a3c53b228d45362b78569088a451e29e8952a25b03c40be8b62a23b03c41af8c2526160c9433e817d0add440e3d6921d088a27ca096c0f106d646fc09650e185c60adc15d8392a1af14b456350c390221f6c3ec908d8bde411280cc53708553f8e2a4802a9f7f1eb47704ebd9762395e894857890570ecc16c882b07fd27ee549910314fd00f62bc857f0c3e1884060803d227a1d844fd4d178ebe11a2269c65120921a1410081f92336134c0394b8f90ce2b7243ac51703d621d447745e79572345c569406993b62ad2017c02f005601a45c784ad1cae179a5c7cb8f00d1181e10086808bcf181c29f85e69caf12b43af860716b24c14a1c85c122c6435a666c0171cad2e3e3038617255d22462878d5e900b0ba463f40698c0e2014448806923421fe2034c80500d2181c29f8de1171e333275dc6ef0de220f270cc3eb0ff92016402853f101a01a43038891288a3334303912d2851224630380690a7e20140a588911999254600b8013002a2542702c6f9211934b680c8d5e9123181c69640698c0e01a4137cde105921fe2034c0910c0e2034403853f00d22b845768ae70dc609bc5498ce712e624bc1f88891058e2b648c68e1b0922451a137c80700d22bb44068ae715c2381456c897119c609ba402c53f0c0e2012702ce051bae0bdc9ae40698a7e024430383f111220b1c8c680691d2a00bc4068c8f100e00bc3038891058e44441a282fd1c323a54a0e8d151c09386674a802f1eee2ada702c6071a5e375c2e1839d2185374e3ae8b769b8b4d549844d5b82964532696c53f244214242bc4b8f8a7e066c0cb8789171d3336009911c8af73e542bd90e0998704f41bf4c1983fe1a1a59cc28b04d9236e46d887296130b5c3738774942f0bd4081948685ab1b9c16a877493b72a9421a8ace900b527c2e04069a28e34b403446178ec22242034c09500d23e5c04645ab96ba07f4039451d868a494471b414999ce2a1a084d45312b102ae3ee8fe30fb100be2d591c3015605243aa85e31bd23aec8b186170a7200bc04581090af900be0a4802f1b8a02ac59c86171f7e16ac3aa91c30bc637a428e8ebb22c614e400994208a3b1474256948a8b5714e40a48b091f7e185c0558755270238146668e18866f470c2d58e348293052430b802f1b8a02ac59c85392936178c8e185df066e112c21e8565100a0bd46a691ad1986276c9cc875b0cb65054967942293b702ac6e28539112220043cc93370a3a3062402cd5b015505266e28337088e10f42258617015620140178539142e374c9cc875d0eb616dc2e094150b86178c9b389db02924cdc75e925f2287086c1a14dd3942e371419b84470c2e14e4a4d85e31122200499b9142942f0cdc30b80ab0a72374c9cc875d0eb6170450b814b26d1374e30b92208293052460c43379ba6177c2f183371f7e185c055853922fa20043ad90f7183145f619b8dd30bbe178c7df86171b8a14e41f99143a2fa30623c4d49d0b810fbe1368ef2866f185c0178dc501562ce429c83372746052c1f791430b821ff4a4e878909090cde50b814d066e17029d1c6171b8a3efc29c917d26d3005c00a9326a2870fbc40043378a3a0cda7dfc0ab0c2e1d7444849db93b636bc53f8a93159e2b646b78a689f2f0fc410f82ff06852eae9b48aec93b73a2c8a1895a848f0d84023824685bf256c745416b941a3efc504414f8692440a079c2df01e502ae3038bab015602e47ed40ab82d6181c5d58dc51f2e02ac29c85d7161233340a79493011614e47a0816a829f02443b0814f011a19644ed4e19a27a005470c51ad80c246b2361cad118222b6a0a7c0910d86053a4edc06f00da276c39784af274547f634f91fc932b0fc492a40bb817626520b5cdc50a72175c3038bab1f2e02ac2db87271ed235b406180930a361404319848d02d606cc0908fdaa93f15e4a4ec50108424532a22d281032e200286dc1f921b5430ea2290c2a93714e430b85b71b8a374c8be8d6ca9332ba453e83a91521525e4959474a92b46ec82291ac89131aac0248488a92744f45d95381999a16dc2dd84a7028237a49c0549184023aa2a47c65128b952366428c230cfd522e36c82890f31522615b87989b533e546d49172a90f0d7419e540d82f250326adc3eb1ab5521617081fb0491356e17e922120661d743ad814b1ab5520e7ec8a80a8df19540fb8680a81b2ee403987df052e1a029cbc367204d4bce1f8931e9fc736547f152bfa81a256a821d0430fb94ad65688a8120fa29aa0a4c149229902ae40380aaa2872ff45db934325e62b427ecccdb15293df618189949b5f2b8456786e915d91f3e5738acd15be29f495a8a668967)))) (q (q (ReplayFast.packedGroup 6 0x9f441e905510f619a49d7830b061109f696b86f704f90c260df93af061249a410a54c795462a9c54e8433153d53166848abea9871d8484654c18bc600aaa5fd22d0ad23b84073c0e7011552f60158add158e29545698aeb0c7e0ecc2e390c518fa25c49b485e6a11f01bc703908f0729516e134945aa9771d441f087e8a973464436c4e7f8c9239fa31bc80d22e109be306802f148e170c2e38a53100e419c13787dd002613fc91c8636a96f14f429d808b0f5252ce22591fca6c74d8c576522da33a48b2a52c18f0c655276340867f04021134039542381e217b42b440bd8f5a02f27f8cb3f14a23fc455a4547a42e301a2a2c5470a8a022a9f7c73515cd05060a085bea70b171c55c53279572171c5635317956a171c56152ff9fa2160a49fcbb7160220a440f893f0dfa3bec3a987c525fb13146af52a5814e2962951caed11e22bba939d385254616fa90ac35d1ce100b69df8bb30c1a17b4086802ca3eb203430687fe9207011c4814fbd9f7a064a8f0d4a50c6146be18f87e0a29714b48a5410188c604028cac35b284a35f4720513d805e44f436b86d5232a01c48c8513d805e1c443899191232a1b72846c6210c3e004a834c7e705661faa81ed13500253e6e9848bb90be20f143ee4f378ee2101a78bc3f3002535163ee85f11bcd34f6183839f06223cdc97e8452884f3e6c52f40f99022022438485ef0be235ec2ed87db05260a3421487590eae004c81e842720d22c4c40880890bb617ac38485ef0be21f6c6bd8293051a10a43ab875900263c5c6a281af2446063c07c9273133234f281ec52b0c1e5274834818f1a89109e4088709011217bc2f885db0fb635ec149828d08521d5c3ac903d0bd6010421382e906ca2a1c5209069242a1a845e0c5871509109e4088709011217bc2f885db0fb635ec149828d08521d5c3ac8013068a2f0436d84b1084e1ebc197949c9e6f4c5c5564bc190221c2404485ef0be2176c3ed8d7b05260a3421487570eb241a4009839d1e6e03245e083129e6f195c32c808b1e6e35140d79223031e49ca834c8110f0a1eda214c6d9163e1e6c214851f096140f640880891af61c243ed828d0bb61d546c589890dae1b642f78657096137166be856123d926de6be8568933315042be408d90220232047c5670ad2137c3b2408d87821f74047808d0bc200aa047c3c10fb61f742708eff05ee00640478de700e640a405c91ae811f01b40bd8998811b0f043ed87dd09c23bfc17b89b7051e35f40398dc502f607244cc408b811e023404580129e8f0bdc1e091e11b693bfe17b83c10fb61f745bf8bb90e4a05c49aa81f925d93bf6306826e9d670f1c3ed4e63953a1b845504dc99b922ab2718cc1f0e9e13cc3484d738f460bac17688211cfa21243a8868c999b201c4c4908d0fb531b638786511e8d263e0f08e93117501060209308920b24142668c890ba60a1461e495f86960a024a8c1a916f124ee2e38d1c9207149c352848c80832c84a1140318fd2398c859401785d247d200ac5eb0111004e0098015002e52dc018403ba8ca01ca018c015002e004c4af80170026005400f898f0f5a00c466691a5007500c600b8013002a007c4c789510f5a00c401dc93b0b0e4fd48344031802e004c00a801f131e14fc993928f006218343b685f9227a38c4020803b0ed21f9c4c089471d661edc34d86a7120635cc77f8c6d198e1b7c37094b29d671ed4314848c92a3005c0098015131e1eb489e93ee803f005c00a8013227a3acc77e8951003e40f43d693270bf24a3c01892a517f5448e4ce85eb053626225bac5eb0ad1254677e8015002e004c020803b227a2dd497f895f0b0a24ec71893270d2e52d42fc928f224611541e7806f0afe44f4759895117f61eb495254b78a6e263aa5ac527090d4bfe29b903d802a4bfa4a8c7310e8a38944a84b759dfa005400b8013008244f481e893b0b0a2dd2a59c6d512a140f600a80170026010401d903c96eb2dd44af54b18bd63b9a8d1c06d04c2468a8c0c713230125a62b584dd16c5259e4b48967047d36ee2f48dbaa95f2fdc245c0f11f6904060238367020a04042458040a04f0bd481354ad87aa4caaa55c049091d52a63d283510625529e3188639294b05dc0d95307892e1d1c35f441b80c205f432b868509ba106c98380729f7f14ec222856d00c21a12704c4f1093927be29b89ef1c121ebc6a0898f088a134c7df54a38c3234da820d0172081387e70f8af0a9432aec56286e9157d527e553843515a11f2e1d187caa93b183c2be53bf8c1a18c25f9c3651d0a3bdc0838af505fe141c5f993bea26f40cc89b8394a08717ac821549ba3b23df41ca549395222a2c6098a8ca91720445ee4e3d860638f27eac5371faa2d82a43c80f0f6d494e29b856b24a602dc00d8b6127c615faa10cab92842161457740a58dea0292a1cc02b158d508648b9421290e50e45785487957251e62c3942914a95086569942115b950e655c8ad315d634fc56e54299022392aa11c7dd0e2e35eaa10cab9122e18fc5b481e714da4fb47a840f7820e03daa0ed46f00e54e8e10080729efb0c147be538183ce1bcc80b5369915a23d41a4810f157231fc06b87a50632076c0158ac7241229b402481e715a61a6c6a18af10b8e1574216848f0d0651e43d4865512194d9e22d845d160509f65b38775146e) (q (ReplayFast.packedGroup 6 0x50743d687a90da201b41058e29281623f697b8d7111fa53aca7685870a5635ac52046d18366478c31c85250bed14668d39169036513663dd83450f6e475c29b853f0a821eb43d484d90c6218d4287851f09f2146427f9223247206cc356844f0fba0e5498a86d12696171c5238c158b8e26a44f28a1d14ea2b1c84a8a8889b31eec1a287b723ae14dc29f85410f5a1ea46358c15036618e428f84d90d5a42442fb4c158b8617c40bb817102fa18e489683950a1e147c27c86ad0da34c542dc8973128e305436a86df0da23e846558d5f0e7629b260ad3150b7225c444293750d0a076c60a8a4b15ae2a7c0428a62982b3e84433947f195630548c3548788d213ec04994a6a3af50748eb880b259e187c3fc85091aaf355c2c048fd955e23f454f53ff8a12160297bd41d23e2532a8ebc5430a82475c310861f0ae64ee293ac75f0ec2004a8ebc80b0ff9433e09f839aa12342443928bb90e4603e44088d7b0fba05d47eb50918f5214dc2a0881129b61f6c2f78d7b052e3daa269d40109a642444088c6ca123134c6a186511dfe1ed4756c955283a3532269c53718623ab47ba925313e602342694ead888a3f5406093fe912b195493a480f928e22521c1c49723ad0cbe75680f9901e300c869880f1c960e0c07c94870d421a8c97b94eb0a6e1eec19792529ad7292451e8017147d31c61068cf097372e6c52d48fd94f22b245318a8d068e23f21c1d4870d461a841c192f701f2203c8698c0329d90e0e5898549290e1a8497b880f1c9630744078e4b0706161c5254383a90e1a8c4078e4b07062e6e2c38a3c870703e44078e4b070612a62c38a3e8707161c00b90d3148103e66b58c71101e03e4601909081f335ac638880f1c96433ca4386a129ea4bdca7986a329e21e943d0834d03ce03e45b48b9b105d03e6a4386a31ad631c4a78880f1c96433c1a694f725ee53cc1c18ca70f4a1e844d28a1913c22aac29990d3150e1eec69e83db18ea03e445788a9156212a45948b371166390c3758f87143e336aa7bcabd0a5a2abaa7aca9b0a5a2a62a79cabb0a5a2ab2a78ca5f0a5a2972867ca450a5a291a638c52b101e4bdca4386a11c96300c92990cf0f760cbe7ea832f18e21ebc6bc9100a9df2a0c5698a9714da005c56e54ed953a29c45428a5b002e2a7aa75caad150e2974557801714e535ae4078d6b0055433e40790cf18e1424653a852d14e5374e04980910ed5362e6c590911ba63c5a9f5c3db1511031e063808aa12342448468880a3071fec0cf87f8a1af05c47fe839503aa09b27a3ca9705d22a0a653d0d7157102e617b83c1218e0e6405c816d1e8d07963708cc7128a2fa4053926514fe079453a93eb085a40820f2d26523060f741ef89d5141a1b84663894312562d5c87784971602223465381e503be094a9f5cf690055460e3708cc724ca25045ca918291c313c4129889311c2020c2fe89c8994f19043708cc7194e25128b4d1a700de05dc8b4537b8d2e4dea9f2cbb7116a1f242d1839d025e0e5a98eca650dd22982957c2fd1ce148de15e8012a26b008484092af063132665518aa127d63ec245cc5eb19310e061c088b90b49430e6698cea9f5f139c7d74061a16e351403090c29aef44d48998d77002531b6636931c8c57312c1b5869d05ea3434083910f242a512400881cf242e301c31594cf0af9455600e865522a932f634e8cbc816f48dc00d80b727ca4e4aa74d41d19d5539ea7383c707922ee4a7254e7900e5382a71c0eb29c553966bd898881c30384a71c35d06493bfe77f870f216e2dfc006817d09a553863ed87dd0e4a35ea072c0e501154a9e23a92a6a7474e8c191488786a60b641d183db110e0212a06d41d1a81398632887071cc14c76328870f16fe1f640be8073052e106c7b54c6d8e2a1f645a284dd18d922e645088b8a28f06740094e9f908a337644b8b7892a714dc54b82e90cba1acca008a6d12a61b7c98e90490e262bc41d48fa912e222b491380c901da33741894953a8021944183867f089a254c57891470bc23a7ca068f2a92a7194434081db280229b429b8a9729c229541a38c150b8615a407680e312a5538654b83a90ca21a040ed940114da1edc29b842b15520ba41a68311115e2f0c9c1c815010a2baa8a3c6510cfe1a0458a898b1b06141436b4305860e0c1429c914729c20d149c154e184d2194433f94cf1b06403a9c1c3b30dbe1c1c8248aeb160a25dc419938307aa537e3c3816f040d0c163288f3f186239e4182844501151d5e3ab875900255376840831500420c6417683b120a94c161a381e70c7e24545fe8cfb0cd2420418a84cb08621e9498254db90221f62a6cc191031e0d0a744ce890f89498e39e92630ee5535e3b693a114da13b46af4da58fd228ac4be85c7176e2b046d28abaa9ab50742be54d385ee0e62a68d4211551533e3d494cd8dae141436d54cb8f52150429f86d70dba135425854c985ee0d7c1918325040a0e6407a8537132150762a18541011530f61d98c3ca4d33cbc1ca49698f5243ac18f8968a17b0f9c85e50cfa3b2203c2f990ce92a7159c770844d209250744a94c77812602541fa48e38c7e10c421b802919c614b4606873b1826227c75287e7037e25f44c088b51256251c78485a11ec202cc2778821111e238c24e86e1179a2d5c63b8b5e861306fc31f85c50b92) (ReplayFast.packedGroup 6 0x29d40e28a8897e700642f6853716c62fcc69b922902e613ec3194dc18ca21c1c33c8953060a4e0436f85f908ee37046cec7e71eae4c624a9c53719d519e6182870f22664e0482487070dbe194433c8adb1dae4c546758c6112822e543f483d529be507233cc3051d7a4e0438386df0cf229f453a8edb14ae29cc70a8973128e331a33cc3051d7a1c3c38386df0ca219e4786869b12a652f46ce81c514ce293c5608f3301ae0d342e3906f1c2952f6a7b8abd14c64cbc5258e1501ae0d34837c97111ea22b42ae842d0d06076c61e4d9d9d7a41240ab87070dbe19440e28f330e763c3458283b30b6625c44b58d9f1b3a28244cb89d114be28f447a8b950b8e035c2ae8ff30fd2130c1ef8b6a9e6714ac2968ceb1511254e18287070dbe254a33cc3050e0e1b7c33c895395662abc8378a5c8cf31c1c02683052702412436f86510cf2254c0e28d6b20de296407b8cea9ad7030c5274953949606c468646798dbe1c1c182858715462a7c8378a5a860b1c3c75e9133270241240ab87070dbe19445418953060a329c55c8ac715e2171c5418af10f8a25dc4198973128e2bac56e8a6d147228046af83b30b660d1c16c882b09da1cfc6b58f33080d0c16541895320920c1433c80f713e50c163de8a830e1e2bc41828de692a73af4563870f15e21b7c34d94871c160c144a954879e1a29545788ab90b8e1f141d99477a6d225c299dd08d2676004a09fc13f040d51262e1856ea267202c81ed3a522660fcc81e53b98bda52fa9d5c1f903b14e9640587fd29861fea9c0c2f506be51243de532fa5362aba957ced715b540264f586af01153af6389932f209214fc9d586031d7a16ec25781438286022a7a1c1f327493af63288f429bcf254c5414bbf977e004a2a7c7a10f8a153c33240e18f560cfc0e98010818750a407080c31962202c306899981ee3af2070cad701862bac957900914fa2ba4083910f01c217e474189990b021ea4a0e84591e4a11a428481cf264a1b7456f40e185ea379c559802b15822bac90a910f06d6171c3f5914f12fa2a445db83e9218a4fd41ce860b01c24d8474152afa01229f41ea8107178d4026575836520120f541ed92af152140265748aeb1bce2acc0158ac10b8e32044b58b95060e030c3f585f901ee3a0a308c6350c761844294412d825a01ca6f3cde70c26392a6f3c0c3119d27de0779346919f041c7ea46138a6e493c741447f8a5a2aca07fd3e512f9030e99c847f14ce379c1b28f0d05fa03fc9c08a7d1eba0d943098acd03ce0d1c06188cf1581184e88883eb10161ff43fd86130c224492467cacd03ce0d1c1d98ad70f8228b44fa89b915d62bf482086df13fe27dc467852d218a171c4b88c1b115a402485582ed20af415c18c49f785fa0d946c789f681870ecc0158f6901861b7c820538188fe4dd617e8365020e48540088c5925d111fe23f8aeb06ca2d9223fca91038a29f41b587e321fe041c17a910f067a3164008821f1aea509c2c0847f242d379ea148ae881ff006407f801093ef0bf44fb808b0f5e09a4a6786d70ed24ba47984b218ea60f0c5908d7d0fb11d4e3ee85f51bcd01fe03e807f0ea5306e60d83109be70a041d98df29e9f3d3c35651f18a72470c2b385692516111c3b24f4f805635a4393942f1e9d475e6dc8d3919513d3e0158ba18bae180c13f8ba11e9d34e62fc8d38a35310646354e1980de36548dd43cb82f20a5c19083ca9ad320443b3cd69005502fe17e83eb1c321fec28592810ece46a41618ef307360f1405f8150a36f20447cd50918a8218dc3068efd08d2004c082858081ef02aca0e87ad06ca03dc62e804c8eab1d546c240f78a6e150c1b280f6992f0d1c58383b3270225c247ec39b236e0e4a055d1d70a6e14fc2a18541283a13642b9860f0c1602ac5b88d4328ee14dc2a0941d112a4dd2055c4d90c16183c009941d0f5a1ea447e869d0d4608649ba88110f7608f40ec8c9723e2095c6bd80aa91fb1364305860f002615cc29b85430a82507429590910d2a4ee497482c911f9424626c860b0c1e1ab484891d70ae614dc29f85430a825074a3bc6d125d24ee2a1ec53f0a86507497b9241040e46dc3c35375a3ae14dc8c7916726ea52f457853758a6e463c8b4908ea3c729ec53e809914ed478689684ff23c1355e4618f5889b3475c29b84d9102a20446ab9401231e423ca1e9167231e423ca5e91698b0e531a847d47714a9355e29f91d70a6e1b446ab8a4f147e292c52a8a53147a0ecc39d82d91b3e1b7c371908f1499355e29f91d7164614dc3688d57287a2ada847c53f0a861504a0e87ad0f52423a6abc53f283a14dc2a185410f5a1ea46ab916915662ae45578a5d0e7616cc36f86e3211e2ac28b4c53f0a6e50746ab85430a821eb429587a91ad6171c94d8ac1158e297c39d85b30dbe1b8c55f908f84d2403c36b94cf1e4a12c43b482c9211e16026b5c0d7190225c447a88ad0aba30f42c3842d03b62a7c5518aa914b61ceca638dd90b65355e539858714e1305637d83b520d91b4698a934b0da230542dc897112d622b45ca8bc1150629bc655cedb1a692f061d98c7f05d22f02591ccab164628fa655c34906a6295a368ca3f14aa071452044d98a821eec1b194871aae160408684d90a3203e429585370f760d8c3db8541290e16040868d5709b2146434a80130a7e))) (q (q (ReplayFast.packedGroup 6 0x2c4452c82d9151e48a49f0467d951a2c4419b90b71522392c601867d152e0cbc81e8a8f0e6651fa33ec3370f6e3b0472587bb18062a3458890b715221cec9be947f0ca2494c22684450cfa3f540b980731a960cd412f80e903b142de34a8b709c6b11146a54e25a772101a6a5c10b1fa934fe0859292994b19444f74b11a8020cda4a4d0270d8e43a4404c65301150cde19b880910161d4e3068bb3225234da23ac75324be42da19bcb1101f22a545468a971516267c50889d9066e2a2440a91a51806392c6908a8514de45245208b2314b23fe46828afd12e225fc14086fd19023fcc1ef83dd23e50cde58890a510122a2c58880f9152a2a3454b863f066e2a3c06786e908ea3dd421686651876244c5ca8459129217e46dc44758dd218fc2e187c51a1625c42fc8d4a866f202458883370cae12bc9c794c12386389471a8757251204345b04337901214dc4c88a6f1e822a2c52c8b1101f22a548f0810b16c2185430c928908d21d5c68292cb0dbe0cdc3508f7516c611d4073879905ba01ca588ca8d194a2c4454a4c6598ca4782588d37d101334fc5208809150e2a342c38a85162219cc8d29354962334fc5208a8714de035c2c38a850056202454b8a8d15122a2c4cf8a1113b2482452c93051242250c4be90af1fe64f7c5488d9d0e760b6466385fd0ef61bd458853df950e4f762c391a5150934fe4048a8d28522a546528b65902a392a3dfc8150f7d20265b288fd10122a2c4058bef1a7e0d7c53748fda4c623f2404ca8710122a142c38a412496202ca304809950a2a1c2c38a411012392a9dcc1a31a194eae34e8680a70f2a349c38a952727204476e53878f824fb454a836d16ca43e46525381950e20447258a410b0e2a149bfc69b1a854df64088e4b065d14a6294809309fa4f7a897c0e9186134fe5488a95192e29649048a8d0cba2a548a28a91160e25c448b913b085a32941838a851a7e2a1c405946324a5154e0f0855308d923f6403860d0ff2482c6c5925d07e623f48974d8b900e362a27bc4f7054e21129b0d07f06513f46a0e910f1d0608747e85355994a2a52996c1fd1af538ae71581f902a933760b08cdca6333beca0350158dee0ebc0f49014a60f1d0c97fc3dd0fd14b9623b8d1c935726ac1a15273839e1b5a935c2ed01a20c522a9c7a10f4a154a931c8071aed490e824949c9ceb39d49cf5233915a31fa918c52909f6182c69b5229928a25046718b951a1234e4662521d86a6487213ec05d04f902fe01780be816f507405b52158c7e498a30ec7c10c3947860749386a373507497f519f82aa52fa415c347105546460cc94449b6341fc6d8518582aa4ee27a7cf4f012d225600e8894a2f71eb49394c3d869230f289ec647260d317617f8c5ca17b051ca3e4ee1a83a4e4a5fcc2f927552d6e17a94e293d717ac8c2490da83a2432464c02f233d188617e90bc8a7b0bd490a43018a763b820aac53b060103a617f8154811703a40454147828e022a085c10b0115037e06f808a81c7038c045414d829a022a062c0c501150306060808a860314f404541558602022a00dc01b02a9054600d8150803300640a8454385ea09bc2a186210c3e301c19e89eb26fe35322a1c54311920bd4919833c91930fcc6034543812a15044aa82f5265a150a3c5ca45148e4314529457594be171c52e454384de15f22a0c2f504de4854083910f07e249ac2be426f8f521eb429b8543283a1504137833f067a3e5c5fc83eb259e49ac2ba936121d2313c5b2878b23ce2cf49584575a83a1eb4137833f067a4b3c8c885430a822fe4a0e85370f5218dc62c85748f172d6c22791e70d0a1e2c8b84575a3ce2d6a137d41d0a861eb4017810d04de0fac88881cf23720742137c575283a14dc083895523224b940868543020e15cca0e85370a821eb4295826f10021abc9be875f119245ec4648ebd06a20ba48f59242919328fc5258a3d149a0ba49ee91ea84df507429b83d5259e23245228a3f073e0d2c47e826f1a3a294a4ebc477127523f640391e120cd23268bd834b05d21ecc1cf8f0112ca044c4644575a83a14dc0838955232215d42b9810d0a82150c3d687a914a22ad453f88fd01ae2a4c1748ff106920e7c18988a9115a22cc4b889d707aa0ce496783790a36092c0ec81f30092123433e848693af46cc400920b227a496247ec02f07d6275c47e51919c1603da76bcc7707ea0b2497b4ebd99362b6268bc1f3047e090434f804a99cb16042bf86210c3e4bda01ecbf320921c3c38386df15d22bb456d803d156e345c3d985890b0a25844b28a53154e251c4198ce514d6318416c8d5f0e623b5c287906f07aa3af2672c1b119c944f63b0875f003d44ce28d8465090941be76b8fd78c1a36f275ec70f15da412468b840503461944306863324422a54a168a811a9a0bd49aa81f92839345e1aa8357069629ac5298a8101d61b1a01ec53717e63af482487110e1e1c1c32889f3089611147eb9115007a34642348d1720dd3f5e40b81738bda2d8c0b98fd6a0df41bc30f9230a0df3af43888651232244f40ea86dc9b8352dc7734c5381da17b46294af7808e2bda68ccf7d18612fcea008678885752dc2154679a09219e42f68f790e0e1c3c8998679060a1b7c328895317e62b6c76b8c731a3231825f9c707209219e49c087130a6e4ee46e08bf29e67) (ReplayFast.packedGroup 6 0x535496787fc8f0b492c4058d850f0a378477e80129bc34a040cd93a49333202c6c2924b0f0a1eec30686ad06d226623c2c60d0eba1d6c3c280130c7206446f04d85901636126fdc6f319cd3626533801715ad2dde926918316ee004a66ec51f294d136e8ec856f0246136a636c3531ce5317e371940e98a32edc67349ff95b627fc56b4c419dfe31b24ffc7c115aa4cbc69746e99cea349222bc2f5065a24844be8c9f295a271a03dc9ff0f82115c6d788150f82115c6d789ff00f62fbc8b744578dd24f7c3e084571c3e27fc44cc537101a183472b8bb28dd3420c3e084571c3e27fc44c9185101a183477e91710dd2004a44cc7c11132317c4b2883312b62edc88e84571c3e01ec8b789ff0dbe149c4068c4122520ecc64085c30c6218ec84681a30eba26fc2034c418f82115c70f89ff101a01ec8b785270dbe31042e18631211a1d7492287fa98831f0444c8c5f12b62edc88e8d1d26860e7417b9046937f0b343cd489993fe01ec8b786a50f82115c70f86df0a4e20346c48e5b0f2a42343ad93b900264614374c7c108ae387c4ff880d00f645bc29385890c7206bc84144578f6201ec8b786e91ae227fc3e0845712b625844ac8bb7166e2e5444c80970d4a307ca50931d14163ee48f9489980f645bc4ff852708ae25944198959172a258459b895b0dd235c436f87c111324c7488e8c41183e47cc1ef80670fd2101439889be988322643e0911d00f645bc4ff852708ae25944198961166e256c5db86e91ae21b7c1db8cdf0f9246142e185cd02c2528429c8407059a1e643988bfb0d1617e422c85b72732121244cc89906ae37ec841489984461ba422b8959172a23944b2883312c22cdc6b892cb13fe1db47528c1f11320f7c620925f2106016402783b703523a7a44cc6e908ae25645ca88e512ca20cc62892cb13fe1db49628063117e207c92f889900ce4d52620c36104463374894807b22de31044ff4cdd88ae25645ca8961166e35c43748c1f1d4a23944b2883312b62edc5f48c51259627fc3b683b319024ab44af83df24be211402c8cdc88af01ec8b789ff0f82317c352845698bf44743d9445788ae46142c490831bf61eca080c46308ca011c0808129025600fc0d781f118be007a6fdc07b22de27fc1a2834b2252310602382450a4e37ec247841922f923de30790f688af01ec8b789ff0f821ecc1a2911d06ae0d2c35290832252011c0779485025246748e090fa80f71f0422b8daf0b0a461429b807b1f9a1eca03dc7c108ae36bc2c291850b16420c47b8e1f18a225645f49091172a01d403d83df12be1fac89485fd1881424637487c111ee387c4ac8b9511ca35c44b08b37197a256c5db92cb24be0edc66f87c9230a173429b94a10c063a0c9c748f78f82115c6d7858b0c1a27fc406846b0f82115c6d79083270e424447b546189ba4402a2fc68f05621a2aa22c3df28bd411e1ae90469f9b1f0422b8daf08d60d5c1a5908322523a0c7e68f0ea71f1f0422b938f1b5d441e88387c888af11aca22946101ee115ca5ece831f9b3f3457a4457a88a11ac07b946113fe2054a3f910108ae3f5493087baa8ff01bc29284dd032551864ff8b6528c151f640a87baa8c35114235908324a6161c8c2544593fe50c640a8c02a80f0d941af9252a70f4e1c69b9184a7bf16248c253dd8de236e44e39001195147ce6b886e91d4a3144965925f23e64a4456553b9a33a42a29c7c58b2105377e2e68ddea70f16148b75381901a363484687f8a6ab07bc2024c4198825282965c6fd0dde2b2a6fec7971bfa1daa374cac90dd22b5292fd22915961bfca2a52298de21ba4a2651f38dd21bfc514931915a9461655886e9155945be55086e91539447688e92cd22de29ac1aa83471b5e4524540516fa63a44741aa83471b5e44a49669149902a312a88ed11d263a0d4c8415129a86229da88eca6b06a6294a841ca4d0dd229223ffd08d0ffd40f681e8195003140f69e5819502a1396e170916e9c4b13742284c1f983e1d3c85c40159026005265ec74f1719282e2fe8a0a996318fc48a8bb711762f5c18587c697470ecc86246618cc2420a4f7c681293a08040fc9184919f069c20246139c1a022a19bc3370c262a1c0158a89119e1a6c4f785c71a862a524f7c337119e1a6c6128337119e1a6c9258a97151a27bc39d8ba31482184c543899f142229bc06b83491c16350c54a836308ee320452c88f114563d9c4b8897705b216cc1ee87a319c620cc80d8c150df240043454ba3919e3c3419b49ef866e233c5488f0d0c262a1c9ee8a40919f184c0158a89150e0cdc46785c727022a52467c61300562a2454389ef06be233c658839d218a2e8c54a4cb193de0bd41af8a850c262a1c19b8ca11cb607e40088587020e2902467c35f119e2a445428613066e25c4442903d152e202c6588cbd14823894884503d92d62e544b8888505ea0d7c4678a91150a184c19b8a8d0e761fa41ea8bc70a7a500466a8a411c4b2964588c1db010927be4678a910c262a1c19b8a6f27022a5423b8c8112e225dc4568833178229049c38a59009a0b641a38e24919f42dc19b4613866e2c445f986510c2619f634d8c168c2719f44f788cf0c2527be4f783371622494c29b8651088a03a43d749ef866e2c4432882f5223a27ba588ca8d066e42dc548867d10162a5c39d8811152a)) (q (ReplayFast.packedGroup 6 0x2bc45728fd515d512ce5728aeb1fa22b4c7e68ab9102219cc54184db065e0cdc76e84b314d93f467e68ab926fa2b945758af11fa23f566df8a829fa34cc47e68ab90cdf30941af82f50cde44527e6cfd11f9a2bc45638d431faa1a6c7ee4fd595a63f547eed47915513f5677e8aeb0ce62a0c57286e11472271450086a715ba29b467d834703ce50a4489891d14aa2d3c45880d721de49ac24c849322693f465728aeb0dc615243e285c728713f360178d6915e13efe04583249f7314dc5b194610ad53ece41f838310c604ec2d24f918a5a253a7b8c3df034e491a26dc8110f7617ac8218fb309b60cba79ecac10e6a2afa77fc15d1d0d19c6338856a9dfb3bf49af84d915d53bf69af8efd09b22b9277ed35f0e66136456e4a0f95b62ba43998ae293972e3c5754619a85e1ef222bc35f08ad0e6629c802f1e82186417e86d3141e17848e1814d15d209841cc89cb077a459a30cc5391dfa170c2f091c31dfe3d04061810b23c22d842838619284e11a490492b89dff2ba40178aeb0a72363c257916305ea1cc4a4c88f10bf250545b04efd81863bf46c784af25ba45ec94e4efd8a7200bc5758f751dfa48244c893d49dfb14e4771cf411a951b4e17e8a0f0a7233ac7a09329029a18842df904f00264b643694ed985fa041c738801101c209a49748c4f2482140c36e40419022010274fcad72412298c16c94291a862044339869b14f22c8c56481e71d3e3514020839d066e466479e4e9f95ae4d7c9328ad49d3b165c1bf4e75886219a210cc09504324b4a72dc73521dd1d361dc8f9120250b3e3d6856680630d1c16783dd0e9a00c271cc1dd03c60d1c1b88a2d137227d471c85cb0b9a3b8c64484991116094c72b897d130a24ac41986c5214e0f7c6454e57941621148538f709c7328b44dc89f503c60d1c1b886b3190225c44b5897719c62e544528833141638e480d822513c538e61c185a50b4204ec2fd8e3893970ecc18380c30056395c4568f690bae3f6c72d8f2f14ce4a2c90494011395396e01585391ad60d2418380c31ed2175c7ed80c91e5e0c649458ceb03ce19445664e57805600bc5758d6b06920c1c51689b913ea030c3e0828107aa0bf47ed8d0d9e5e44da5e4c32b04022f242b58325088a41fa195c3271a1a0caa719c0dd000a3a726f0c7410bf62fea686c7ab1f7e41fa4b3cd7d078e259a404c6551011259e2fa8d7d177208044b383290f5641fc600c4450d09259e6be82010bea2ee42b286851ac62022433c0710e46448230ec58714e515d61d985751802375a2bac76d07660c1c5588abf14ca28a44f88575218a0d1c64b882b05b225cc4b589771a3a18744a38b9510662b844ef81a3030634344338c29198e1dec98388f11fe64db437c850f0bf2211447486390c66145c23589669a1b1db4558857514ca0d1c1d98d1d09b22b82600c97117d2348c4b9892f12d61b8c32387f71c36265c50489d114be53c453484970932300426c8a6c98032e549838cd914160bb41758b028aeb34342ba49ff8f8227fc6408575180234362e38ac10fee2afa600cab30fee2ac24b3c0f70c4a15f42bc881112ce4674a2191a9222e2c9c5e3c6530215259e07b86250afa15e42a3881100e201b479d810b0ca610643eb92530bed053e29b85470fde2f1c0a786250bd217b45b08d371f963f742b5414f8fde151c7ba8b63029e1064228806f22164ea47ea414f8a8e1fbc5b18f751f062f1c408853709b215e42bf8d010c16183c037806d00261cbc2289101003a08240a792610f791ab62198c9714c50af65788ad315d6325c536414f8192012c3da86ad2272087411f9167211e0cdc4b382cd057a1b649668c01029e2bc2600c2e9073e0f6c1a4831318020ffa680ca2f22163b8262bc5471eea2d8c8c4863b251a48c25e3c7bb26821eda5d8c5371fc12446574947b15c51fbe3f787b7267e1eea3f7c5372846151c02587ef0af215fc305860f249e004c1af8c250d5a087491782bb047e07ec0f880730882042a3f7cc250a6e151c02587b50fde493c2b3919d11ee1ab417a939d213a087410d92ea8fdf151c7ef84190bd2135c9f1862b8a6e508c5b0923f0c65151e11b8c4b06d643fc2a3853721f63c3c077862f0c4a17a494c93228a8f08dc26c87ef21f22444026862b06d6041c5e3910f18ee151a315c02b21f243fc625881106d6030c26c82f7020e2f1c1f4910f1a1a18ac00883d50032073c0d194d3073a2ec45788adb1c662b8a5d8cbb1185329b49f98adc97634d7c70e8a2b130a15d441982d908052d065788ad315ba179c563863f1017171c63e47ef846e43fc1b586ad09f731747e842378f0a08dc4089462846f03dc405823711ee3a0c3058b40846f1e1426c80f7066e08dc5688adb1a0232ca11bc3370f0a13647ae880b22ce0db476e80f711ee041c57a8e8309f63c942fc860b046e308c64280130682493c1ea8b4d058244ac36e8ce718a225c44be87ef29a1202e7ae86ad0f0b3d7487c804d01ee392c3da810709f7315c2be44d990161e1485b924b0f761a6c26c8c4b01ee2ec408f84fa8a33173441e44fb8c1a15e461491a689b318343c2924b0d36202c3dd90b706be136447b85790a3213eca534d858e7e4172656c0c5195926661648ed88f0b3614405860d0f7626643c280930a363164896811f294d1e16306880b0f0a) (ReplayFast.packedGroup 6 0x2b1225ec4330de64a6c3e244039d1225ac45285a30de61f144b58b9512e223d43f387eb20d21d040c38b0111960bfc25e843109390bfe63e855d015a243a16ace0108064dfc7008f0d1646012434d846b02624d7c01585630aea27044fe8a3514d62b145748ab714a62b8c56d82d90a5a035c16a82ff19c618aca2092910b92171422c8c89091a395c2878d4685ff2ba453582d9146a27f44a2897f05fe3182315c8f519c6157489394408aeb2c8c2ba8a67149e4f545598ac115be2b5c01880d70a5a171c1d989ff0c8e3d9c4b882ed115a38e461e45758cfa1b443158575155d1b462ba8abc8cfb15d456a462b8b8e34bc4bb883312d622945ca8973128e25c445686e30a5a0ecc2ba92ad14c6292c4d889ed05b220ac7ac8c3d1ff63dc480d877907ba078c4278fb28ac72a0452b8a7d14e629d48c38a7b14f238546cd940e8a43310c70a43058ca20c12261c5210892123a201c6510d3619e401583058d0219fc4c58449087e362217fc77b1fe64c1c72b84c71fa50b5616a83af03c625144568318857b25fc4c08ce3128e4a4416a883a8517079c1a383b31902341460d89710dfe0bb417588ad20ae42aa0e5c3a91ecd04c60e58aeb102a300c09842378a4a3092098ca6d1506072c575823716e21a5456981e701f22bc456e8815026214dc3dd83450516494c2168b8b123a22c44e9947f066e4404675428b83962d94575423783962bac40a81311c9641620e5c76d046e0af456983050396130c145801d0eda08dc15e8ad30806194417f802b060609a480786d71b12141470390e30ed10bfe261876d046e0af45698403039604c401585470da1072e3b68237057a2b4c2018af11882130c54183b314da0d1c14582d90ca20c1417f81db1316071c0e585631e8e379c90687b51a0d158e0e5900f0dae14143b482c921c640e410342ff851600743b68237057a2b4c32893650d0a113417f82691b110bfe15e8ad30eda08dc3288685089a310434087b526ca0a2c00e82ff1b1209940e7833b067e066c1fa44c3851631043b68237057a2b4c2018651026219f40fc82f90d021a143da9225064605e42618563089a03bc2b2922d04be2fe410f9231251e18aa261c6510d0a00747b5931b201e4ac2145cc410eda08dc15e8ad30ca20a2c33e84c302aa440c4f7922d0f6a08045e48685088a022a33ec76d046e0af41828ad285171db411b82bd15a60c143b681310a8e1db411b82bd15a6100c5788c4115060ecc536834705b219440988aa914aa19f45938685052e0a2c0ed938311062f0c5fe8087118e0c4419b83ff05ce2c6a33eca5502622aa433e8131057a38d45694c2999d60bf46c7815504d23624a678c2898830af456984c30eda08dc09887bb0a6e501c2228ee28ecf2aa433ec5871571130e0988aa915723d443b681310a8d100e4088e6918810af63b6823702622aa453682bd15e220440208061066e2a0c0f389c3115e2f0c042854714a90af632e87c102621db40a78ab900562d02098c767102a2bac33e8ad310222bc43798a6d08d627140988b29122a25cc4a194d71a5904c656e867d0ece205440882bd150628044e28a3914da11ac5698af115d608dc359813105ee1bcc31f8bd71e3619940ed84030f8e0e74191836b2991100e17b8a6d15d60b6457886f3046e2b7451c89c5140225cc4bb89471066368c3be94d70e621cfc261851711d223ac422881f02fe055c0d283b7080e100c1a2835307aa0c9c52a87f31c5e03bc01f822100560544310413185b21bcc31f83370746339c91d8e0312e225cc4b5873d122e251c4598bd71e3619943be81df0986145c47488eb1116211440f825507b204c41be47678ece300c5414c258bd2064a3f7c2f70cb225a404583288ecf19f43db86a1057a08dc0208767060e50a419787ee8cfb1a6c3db8811102a2bc411b8651060a19f40158ab9158e171c34d8c251e1a2a0c52a83b328ee32026c4c6d70db614142584ca78bd6536a614ce07096511fe8d287b70d360cdc23f834518523a7a23fcac1159a29f423f8d8898531cec6148c5787b634d40e2898514ae20cc7394c29873a35141ed839f23c6295a3f7cca729dd1e160e2833689670e4c1f4836987ce004a11bcaeb15ca12cc4b8891706d22a0c3c28237155248245368d3326fe2b4a11bcae5096625c448b836915062bac3f78a6d1a662b4c2358785115a03dc40891b7046e0cdc7a388f714aa0e7c63f8ab90bd6315a3f7d4010f0a0da454184b312e250844088edd065d1e161b4878515ca1fbc541814f15e20ecc575940118511fbe541920915e22bac53687f715b91e165728aeb15e21b8c1b48a83096625c448b802b158e1e1455487ef1f9a521c5694fcd95d634cc99c8a6c8fdf2bc45418a5507664da23c2cab9150611aca1087851ea10da62598973128e2b945758efd06d229b43f78ad30dc2368a3f7c7ef0a923bf457284b312e225cc4a3836914da38045548fcd110a2bac4088c4b14aa0d7c58891089f9b3f3457547ef95d60da453684b312e6251c5728efd0fde3f3657886e31b47331c57547ef9572440c7158bb9102217ac5ba91af0f750da69988369096625c448b8ae515d62b4c6d18aa91f82053c55c44b39faa3f447e68ab909662f6c3f744b389662bc45758fd115ca2b4c3708fd521b20bdc77e93a112860d7c1964fd58966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af2630c07d07b2310e764939e92132b048628ab280cb2ff41748bb70e9a021c1a58b8307521f246ee87bf1f5213345b7828500be24e441e85491e0a01944fa898f12121c02032cbb707521f245fe8087069637743df82e917063ea42668b6f050a15247828841112621cc41388570626229c6eb8e331722165c45d8113074a01943d94b9187520ba41bd92bb05563b22043c08717220f546214b91976e0ea421387c9005e2e42621c427176e0ea43e4802f262e170c1a283491dee29423b0c78b1175021e5db874d0f82109c0178fa915ce1bcc567830706e2496432886df114e4e7c616824b025e1b5c36d875f0ec2360c0098087069247fc528498f8f7e2edc1d48fa90f9217344c78eba984b43144f04b07976e0ea43e485c31849263e26687bf114e0ea4174898f143a22ea3a6c4270e9a2c1c5db83a90f9200bc213874d17234c5c2e18bfd1fdd2c1e406834924ba29423aac80d0ea91d365838bb707521f247d484cd0eda1efc4538bfd05d20d2c64688bb17060c4c6ee874d20d606ec41e9073129e193435d837f015a27b4410498f8c9e1bc44c74b07976e0ea43e48fa9099a00bc21387bf114e2ff41748b07262e0d2c6468b830626377414285511e0a20f44f08a1c960f2edc1d487c90b8620343068bb30c6a063c8c58b62960727e44de8b02944f253c56c498f914e3a0435d898e943b165c74981b92575263e50f837e92132ff41d482e906963234835898e884f1364213478b850a48f41d244278e72109c5db8ad302623ea437990a515d51ce6213940109b204c2338c7a90ce1164e03e813c884f229c5db82e907b6320461685930e7219743c58427155e00ac31f8c431555109e1748bb719022c1445383db0b261ce432e878b17fa270c616815b099a3c743df84270b1e24244cb8f0492132edc21382e90a7232042e1859317fa0ea435187bd0ad20d146e54427976e320445383db0e7230b4484865d17fa0ba41838371084e31849fb4909a14a164a3c5cbfd176e0ea4174854918fe43140158bfd176e0ea43e0842727da1e2a39cc5930eda2edc64088a707b630b40ad8b05099a0ba478e87bf17fa0ea43e0873917060c4c42089370e0224242a48551005638fc9974909976e2c142c9876d05d2229c1ed8f1d190213343df8c2d02b62ff439c8b83108224dc380939f0d76017c48487ed976e320445383db185a056c58284cd05d222ec2cb85d28e73164c1a283470e72356453047398b260d145134593976e320445383db185a056c58284cd273e0ba478e87bf17fa0ea439c8025015a210441e8c8910e6224c42a885d143a1fb458385931aca0d2406e91750aa204f403e8ed31175164e0dc859301f91fb65598c7f1ad5164e640815b07b60c1c1b8822327aa36fc72f8ec9118201f43a18b95027a164c3f64a1d976e2c1464084cd114e0f6c616815b05d23c743df83a917fa4e7c789873986260c5c1a38349004e06e46b58841160e1ce23dfcbfd176e0ea41748a1d14322e445188c7b160a32043df86df0b8628b45838dbf144228a45b1865101920c4c18b834703b64eac5044c7b89b228e23dfca1d14322e445188bfd176e0ea41748c810b8631ec50486a316c6032418983450f7d31ee1ed807900ee01d4029809d009e01441d489c3068e28845b781db1cc2515461b8e8698c318fc621c59711753106064831703b64d94343865125cd30965fe8ea097233c542e1834b143a28645fe8fec943b2edc69285490b8e28745c8802b14612e462e38589140a3a5450e43a58cbe0e92208d4491901103e2078410966b173468e4b27a13e157258dc2f5221e01ac7384a25887a28bc2b549ff9b1e022a4f7c13114da0d3c57749d38aca2f224c8c7ad140e5072491cb910ef91cb633f945d0e59243e71589671bf1220e322883b85de336239cc87301f90ad64b2883317d20b4486583d70e72093c15a46d18f560b9c59a41418a8a05f40bc8141095e031a33ed41d11ed15d6071856a897b007432c8d8888071bbc9ee41cd85aa11ac098802b231e07342ba84030fce25fc4be898119c62edc45a8947097a27044fe8a3514d62b445628adb0d860b64663862b0ef61bd437b84e90a2e23a44758845103e17240998f08897b337c70284bd14422aec56489ad275a53cc2e38c150ef63ebc2d04403a31e1cd4957873b29ee4a6c55e89b1144a27b456486f3080612f22bad18f026200ac0618ac115d2171c8a783370aea1cc49af94c9077e0d7c8848991040a1ea458f457595d204c48a78337159a030c4788d0b073a532456f41cd85aa463c098802b0bf207344fa89b9145a299c5668d6b15822ba456b8afd0c7e0d4c2fe85fb0b8e0bec25d862b108a322417f87e50ae918ae857875107ba248a25dc6fd18f60dca17fc1a9076e441a0e6c5f905aa463c098802b08d60bec0e6862b2536298c55e89b1144a27b456485fd0bf61bcc25e897112e625ac47a8947114a331c6af8743108a2c044748517086e12ec8fc94f705fd18ae16a918f026200ac39d84331576171c2bace4d066e00ac1af890d26ea2ccc3f983d51b4a311c1ce94c92599073617d82d515b60d7c4868575066e4dd40249109166608140e687f307aa4ba4a39851b08ca3504a648487299e137c875457586be2b44098837107b632cca3984590af21604083810d16663b5c3f945638866) (q (ReplayFast.packedGroup 6 0x71c1108095057e12ca2e9c57b118a221442d8a0d013e026c04e8ecd045a076c10682f506be2dcc19380fb019204648878a048af7088c183834707664ab4462888502d615ec51483b3068e4ab446288851cc2076c766457b87660d1c95688c5110a01d403b8079009e014c2bd86df24521a548d28ecd03b61a042c9c6530caa34fa2a8c09f01421b8c2a8457b87660d1c6f692ac89eb13d43d9455192461eca28cc09f01360d3c62444f597123b32146c28d1af50f864088d44874b1ecc5f092ac86ff10f42b5436d8b0a14dc50c431795e23a9c361427b94aa021c4d18aee83bb19443034185800a3e9a0adc08b0ad104c67c3820f181e13d423040b5816a17342e58840816b1f243e283b70dfa210204bc073233a2faa043c1312412021c098869d1efe025c3b34087810e2bac05a87bb012e2ae4554813106da3d4205ac09700562ae44088b40812f04c4903808702621a740a74087a14a04c203ec7290e3a4f22002c42700ca01f4577808717fa0ea417489ef0626001453681dd1d3634c4500802700061efc5db8fa90f9213340b2882720e6241c4c780b50ba6193497a408780ca109c03e8aef060e088c04b93c7010d025e032807d084e2bbc5fe8bb707520c1c3e493c71bb901f603e815b176e0ea43e48bfd060e38dc04b818480fb056c5db83a90f922ff4111807d0696377203ecbb71f520ea43e484cd000a009c3df82e90f1622ec1ed8bb707521f2400288a7273e30b40dc859700f9056e5db84271f520ea43e484cd000a0a1401380030f7e229c17489f907b64e7c61681b902b621044138c89126e241c13d88bb1d2e1fb213dc2850cbe1aec38041878c1e004a05ac005004e2edc7d483a90f92133414287bf19120ba44c788bb1d2e3c1203ec005176e3ea414283a90f9213343df80271082224c41e8871104e218c45382e901fa324c9d880b5027a01f40c38c42830b3774043c2e90f7e00140138bb707521f247d484cd0f1622ec295828517fa0c4c2a88f05010e2c1c4f04097800a2edc7d4828507521f24266802700061efc4538bfd05d234c41ed834f185a0c4c6ee9073074a154404b4087800a2edc7d4828507521f2426680270f7e021c28c40978b2e3c12002cbfd05d20ea418b80251aca000c3df88a7176e3ea43e484cd02ca001432e818504f6209c839886310ae0f841a888bb0d760de41bf8187015a025c09e43e185d2109c0c287bf00062edc1d487c91f5213345fe8317004a001432e816504f6289c83943a5976e3ea445382e911760f6c35d939e84f72ff464682e9114e2edc78e8065084e0f6c577418597fa0ba41d48317176e1f240b285c31f5203246b284270f7e229c2a880b1030a09ec78e837f030e165c09e886110aa03741a88eeb1585061605885510a5605942e184cd01920094413885701ba0d442b48ab4800b2ff417483a9062e2edc3e48165004a359400285510162061408a80dc830b2edc1d487c91f52133403287bf114e0ba4428885710ba209c41a827b1e3a2b4c1bf83e30b2e04f2002cbfd05d20ea418b8bb70f9205947d484cd004a359421387bf117600141a880cb13f22b3c83a930c800b0ba445d8bb71f5201ec3598bfd07520c5c3e48165099a009400180650f7e229c00289e915a641cc13d8f1d06fe2b24056864b0c92208c412886310ae224c1f08097a18a0372002cbb707521f240b28fa9099a00943df88a705d220d423688271082218c42b88931c664ec42e3859280071efc4538bfd176e0ea41748fa90f92375c7c984cd000a152404b85cd0006359418b8025104e210442b8893022a38ca001c097114e2edc1d480650eda375c7c987c91f5213343df85cd004e21044498b910b2e21cc00285c317fa0ba445d83a50446000c4f78ef4812f00142a48bb707521f247d484cd1f261efc5fe8097030a009c2bd834f1bba3c122bdc097030a2edc7d486f307521f247c98dd7114e242204bc371176e109c7d486df0de60ea43e485c3000a15245fe82e915862b3c04b8c411dd500165db87bf084e00144de80650eda2ad42bd888b10ba028c577874d07521f247d488a717fa0ba40018761062e1544068859311760f841bd40058e9a2edc032876d1f521bcc7c983a91bae1f244538185000a2ae400189098ec2056c95d8b91037242ec4474761804e2edc7d486f307521f242668f931bae1efc45382e9104e21043c5886310e6224c45d80fd172202d43b04005830a009c5db8fa90de60ea43e484cd1f26375c3df88a717fa0ba4051857b1082217444588731722164c189834f01fa00143b0c1b92779164e5db80a307521f247d488a705d2154406888bb027a061c2c94185976e0ea403287c91f5213347c98dd70f7e229c5fe82e91aca0c5c1a8802502ca209c420883d10c6215c4498e330aa2034445d859307c228040c28adc87c30f841f18ed31985164e9cf8c2d0b263b4a3a6cbb70752109c032876d0f923ea42668f931bae1efc4538bfd05d2163c86285cd262e2ae44d289e1104e210441e88571126000c0438d65062e0d447194087976e0ea43e485cd1f5213343df88a705d228743b04065884e1efc4538bfd176e0ea4174802f0e9a3ea43e484cd010e0d2c5c18b6f0626377414288271082218c42b8873112601944848dd7172202b4630813d218a165c5d789e11176043c1d28ee50c92) (ReplayFast.packedGroup 6 0x27e401b8039045508a603289d50a0627e401b8039045208ae2bd8b92845301944ea850313f215ec2ba89e10a0627e403289d5006e00e4114802f13ca1ecc2e389611a3a2cdc1d18ea50d22276431e86470e6248845988d4113e2187ca1e4229803e01944ea89e905ea15d44f0850313f21f0401b8033130e00e450088170c0e1ecc4ad896111e62edc5e18b3719be3a945f6863d0f4227c43838dad186627944e885c7218a38541158229073a41cc0ed8329099633a22bac50300ca275432f857512c22cdc29b806513aa3a9431e8d4c8cbf27e42bdc34506ae0d544e684fb13a101962bd8a01005e279428189f9006e00e41a58b930f6627a44ad8961176e2cdc75286910c7a191c39889f100ca44544f08ba3100e27f2032cbfd05fa03a44ec8065073e00f457c86d08c9b00dc01c93fc8af7140c4fc803700720d2c30389f5102615ec4f8908917d9181e28189f9006e00e439d8f1f0f6515ee01c80370a0627e41a58b9313d219444fe83b30aea256c5db800513b21f5c67589e50a6e30922bac5030f6627e2281c50313d21364500881513ea10cc40889fc8a332c7c134927a8a071464281940113aa27441a38551216e27d22a8c037006600e439d8691168e333a281c5030a3313645004503a802274401b8033007220544fa873b0d22249c59b88891302333c3f4835307aa14f44e6400d83fe003434344f59dde07f46be409b8696275203cd29713a101de3d486550ca615d203ac745264a104c4d94053812612ca028cac101f22b0a027d1410f89007e04d8a31003e28241b184f5013628c403a807700a201e402780531d0e007c50484d91022205451c8a35145a3744219944c89eb026c3dd8a3087cb112ca5b89f2874b1ea4a0e81c70d010db64b3856d089a11148229360869b1b848184327901a0c169c08d8d0eb64cea0c2c8090ad9028691380ed2459023e147808e8137026c0508185140a16242c58a19142a14dc8bc88f700260c1450882fd07ce2f7c50692ad0cbe0e7451a926916e90c1604d8a0d01420e7c95682e9118a230c45687bf062628d40648b74830b028400f8a0906c2041c62e941d0cfa3a0c2fc860d0c1628e4009931f07aa3e8c96240fb88ca33542bc81f1283902761ad869f1291026e17a801f14120d6c050809b013a0c1450285890b16286450a853711ee45e40099139245e08741ea88f901f64b14462885b023203245b18b75064e23b4192416b830a05aa182c01f14120b3e1ad84fa845b1a7c8134185a1be07c40aa416b81de437c0fd922681430d1400f8a0906ae0d2c50284fb1419027e074843d059d007e1828a3106aa028403a807700a201e402780531d0e0c14518809f013602740c2816b146a1ecc4b08965178620cc116820d003e1cc43a28a29255a101432f839d07460f545068a1105ea3444717941d06864f2c32b8d4084cb12ac009401f860a28c40c2816b146a1ecc04f809b12c22f0c116820d12ca20cc00f8a1904ca16245024265a21e197c506401f860a28c40508bfb0bf23a1429b8a0500ea01dc0288079009e014c743809f01360c1451880a10f6625845e1822d17f617e41068b3709ea076c2c585790afa285422c846308ca04343458ca901d2042c00f863d145209940ec4185814201d403b805100f2013c0298e87060a28c4516873b205e3d820b5c16b162628320b5c223060e06144b08bc31d9a05ac0ed8813060a28c41a68a050e3202843f18107074a2854949836d297a1a121d2c7190a4e1a5c62c8e7724de33f21a6c58b0b1228547cf8a18830b0c1477840a1860a28c4053830514620d544b28833014228b451c809f013a10141ea91b2814328e41828a31013e02841a68a35074a28341a786070a3206142a887b3144208345088a2912c219441f582fd128e1dec3be83430e621b7c36b86d52442099c2819146874b0c1c1828a31069a28d403a807700a201e402780531d0e027c04d809d01420d543d984f512c225944a38bc31066357c11692ad080a1bcc10783a303da0f9445e886e869b28e41828a310142201c1aa80a7074a25841ce89471ac21f6a182cc7b060a28d407c8a2d00ea01dc0288079009e014c743873b069a3d845108941172a34d48db8a10869b01d403b805100f2013c0298e87060a28d407c8a2d0e763d844a08b95128a338c44282230cba3034106834d141a0d1c0b5434d92ba1fca182c305141a15ec516807500ee014403c804f00a63a1c04f809b069a221432684d914721cec2198f61144225047058b950a8e1fa450283d506a64cac116464d860a0d7c506434d8af628b403a807700a201e402780531d0e027c05089450ef61cec63d43058af60d341828546869b01d403b805100f2013c0298e870af628b41828a150c0e28841838223140a0d342c38a1909b202ac9298a390fee0ecc222873b1452315c68c8a10860b15ec516860714421a6c18281db0c9a252c4198e0b068a197e1d992ac8c9b28b404f80a10efa1dec36f8ed51df90c162bd8a2d0c0e288434d830700ea01dc0288079009e014c7438223013e02843268885128a1df43bd86df1dfa1cec51c802f060919366228ecc8c0f01d403b805100f2013c0298e87013e02840f386f317ae40743be457b8af60d4c5b28a048ba7071c887457b8af6283411185d3255a4b141ce83a307aa284417b8ca10fe6))) (q (q (ReplayFast.packedGroup 6 0x3c9c0aa43fb8f423f4a151c3cb0d09089e34b8eee800309e4323873b044e0a8c6628001125a24ac67189430c4d0a8e4bf898119c6251c31342798c8e1ceca2387e712fe25f4671892b0d1613bc70d42278e7628145808cc5000224bc495897312861f14803877280030a8c1fd818b0f7e21ec3b388e70fae1cec70d9475000225c44b98ce317d2251c64f87b30eea06f4113821480031f1c3e2816704f212fc2c8867d0002126a580c97d13022edc49589470f8a386c3b984bf0a2d28161fd82a311d20f7c3d043fb8e761fa45fa897d13022edc4a387c707f61dd2151c6470e760a8c4c08fb11f860aac50293e085471cec4a38b370eea0a8c64f4af78e7625844ac8947172a3f0c3ba4a1f9dfa287a51cc6530caa00fa51ac35b0b1213ec5264a31a3ba03c41b64a2185fa2884009422983fe0d6c11490ec945b1c6c3434a298506289e0b3881c8f1314e494487891a6d05060a0814b012214e49448789294505060a085391cf612bc32b8f35238609842d4829b20f528861f493588f7301ec3e24141829605043dc8f7d07d240ca2d6caef15a64a5456e414194423df429c819f033a16b40a08f34944314e47be80931ab6067c2d6853902964a2c2b34a1fa7de2b820a0c14b072a40cc2538207028201ca50ed1171a3242f250cc539088a34649454a15820e4bcc8d54a118e7e44fa23dc26908f5283607481f503f60d74a27801094131bc4377865e940b50444a14a018026301c1608bf893fb1fe43df49f99b9a2aba4fac7ed0cbd27c64908b37176e260466f8a0b13df1e8432f40b594c610cc530401f803e02d24f6c01f16051e2e00f878a857b007c83940338066007c15e4403803e100a4f4c033003e42c24f2c033003e395a145c01f00660a2a4f0c033003e36121c1c01f00660e0a27bc01f006613da4eec01f00664c624ecc01f006637ca470c033003e238213ec01f04f90c26019801f0611029600f80a493ab00cc00f930493a300cc00f9366939b007c01994dc927f00cc00f893e935f007c0198d7292bf007c019895e934700cc00f9054934300cc00f8f6e920b007c482498f8066007c90e4987803e00cc825495d803e4eba4a5c01f1d1924de019801f16d5249e019801f21290e460198390822f007c01981169247007c0198b3a923700cc00f93d68bff007c01985fe921300cc00f89a091f3007c0198c78917b00cc00f8a1e8503007c0198280911300cc83a48558066007c8534849803e00cc67b484580663a4a420c03320f10c6e019801f063520fe019801f123520f601989ae905300cc00f8ff8904f007c7ff4825803e4002411c0331d2d208600f80331dc9207e00f80331ca9207600f8f04903700cc412400b8066002a40cc03310391fee019801f1cd91fe601988208fdb00cc40d47d78066007c58047bf8066007c42447a1803e00cc42247678066007c41447618066007c41f40838066007c041474d803e209a368c01f1081017e00f805e8d87007c41e467d803e207a32fc01f1911193600f8e7c8c0f00cc40c457b94c629842198a668aeb00cc87e45518eba47d228ec79b248a0b8a1bfc37f0acd140e8ce8b6286ff51fc2284187a59e0cea03cd07f00f1026e81e857e80f300fc19240659582171c5594039a0fe1eb4077837e806f182c0c3403393da026c0328037007200cc31e86470c7e27c44f48bf30a061a44398807914021cec60289f480f31fec3fc92df211900ce01b80331d4a249c444850313d2147403c809b06c6026c03287ba8a3b026c4ea80651805140e49388890136019401b80330f6e1eec34a869d068a27d466789d08137026c4e6850313f1026e4fc809b140214748d989f900ca026c500851d021e0fcc1f8908d19ba004a267c61f099d147604d8a0113ea1474281907113991476032803912c22cdc6848d7713e1140e04d8a0100ca49721a8c60b1d0508ae1b08c5c813708ac04d810700ca31642818351002606bc3078af724fe15444e8435184560d4404d8503020e00dc01c851d0f6617e44b08e83166e50743268bed276a27d498189f08a3b019401b8cf117f627c4398873b13ea149c34b903e813700dc4ee858513c23a5429b8e851a0623dc2fc860b1846004c234809b1e1e159c4f989d50b8617ac0a889fd1a3a33c41d489f10c4227621a8c22b006e00e44f4835113ba16144f085371d0a23dc305809b17250d4611583510a070d14083806518b2026c0d7860f025618e423e85808137041c009809b0a7a147204dcc07221e026a1a8c039006e2e4a115c0370072273411589d106b20d444ea858b0b1227744f085370a062e4c4f44503a8463e7c2258ee7245a27f42b585c3040220246ec8d1286a327341ac89cd0b12278429b858b13ba0c1c01b803917261ecc4f4895b12c252c42258ee7176e2cdc4fe856b13e6170c6928ea51a0228bc4ec863d204508ae4e68037007208ac4ea8351172627a42c5858913ba278434f853707ca45e4a5890192326112c77388f7245a28944fe89f10f5619542e1801303fa2fb408586871242495438e8bb707ce09aa115c0370072162c2c489dd13c202744f48357172508a638d8dee80cb08ac4e8850300ca275411489fd0cbe201c4098a010aa315444fa422b845627a403289d5045227f40ff93c5078227644038813140227d439d93890c9908ae03289d50a06) (ReplayFast.packedGroup 6 0x143c63248ef8a2e017c4774ba1a41231840a74619829a18845df45e589b22bc46308c67298e4abc5d08ca10e4e18641af85e4994313645788c6118ce531c5d08f69087a175c7ed85390c261b4c98a4ba18d4e2e82633cc61139f11ac0a7482d9d062bd42fc8459105909fe4e7827f0d464ce42a346758cea1eba4e7ce4b139e31ec17e8c6698f7136440a931498cf0d9429b8e8315ea041c7388507067e301e0cf8c06939f0d9463082f50ba703bc4fb85d3139d318685b8c61156e2f2c55385471c8d31865e5854717e614dc79d4bcb8d363b045e585370896464c2b5924f0ca619549d48b60979713645b9cb73174f1a6c3de836305a92dce34d8b7080ef1ca403b4b518d8e00425a4c8191eb52c1e0e38220940f0fac717499995da2b845738ad90c8e1ccc5a842f985f2281a3dac88d0fad1ec60b7903c8eb3034406c89f48ac72b4c5728c9115d5158658380c90f52158434287df03b60e74a2887b28a4703248e84077889601dc69d44bd8be635f42f0825f097910461a784108a331ea42b444578d4a148c24744298da22272208c1e7174d01ae1d9831920260324334842d082100fe17b853d06ba443c191806b03f200fa1f0c6e1281e2af2054c6590a31018626c805188520cdc04387b514be134c55d87b1135201840288ac527d602a453a81e705d20d1c4ec40a980c250c4560406180c210a404387b514be134c55d93eb01322afc1f0856280c30e7421487b509a601841e6875908ae1fcc14b80a880c310a404393eb066e1ed452f84d315761ec402880f9102250a416c8a4706a60ffc46288c7115a251c4e18a7500c22afc77e94128eb310a463b839d066e1ed426983cd25620bd41af8457040a0f2c14b89cf015200745b984b1133250c42698abb158a1ed452f8ac10e5e1bcc36c8efd2475115e1af8087158a10a49f587b514be134c55d930b28622b046448353148e03bc5a444298f6a297c2698abb18ce2b1422b8c7b14ea2f2c64b8ac1102a341436f842907d20f9c3ab80130a3e4bec28e442998ce2b142698abb18f629d43da8a5f192e2b0468286df102a0bf45e58e0708ae3184650807304c240cc21484bd207a1d648684ca198ce2b1422b87b514be134c55d8c7b14ea325c5608d0517961bf437f91a51536079c4d4815702de081c3108221267a0d94523882912e232042c3881c98c30bf4149946b07a605bc3104bcb98c220543da8a5f09a62aec63d8a7503ce115c6338ac5135246941a383b31536341436f8bcb07aa0fa41f387570026147c3cd82cd07fe23147258829148d2f2e17e88150f0e0e4c1ca826104ce43841108343032a1d5c5e5801298c3319c6304c7b86be31ea644c6f305b241da63dc4d318ce2b140438abb157a10cca3e8ac096931ed46258815039a151a01fc2f7064a0c8c10294d300a603d40b6801902a200fa22bcb4914ea2afc6338ac5010e115c55e4b4998ce134ca508abf158a1ed452f8abb16922ca44b98b0498cf0dc404387b100a202340208c6688af134c22b8aba98f31d043eb4c678eda1ed452f84d315762afc77e81e498c32b1404384d3234130966af901d0cd91ed62698c2515561ed49e0814f1a421ed640a87b529162b123dacabd1582134c55d84330f6930966128a472726309452393ed1582136404384d31576158e2b18abc984b134c55d858715361a9c26c8d43010e2b149e08815231a2af25b2c9552819134e26987b589b2021a269c7b515821a547ae84d28f6b1db42698f0d0a8d134ea008a5f16ca2b1426989a9148e0d4c40a8ac105b22af439d8c25260e1fa43f387b51786221446389452036331c3bd8f630df230a633e883c8f6b291ca008a5f09a61f8c0248c291536010c40a8ac1157a1cec5b28c250fd20f5469a833706a62b140428ccf03b608343f9933d14ea1ed43fb85b3246a2afa614c81505aa1a6c225848f0c5a3dd2612c4d30fc62d94a008a5f148e0d4c40a8ac1157a1cec16c8ac5135225fc4c08985110a338c4a388331f0e331c3bd8f6327c2406c36f86f9157e197c368865110e630941838f7121663ccc1ee8c290f420b542898a9a984b134c40a8ac10cba29d40f6835f010a382c54d4c0592e230944b546798ca219e46144b659022134e6018a75180a2b1407c8da709b23b0472584d31dfa021c3d8805114be31845b2833698c330148db8ac4980b369c52f84d9010e30145608ec11c96300c55e8a7501561fdc7998ec7157d31763df887b0429315e0c981b319e6205a624c4f70cbd3116a5788b88e3f1c7c3f04c43849e09341c14c4186be0804875832293ff38344ff4c2d928a2504612cce3172a475a5f9c15509ea50042418653088a3534929448381d2042c008436b87ce3cc20c7c18f079a05d41e980191a4e0ce4633412d86d61ef4223848302592f868ea83f489eb13d4222940689eb14dca038f3b1a950f9634f8f7907ca2ee427a4bc982aa15b25d7cdc502a92e4630f9176971314dc6a64b838ca6513c0704b6f87aa4c925b5c65124852d961ed825b1cbd2d1e0f8935296830bd48234b3b86ce49c2598c7d11ee62c2a583c56f0ad635f46b18154960703bc1b3804721f64704094432b81de0d9c0ff832a945b11345164b01810622740f74a058a6e03bc1ae8bc892931a641ad894891cf0fc478b46278436427225fc0f110123544039449b8f52)) (q (ReplayFast.packedGroup 6 0x1cec3718e4d15620cdc07b8ec6885f32044b9894709522abc2178aad0a26179685b8ab28a2712a426c80870e76331ca008a5c885f25c448b84d9010e12a455789a50f8219742198cfb231e297440a93ed148a10bc5f78a98885f0ecc4b888ad1ff60d2448b8cfb0c7e25dc41986651052424c21781e903c21fb444b89510cbd12a62f285130a8e136404385130952179435346ad85ae3052254c4a926621ab4329865506be120a356c5e50a26151c3bb85e50a261ab23bbc5e50a26151c2a484a906be3ab2339c0130c16529a289d431095317942a485130ce630742548fe300c2171c2968777102a348433985e50f0a25c447a8b9b0b3e0a2a3c2cba300c112a633985e509511dde2f286730a261ab626c80870d4f1f048b493fa8ce717945d08e4a8c3b34bc9a645138ce61a7434a8fe300c2179407b854716461a9c34a85e50a26293c2c38aa28a272e8c4bb883312e6251c4b888ad07661a7434a85c70bca136404386ad05fa30c477e8d530c3a20ac16c85b307ba0f7c9f0877b080e1be45508a4d0a2606a4a2a461d8c3a28f2356c5e509b2021c19b8bc11eb228f2353c5e50ce61a542a384a88ce73f8c03085c70bca136404380f716e21ef4a0083450ce6295c53e82d90d4e194467583370b7211dc1ed90f48d4f29f426c808726be29ec9ad8d9b27c119ce5b884d90f7a0d14a008f5d0bca021c0e2833705fa30c49af861d147a35ac9338a4c8c3b171c29680d707662e8c7b38a2b11e225c44b987a305da0bac1ee83df0bf623d449787d70b3e157440c8587081a2a8c93c8aa0895312a453845e589b2179485b8549174d17968d292090f8215240e6802b00c2171c23584d9010e459c6408971115a17940618a4f159a299c0f38c3c8bcb32044b58b9512e6251c05a82d90d5a20ac5648ec507be0f746638ff30f421dec37c8fd2839b13645ed91a50399167e01480250ab915d607a945a8a6b22f42ba4529a8b2120a197c0ad02b204ea046c13d10be1f5a028cfc513d1010613f805128520104197808c886b3ef426b8528811b20440468c0314e10236a1486730c3a28fa020c04104fe023426c8337010e03e48508d42811b010413f8051285202341979429086a307226dc2e91a6a36444bf897d113e24ac296859f1cb62ac221ac33709b2021c1cf82e9060e0f6c40887bb068a10d41b184532236297221ac8110f760d14a1482e9086a0d8c69e443590221eeca1484d9010e2ff44618f5906c62e6a046c27f00a250a407c8d6b15460cbc2c38ab28083136413f8811236e0104046837100a2021c29a8435102203e40208efd09b646dc0468ab317ba4a8229ac0f91dfa2a8c5508a9d03ca2f7452d443584fe01448db84db2852307426c88110082021c07c84350b0e2934527902117ba28f2299cb4f19b21afc36082ef08ff1264249824d13e9014613f942904fe20443dd83451a861a9c34d84d91ad20144235808701f219cc60485351ae23bf423f8a6714ae29945308a63147a1b8413c81c5066e136c52e94f101ae318417582ed0a66396c9c6892d07ba0f7c6718c5d193d14ce37082790932124c40c88d711d6118428b8b0c88ff09fc3398d430d4e1a6c40887bb1ad2136404380f90a662b3456b8a7d0bca0cdc23f8d6f0dbe329a2f2c0f90ce614cc53e8ad709b235ac29a8adf1a861a6c5668efd1ae220443dd8345181235a4028808706e24cdc26d86df156633ec29680d7122624745b68b4f19b222c44f18f870d7e1b041769081205612643fc888e8a6703e429a8efd0ce6350c353869b09b2021c2998ad5159629ec9e7901f0dbe4cda29ac6731a861a9c40887bb1ad213640438041065e11fa299c8110f760d1460486731a861a9c34d84d91ad20144235808701f21acc39a8d710a6a14cc17582ed05d20cdc99b86df0bca4eb4564877504f22f344a289430bfa338c49589af0d16104c35f45e58e6a34cc4898915169e250c72d8b57092e126424988190ff223ac447851716be1dda29ac7350d66478c53b83db03c914ce26c80870e6a350c34d853324ca2b22299c4d9010e1cd440887bb068a30246a186a71ad2014423580f90a661e1426c80871a861a6c3598d710e6a35a499b84db0dbe53cc4078cc68a671b846998fcf122614cc29a8b6d169e30447c3913d169109fe2f291a50bca482413f4c618c7e22ec66c892112fa22a460f8c0d260e282c0108c5c84ff09fc2f284d9039a2a046308ad1241e2ba45358ab700560144296846b15e2270456d92af18ca24542368f5325ae3eb4218875913a9319631f8921128625f460f90af0fce17f43d08cc705b223a499949c3971615644ea45e58bca270c2a34c4b941641a43eb49c3938645242f249c39386312c17e85e518f6392a625c5e506ca270c02680f7020e39c457a8e83067e485c8ab447b843611ea4e7c9cf03552efe6258ba1902a151a4e1c5e527da151a2f2d46d04ff179440a8d2114d631845688bef2862483c540827f15b614dc929842d28fe2e2c880891d1162270c6758a949113222433449cf8ec221b22f2cc61139e2e8453584d918c22b4456d85e500a24abc6328bbf182131965788adb0c562ba416c92af166e338c4c089451fe6282c663877b0f421bd47e94bbf8a6e13645788c61298e09fc5d08a6b15d20b6402492af08b234dc2fc87e71302251c663877b259a) (ReplayFast.packedGroup 6 0x2edc4a388331f2a156c321881c8fc32aec0178ad28f870c0c51d47b78db61b5c8ea850522491e1632a94b28eef4d744cc417380de05ca299c19d29490e360aa85670ad2111c073807282b705540ad41d591760bc429940c1a22a200436b838d0a6e1b5c36a8e2d03aa3c9422280c10b051dc631f8c0f28be31723b7c437086224544ea92d70eb11a4e5db88b519dd19b6226890e8cc33e4455a450f8a1e172c2e389a50cf9143e4d48aab0b9e19f2276c77113c2060e1ff8183080d11ce0308ac30567162455542b18562171c2e889a914110ac64d286931555008e1aa87b305b225844ac8965128e2f0c5ca88330046156c32182b307fe45cc202839d0f860ecc1d1867d198e357c43488eb0e6213b428b82b100ce069c99384730a1e29cc54382f506ba488477983eb06760afc846450f8b8e2a24262c60d24410ace1aa82d90f662594419864312c2251c2ad8bc300460acc7b18e6b198e19f43e18869080e060c0d5850f11d620f427582af098a145a287c35505b21ecc4b2883312c2251c32182b3198e1f0c20381a31cd62fec993850f0b8633ca321c3b727d10ace1ea83550f6625844a3855b05b22f0c01182b307be3f5c993455b8df24bf2011c023004e08ba159c2b306aa1ecc4b0894712b62edc3e0855b1abe1bec33e89e1265d0ac61aa87b312c22f0c4ad8bb705b206ac2ad82b10989156e3b784ed0f8e1e841da865e8a4706ac20344c586b23ac2239ca450b8e291a16fca3924ed03e63bb8223060e03e45fe82de81f303e436f84731592079c1a385c30f6613144ad8adb122a148c55788130fc20e74809855a8a471f7c1ce90130632148c33444c5868e1ecc4ad8bfd122a079c2e189b107661bfc188901306320bac1768669019205944d1842d0ade2aba07cc4730b862b240f3834704460c1c262901712e2190c5fe895b0f8e3a2c07c464383ce0d1c809907d1a0a03e656c80f915b51316564839d07662b6c07c8ad920fa4aa46b844739592079c1a3822313622b5c16c8785098a1ce456c87b312b625844b2891517fa2f0c419901520ca08bc407816700be234c3db907d0cda1e8c32184730cc210e23dbc223068e079c26287b312b62ff44b28833122a40544b08bc320ca203c64b86df1f1a2b6a3c2cad705b22b2411181e7068e170c3c287b7115e2ff44a38bc312b61dec6af87b31d961b7c37984cd0dee2b6456d87d90fbe20e4401839d15ba4edc3a083df02c23a1a3dbc78515ae0b6456481e7068e170c3db877d184a251421689170cce1e8c330831523a62aba3dbc1e7068e088c2e186df0de6133437b8adb0f6e251444290650fbe0e74407d0cb101d1ede16c81e7068e088c2e1877b1abe1b7c26686f70f6e2b643d98961178641947658cbf101f26c49db8319219a057410b887b0d851ede36f87d90fbe20e4401839d05662b749db83190e820f7c77f4785868e23145f487b30eef2b6439cc06500811b4e34b844b0a4e1a9c24781fd00911a9e34b844b0a4e46746e094aa8c3b03ac51c8b5c8bcb4764795932d24dd134e24985c50b41109e115941c81ef16143bf40ab83fa3bba032c0f7102a019472587b7234a136404380ab060e14dc929947f22023f7c6758d37066e17e4213931281ef134c07b80ab00ca136404381c5066e0c1c0a7853722f23cfc17e88f7121a363c00993f523c218847978b63176250ea289c5d71ed23f6c29c86d327f103de055806501ee144c26c8087015601ec582896b172a25c4671891700ca179467d91d714c917968eb8aca8a2702ac03d8b0512e22b2481284d38156019407bd0a5018748240a740aba802019485b83b309b2021c18387c101ee071419b80ab09a619e49af8513018617944da8a65068e0b64356906d0df21a9c4be8981130a2edc45a8947106618743bd89df216617341ef83dd0e9a1b0ca2a886310da17ec27381ab12fe22b46718f87108a169c7fd813a8d4f282c7f993070fce51542fc8b868bcb30146df40c380ca03dc26c8087216e071419b87c1060e02ac33c851309a60ecc0618a4f1372299c56f8b2300621a5434d8ce30bc91a6e0d383df186d1a561d9897112fe32043e3842f0d27173450445e5915a191c53389b90a6e2d8c77380c915460c4c6548cbd08b626ba289c4d9010e42dc9af81c5066e02ac26983b30b8646746408a2b11e209cc4b8897312d625dc1ef83dd0bf217ec4428ce3128e24bc5ca8833085e1f5c446851323ae2b7a289c51314ca34dc371864728ea116481586928a270ecc1a38c3f05b21fdc66384070df23a1432f81a9149903de03290b709b2021c18387c115ae298c2298337015619e407b44538e72355a07bd35f290102ae2eb8f690a722864180911702990196254802b155e03dc22994010a261a5434d80650a8e02aa289c4a91eba1794055c4a914ba1364183876d0fee0b549a58ab105fa02ac618445389b212a43e0918f214a12a43e084d9231e2ab40158aab01ee172c2e68087155e0ecc4d2830714ba114c8d283470c562bf454c874d0cbe215c217897f115a20a4889442f94163fcc3d040f789b2021c2548aaf00562aac1d989a5060e1f04640897112d6245c6718b9514163fcc07b865d231e20548d28a991a4229742298347183626ec4d740f789b212a455680f716e62a6207bc4a9155a10bc26c8087155e0c1c23590b71566)))) (q (q (ReplayFast.packedGroup 6 0x2ac08d919d013e47bc1528ac70fbe196405c8a891c8247641e28269201e111c58f87b70a0a15bc0ec92e90ed2442c1058847263d02e60308ac307b602e208dc07100da046c56286bd210a46ec1e18a1882370184561813d085610cc563857715120bf491083eb04c21cc43af88471afe4a52055cabb158202ac08d871705360a3c56284330541046e0558abb158204f48ce809f02362b1439784331b762b1c2bb8a8924420fac93a86c9031a0e6a08dd19d0dbe018456187151616498c563873b054a046c86e8a5e854b055458b838c82370184561811b0ade2d1c2168a751f0244ea08dc76502f203c4a2d8a1881571b7c0308ac3158204f455f87271b2a1ccc2f5809f01561cac6dd84470ace15bc86e815514be086ca6c81b306c2046c19f40ab80c22b0c14d828f0532448c56380ab15124fac05cc0ad09f62fd2055c06115860e4c05c83d514ea0d2c5fa4011957a0184561800715822aac00886df01561c94389829b051e2b1455f800105432b1c2bb8ef3151102ae555844b233a3dd2008c44b00c22b0c008919d1b823b9c2b78a5f0f52055406483550d0a076c0fc8a751a4615844ad82a1158900462258abd00c22b0c02f8a5f06aa02ac15286850f5619543298671275228ec00842a580c22b0c0ed81f70402055453a94b11eca348c56280c912b60a861d98a228157017c52f844b182e3bbca4787a904022afca588a750fee2b1202fc69f0155001e55e8aab000e2aec34b844b1e962afc3238527090a116409e842b00c22b0c3d98961166e1a2c6548731158e20343ce888f052a4ee2003c13d155627ac562842b00c22b0c3b68abd08d626a431f87b312b625844ac8965176e2cdc5ca88331452017c3e38d1d0dfe1bf42e1881d2152018c0b08643101a0a945638c1f07be4fac1ed87bf0106234444e8b79000e079c1128a7512f6277c3f29334800f2ff45db891500d619a421c80070012212c207405f80c204f455589eb158a2b0c55e863f145210ac3d9895b122a11ac4d4839d07460edc1da83b3151229d41508d130dbe1bf432f805f11a6138c3348439000e0024432840e89c70bf48238a470d660184561813d13d62b1421587b312ca20cc4ac8b9512c22cdc4a3895b0c7e149c4d481db06464f141948a5f009203c43f7848f296a138c22c8ac718221a3ca2f8c1f044a24fc1ef88ce8fdf10f422387ef137528a60308ac308561ecc4ad8bb7122a19744d48abf0f722f4464984c9145128ee071808b06dd277e0aa8b1702b51f8e8668c5c8c53099c3288c208aef1f8c4018a5e89f713ec53a42b386ba0b6c07a90c685631e5c3148798827b04f4562842b00c22b0c3068ac70c1600dc51d85f90f662fec586895b07be4fac5db82b314ea320458285c30aee211c1338263157e01ec085885506020ac2423c2fd09661ec63d8839a8aef1834563813d00c22b0c562842b0f66256c5db8a75160a1b7c51d80370bf22c349f582fd0c16277c1a1820d057e087c55e84b3283a15fc6788e0729722afa159ca3b006e18345638061158610ac2fc8b0d27d60bf4305853d148e15dc1a1833d057e12cc1de831f0a060aca2bbc60d158e0184561842b0bf22fec58693eb0aee15cc7278d410cae478209ec13d108e2a865898a74908f04f405690d3151104f63068ac7006e28ec2fc813d15123d5c056897f14ea2fa40308ac3245e14f4423413d95820184561860d158e00dc51d85f905fa2a8419d8343068a04f41338f3d17f52a860308ac3057e087455e8db50e764e2a51dc60d14751e7629386970f3928ee51d85f915422b1a586c06117e22b0a550c06115860b141f38a89015a3d5c53a897f221e2fa48388a4694770f542fc8061158642345638a3b1d1e297a51dcac70bf22f4c40749df93be18345634a1994ea02b454449df80c22b0c39885f908562fea4ddcf5f1b1125461ea8fb088e711cc523490f983e17fa486c18b115f0abc2ff488f8a4e1a5c3ca48818b0a2a6a001c003189921b637e867c90c30bbc1c8482b8b162a6a39bc1551776056a27dc06115860d541ab8a5f148e0bd40b5442b88560184561835709f6291a288c63f183e2772215ca7500c20d2c561434d8d3e07fc16f9026855b01845618961014e203c52f42a18992289a0c0c69f085504f61c9839b078a40f207ec7b1072502fe4039263017d02b61b8886d12b6001456280ad07aa4fac9058ac6815b0e7c0308ac3069621b44b2883308020ba44ad8bfd062605741568e5f07fe430464688a713520de466d81b9030202b4150867b027a218443188710e9a1d8407e85110e6e0d32156c39f06e20184561834b10562b1c9f588391a6a3d5c5ec808d08020ffc03382a70bfd02361cf82e9118a230c45688a706260de466d82ad031202b40ac808c90730d2c5f2482b95820dc441585f9107120ae4158ac090db01846918ac290d30014626482b80c22b0c1a587b312b600144158ac490af225c0f7483980c22b0c1a587b31512256c4ac8005172a2b147ab8d8b158d20ae4408b3d11cd20a632587f889f70184561834506aa13ec52f48118b12291a407c061101e2b0a3f1c02f00c22b0c3f1895b101f1ecc1a2834b06ae29d427d8a468fc70e8c01787e3176e00146eb8dfb14ea2afc3f0835b0ca209bc6a648038746018456189a905b20d5468e87b30046256c4b089650a92) (q (ReplayFast.packedGroup 6 0x13d413f469d86c60d941af82d51ad20bf413f85390f5e47c40368a250d3a19547b2814d1a1a0f9c3c4469d85aa0d8c13f835f06ca47c4036869d22163f6a34ec36306be0d9413f82d50a7247c40368a2511fd0d8e16a8d6904fe0d8c70587bd0d42425a1b1c36305fa0b5413f85390f5e1ef43dd90531eea15ac4f991c30d3a1a8c2128c850a0e120c7a78ed10d9a442a351c27f05aa05049a78d3707ce36da34ec65517062fca1b1c2d524120d8c3de869d0d463d3a1f7c06d02de0fba0bec17d07a50b5626c82d48e4f4a040ce92208e4b073c3d881d085ab0b5402047158cb21f0a367c53705fa363c79f810a8d7b0e14063467993164f9c1cb42d584fe1f04043806505aa500485b86bd14f23b6c53e8a570cf20b648c38a7b185a1dd235ec27f06be1af48ce919f03f243b42268f748d7b0bf40388c4085ab09fc3e0853719d60b54a188815234a392c929947f22010b5613f853711ee053c8bc801307ce1ce48b387f3284e0afc423427f89b20b54367827f09521c5c364835f039a151c8c7865116c90b5626c86bd0d9e09fc2548a5d05fa021c38b871505aa463a38bc4a9102a300c0328a728e2b12a454c8ab1156633042a386e305b2291466385b31b3e2514539839d110a0d7c58883228d7b1af4367c7c100811af613f84a90d7a20545d486c98e7229ca35ed40104fe12a426c918e8cef1cc4338d08d2441187e0128027063115de19b8a928ac3021c577450f8932124c4fa42a59afa0a92282c6db0dae141425944fb86963faa208c1e720fa104418881630149138e32c8dc688e7132c4a543fd84460dbc9bb8c9e807314dc01c90fb0be64114823427587b621041fe885f0cfa09d478c443986ba0bd48228b5b274510ae40486771c2106163d48967089a06121f0c6551472513c1ae8b50871b335411a42698a7a239c083861f189d07663298c00827b10b489d40ad85da1fe2055c68d0d22192423040618ec2242a01fd41d04d2533a011c16f0031001e03080ab000e00fc53a80ad15121db42a4813d05fa02fc5628023041611ca030cabd00c22b0c09e80ab007e29d40568a89000e0d2c3d98961166e0764563873b10220bf47418107283a31642c092e908b230d41a141d9800e01844408ac280a31cec3d182eb05da4c1c4e8868a807f0e3417a803f158a008e0308ac3000e02ac52f83550f66256c5db8549004634bc55f8803151204f44d48abd00a22b1c91092751bfe347c1f58ef30d921e1c3678b4a80a30d543d98959172a25844a3895b176e1ab439d8e0519be1fa43f39307185239aa01fc0611586001c1c68a5f06aa02ac3d98961166e251c2a483e1158e01441e0803f08562aec55e873b198e1b7c72085f11af608040ec90c288572af41c68a5f07c201441e08ac705ea0184561835501561ecc4b08b37128e1cec6098cc708b21b7c370842b1c822afc25994d3299e014c2f8815123c10f860308ac3071a297c1aa80ab0f6625844a3926329ce2afc1f08aba80a32a240308ac306aa02ac3d98965106625645ca82d9158e4fac028806708090e360038549027a0e340ff82f506b6082c66a80bd0af90e361c68abd01562aec21c84e30dc22afc0558061158604f41059263148e2b1c1ab93eb17e9138e55e8abb0c7e018456180070a9204f41058a4706ae138c0ed8cba89c70d6c17a8ee919aa0834599821d134e46e221ccabd0c7e0e340308ac3000e0bdc1e0880f12b62454207832306ce2042215c0ab0dbe1b847208abf084f09846bd440f83b607ec3338d7b13190e3655e8061158602ac09e8ac508561ecc4ad8bb7071a2aec6fd843315122b1c1ad922122221cc470b438d80c22b0c003842b0f66258459b8abd027a0e3454d869f05f607649cb881083b302ac09e87a90ca207642bc438d80c22b0c2c28006855b1efc17887f884cb032459d40ab95820184055800715862b1c406925d102102ae2158061158602ac55f87b312c2256459b8b95157a191c47289c71b72307c1ef85fe8417109c74140ab885601845618d1515820ab455d87070ca21acc055842b00c2001c56189a919be082c6198a7519022c142e782bd160a0a1464083b30f66256c5fe85570631082e0308ac308562b0455e87b304160bf44ac8b9511ca258459b838d07aa0f7c13287310eae1f9c2ff810d1afe38c2132c2fd15820ab455d87070ca21b54717862904420d0c085810d04c90e360308ac3015610ac56082ad15761ecc1058959172a2fa438386511352257c3f48a750e62353436b82692839082e4b2883312b22e54055800719be10ac2a48a8927d60e8c105432180f6339a156c32114ea10ac0308007027a2b0c2c48a47221e041c10682ad0b010c862158061000e04f456180ad15120bf42c48585148e2a6c7418107283a31642c08abd25d211644d540ab81562b12156c45917262af2150c527294d02ae0558ac0841710043e383ff0f9222fc287884083b31164a6240b9a1d6113434281f906422f22003caab027a3cb40308ac3000e20aa055d0d3151202b45504011a33a0a92003cabd1556001c5608011157618fc055811b03b217ac8f78ac701722a243ef8ff723b107665148ac4823701845618abb157a2b0409e811b158a10ac37982ad08662ca44a38b3705522b1c90a857715124884398927521ba4a540bf8a3718b9046e55e8ac11576) (ReplayFast.packedGroup 6 0x554045815b1c4a15aa0cbc5371c1a00bc1ad82f51b1e042c30980c7067a0c940cb926c832b50742bc418f8b2e0dea07ec02b19c62fa43d9914c804703141f582fd005e008c04880fd06863e5c15f8393073632b40b7815081fb008c04a83eb005e211c16184c480470bf41f58195072a0e74011802f01fa0df412580c5031e19dc144418f85fa00bc1f5802301fa1c94888837d03ae1ebc0c780c504aa0d742b99221250e00ac024875b0a1213fc3558537091a2cfa12ac02b05fa00bc1f5802301fa1c94888837d03ae1ebc0c7909a832b0bf401783eb004603f43929111068a0df40eb87af031e092c0e48195207a4b4c037816d12ae0954338436380562eaa12ac02b018a1cc43ad92cd03a21ddc57641d19ae21ecc4ad892b0d822994565907d14f5063e017818f1816095481e418f87d61abc2b9922106b60bf4017872506fa075c0e4825d031e05f408681d0851300ac5768ae1239e2b3a12ac3eb0d5e0d842b9922105fa00bc392837d03ae07240ca922302e207461b192d281fb4d641cc80fc804703141f582fd005e0d0c011821b26b20c9c8c88cad07de054208fcad1066e2b6a011c2fd07d60d0c0178221039e008c1cd8327232103161f582fd023e0d0c06281d11de60afc110811f05fa0fac1a180c503a23bcc15f8de304da01c40368289094a0e5c605823523221a0412a80130f52142c2848582894b0bf41f58343044208d42d587a90ca62874009875b244213f43cc40c585fa0fac08f8343018a073c15f838b26b1031619382fd07d60e6c0b7811f068600bc25289950436464412a81510026142c28480c50b051296193811f05fa0fac1cd8343005e464401193f105fa0fac1a191250989047e1f582fd005e047c3d88392823f047c1f582fd005e0e641619221021615cc3298cea88a7194c20e868487334d64136806d2079047e1f582fd005e0df4131811e86fb4a7c011411f864e1c9c17e802f07d61c94888811f06ba423491083270392097432a801311920df491c90eb06c61374a21868486fb302c07a82f8823f4234910825d05fa00bc1f5872522220df4081811f094a004a1bec02b04960c9c0e4825d05fa00bc1f5872522220df41b788c9005619543bb8b3f0d3e37d48fe437d898a0fac17e839906fa114c856935888a700bc81e806d02de361c779439987320fac17e802f0046073c229834280470e4c011839a894b0d8c0be90d70032302a229c1070056294c57688c91f310e661f5802f012602441cc819d032a211c91088d514420e5c0eb92810f021e0c340439987d60bf41a1837d244237ac0cc8ce086fb00ac17e83eb067a0d141a1820d15da2b8c3988adb21124b221afc42d14650cde015873115da0cf41a183451c2d037e06f80c684b70bf41f5862904ab423440041ed86ae2952079c26707ce03ca0e9d1f5099e1d7400941cd816612642498534829f00ac4de8a9315c204e409a850e828317e40368d75221a05045f285b482831b7c56e8af114da2b949688bf712c22bac4a3940e825b14dc67582fd025a031c0a3801307ce0cf41a19255057e12cc015896906dd04b617e81d325d20d0a08dc02b102e10d2061ce63154502d60178006810f1b0462186be80cb23144bf815f080a2f6450589ce808304b47ac402b808212a4032802b0e7229cc02084a90f8213648529331231d00ae02084a900ca1b240328041095229740a083370746136404383db134a1f0418381cd15322efc5228353008602d45598c8905b236a444383ff118a230c4638885176e251c6678bc50ab606dc0f6802b10e6001c2e686d0816b019438b804080cb02d4a1880b5102a1eec1a28bef0082019485284d9010e050419b80c322c2129472440c3808202d440a8bef216e42943dd8345094a01ea05ac0b52802030c05ac14f0282136404393d5016a1ce452b40b582820cdc02084d9010e046c05a84530a8e2c8c26c80870082050419b8fab094a29ea0a7c66f023504b639d825a8237053c05ac0410f82136404381411796138408d8255016a0d4c84782f513ee411c07788ed052e04b42b742559ad60d4c533411b89c22f2c0a0833709b2021c1af87bd07b6046c3f48e1d0fd61cc42fc85370af22d8417d92c308c636c47ba8659233a17a40fa825f21ce1b5a08dc04109b2021c5e58141066e144c5338acd15ae2bf4315863f137235ac1d183db09c225fc4be898519c62edc453883319264be4673921108020e6408d84cd0b86069c00f89df131e224c0da874f04aa1a2c1be845f1179144e1d183db016a322416c8ac907fe3b1412d435f86be13865e580410f8213640329166894b12940a784e10a6e481227ac21f006d13860a0833709b2021c02081c508ee295c53e82d907b60ffc4608b95195512960a08337008213640438b71234a42dc40a90a500ca1eec28994071c96300c003947f1fbe28fc53c848114ee11dc52b899b14e234dc57e83db0bf21fac8a78925130a172c4198c8b131d0e5e0e48b3886cb1ed412943638a1613fc319409b84c20e4c1cb87ab1efa16a458c842101350b562708df684ff1b5457c84a513e601ca0a0c2fd04fe0b5429c814106c6363c7a0861886c70b546b482fd04fe14e43d7869d09ea0d8c1b2835f0d4234347dc46a186c60d7c16a84f50d3a0d9417e827f0a721ebc1f387891e5e3ee227ac69d06c6))) (q (q (ReplayFast.packedGroup 6 0xf3c28084a109f2443c0398a53017a055c838835b014a25644b182bf090a0e44553949f08b6105a349c4e11e821ebc32b810b18b24aaa31bc5370b533d0423d43ed8c6e239c8d9411fa11a239c0098801021a047a15ac4ff09fa1b841be425b9b922aca109c4ff0dc613f20a3c357127500be23088d711ba20641098766803700bc9318713003629dc017875514fa2a0437984c5016a1ecc57f895b0b8e2edc53987c7119211da017c01b14ee051c12d82b5064e00ba15ac01b028e362c12dc4c514f229dc2408a7d20b632bc3d992951976256c4b081b7122a251c154827d198e07ac43788770429051e262818f06ae201c476402f94f61314540818f08ee3454649401b898a006c3aa802f101a362c0c7814714e601dc538925d2785089e32390cb0e9107563238747171901de0ea8c5300ed075636986a70e3a089a0a3ca81098a29bc05a80c58b8e2c92017c327003707540178a6f0036031209fd41d007e0fb43c3401b8ca200bc53781d515021a4c2628a7d133602d41f582fd04b61d7c93a801b0f66256c4b08bb7116a251c6a9814714e6363c50e81550f0e04fc70383d3209212c42d4414787d61acc05a852d0b8e431466f8e05073a197c605878711be04bc0a385a30b4a1024704402f83aa2a0426280b5056a29cc2e3802f16490ad653e81d515020e8c15a8a7b0c1a185c29b8bb31e76231a15aca81098a1acc6eb818f1a2907563498a7d14f2201c7cd94e124c629ec15a86df1772055c0bc8fb50c8e02d453784c5133629cc29681d520e223b20eac95b03aa256215ad26314f602d44038f9b14de53841ce84c5133647bc4c48a730b860ad41ab88eda4ba28fa46ac69f0d0d0ad629687b3056a47ac4ad896112ca0bbc17888b5128e2cdc4198b1d1a12235410a88791032126422f85a10b4a062462e48d585b239ac263818309d211bc1fd46938e62416c3288693100e1c3ca728f4916fd1a4e26287130f66256c5db86928e2700bc262469392ca20cc54086930bf2416c53e8731098a20041ea825b14de11dc017913119cd1a4e82d86510e6202d4389860d1002419c54088d312b61a4c5398b9111cd234e26290711d16082c51f46938b8e14b434948cf8cfe1a1434f898a8e27416c39887130ca21b5479286d70c1a03042bc931b1d325072389ca7120b6131438990490e2218348e2919d0a0648c48bf48c7a11a0434085857908ce004a462c52d20a24312263c775098e1dea07dc03701f6004a162d10f058a14f2460c03704151dbe29c85d70b6d00a6014876e84fb016413e427f8cae09fa0ebc7a503ad00b692e802c8bef01c4a4a40018dc600021b6ce2b06d90f8632983e08b7f01b4a32458f8b1e17da00cc58f003105462c78150896f163c25b44b58b1e12d2258c58f0961054e2c78152800f16fc00345b78b6e001a2ddc5bb000d05360a680068287050c00345df8bbe001a2f1c5e3000d05160a280068297052c00345af8b5e001a2f0c5e1000d128e25180068c13182400346038c06001a2eec5dd000d176e2ed80068bb3176400345d78bae001a256c4ad000d185630a8006893f127c00344af895e001a253c4a7000d15162a280068a7f14fc00345398a72001a13ec05504f9208630f89048a77187c410427f8a7609fa098c009026104061b38100886b43cc21a4887805227320f2c73503c908de037823691030d2c80a4873a56a138206fd41d01bd16ae34c85aa89a714b4269475985922f82012c0250eb108a634b822890cb0d7458d48478052268a013c02712b911ee01b92ea87c341fc1f04303860611ea05fd0d3017d20ae1e48a30902f1954500422d86b608b22afc55f13a51e2e013878a902b14dc8c944b385fa12ca10cc091043109161ad8244902319547a1480f86b6409a123c6a5048d0d361b3834c900717cc7fb41dd8e2607723fbc80716ed1fce32a8bf88fdf323c27e47e59e520fba3e7cccb0aed1f0e7e384fe8f7b4f1c2b047bba40613fa36ec419254d170671b851282db08aca0e8af4824f46d4603836082071704003402f9c6e0d5c51f82c1031d006e0c78357147e0d14017927507e6040c0d791ff067a0bf4074801b02da049a160c107045650747418af5006e087498f836105820b243d580e908421b720c7c7b106ae28fc7948e37068a29ec3dd8007020e08aca0e8e830bf2183401b93c722a6087498f91390fce0d841ea8a6f08ee25f41738e4d114e063c71f47bb86ae3e923d8ca81069613823cec509224a1dac164834286c3041c1b0833e8f13194c32a810a81bf513c06f43fd85760d0a015c02b07f91dde0158e528ecb00ac51d4661805619822d6c02b0b591d7601589988e7300ac62b472780562852392c02b13d91c5e0158f44820300ac08046cd80564d8a364c02b25451ac60158ff08d5700ac8a646a9805627ea034c02b00d11a8e01589da891300ac24446a180561f3a34ec02b1b5d19de01593448ce300ac9ae466f8056465a30cc02b24b1165e01592bc8ae700aca04455b80564b822a3c02b23cd0dbe015836e8a6b00ac40b4513805629a2285c02b137913fe0158ae089fb00ac57344e180562bb226cc02b1549133e0158ab4898b00ac53f44a980562942252c02b0d610fbe0158ad8873300ac354437d80562b3a15fc02b0d5504f609e856684ab3b4400341d78b4216940c4916482b7) (ReplayFast.packedGroup 6 0x9cc28581c905bb434c2bb41c98a5a0f6c3f8897d116a134c0e441038c1602da07fc0b70c161a7405b8095012603fc2f685e918de3cec23d40ff89fe02dc016869d07de15843bb80ff0c5e0e4426c864709c21bbc37884e5012a170c28584cf02e20b74296889f0206161c25488c106ba3dea242c1b5037e507448542dd816e139401685610b861ddc366869d0bb2121427082dd0ac10e4627f83ef0c8e00b42b0877709c21bbc378869d016e147c27285c30a161b7c03b84cf0d9a05c41c885d9090a0b7633886c914560f7c16e4485877a16ba1c8c5c30d9a133c34b84e5012a0964296889f020608a417187990a1212342428049089206861ae936a820713842b08e4d098a19c464082ed05d61b2451589730bfa0f7449783650e4a126436240ff8b86024c28f856101fe1b3416184d9034214fc1c886530caa4b040a6810287231b341c0c53f19d50b761ee85fe8587024c62c81070541068612c84e509c2025404985c30dbe11ac0d0897d176e3204262851f012a024c3588107118214f42c08b4d0a390686235850b09c21b7c50589c707aa0f743d08a0902ae163c26e86b11d06041c460853d0f52332433c868482e325c44bf868681ff3a14a53402d816e147c04a86df016a20346c5875b0d3a1ffc3ca86990a3a00b412c40b78b861b7c07f86250c4602dc2eb85eb0bd2467434e84b509c217e427f860d006e14dc2b082dd0f360fbc3bb82c3058e191c6dc897f12fa338c5db868b190211642628e5d0afe1fcc08540b781fe188c31285f90b8613fc28586df099e180c30680370a5a158492283911af617bc13982dd0f361e7c39882c3058e0fbc32381a105ce0d0c19d8107016e0df43758380816f1a6434b892506de02dc0b843918dbe49142b084ff0d3a13841f787771b721b344be93e505864a121c0d0d30aee0f6c0e4915886f720ec1c842b792e225ac430889e84b301c4036858e8343227c48085a30b4204bc35a915b07aa0f6c6ae857681ff26f426785c309fe142c36f80ff0d3a0df46c588130bb61bac376856121a62c4c3ed8577098a0e741ed82e907020dea07fc9bd0dbe03fc0d08013021a204c6c5876b111e23dc0d6c581084611a20d0c0911af6204c36f81ad1d06041c3d6941d034216046b186dd248906b640994a70a4e1ac20b8d045216903fe4de84cf0b8613fc36f84e10de21bbc12c85d902e2004c14f855107de158432387770d9a0bf433b81a1020e1e2425481ad11e203fc16182b70af211643fe88430c5a1e5a07fc50b1baa03fa492c7f310220dba478c013283a098ca058ffd09661fcc9f348438c8e0a7c37786f1099e142c36f87fd01fe0b0ca4440ff9c9a191c29686ef0de223c45f6859d01fe1f9a2cec6f10bf617f404187a11126282481583b719be03540d4897312ea210c497859d0d8923c6296892113e217ec9f247fd8a161a5c34584d913e217ec49241ad8c8e0a7c267850b041a087ca0e857908b21a2c67885fb13e106861a1821f29a905c636f89bd04b2176427085c309fe024408681710b1e13740d0880d11ce1ff20d0c3ef09c213fc2b087770d9a0bf433b8343067a08340d08d1b0f9106861ce86711b860d6c583868482e305fc2e1850b02ae06b40b88a09034219dc1f985770ac2215472642598b8601c40368c6f0b1e23dc05a856109c213fc009829f07de1ddc32386cd05fa19dc12c8393073a23c451587c907be25c42ff8ce3217126f636f85eb0bda17a48ce869d00ee3a1463789bb08d2308c0ec856b040228ba2a8c8e70aa126ee2f485ed0bd631bc2bc45d98bb2177403949ab872a1eb42dd49a98c2a18ca35dc5db1c811ae62c384d8884310847a6464f8bf216ea1c0c52d1d7e227c32786bb0d7222f41c0437b916e25fc1bd46b78bb61f621bdc37b06f204dc09a86b7049e197c3f885fb0f41269e11b9044934703a43b2940493331c9c7424995889241124c6cd0327c63a124b4c35d21d221924b3d16b0685258e0cc85ba92bb0e741cf92570989242e6ea8bec8b5f14fc17e8ceb222e16bc9ca8a2103324b04081c10308ca3c92482c65517690d96155836490ef12e443b8eae88571a6421546879212271a215c1ff186610ac34348ff83fe38ac4b393c524564112476c14d018d19b6336843890ef092c8ec83928feb008c2bb474983b2022a3a3c4910b6d16be0a685af0ca61eba38ed4d3272a0e5a389c091072e014a371c3c11b6a0b6c07a832506520d6c10246d3849e094439241998c12185400941538332054a31bc5390d4e18dc2b346a78b6e4de400346379b2635b49ed85ba89f3211436144a1826a27ba0e4c8b5039212642d041c9916a22ec78482ef1179047e1f686df0036047c66692cd0c1a185a08fc3ed0dbe006c84681c9259a047c6bb84a1041614f41ae8107221e219407087f524e512860e492cd211a02d42509221165e451431b84f90de613f4349ca4f028e2aca27cc37d14922ab40a3c3a3028d128684681c9259a35dc36f82f5016a1cc43af92750fea37fc086833d041a2ecc1a2835b04422c1c00e8659039e15f436d84b100de334c1ce84a106fa24ec55644a18de613f494a8ad683931b7c666411fa11a0fb400d82f5016a4b3408f80930ebe488431b8ab70a5a1a4c55b8a9509c22b6c568863f15d2270496686df0f52533ca0e86d504be072471081b50922)) (q (ReplayFast.packedGroup 6 0x1a7c40a86532752112c4048f750b86017c5d985610f7a344c578405f88963dd436f805f233900c601682b50426138401884cf0bd614dc7cf8fb511ee3cec180847b1dc2025423440339cd60852018c549005a0ad410984e109fe1b7c018860b00664b040ca80b90af2182ca0e801d03e61a1498d8c6b010244620cac4ff005a0ad410984e1006200cc30580950126065428d8c590af2041ca0e853f0092007424386730892201c25b92b6832b00b415a80310c1613fc10984e10066067400e8194833b00b415a80310c1613fc10984e100664b042a486df094a19fc98d844f18d6020626b8989256d00ce2a484590a12119423383ef0fee15845b780e9012a1b7c01984a50d6208d41a8403391821ac2018c4ff005a13f437282b50426138436f8031006602040ce948d190a1d8c2348c23094a00742118685047a08ec11981fd19d60d04138810d0596004a0cec4590062158450f84fd09fe118c1f780e903a606743d48789068615f410685f90d5633b466241d387de11ac22c869f0a2615846548ce3128a2cdc4c084fd05b24c1c9928db90ef60f7c27583fa833b03a42b086810cfe112499283db0aee33ac8ec8ddb2839020636f802d056a084c04080b90a2600cc27080310ac213f41188253021a1e2400981d30ac215dc1ed819c84a715fc1a1858109ea5072040c033005a084c27080310ac2287c15a84fd09fe1b7c26c80810a2608c4252858709522bd411ac107074a0d0a118c7ad05ce0bd417e8af5098a15dc73284a8810300c42b0816d07de1524040897f1a6a1f9c2bb85f905fa4b04675941d04c62254009810d046902062548549115a338c64f820d02be1314040857705fa0d0c08687890026074e1318cea810325744024033805a084c27080310ac2287c2a484ff09fa1b9415a83d50cee15dc040819d07de271c4bf88ad19c600cc64f816d12ba0834254815f100a13120afc1ff06b63ba2019c56107de271c4c2883309b213f4992845d0a16144c16c84a50ab625a42548353080a057c0d38032833b00b42b08a1f09fe13f437286e7056a142c36f846b07de271c4bf8981130a338c4a388330d5632a410680b90a26156c16c910f0ef612a4274851706a623ac0af867c81731a7c482941d0afe1e246d9810a8103116401883d50ac24c941f7403191ce482a016c4ff0dbe00b401880b91e421384378819d033e133c040880d11ee4efc0e9851f11cd067e741807716c623dc18085792312477c234408189fe00b41f7803101721b7c79084e10de2067474184a90ac21ddc0cf80810443338c81641cd89e632a2040c6ef0de2191c285892d12e225fc0b88cdf1a6a1fa43f384e5010213c45048577104a1b14445824b2056094c2dd84b317da06d40e1839d124205345fe865318fe3504262419f9d0612a40cf8e83095223dc2bc801308ca1ae20cfc4e10ac2171c72686ef0de2191c285829f033e17ec2ce89f11215067e27085c70d9a0f9c29685610a1636e45be86c912fe25f41d9867119c622d491785a11e12144c7c381cc833b3c8427083ef09fe142c2fc860d0c0615843bb8db912fe25f46718bb7116a063426786610a5a171c5d18f090b4207340df92c8831b182c03b8b630ace0c046118f3b1dc103fe0a685ba81731a740168c86816f3ed40bc88130afe2bd44d38fca806300b436f8f210d3a0fb42b08777016e02e41488030817302dc36f802d07da13fc79084e10dde1bc42b087770f520fbc28f80b90d021a143c186970a6e139404a86470a16133c98d817119c61a2c22c80370a1902e636f802d09fe3c8427086f10dde0fb42b0877707de50740ed83ed0ac206d40f981f90a2613143388347017214dc26740b989ca191c2858171115a338c18c8c3d0d160094254845b09b2041c62c40b78dbe00b41f68f2109c215843bb80b918c600c61f685610f5a0fbc27f80b7006102e61f68561012a088205bc5f90026067c0ce8c71068500c61f685610eee13fc3d683ef005a142c36f818d102613841488013058602dc3c886970d32144c11885770172131401880ff253e0e6c1a1814b041a2c3c34a40b98f5a1ea450b80b901ff0e5c22980ff039e42f207fc7ad29b218ca05cc4a909b2014c05c8587099d02de27083ed0ac21eb43d48681072e08c42bb8713253e0a5c05b80fe85870fb42b0867705850a4640984e107da158414883e7058708c42bb4291902613841f682910ac106361f685610eee00b436f87d909c20634110c221052308c42bb82638f5a507413193b5043e3cc4083892484630e8c69a897d176e14dc29f90c5099d088604883ed0ac20f541f387e90aee25f400284c5102e50720c6c3ed0fb213842b0877709fe1ea41f7850b00261dac0bf888f09b206341ea86770fd215dc4bf897d000a338c2628c330a264c949488f870a6e274429f82f10cc106361f685610eee1eb41f784ff04621a64148820d0442327c0e78b37130234d42bb839b031a18d2148d4d90c6908c63d687a91bfa1a0433f829105c6107411881f312cd040e307863281ff024c1e683d305fa19dc86740b7863a0cf2016c0ff0bb617ac267852d1af6204c27f802d0ac202dc27285c307de1ddc3238103072217f416184d921a615dc1ed84d3073a0f1c26282e91c8a227c49088b70d16336c1bc845b02721b4a269c6df01fe204c3ed43918c8e) (ReplayFast.packedGroup 6 0x14dc2b38af5083203a447b835100263ed4071821f067e0d1408e83e71d06049c06480390ab6027c1e440419f6a03242f585370ace23dc01c8f2f231201bca588301089a0f2c0748633186217e401b860b053e04842348ee1036a048c1f7856109fa13142548577006213fc0208cf106920e7c13c869b18b9048e047812310622a0a091c08f27b104861f3949a80df3ed429b88f7231200e42f58567019201bc09182570bf20614064812084af34ac2bc409f8a6e15f42fc809e824700e47da853711ee462403785eb0ace03241e586330bf2048c0c2c561098a12a42bb834905d20e7c1ed8bd50625048e01c81218792023c04fc7b312b22e546ce408f86ae2bca037cfb51e5e17ac29b8567011e33ac1e5841f220218cc03780372216188432d408f8bd6159c21e844716ea52c404f91d90fbe06141cb80ed01c6095c1c8808f04ba0a6414a851b0c2a16dc3198421024604842468415057d06162b3843d088e06147978256884705145dc408f8fbe023c25943c995061ef4418439796422fac59891da86db180c29c8f850b6d0a9629381930c7605d476f4257a3b23df41c890370fbd0616797818502f20f0c88582a4830b4214a2d806d054905061b28b568073050482285f31a1e050412b803881c3073c3db403982824114070803882a72bac1ed8a90810b278c5754039828241142f9818507920f0404280390a6e054c2b388f7085a135c0d985630c6617e421142a387fe10040d3839684af41142f983c9100e404466641419682095c0a08baf08ea1f4425e85f50bc204b41b64257854605064ce8b4106da050412b42cb800e364c2dd42578bd6121c4ef85690ade47b42238b13196d0506078836d100601cc29b808500721f042f58c451eea277c21e81f520fe0c8c3b1845304ba23dca1a91790026087c12b87df052a0b2c19981410af9097612e8e3d00a60062229c5eb100601cc2298636890f38aca58445384ba38f402984b32446006428d89a8889f1e942d2436d8bd60db2211c59717ca3d5a1e5c4d724610db617a87df0a6e19d47ba434189aa12da042c15301090aee077925082a70bd429b89ff1f6904b617a8d8f0c2647840858465025a031c0a9857c8547122c84240858bd6343c2548b13010a411440184a91626021427f804b030a0df41e08577208a13f417a85371f6a0f2c18f873705aa33342b082bb07b602642894185a08a0f047158723089a0614151856c810b021438b837d133a158450f84fd006213fc1a0857707b634d404c844e86830df44ce8561143e13fc27e8e190682144ca09809912860f544958dab1b690d0617a835b16864f140f8832506824bb43898151084502164ce8561143e13f40188e2b24ae52c428984d9198e2514442808503b60db4415880917721294a4e444f92fe144c48b8d292789110617a81f1057508de1ab8a4280730d1401c8441070e08dc2f9853717d614dc2f9804b0ace1cdc16a844d043607c4122823f07321e4c9004441846e17cc68742e586aa29b211bc03905ea0d148228b41064a0c8c078807303f60e1a070c813046d00e601c866d09520d4c47f851280730384172851306a600e425442e5868a03845a18d7d05ea14dc17280f1100601ca172c3250ada111c82240e181c21104289921301c211042898b431afa47dc1a2804b089e0e6407882e508fd11061a984a913ee03bc5a08297208a35f42b784df23dd038617a83450a6e114c3d784410a2603841a98107095111062f0853705ea0d14909804b090e0f0482284ad0ada2d1c7c18441021616dc19f821d033112b617a83cb0d4e0aec251808a890f14dc17a87af068a0c9492d834088a714dc17a8345089e03c407784a900960d4c2898b431afa114c1e0919514060c8c842834120521c4c0a84453889e03bc25483530a2603c417a834508a60c8ca1a81f108ff1cdc039446798e20fba229c44f01de12a41a985130a6e0d1482283cb08a6159a15dc21b05761aba229c2f508821cdc804821b05770cfc11f819b05760fd2227c53705ea0d149858325052e26da211c0f10a7217841e094250d761f741a0807309aa110492785b687cb206c43e43d39c3e2c1457843a5860e1584780831919a23d1c0ed830314d90e6e31f873d17190e5e0d4893687231cac0398d7d0ad205e43ef424d8d6600c428586bf08fe1b020e4c3db0fe207244be824d292d021e1f787450c8e176c2f584cf0a5a35ec13985c30d6600c42858391113e22dc49686bf28ea1264869857707b6072412885fd010d0e466bd872110264c246bd857705d23acc262429b8e9a241a127c7d90fba0a6c2db85bb168a1b2a0a7c4ad0b6d021e2bb84ff00621b0412786bf0a16021c24b814f07423e2c392434f8d323062120c23f04821a940254341a0fe47ec045431d8f56196432b8fbe8587171c8a542b5828a0a44713814c852312bc32b86d484e34234a61904c847b21147f487f884774e9c80780130a8a18242db4231895a16fc8078230846b1d0c63c41818daa4e6c253807280bf060402f423380e605142dd42318bb215140fec4ad0c2a16da0e9c4a70b6d06762eb85391dcd0656183834f0b81000e56f8003151d02560118a9480bf52dc3c28f110d3e205432993a90afa17e41f2880908963dd42e1805f26be1f9c4be8bb726a2020627087b117f5017e1f287851e22))))) (q (q (q (ReplayFast.packedGroup 6 0xbb418781e706121572164c5db0a7e0ad41c286030b76053c25783c304c2052c009814d1efa0e4c164939080db01441be83ef0c7e13f42b0873b002a133c35184d90a16030c1e485770fd225fc4c2891719c620cc89d8b6900da25ec609839b0dbe1bdc0ed81b7041a116c1c6852d113e0bc48878ee90ff212a41a286c307420a8a1e4c2f707820e5c35d8e4102ea35ec13094d30a0a195c9e59292872f1cec36f8c39227507d6a0e87df1af617c40fa8cd280a300540288f54871f194498d84430daa4e9c987900f289e00dc9ff438d8bb60ad425391ba80a300541e483db00a2332a180c2f506b607fc1c642098a7e0ad4257912e80a3030c02886510e1e0f241ea830080a30f241ed8209018600541c787cf07ba0f7c1ea801500a21ac42c28a9d072e258417e82c1020e14f45e18a5b1c6e0d0c53882d903ce3aaa1c2cd7b0c0614fc15a85bb094e05140394051802a0e1417e895b12c225646f2891517fa2cdc5ca8d7b07ae29cc1a58aad11022a644d28aaf13f232f44bd805100da1f5c3d084110cfa31741d890cc87af0bf41e086e316b642121cbc7b306aa0e5a1e4c0c3071e0f5c00a8b9907911056477877a87af00543f4897f17d20e121c7c209002a0e3c6cb43cb86aa0d5c53082c114910f262c280a70d620e5e1608a5a8723029428b89370ef90e3e39d838b8b0a2a7a1c4ca5d058229121c2c0a70d620b0452e437f83fe1292180cceb007e5074131876909c503b6328870f0462176c076823b094e47620ddc6030bb614fc15a85bb094e05148ec9084818700543e1801501863d542b040ed8bb61f7a061c0c3037603b439a8015060215dc69a897f12fa260467189470aee00c4663851307de1aac6848351041a1164174816d02be13121a8c92b0cc2386c19fc49105690c0600a8301193225fc5f487b3067e1ac2180c0150e6a1614802897f17d21ecc3588355060106ee061801501da06ec01885610aee133c351837d07b6472c70941bb83761ac43d9833b0b0a0cfe1aa834b14b60b3c538433b8f66029c180c34b14ba0b3c53941bb92b62454a388959172a256c48a8c990e6a3ec49b98fc1200903b600a91cd09f9030e00a80c30062158427e8a1f037603b418084c509fe158427e84d90a160cec4a289431282338c5ca8a0b07de0144330433b85fa287c27e80310ee6331c28983ef09b213f427f8a1f067625fc671846f1a110cee3f483d5236a1ac2180c3c10ac2136400a92570a26331c4a28941110a2e543f483d51a2214f407a84a91622431a0ddc0c30ac2287c00a84cf09fa13fc01883710d460df438b8e13122624545a789431cb62c2424881bb098a0ad42968e13122a250c4898b4f172a40341758140856b180c2ed825d8a7e16da0ddc0c309fe13f41be8561143e00c400a84cf0d46384c4898b4f16ae092c5ca89511b69030e00a87c3002a030c7aa41758fbe35ec2f8825c81db180c2ed853f037616ec1c2814523c9030e104873502ea030c00a80ed0b0a29c41a587b317f6256c4b089590bf20bf44958947166e2e547d8930707aa062c54f81bb0c8e307c964842f0a5a22ec43b81bf18ba23a414cc5171cd506ee7cd85db0a7e06ec3ef85b70b7647641e2838907164c6c0a5849f0946004c07f865510221294a0140ed8e6a269454c8a7306961ecc5fd895b12c225642fc8b37172a3ec40c58aaf258e014468488bb08b214ac07641758186005414c87bd02e90a66061820906e2005439a82950b0a29c454e834b03ca2fec52d85f90416492214acdc9155a29cc320834b0f6632ec4ad896112b207a40f0892b128e2e540a040c38412005414a80c31eaa0f0439a829924ae296c1aa82a58f660b646f08bfb12c225642fe8947172a131c735930707f50a662c287350782005492b8a5d06aa1ecc16c896112b2251c5ca87751f621b7c1ea8e410a7a34446bd80f5071d030e00a8f55041200541528585153a030c14c8355046e0b3c52d42b38a7a1b8a152c0151b922ab414c835506ae29741678a448533190417b83c10f6632ec4ac81db172a0c8c4a882b2852b0bdc00a86030bb614fc35d85b70b7613540c2872b0bee3a0c07a42438676041c1b74209954600547db41bb97721f4c0a289aa830b108c35d4141998a3ec439a8979031605020bac5e70ac503fe2a280fe824740ac445865e824325645ca895b114e2a348cc8cdb1eae04bc32740ad85d602b208ec65112a503b69608cea81c70d242898999095102fe09b92ee816f117c24a8416813f0f5c7ce400b8376181c005881905b224e44f08775098e1c12030c0610c0101be1d880a480db1bd464e404188b21dc201cc10f06dd001e2538007005b0ad40a58756802b00e42f580151b16267405f91231312201c9318d7900e61cac0bc817518aa35e430840158bd601040168f6d002900b67da85eb00de3c840768bf6802b17ac29b856711ee3ed402090d31026005401c80e306fe4624025809f003a1064517863b0c6a158401684c506fa15dc27f8717016e01b42fc8c751172082428984670f1a1e3c12140e38a6e17aca5e8566813f00e42f585370ace10b402088f71f6a434c409801506fe4624025801d083228bc31d863508f602dc03685f91172082436f878d0f1e027c745895b12b224545ca8c2b0b6a2b4a04fc21d048501be40985eb0549010602081070bd6) (q (ReplayFast.packedGroup 6 0x54c5ca8bd91522005435987b312b225945ca88331eae17e456b82171416019c29f82b5080215f4257820304b7383408542178c7e1ecc4ac8b950fd21d444b2883312b6245455989b90f8227a43eb852d119a391444188bb14fa0b9c1788819086244ec33488bf03b61c0c25c904526921fba10acacd002a2acc4dc802500a21ecc4ad891515ae1fbc1608a671db20d7453e81e7138502962028a13080101b63d080a500ba01b20f2c2d121960ec40a041bf8782103c9e241b786a612a20bac07500b60a620a0c4c7082902963eb87a10cfa029421b913a81871d0c3a082350f42217c03684370b8a3ce4197855c81330d1c0f3895b12c211b45e1821720c901d60df821480df1ecc4ad8bfd122a1e842088c5d146e01bc866402580a20054012807509fe158427e8a1f06fa1c5c2bb8099098a0f6c8ae84db067d026600a8051004a01d42b085770e2e0df450f84cf09fa13fc018846b060e0f6c69a915d013225fc4be8981122e24ac4a38c95036e199a03ac0c315ca2ae45758ad3152e1b8432080751e8e2a0c3de839f0ac632ec08b8f00818705040618acd26e629dc1a58bf51591030e061935f03ca29ec0ba8a8e83cb07949af846b0dc2096c4bf8be905ae3a2a12dc6e1260e3f9c7d8834b07be0aca0f2ca7d15224d7c0bac34b239105060a08aad1d862a2c69a897f17d2162452487b306aa0b3c530414188d6030c0a0817526da2e5c1c64175860e1cd4370817512fe25f44c0891717d224ac4a38c95196a029c72d81b796ae1dcc58484e7037221d20bac6e10e6a4c1c69a8fb107aa0f7c29e82b306ae29020a0ca9126be34d44bf8be90b12029c07eca4f059e299a061ccc1200a25fc5f487b306760d5c522402580a211ac00a80250ac22b9455c8aeb15a61b8432080c30f7a1ecc2b18961086e251c59b8b8f15ba1dcc34592151d21030e012856100a201d6235830700ea0b941ab82cf14a901d656e8aeb171e2b9456986410dc215843d98cbb0ac616b44ad8961036e24544a38b3704fa504c345921503d6236c651402580a211ac00a80751ae24d7c012803104b632bc1a587b312c22cdc06180fd15962b54609845905fa16245268af5020e507462c92e904a503f63d9895b122a309c4ac8b9512c22cdc4a386e117f61fa40ba930715920f7c111868d183e17fc3df8c5d0a5a253c00480ac818700c43d98959172a258459b895b26be35c45668ad7028202143f4855311ca088c60f83df18b9009600a805100ea35c41b8846b004a0794061837d098a03f41a28349095244e446040fd89fe0fbc00a84cf0a16088c132897f12fa260448b80fd06a2154c154866505da085421883e484cb13fc1f782790a16088c9af87e9198a4c1c1ef85f90bfe1efc105852d0952099406b892118c21aac180c2eb18b9030e012822326be35c4061830115962b5453d834b1a4632ec94a895b12c2078448a8947166e0aa43328c13242a10c4230821510fe2372180d35f1ae20b5c5648a770696348c8188bfb17ea256c4b08af7107a24ac4a38b37111a1b04584902b0d190b5e9af82d712fe2fa43d9834b011e1f94469816d0ae220b216bd35f0fd2507c98383d507be17e4159834518b6023a159d0311922213c21b83fa83cb0dc4012935f09fa2b3453e8ad706964a5410682fd06c21fba0bac7350dc21b947d89307275a0f7c3bd884f07f505065fe891515be2b3453386ed0c82079c2a9926b0cd2211c06c8886804b1a8401284ff06fa079428940259d1638dc061895b12c2256448a8bfd128e2e540a08acb14f62994615888120fa079c7d684310f4619140128314828324ac39a8be70eea0b5c9d68553028101d617b83c102ea01449af87631ae20c041b8846b056613fc1f78279070a3ec4992807512fe25f44c0846119c624ac4a388d70d561b04584888d20550ace6b8846b002a0acc5588acb15aa0e344ad8961122a251c59b86650ee6304c90a84371d210e365588a350ae50ace00a838d05662b221c6c3c105ee0e147d8897f122e2fa433387b303b64b521c2c01507aa0a52180c3c105ee0c040bac6df1c821aec984862502ea50746758579084a196a180cacd15be190402880150ec64d7c56b82b3852a0f541f383e913664c9401b80130922116428d850c852b0bdc1594265922a22ec7098431015907ce1b289c681870a54558406d91d20e42028c015018601442b084fd099e01b41f7873b03e6335c2bb84a51a6a25fc4568265098a0ba41cf82c998fe0b04254426580a213f42b083ef0e7607cc2bb8d3512fe23d403680150186335c25286510e1e133c1c681ff0a5a3c8c216931b0daa1d641648f2b0b8635ec2ae82650d610b263878651078e466c115830083e70054061806d03e63e6c328870f1af61f5431282610b7e141479287ad0af107ce3878f2b23b207cc1c786b083e719443878f230cfe12940f994e881c30bdc1e08e41084e1412036c01500a2133c27e856109b2030c351837d00da0f541ef83db07ba15dc17e8de51af60e141eb84c507de1cec16486df0d62041c416929306860384a0e42c98c7e30ec595845d08b60bac176872480db01441be8015099e1a8c27e856109b2142c06183ef0e7601b4262839b0bb614fc30185bb025e36442bb839705910e6e31f873b0a5a1fa44bf8981130a245c47a8ce3113e251c4198b6912f6) (ReplayFast.packedGroup 6 0x387205dcaeb1522299c9af93d2805f00a40128051002a1a7c006802f0e1e1944104809ba4de02e407e8b1508c611946bc84b0805f02140178ab915ca2b747a391eb0b1214b452a80798c06082a017c08508d600bc03c4085868a023c083822b008e05b4105812918b2118c05d8126805f00bc9af8bf50f662fec9b6818b12c225642fc8647166e2e54105868d183e06144574079a3321f94711402f95d6054c53e935f10721fa2014c02500a200bc387865101c2006601491d500324b7c675803f0ed1006604c80ed0e1e006479587871af617c4a0e809a803319448ec83c50892219c00c8206805f0094017808500f238da042c02f004a0144090801501ea021455c8aeb15ca2b743d98961166e34241018b1c810b0bf4235935f010a06ec3d98bf512c22fec6f083d503162cdc0db820d04860d0a0dbc0ab11ba0f743b34085a6be0bf456f8a6715ae1ecc4b08959166e2e540428ca90fd2083422c83d5037e00aa07ac02f004a0144090846b002a03d455c8aeb14da272c3d98961128e331c36f91bf282d03d61e0830706e200549af81b703762fd45fd83d50bf214f416d80f513220be46a68bc70af906ee1528a62836f4d7c56f8ab314ce2b5c29687b317f6256c4b085f90bf617f44a78b37090a4a4465480830ece212c46e874a805f0094028812108d600540178151030b023ca0c822326be1fbc64d87b317ea25846f083df07ba2cdc3b388dd0156317400481c108c21a2a0a8c2fd236a0f9c46041378f662fec4ad896112b217ec2fe894f166e2e541758c9f11ca3172090c53f0c0633ac3c4857c81fb1f7c9968680801b1a7c36381ff24ae05e46aa8bb9001901e617e8345078200bc1928323070e03ac38e81f90e2601e40a8818481331944387869f1b321792030c4c70a2d00be1e092568053194438791a30dae35ec4678cb91e550096028846b002a0094030850b0ac213f4267837d00520fbc39d863f00da131410a80990a5a15dc69a897f1302245c671889f128e3034106827d221e06dc017406d86920d1c25482c10a2500a6030837d002a133c27e85610a160144012846b07de1cec31f80290aee34d44bf897d1302245c67189471826303422c820d04fa096c2968e45113e1314887802f04460b6415f80491b421dea017c2f10a5a1cec69a897f19c630346098985106626044a3897d116a245c184802e80530df41f7863f099e13f4285846b037614b404c84c50052227c5c08cd9128a25fc2fd85fd122622a49838eb500d900a631f873b05d603f4632802903ce2e9207ec2ed05d614b42858513058212a406b80fd181a248459b8ce3122a23cc4c0894514163fcc983806d0e4a172410b40fd85da0bac296873b018625fc4be8981130a245c47a8ce3116a251c41992d718260c2403a855d03ca31742fe88e28187282c7f9930718b9026617e83c1052a026433b8bcf0c1631642bc8107066650742ba832480c3018407e8051004a00541e5835506ae05d410a80c305ca0b0452a40c3871214b4090863f08d61cec09b81831a6a25fc4be8981130a245c671889f116a251c4198c270185060e52c82c1148105d604782c11c6d04de14a809907aa2f3c1f387e9006e25fc2c089170672060a090c1751495030e6098c0d05e20c2413e802f80ea00bc2fe81371e1101d62fd84ef0b4100be17882ef18ba00bc1688413028204d42274061802a1ecc4b08b3700ea048455c8ad315ba01842d68c1108b2030c12dc53f0c0615e2061c20d12b618fc29688bb1e8e443ca0b4061824201440128add00ea2b4c00a8ab901fa11ac10a852d0e7e18fc54b89c50f6625644ad80c3110622ec54182f100c205fc2c48a550a7a0b141fa42158a7e180c15a857d095e3d04085412180ea009407e80150f6625645ca8961166e048469a87e7200a17e4a4984590b02041c9714121802a1ecc4ac8b95260e2fa439d8dcf233204842c4806514960b640bac2c114c504865468959172a3d5c2fc85db0a7e0ad4090857d095e096c76d407580a2009400a87b312c22cdc07e807515722b4c56e81750b5a3044101c20d08b2505c0dfc2fd020e2bd462c834325d250720c1c295037e026488783e7057e01243b4851b091905d656e8ad3157206ec235873101322a0c061c73f0c7e14b44e287b312ca20cc4ad88bb0aa60bb4030858914aa0b0453682d913aa0c340c14099852a080c1f3803680c31cf42968961128e256c45a88f3122a2784030806d1032172421885a302b2157203ac0250376014400a87b312b22e544b08b3701fa1acc2358de114164c1c3df88d905fa01d45568ac91d8a2fd405583d5041a0d0c0838f0a80eb1ecc4ad8915184e25645ca93071bc2282c3d088e90f7e21ec4b08b37128e11ac06187e70fd20f5414a80750a5a026431f81751819026629685f910f602643d940758f66256c48a8c270f7e236443d8961166e27e45578a730d1a304c0378ca319f201d2061c7b312b624546138de112b22e549838a0b0f7e1f5c465837112c2251c45a88f308d61cc439d8dcf0a5a0854061805b0b92168c2d08159093a085e218855c842b14b43d9887b0bf2080c04cca790132298c1058cf484070bf414a83e907ce004c62c851b08ca041c199850d01f60f3c244417580da05d445d40fd84060d2c1aa835701fa29f2101cacd15d600943d9821512b2))) (q (q (ReplayFast.packedGroup 6 0x23c020834b01762b7431f89c50f66256c48a8bb7000a154c1b9883501462a5c32f882311760bb44238151206a19a205dc34b0f66256c4b0895917d224545db8b37172a309c41a80ed0232043c05d8a62808300345788adb0c7e0d2c3d9895b12c2256448a8553166e2e5402088bb0a5a04de3018254808318fc60f80410253041c50580e080830264111804112050266006863f138229ac9078098811f03f4a0b8109011e1ecc4ad896112b22fa448a8bb7166e2e5461388350b12292c08cc63f183e3bec48d4109801a3dda07ec00d14f212045418a7713362a04767810701c203f40ba81018b8e1ecc689895b12c2256437f8bb7166e2e5460f8a0b19be277207ec00d1502171c03d818f1a2503d61d49453200503b60f38e5112b624545db8bfd0aa620d405190a324d6197c423888881c3180c29f857c81630034568807b1609021e29681e70c822532042c2c5160e443a032c53f00a3066401a40458b8616ea01ac14f0b76052c009402f89a212c2012cce52986160200cc031210e13fa00bc7bf1cfe20a445d400d91fa003200ac35b03fe150c8878ee8801b00540068813004a133c0178709006a2c4c1be84c507de18fc00c857705d20e7c35b852d002e1e9c28988b1059100be00a8025099e1584006881309fe021c1f78777005e00642bb80450bf218c431a85270d6206c45fb8f20805f0054267802f05b9011629684ff0c8e0f6c018850b0392456c3f885c905de0bc44be892b049900be27f83ef0c8e1ddc0188b13098a0ba41cf82b50c0614fc2488e830d7e12a4919892c804b00344098015004a1c245898035005e2b4c55c8a830b12006452a8add152e1adc160852d002e29b2017c00d004a01142c28b13010a003401280450b0a00640178589006a2c4c38486b310261db44ad896112b225945f48bfd114e2cdc5ca8833141601444728ff30fae2234032834b01620f6c04440b197fa2e1448a85891516351431f8183073a01840f380999cea26ba032ca6f14e23f9c1ed81750a4e1cc44df806481130ba41cf88a3191901468cc8a8d14f223e43f482a72859011601a8b130d660054539834b155a27e43d9895b12b225945fe88a7172a20cc8698a8707b60ba41cf8c8d1c8a3d5c66d90bf008900d63848813006901161bc831303c202c42cd81590cf500960068813002a009455c80450e3216142c48aa900a22952022c025002a2ae40068ad315ba434c54b8b13150601145368b9d0a96005a030cbfd285622ea028c5270d2e223c083879f1ba6316491b4025801a204c02887190d6e434c04480250a5a1614030808512b625844ac8b37172a34d45478a8d14de033c4e3894f193e0d2c1ea82e7041a04dc1a181070055022600690d3002a515c802897f17d22c4c6918a7280a300640288015004a026404440bb9496026e12388c0813314b46b885850b120264042895b013629ec7228a8e810b3a2c3d9834b010a29c204dc74512b625844ac88bb166e2e541738ca90fd234d422c83d51482041c129409994f21f9454681090f650226539945706962f94802405180a2003201ac7d90bb62c4c384881321a619445bf87d9011235e401a8d7a8113204c044828d1a89011600a8ab9001a204c2c28aa90b12149c3528a551206011c2318101091e1154634804480c31cc4447877e80a3204c2ed853f0c06093a022cd790e3d00d614b94cd0db6106c258402f9026176c0444029829618242dd40259626003200cd0d3001b005402880250052158427e802f0e1e194400680350032156a01ac70f0ca20034104869f0132026a006c00d01c100be1f7873b099e142c235803109fe191c03084c5005e15dc09080350a5a144c16c8cc704f22f344a289430bfa338c44f892b135e126470d402f87b60ba40174035844613fc018873b099e142c1b8812102a212a405d83df07ba03b417582ed006a25f44958e1b227a1264392403587ba0f7c39d8ff3085e1d843df883711d2218c42c8045006903b61a4852d0c8e227c3d3892d116251d470d8eb5105e09dc1c1403581ae0d2417680ad006a126470d892d126224ac42d88a1128604641fc81a90ef2075c2e2851681770d2427f864700621cec285802f1f6226cc17582ed130a125c249883305460ec41d7850e80c313fc018873b001a144c6638943128224ac5ca94750fd234d412583d51b6a15da017c03109fe3ec41a8897c80530094028846b002a1f04014802f017600f4328820901c24d2c71b8fa10a5a01844e28add14da2a5c7a38a831a460b641cf8f01237a256c4b080d901a2192c3248bfd114e251c29d8819017e278426340619c6e03b439d87b317ea37844b08959128e2e547f381c514b20f7421782d91cd623a403040ed951a071453c40e181ea3534a0e81f5132a436a05dc02f0052005405d934b1c6e3e840708ae515ba29b454b89cb1e8e2a0c69191e905b20e7c780895b12c214bc29880d917fa251c263853a81c338dc9af93cf01c21ecc5fa8bfb12c225641ea85f9166e2e546848fe708b207142c0857914b2041c3d6802a817700bc0148051004a11ac00a80bb01ea0e1ca0c935f01da038207ac43910ca1c8c22490da81db1ecc5fa8bfb12b625844ac936d031617e44958b37172a191c60f8c9f1a12083415784590ece17fc2bc88dd283a11843f98499287d03868cc8a6327a2) (ReplayFast.packedGroup 6 0x25645ca8961166e2ff403080410a9203e40bb843308e23bec53381e71902056408b4177a5062b5a07cc7b312b62edc41a8915184e25944198959172a258459b8005008203e40bb8a59008a0ecca22851082ef2edc5fe891502cb079c03540f994c603e4640408d801a0184016804122ce266c5418a7914ae1ecc4ad896112b2245477d8b37172a3c6c238808d14de14dc08881590bae0db20acc7b312b22e54217865f02670edc59a4111801a0bf447b91790eae004c31083e704ce0e4c3678d8f1c0e05bc07084b10b6102360168a83090229e43d98961166e25645ca8c1f08e2295c4ad89151e362594419894713360184359837108ee3f9c1ed944500c624fa030c02d00821524030807b1ae21ecc83e895b132e261c532406180f62a0c53c8a7b14ae39243d9929517f607444ad89590422083c48a8bb712562e5489d896f0f8e2d543f4837511c100b60068adb0c7e2bc49078a6b1502270402085490f6621cc4ad896112b2259448a8bfd17862cdc5ca8833171611c460f8061005a2ba49578c1117ea30345fd840b031626bc037402d801a1acc56d8a6b241e2e2c265863f183e11c436f8a810a921db40468a950222282c29b85d70c0600b42dd41118ece24e438183af05a6286c84080dd022208ba046c00d1382023474d894a80c3003456d89151716132c31f8af1183e11c47538ae317f61fa472186e1031601842ff411985d22eb204ac00d12b2514c04a408d874e3a8a044c00d152a4dbc044405d8df2172c6894059801a270454a936f05d20e7c41c8d351eae2f64046942d288a100415384f7112e07bc02c805d21823c1c13a41178186207206ec05903c60b4c7378319080e0bb40d5885301b902be505811680c300343d98959172a282c4b2883312b622d45fe89151382018408c83b120d633441888669015e05640ae87a505d6113c20085a3081a0f742fd89fc8233003450589c11296197c08bc85525fe2792030c00d13820184061c16502ce0c62030c29b0ba90106006804100c20df426284fd0cde030c00684e1099e02d42e3837d07de1bcc3e28971122e33ec289834909521c9c10540c389fa003427084cf016a171c1f7863f0de6131463e87c5086225c44b98977122e338c4a38bd703c2045c3388a1113ce0bb490a89230e4a0694099816881331f5c11a884f1fc90186006804100c229cc5568ab725062aca030c00d008201844d68ad114ee2b34978834b159234743d985cf0b8e17444ad896112b22fa405a87e1176e251c59b8b9505023b1447286ad0067242433e8c1f109e38c443c864b006501860208061016a006c1a587b312b62edc5d1800d0f66256405a852d15b618fc8de8cd9152a0b9c2c48a530c1a0fac083833724410186006916706961ecc4ad896112b22fa448a8b37172a309c0309283176e20d4575811915ad0186006916706961ecc4ad8915184e25645ca8961166e154c9578ae915e22b6c04092950fd218fc4728c1f07be17fc03780c304460262020c00d00821314030817700d201b41b1417780c2010426283470692144c04d84a881af00342708ef90cd50186006804106fa133c26284e10a16018403486b106c60b0408380e10a26171c1454061801a05dc020837d07de18fc26784c509c201842a5855519b225ac6404061801a05dc293804106fa0fbc31f84cf098a138406b81830a261a940238903091e116433883cf083223141b1806118d21154490807109be1a2c90f87312436138c2a28006830718fc0f38b8b173e244c2a68cd881af00340bb8041099e131427084a901ae19c407a8f6682ef01041be84c505da0bac23584cf0a1605dc21887ed11f6060c087858c830700341f781830a16133c21880ad113615542ac82ed09c21db4254818503ce07a4185883f0f9a25dc0d4883316f1061617682eb16ce247445883191b020ee44234183801a0bac17684cf0aaa156427086ff0cc6211c1dd8319115a060a0bbc4c5099e05dc00687a5099e138407a855d11ea060e4b88c8082ef00342708557061e0c34855911e82db003417487f482a7173c25d41458776174406c8f6682530ee40f4904081eb170c2e3860304aa02ea020c00d008229cc5568ab713f205140948ab9101a03d4182814f90d21f3a094caaf14e61ac41a5800d156e26943d9895b12c225645db8005130e2cdc5ca8835150e2ac460f804502522772022c1571bbe0eec6f486030a7e34740168044828b00340208aad155e2adc539852701ea051455c880d060a4efc543814b8b862c920a2c00d156e1ecc4ac8b9512c22cdc4d2895b130e2ac40028a87028a003455b8471134a2edc41a8efb1bbe10bc32f41458a7e096c0708f3f20c103d61a58a72810f0eec7818d1c8083003402080b50eaa35c40438ad100f60b0c006801b05d2008c545408780822034043925d0d61021e0208755010e01ec05a85c71ae214b4406801b0b120c1492e80f51481021e0068527008202d4406875500362b8c080860d060a42a431c8a9502ee0ba42c4858f010e294c26e8a6b008e115a080c00d0f6103f62dd80ed828a37a40164041808203f42c48a4906961ecc4ad8bb7001a2b440838ba301c102ee29f86030a4e18cc91185ba808303f4020808f0716348c4ad80050d6216143e78aa9122a309c31f810702a203840ca8100811f0034955404181fa)) (q (ReplayFast.packedGroup 6 0x25644538b95038a02fc7f994bb1eae166c09c8016829f09d40a7807f031b14dc0c6819e84f716140ab427580fe01dc29380f504f62a0c0b28a6f14e611dc2e383db229e09d4883427b80fe01dc07a827b01f22a5c141c0c5157109ee03f80f504ee09ec17480770d2e149c07e819902ae0e7c2968bdf285a100416681a30c6617e45be81810e0e1d5c158427b81ea21a413bc07f00ee01144eb8a8684eb17e48314267976e24ac3e286bf0b861d1a12acaaf0c06162412a8a4a81eb01fc09081e701ea04dc13d40f583ce03d426283ef099e07f42bb42478b8607ca0fec177000a25f446183a905d2142c0a2892707b634d4a22840117b21d444e740f583ce07f407a8247238d099645f89c70579091e0f381fd01ea053a0fec53f0c06055c2c48e8302c503d60f381fd14e629bc07a8b2483fb079c3d9895b176e078407a85b883e714fc30181fd0b6e3c942578583021a4b6c08541e9811e055a0f0c157000a2a1a094c88b0069044617e853719d6445c3298789134623b2041c5e300e502062e1909880ff01fc00f81a5003e142c0bb837d098a1584338876d010215dc02085370106144c6828031022233ac36792928107142c0bb837d0eda02042bb81e707de15240a884a9010600c427f8777025241044c3869b16a6091c0f0897d092e07ca041c53711ee1d5c041803725d6004c69b850116b1079e29b85d70c06096c74185b701763c92040c2e9000a0f6c461897d0fd642cc3f489d9288a13dc15381e703d2215a006c00d010109660068258831f00340c7424f801a51a2011c00d0045091e00682888237003408d417d801a05f2054c00d0151090e006875c8457003439c4219801a1cb210bc00d1221085600692ae84230034507420b801a423a104c00d0d99080e00694c683eb0034a4f41ef801a51020f2c00d2765078e0068e0683a3003495941c9801a3f620e2c00d290507060069166837f00348c741bb801a2f8a0dbc00d18e506d600688aa8357003475341a5801a19ba0cdc00d0c310666006936e832b0034958418b801a31ba0c2c00d1381060e0068534830300345714177801a13820b2c00d1501058e0068a5282af003455b4117801a2ba207ec00d15b503e60068af081e7003455340c3801a0f32058c00d07a10296006872e81130034568404f801a29aa022c00d152900d66dc8cf112fa40aca0840218dfe21b200fc00d003e2b443d98a7712b600840028a8b11920102010c00d003e2b4453b8ac900422b343d9895b000a2a2c5db8f9312ca20cc4ac8b9517fa26b4020854915a63b1400087e7159617e40279307160a170c37c81590a721dbc40e80350b7612bc32180c3029a4eb40ed865904310086006801f14ee2b44010800d003e2b449788ad3159229dc4d680450c0a35c4565807b016225cc4b58977125e2e5441986bf11ca36e4a2284f10f7e17fc24c8599015a3362022cc4d001a007c5688a77000a2a2c5db8c81160a133436f85c317fa1acc020853725e21db44d68045057a0a1418c88f7022203243ab85190ade3e0c36a406b8f662fec689895b0b222ef2016c00d26de271c04440078bbe1c2c003401f8082152400f801b005a02943d9895b01e6232403540f3801a010400f801b005a02943d9895b122a309c4b08b37114e18fc05a8ae90c1a14dc5d9857908b25104608945f20de1cf41ea819b1192185c9758a951fb206d43fd91bc80d724540028c2700d62a42052c01f00ff20343a98040805b003456d8177001a2b6c010c75500f63454582401f801a01042a4802d0446008400f91670f66256c48a8c2702ee01ac0338aea80d718fc3d9895b176e20d448a86f315fe32c45eb87c7099207840b384f9144d007e0068021005a010400f87b312b624545db8c2700fe2a0c00283d319022a5c2e1806b0a7203b401485bb0eae1854079801280d71ecc4ad8bb7160a1bf40028a97076618fc48a806f17fa377c361853700d6078442288bb061e0e9447b847b01071d5c079407f8eda088c033c7b312b22e544b08b3708e2256c77d863f122a2edc0378965106601fc03383df00c610a4052407f8c7e307c238851101060edc44e8cff1a39007e0108add189a29e41d989b1008215245db8005192620d45828c81151a2b5436f86fd0b86007c29c881d005203b400381570eae16ec0c080730c2a1eac1b49032803f29e43b68041176e20d44d88b050dfa377c3a68863003e24f4361867d17fa0ecc8358c93000a22d448a87b300d625644b28be903c22e54419895f108a51141ee88bb1d0e0bb405685fb0f662fec4ac807f172a04ec62584950b4d02368d88a8480df1bfc3e382830ccd01663d98959172a258459b895b00b20eb459a4059976e0eac31f8c1f1df6277440f8e0e8043003456d863f15e22a044e0802d044601043d9896112b22cdc5ca8471183e01840108ae9255e2fd46068bfb03160c040374021801a1acc3d98959172a258459b895b17fa2454540876d004214dc04685d70c0603f402c408d801a1acc31f8c1f08e2229c5fe8a811382282c3df8083108a224c45d808905da1dc44e88111154d0086006863f13820bac0f0802109f60c445b3866902c611ca030c00d15e21ecc4b08b371d4e0c5c69c8bfa805b023401680410f66256c48a8bb717fa01840b28a6c80c300b404687b312b62edc41a8915184e) (ReplayFast.packedGroup 6 0x5114983873b02b2021c40e82d90c85021e0ac881d010e1e8c175868d183e3172093c34b003e005c0c18537024e04ec0ae81730f6648b44ad8071176e48c40ba41278a6e0d2c00f80170306017c0b987b3245a256c4ac8071176e2e54918812702eb064c2e18c8082bb3de4788817b145e442c4d1413b803e005c74285f90276057410a800c82773a146818507020e26349498c23003a04ea0aec01f002e3de42e18bfb1a3a0ecc76d4127802e3a1468185f90a0e367417e8126829f183447b92ea8277005c2528e7881cf14fc30185d901ce08ca09cc4af0b6d04be17481ca824b0f8c707410f9bc201744f741098b12055a028c73126be38bc31486510a8a308402882610bb1028e7c98e05014619f2082c2111b7a194401e827081eb3b1c01140e78a7e074a03ccbf5022d005e00b8079003620341a5834924ba12a203cc01701ce05dc2628561068e19c403685130692011c03c84a881cf005c06ec1750696063a048c21b1a2d01f65db90c500f9005e00b880d0c1a037404886b101bf149c1508b7b032246ca06ec017101a4972048c899002d01fe2318df080fb0784539402b87d2003a00bc0f500fe005c0158177098a158433880470ca21c1ca1b803700a6024ca1b87570026138c36a803f1e4a12ac7fa40538ca21c1c34b8f4b26f633ac21f941d007e12c4807404787de142c0bb84ff00621ddc3238b0512e625ac4978b9528ea44f435f8a0b1b72271c15584990b221efc0568928807314843f3402d8c8e256c4ac8bb712562e543e286bf0b2236e2015c0f500fe00ac307802d01f22a0c1d98d1d0b86171c55c8537033d00b6023802d238e00b40238fc9005a011c015801701ea07a402987b312b62edc5d180dd0072039a029c1510d6100b6016802a808f00ac00b80f500fe149c34b807700fa326c023805280fb01fc03b86970a4e00ac048801701ea037c03e8157008e042206fc07f00ee1a5c293802b0122005c07a80df020a01f6029836f00f9041653980471d9d037e03f802b002e03d406f805306de039e048807d821a0fa46a7405380ee1a5c293860f012206bc082905f0c66160412c817d00fa014c23c898b1e961a0c32a826c81bf01dc34b852707661ecc68e85c7025d026e17e88f7021a0fa48a1941c808f183c0d78105008e18cc12c807d8986399c092402b81ea01fc01580f915060ecc68e85c30b8e063455c402b802e026c0158a71238a1ecc4b08b3714f201fc29b80e722a629ec5fd8ca90bf211644dd819e805703d403f802b01fa0ecc68e85c30b8e0634557402b81be026c00b80f500fe043c74580f3009e25844ac8b37172a09ec17e807d01ce06ac0c087e907aa00aa087c10f0d621ecc4ad8bb7190204662e1818c81cf14dc38387570272138c281922d04fe039a087c10f00fa046209cc6510eae4e6a03ec537014201f417e8d031d0a041c0c68c310f3a00dc311862522d9037e04d801702a21ac403f818d0bd217b42c985aa8137005c1b880f500fe01dc06f899b02ca29e453985c70a5a026c52b80a702273474689895b12b20ed41db88f3116a2e544728ff3141605643eb84cb0982217c593409b80fe01dc06f8a7301363b3a06fc07f00ee1a5c293801701ea037c64d811306de0124246846508c6004c1b58482822701dc089810902ad044e09c82230226171c2c48a4d07662e8c3a2897112d628ac4568ce3172a0f541ee83df029e098c0ae411380ee0ecc522813915621a6c4d2822306e21db40a7829f07ce098c34a88ad19c63fec0ae897d130a2edc45a88331bbe32045828f8f0b9628241c186d110ba1e8444e813b0bf62de42d38113295105767f98db90f7e17e443d857908b24f345f6414f8d2e149c00980370ce6119489980b9087e1e041a0850c82731a5c29386510e0e09d43ab921f0daa1e64009850104721232097c9a512b625644b28bb7172a20cc6ef8c81160a239421785c30b961b7c504865f1562286c90f81a3006e18ca06fc07f00ee1a5c00b80f5027203f455785c70a5a2e8c4b588a505fa041c62c801307ce098c12983431d06118c163821f057217e415885a30e5204bc06f413980fe005c09c82fd020e316400983e704c60d0c741820d058e17e431481d0827301fc07a809b021e01dc08cc0dd0f66171c6a440dd934a29741d980a71a3a256c4ac89650b962ff45ca883311ca282c06e81588187162c079401780fe005c06184c50ac20fbc2bb81fd099e01dc04940c3818603e40a78a828187005c0bf80f5018605740c2816501fa066417487b312b625645fe88a71cfe2e546468119039252ec7f981b9027227f20aec0c301ea01fc32e876d02ba266c1328a7882bb21a406140938126183c47b810d0359030e00b80f504ee1f3c016c53711ed005e07a807f002e05dc28584c50ac20fbc2bb82e9000a0ea4461897d018607f41ed8f57141634d426789a113b2491c1ff90bf0eee03240ed815d059a13dc32f87070a060a742e5824b0dd1005e07a801701f200b40b242899d36013a016c0fd008a1ecc4ad895917fa229c5ca94bb1fe600b450587b4802f005c2e192e484eb1a5c5ff401781ea01fc32e876d002e266c541816514f229bc132c3db0f662c944ad895912ca018c2e581c5976e2e54419826519cd005e00b80f9029f21a454b401781ea053c0c280fd008a066417487b312b6)))) (q (q (ReplayFast.packedGroup 6 0x7c0128089009e011400b801b0006058c29b80fd0c7e03e40c294230f66256c4b08959166e2e542388c1f024a1efc0138f571a6a17e439881ab0af215f46f484590d1e083c42288bb05e21934204810b0186196475c8096804f25645ca8961166e03e407e8215182234e43f340258006007c3d9895b122a309c5db8537284623dc00b801b004a2b7454b8ad314da2954013863f1e362bac5928ce70642170c2e685cb0dbe1d5c5b185670d8610b45c581df108a22ec178831b0812022c2c58aa9012e111c8bc825f09621b62012c01b003e1ecc4ad8915184e25944198959172a2edc02083a3004a2c92020c95b122a309c4ac8b9512c22cdc5468a5915163bec2388f1b02b1007e00f80fd01f2000c04487b312c22cdc31f8959172a307c02294bb12ca20cc29b94230076088c9e2839d033202c4a228bf507fe09cc580403b800607ec0f8919d08fd009e57f86f30b8604f200fc537003e006c00682230f66256c4ac8915176e229c613803b15ba2b4c31f806f07462f142e185cd0b96159c2168669004e0bbc44181b91d3900ee4b2883312b22e544ad8bb707462f14012cce707b60ffc20085cd0b9622fc33e8840803f088c1278a8d133e2a5c545876d00cd006e29b85d716c6180c47b93010b75005e001808513ed0036183800280174c1c08740058b96173432f88bd2775000e00180050036002c020860d001a0d141a4826f1d0612a2006c017000605dc002801b016a002c2678ba312e624bc4a383ef09fa19c4285800d042613fc0b6802304861aa43998e1b161205142bb825101a2143a006c0050c1a000c0bb801b016a002c2678ba312e2338c1f7800d0aee0bf491087310049003600b800302ee001400d80b50016133c5d18977106625ac4598971115a171c1f784fd0ce2142c1748eb7025e02fc4628c7f01a2192c254823d058221ac01d85128017000c002801b00160d1c071400b80060fbc00b84fd02ee19c4002801b016a232430685771d0a12a4005821309fe090c0cd86a90c8e1ccc12889730196034c497824c801718345d9810d0a6e185c2d44003800a003400d8d23016a000c0ab852d008e0d2c00f803d0c1a002c1ce839f008a0fac17e9221072a04fc86a92748017001400b800d01fa006c69180b50006055c29680470c1a258459b834b003e002c02283eb05fa488408280248017005c002800d022e03f400d8d23016a000c0ab852d008e1acc4b0894712b6229c5fe81850696007c32e82e9237a323405f8e7f0b120c4c0b180d105820a24005404792c22cdc07e80050036005c10881ef03ca1a2404a403b85b2148a006c00500360ecc001834b016a003449d8aae801b0034002801b0766000c1a580b51a46017468e895b12c225942e38bb700fa2cdc41989a51f262c141f5802305fa18340198801004b49d46ff810d041a1a4422c8024801b001400d83b300060d2c05a801712762aca001c00500360d2c00f800d002e14dc00180fd008a348c1cf82e91e0225840648b370c1a15e42b58459088a44bc0f740038076001400d83b30696007c00680171a4634744ad85c3176e25b47bc8dbf0c1a2ecc36f809300061e2493a80c08077001400d834b003e003400b88691521003617e802307d602d46c780f502aa281c3c382070ebe078c0b784b10075001600684c5000a0d24254856102ee19c40368047026d00160068561002e0fbc0d284c5000a133c0fe857705fa133c0bb867100a225c44b5897711ea22b46718b951066511400b84fd0e761f9c98381770ce2131428586ad010e171c2968ff30fae1efc051867d1d6a03643d180ad21921572051c7bf11b21be428a85b30fc602aa043c1370bfe12a460f87a318fd014626781770ce2131400b87c719022e8c10985c30c0614fc09c8086800b00342b0801709fa0fbc39d81a502ee19c4262800512fa34d42bb811d008e0482002c4c502ee005c5db8005160a15dc08e8212801b005c00680f90f7a2a0c00f8d230766256c68e8bb7000a170c5828a970dbe4c4417e865100a22ae42e38231047612bc043c6510c06039c03280ff230207dc71440518f7a005c54180f91a46256c5db8b052622001454b811d003d00ce79b84ed02c219f2006c017024e00cc07e821502ae00340808017022e2fd40cc82fd02ca348c4b08b370bf20f542c48163020e0d0c7c48580806703740938051002e266c53c8a7d1db629cc3d986ad17ea0f744ad896112b22edc4a38b37172a381466f803280a3049c02881510f66256c4b0895912ca2fa45db8947172a20cc7c9808713622abc53182810766511470280a305b2242411a9320810f256c5db8f9312ca20cc4ac8b9512c22cdc4a38bfd0e762fd41d98c81160a187c26680871212337c4278c1f1cd604ea0a8c7b300a2049c4ad800502ba2a340a88c9a82bb256c5db8f9312ca20cc4ac8b9512c22cdc5fe822317ea0ecc6408b050c3e1334043890919be307c09dc78b202501463d980170766049c55989b915ae010432e895b12c225644b28be9176e2ff40028b37172a20cc1408cdf174632045828a9111ca51141ea81370b9e0bf45278051187a20843f382850f42073415e4127802e049c08080fd022e085400f87b317ea00344b081990bf22cdc08e8d3708b207ba093c0dd002e049c0e08a7d14f2000453d8bf507b6047453740878766) (q (ReplayFast.packedGroup 6 0x1f12002c5cd0b96197c028800480af000c2a281f1017901162e38148803f000c8ce82bb00e5005e00f804502c6030c00f804502c603f400b80570211021e09a85c907423eea02bc0030c1a0bec5d98537172234dca11845908c6025c03880571e22112c404808b126a12fc19a828f0fe5015e04490710c7e258459b868b11ce36f2022c057002e007c04380f304f600ce001860d01de2ecc7878d0f1a6e140c20c85e920fe513c228816b235a1294a37401f803e01143588045002e02d400f87b312b62edc01985c72209016600182cf094a25a2019c003002e183400f87b312ca20cc4b0894712b62edc01982cf14b901160018017003e021c02c8015008901e63498a90808b005c306801f016a01143d9895b12c225945db8947106600cc2e38589037500ce03c8017016a017400f8aaf134a2a1c67383a305b22c947ca8033080e170c8458e6a80f3007c02b8017016a2acc2e38078810f011c00b4059803e015c00b80b50f66256c5db92110b8e2a1c5568dfb1565007e02b8017003e021c3d9895b176e01640018bb30a6e508c91680712462023413585c30a6608aa046cca500050166001801f0656015c3d9895b176e343c02c85c304d5021e00f805708961ecc4ad8bb7011a021c001844b1dce126c36f8c5112b5023600185c3233a5244135408780ae007c02f80870f6625844a38a8d14b2317c02c8a8e810f000c00f844b00ae2a443d98b2512b6170c5db8ee719ce1b7c24d401f803e005c02b87b312b62edc90885c3014e02344ad8bb7001a021a053c00301de2d0487d856f032a1074228401f80ae1ecc4ad8bb72422170c00b801f014502966fd8a48814718345d98537021a3dd45b1918904ad021e08f8ce6803f000c00f801d20fe27dc5a090fb16060aec506835d040a071c1ce80a5030e533c040d2bf0f6501e65928a9080af0fb400b404784d2000a022ca3d14ba051c52c403da4fa000a00dc6b10c1a203406f4017803603f407c819900f2006c07c8199008a005c02380f902ae03f4012804f014e25645ca89c71a6a0604398803d011e0156001865105ea1a5c2938f4b03ba1a043cc843f03f20b8c15c810b07f9011e00d8017000628140b1804180ee030a012c69900a9006e00b801b004a010454b80810f661944592895b0b86171c5db8ab919ce1b7c02c8043800628140ff822d0d8e046c3424041804a006c02189b1151a010456b4043804a006c00b865d00860f6c5fa89b9010d010e4cf8a9117ea017435683dd02b1010642487b2804b006c00b802515ba2a5c1418003074627143b6865d129229b40538b2512b625844b285cb0b9a2edc5e18b371066339c502807714aa2aa4021809500820af433e822703aa1f5a020c2d3050a08ba012c01b002e00945468041018a2aba020c1191649009600d8041004a011a02ac00305ea07fc1ad92570d8e203c0bc861d21e21ea40af8cd50d62402447b9218808f000c00b8047150e01540ff86c70d32187497140478006010400d80171292011c012c7b307b6256c4ac8965004a2edc5ca883319ce2f147f989c7024a52ec45f84cd28a9011e00d899f019e2a3c9528a5912c200b459b86f10dde4a440ac404180061db400d80170cba1acc617804700aa1ecc1ed83a312b625940128bb7106643146738bc5134a010202ac01b133e2a1c95285c70a5a044a023c0170d661db400d865d0f66256c4ac8bb7172a3fcc50588e50ece24e4023808719ce015402b8700808f000c38386511a762a1450291b08037006c0238ab9026e505a04ac3d91915011e00d8255002e01f400b865d0f6625844ac8b37172a16d40238647193e271c60f890c808f4db454789b5008d021e1ed804680fb14fc328805a80b3000c29b942316d601f402c84a481032b7457587b312b624ac5db931115ca272c3e287c728ea386c32383770b2a2bea03ec003089a01c4328871100ce126c04b406d800607fc46a4067800652741bf868480c7000c29f83e100b50166001844b1ef20164788405b9a9a000a02cc081097d014617887ec808f2fd43d98b2512b625644b28025176e2e544198ce7138e010645f84cd057900961ed8062803f277c0014017803e022407e863f002e055c07c8045030a1ecc4ad896112b2245459b8b952976307c0cc81b71a6a06ac012913b086207d4013852d024a220c15688ba804f04dc02080bb0bba37a2012c00d011203f43d98959172a34d40d589c717ea18fc4b08b37183e52ec4b2883312b623cc48a8157030a22fc012852d024a10bc44188bb0fae214449982f110321c0c218805b0992036a012c6df026e0104358401f802e007c5648ad3151626b49b98aad17ea1ecc592895b12b2259403185cf0389007e00b801f15ba2ae44e28a97004a2c9436f807b0de6170c2e38aeb026e02ec0f9401f802e007c4d88a8d23322abc1d187b3164a256c4ac896500c6173c5db8b9510660eac7ab8d35288a31241ff401f802e10cc3d9895b122a3bec613802700b204dc00f807b0fde01643d9895b1df6007c36f8041029607ca020c53f11ee096c070875708ca118c9c8810a804f18fc3d98961166e25645ca847112b624545db806f184e3bec00b8a8702b204dc97140258c7e1ecc4ad891506e6344c2e3801f8f66256c48a863f176e01bc4ac8d130f8e44ec1d68a270862197c2a7837a802f) (ReplayFast.packedGroup 6 0x251c59b8b95184e01bc33284c90cfa197c46f807326be507c70e808313920f7c1ee8b5501322b7a039ca6d15ba2baca078ae4809f007c027406b80d601cc0464083810602bc56a406b811a00a46b8807b0036007c1c3806b0a6e0522046c02900f6006c046801f0d6202ec2e183871a25030e00f9418811b007c032c5d701760db2014c01f011a082c06180290a6e0192014c01f011a082c061808d030614fc00f80170bae180c5b1863500524622046c007011a01ce00d801f070e01cc68e8d13050e1ecc4ad8915184e25645ca8961166e0edc05f80c501065062062c01f193502fe00f8e3a80e701cc9c2408d802e022e07680e7019e0984089408394161442003c0170a6e001c032c11b0a6e005c00f802b81a23d040968d8f02a9001e29b80d1000e03b407b93950226019413080828037006c00b80a1227203440158013003e023200dc0bf0036022a05fc537018a007c05f801b1ae2032c0a4810b959a2b245698001159502fe062801b1ae2079c03585370142042a035cd71003e2b4c5658e59017e01aa085c01f002e03440a481ed0f7602ac085891e8293344c3d985c312b60d7c2b340c580f6006e00b853701a2028400d8ceb0d9e195c0ae833d02921af202cc73d1a5900f65578ab900022ac200fc017007a016400f400b9416002a02cc07900b1007e00f803d002e034404880791ce20fac06281be810b034429c87ae800702140014015802a000a0b6d0db000505ae215800282cb126c0014161869e000a0afc4bf000504b6096800282bb0c74001415ba4ae000a0acc5290005055e2208002823f0b14001400d801a047a0aac15b00050546617800282970d3400141498c26000a0a3ca0500050516a488002827f08a4001413d9712000a09dc22d0005027604e80028273157c001413782d6000a09ac865000504be4048002824f091400140e581ca000a092c53d0005046ea118002823345540014113a9a6000a087c6c7000504369b8800282170cb40014105a84a000a081d44b000504064ab800281ff48bc00140fb92aa000a07bd0eb000503c6876800281df402c00140eb801a2132071c00d05e50386078800281bf0bd400140dd8646000a06dc31f0005036600681ea81a70ca400140d185ee000a067c3bd000503061008002816307e400140ad83f6000a052c1ff000502861ad800281230d74001403d807a023e3aa808b8046005a01ec03d002e022c031808f03d100f600b808b011e00f455485851572018e00180ef1e1e14dc050844d286500f60018063011e005c17b808b007a0d741f081a1140a1c6c4328085221e39c401583232816073c1ea839d299a02444bf897d17d22edc3d990c5018102463f480f726ad018e031808a807b000c1b381ff05be00f2047c08b002e000c1f0937b0341022e048801f02ae022c047401f8006025c077801f009a000c1ae8eec803f007c00b40918116025c09b80911eaa0294001809106ba005c17b88651ce2041c162808500560f5401b83230b020e747928b4d14562d647e487450f8502960398091800603bc4fb8b41052e140a045c01700f3000c1ae82f7221e39c4083802b243101ce2e385cb134a297455680c1155e2bf43158158803f000c4fb8b41052e0efc00f406d8a4a18ca022c60304b9006e00181f10605005e0018017068a01b40458387003607fc3639257036a05e40588293012200543a4800280370034056801701160e1c111806d016a02fc00d80a500f21bcc02286b112e225cc4b5846b06ae02ac48b8ce3128e264c5208a450c7e0dcc5eb913b242a14b42188883056e01ca052c00d0006005c0458387015a006c03680cf046e162c08f81971482293c05287bb123202aa056c08b002e0d5c0b1401b80da022c00d8017011602b41c340cf802e022c1c3834500da02e6001853705ea2e4447386af245e231c19e408b80da005c1a2808b0a82000a045c06d002e025c04580c10b0a011c1aa8a5a8117000c04b801705ea0d142e9407390de23a40f585171acd01b600b806d070e0d1405e406d812e022c3588003002e01cc92b86c702f202c4149834503fe06d434f806d049211e405c408b8006005c04b834500e607fc363809d24ae06d40ec80f10096022c31380b080e7005c04b807301970d5c1054097859e000a027c04f012d032629b922c809f013c9fd83590af503162c282031551030e2c481be80cf000c36385371012113416a8066809f013c1ac816280e7005c1a28073017a0e1a060c35514b902f600182f5010a0b1429e8107268e0c8c01b83f50322485c2be858101d60654049847d0316040a039c003002e01cc1ab82cf02c501ce00180bd05ea005c1a282cf01821a6401e925703fe1b1c4aa815f0ca61e240ca81b502f2087480491b900e60d3c63b8c8508f25212060c003002e0b3c0f680ab017a030400b81ed04460d141ab89931482292452283db074618fc2e38a2b0f9223148a787510e9e1d144b882f105de17e42fe87bb19c61dc43eb8459103216042bc8409021a3b5c80440c18006005c16780ab000614fc16782f5068a1ac447b80e104b6009c07d84590f762dbc91740bf86ae292205ec017015b0d1405340ab86ae292a053c0030a6e0bd40b588f7284600ec19180b105c2090410d821d08f5025e536835914a902363588051800603ec62c4045808a))) (q (q (ReplayFast.packedGroup 6 0x6342b28f4901a500160018005011601640018005005e0442002c0010aee007c03e8003800200141b883ef06fa158400184a9004200dc2898017099e0044006863f0a5a171c015815306a618ac57e8035004e19f432f86c30fae217446f842f0bfa25fc4be889f176e22d478481d7016603ac0048c83093900d6008800d15fa18fc1ef89090fae1efc4b889770cfa2364671889f076e06a406a81690b0e02cc09880ea80573fcc3a7897f12fa338c45a80750d15005e006800106fa15841f780370a2618ac57e80210006001429b811b00020034008853706e20fbc1be863f0ac200ac27f80310eee005c2e685cb006a197c2fe8128802f000400684ff06fa15841f787b9002e25c42fc8220806b003400885cd0b9619f432f87d7111617ec01a402b8a6e00aa01bc003000a00f429b811b0076028404d8105227203c40d9919d006e01b201ec0250d61009e17f800c804b0344050809b2272002a010c00d000200141f7837d0c7e1584301853f0116008427f80310eee0f7c1ee8267124225f44878db8800700040028561012e000406883ef00f2024408f8107024a04d4001804d006e04ac2c083d5179e03740d8845901524c9427f4021800200341f786030a7e022c27f80310eee271c133897c800b00040068011008212a41be856107de00942898afd0aee007c1ed83a30c7e001426781530042171c8628209229e25dc3a785fd1066263a010c001001a0fbc2bb801f004a144c020800509520d4c1be85610c560f6c1d1863f004e01a401086df03e6170c104803d229d0086006903b19cd0016000800d002212a41a9837d0ac218ac359857707b60e8c31f853700ca0014104914f178a441c3a785f90bfa25c44bb81a91a6e1f5c48b8ce31066008422c83ff0cce08943474005802200341a9862b15fa0f6c1d1863f0b8617342e585670cbe1b0c216842f12fe25f44c18985122e229c4198b8b012a077c4c78845016e0012020c025007f024405e403da20e1d3c0d385fe804b00040508097004a0fbc1be8223095200f402b8577003e1584013804b02ae00fc02085c30bb2082438680ad05c21cc43a78751047e0a442ff821d201205fc1fa4041804e180c02281f30b7612bc0a18de8807f000400683ef06fa088c0128097095200f42bb801f004e15848a8914f0dbe091a01ec00d0022000426785610aee0f6c1d1863f118a171c29690c505e20bbc104914f12e225dc3a787510bfa23d441980870f7e1f5c3928871004210c406b855d01b2045485f40258142029a00fc001001a1584018877722c1005e000800d0ac213fc3bb8d0a80230004285400d800205da005c0510025001e0b681450021000600b8001004a008a000c01f0002058c084800d0306001c00b80250016006c00f801701a2013c03880cf0182034c097802d094a10d410c402d81a2013c06780c101a604bc29b88f7007e01c48bc84b5281601fc3b2401b81420414027400d803e00040b18041000d002e000801f000e058c2c5819d01e50006006800b003e07b4055801b0002009601680068037001c00f8025070d00063dd800106ae293a006c00d00160d14003801f002e0e1c052809d021e03c40708066801b002c003801f002e00bc1c3400b801a1ecc4b0894712b62edc003802d001600f4988807300361f1a01ec0070a9200b43d98959172a007c70e935f00c200f400087ee807b001c016801f2835002e003802d001a1ecc4b08b37128e256c4958bb7002e0dc400589c515ba4c445728aeb1396344ca3a8121163a017459685cd0245002e0068007005a002c01e8ab280171ecc0068007005a25645ca8e1d26be0184a0f85f9001501864b0894712b62edc56a8ad71bae0fdc9f0400b8a6e001c01687b312b22e544b08b37128e256c5db80171a6e15f422c87891952021456f89b502662cb4005402d803e005c068811d003a30c4388941d01ee03ec08683310f0d006e1ce815a801b006c2a48007001a030c2a48007002e01643d9895b176e23cc2e3852d0b3e337c2c4801f149600b4526405981a214fc1c091170ca61e240a680c701ca1ca402c815901b616bc9ca896280b304fc0b08c6b0595014e383801c805b1d14016404f8a6e046c064403f80e20304078402f814a1a640b58a2d0e520384080401b80361ecc4b08b37000e005c0178aaf15722694a2b92c715622fec34585f908b24b041c08133005900be0178006805b25645ca8961166e2394201802c805f007c00b853700ee00a608d818d0e5203242f480c1020243cc0af401d8ca201f4675941d007e00740b6802f201d006e003800d803e005c08e807d00a61ac2003c00d003e058c084800d0112001c00d88c9002d006e07e8117003e058c1ab87b312b22e544b08b37128e256c4958915002e0dc407c8215260e2fd46098c0d0fce0f54413820d04fa2234815821701a21b3c1a14007800e005c193801f001a058c1ab8060801b013c01480b50036007c00683870f66256c4b08915176e251c59b8c2700b2344c2e38ab3148a2ab45578a5d242a162c6964059803e1fbc37980be801b006c0278029003e0e1c3d9895b12c224545db8947184e00340358a4914c22b24566858b00b2331a035c01701a2445429b863d0291013e0478029803600a403d8d7100d6042c02780811a261ecc0b3895b12c2256448a8bb71256) (ReplayFast.packedGroup 5 0x40058007003615da007c11d0015001e006800900020fbc2b0873b0016037c1d183db1a6a007c4c28833028e12a40078513014203bc003400f98da0022003c0030ca2037c05080430272040a002c0090002003400380b5001e133c2e380170f8a25cc4a383ef003213fc62f80050a25006600680090002001c05a800f099e171c00b87c512e6251c00586510276144c6638731165e037c618860d04de4bdc400833318b1005e001800d0002002c36f8213002e00742bb40178006003400480010016084c328813b0a260b641f780df000e30c437c86fb0dbe02d400784cf0b8e14b48ba897312d625dc4a388a51066005c000800d002200243bd83a3016a11ac1378047068a12a480d809f07fe19f40a0883d09ce168200bc009001a00442e3852d0e621cf439f86d5092247e42d081890941003e004800d0002001c00580df07de0274225851305b2008400b801912862edc011800e802f30c40a2801702c900860008003001a1b7c10981651861001e00680010012002c1f785610e76001c267802122c215dc0128513004f331c4a18941176e2e540068011001200041f7873b0fd2381470a800b0d5a242413c807d09fd00960a58024804300040048007099e0fbc2b0873b0016004e001800d0002084c36f807d003a171c104400780060024006800107de158439d800b00be06742258513000e331c4a18f75009e2edc2e181450f9600b42bb40078002000c006844b0dbe001c109400b80060034004800107de0df431f81a5016a002c01080130a261bcc30688c9006615dc25483a324760d4c30d8c8880430004006800906fa133c034880a8027000c00081a50042002c1cc80df026e14dc0258127029d003e67385768017000c000800d0012002c28982bf034a02d41f7837d0c7e1bcc0238049001e133c2e387c518fa25cc21689471122123a007c003001a0024000800b0a260694306804706fa1bcc1f788c90a6e45e4051857711ee239c2e185bd00261ccc87284fe8017000c00081a5000b008405080df008e001400583f3001d00861f880fe802f41248ce80e10add0026001800109f9000e1f68002800b028405c4003800200340028017099e171c296800906e2000c32e856107de008427f80310eee191c01c8e15188e0b0c2fe85fb12e225cc1ea83dd11ea24bc09287bf0ec21b0435f84a911a2070c249849901c603342ae85870875008600480530005005e00180770012018c29b8028801300040068005000615dc00484cf0b8e082400f87310e0e054401f80550d6100260008577003e000c32887071a76002404987568013000c383804f018207640748ea90ca2)) (q (ReplayFast.packedGroup 3 0x1427f8c5f002a144a002c00f0016037c61880038006001c002800b002a50742528118801f002c0038bb30f1204f2003c00900060004006801107de002c2b0873b000e133c356800f06e2004c10984ff04f2005c28980a1014a056c078839d09721f1c121817112d6338c5ca8c9f0fd206f41ef8364802f003400180010012004c1098007099e0fbc2b0873b004d004e0078007000a002c3288013283a016a009c003016204642a38714801f002400680010ac20fbc00384cf0e76002c2bb801322c1001e001800d001200041f785610e76001c2bb800f042613fc00b851305b2331ca3389450bf2338c8af8d36802f) (ReplayFast.packedGroup 1 0x2c003800101ea003c0014001801a00240008007016a002c1f78577001e133c8ba8973128e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h91 h107 h112 h115 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3263 u123 123) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z3977,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2407 u43 43) u48 48)⟩,⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R Z2589 u122 122)⟩,⟨⟨(R u107 Z504 107),Z3737,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1997 71),Z2776⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2887⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨(R Z947 u115 115),Z4001,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u65 Z1679 65),(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3555,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2690⟩,⟨⟨Z564,Z3786,Z564,Z564⟩,Z1312,(R u112 Z2048 112),Z2794⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,(R u32 Z1484 32),(R Z2297 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4136,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),(R Z2722 u61 61)⟩,⟨⟨Z610,Z3826,Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),(R u121 (R u107 Z2104 107) 121),Z2814⟩,⟨⟨(R u1 Z808 1),Z3935,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R Z2328 u125 125),Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,(R Z1768 u43 43),Z2551⟩,⟨⟨Z450,Z3663,Z450,Z450⟩,⟨Z1202,Z4159,Z1202,Z1202⟩,(R u70 Z1951 70),Z2754⟩,⟨⟨(R u6 Z648 6),Z3862,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1409 91),Z2150,Z2847⟩,⟨⟨Z854,Z3957,Z854,Z854⟩,Z1549,Z2361,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3981,Z896,Z896⟩,Z1640,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,Z2610⟩,⟨⟨(R u107 Z513 107),Z3749,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1271,(R u71 Z2003 71),Z2781⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u44 Z2239 44),Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z4005,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1685 65),(R u112 Z2469 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R Z2694 u115 115)⟩,⟨⟨(R Z577 u108 108),Z3801,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1320 u122 122),Z2060,Z2801⟩,⟨⟨(R u32 Z751 32),Z3921,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,Z2303,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4147 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2730⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,(R u32 Z1387 32),Z2117,Z2819⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,(R Z1795 u115 115),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2758⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,Z1416,(R (R Z2166 u108 108) u122 122),(R Z2857 u115 115)⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,(R u91 Z1572 91),(R u112 Z2366 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3302 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3987,Z905,Z905⟩,(R u1 Z1650 1),(R u112 Z2416 112)⟩,⟨⟨(R u71 Z311 71),Z3522,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z538,Z3763,Z538,Z538⟩,(R Z1291 u58 58),Z2014,Z2785⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2278,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4009,Z978,Z978⟩,Z1701,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),(R Z2698 u115 115)⟩,⟨⟨Z583,Z3808,Z583,Z583⟩,(R u91 Z1353 91),(R u57 Z2074 57),Z2806⟩,⟨⟨(R u112 Z778 112),(R Z3927 u115 115),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1493 32),Z2311,Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z4029,Z1022,Z1022⟩,Z1742,(R u121 Z2519 121)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨(R u32 Z1172 32),Z4151,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,Z2124,Z2824⟩,⟨⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1531 u96 96),Z2348,Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),Z4051,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u44 Z1810 44),Z2570⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1973 7),Z2762⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u107 Z2207 107),Z2863⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,(R u91 Z1578 91),(R u112 Z2371 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3993,Z925,Z925⟩,(R u65 Z1670 65),(R u107 Z2421 107)⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,Z2686⟩,⟨⟨Z548,Z3780,Z548,Z548⟩,(R Z1295 u58 58),(R u112 Z2039 112),Z2790⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2287,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4013,Z989,Z989⟩,Z1715,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3595,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2706⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,(R u91 Z1365 91),(R u121 Z2096 121),Z2810⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2324,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R u32 Z1181 32),(R Z4155 u115 115),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R u44 Z2132 44),Z2836⟩,⟨⟨Z840,Z3951,Z840,Z840⟩,(R u32 Z1537 32),(R u112 Z2357 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),(R Z4057 u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1829,Z2579⟩,⟨⟨Z473,Z3713,Z473,Z473⟩,(R u121 Z1251 121),(R u71 Z1988 71),Z2767⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R (R (R u107 Z2217 107) u108 108) u123 123),(R Z2883 u64 64)⟩,⟨⟨Z880,Z3973,Z880,Z880⟩,(R u32 Z1595 32),Z2382,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3978,Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1841,(R Z2591 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3739,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1260 121),(R u71 Z1999 71),Z2777⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R (R u107 Z2222 107) u123 123),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4002,Z951,Z951⟩,(R u65 Z1681 65),(R u112 Z2463 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3557,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,Z2691⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,(R Z1317 u122 122),Z2049,Z2796⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,(R u32 Z1485 32),(R Z2299 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z1000,Z4020,Z1000,Z1000⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3615,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),(R Z2725 u61 61)⟩,⟨⟨Z613,Z3827,Z613,Z613⟩,(R (R u91 Z1374 91) u123 123),(R u121 (R u107 Z2106 107) 121),Z2815⟩,⟨⟨(R u1 Z809 1),Z3936,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2329,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,(R Z4042 u115 115),Z1041,Z1041⟩,(R u107 Z1774 107),Z2560⟩,⟨⟨Z451,Z3665,Z451,Z451⟩,⟨(R Z1210 u96 96),Z4160,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1952,Z2755⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1410 91),Z2152,(R Z2853 u115 115)⟩,⟨⟨Z856,Z3958,Z856,Z856⟩,Z1550,Z2362,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3296 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3982,Z897,Z897⟩,(R u1 Z1644 1),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1849 u108 108),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3754,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1274,(R u71 Z2004 71),Z2782⟩,⟨⟨(R u7 Z706 7),Z3898,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R u44 Z2243 44),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z4006,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1687,(R u112 Z2471 112)⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R Z2695 u115 115)⟩,⟨⟨(R Z578 u108 108),Z3803,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1321 u122 122),Z2064,Z2802⟩,⟨⟨(R Z761 u48 48),Z3922,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1490,Z2304,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨Z1004,(R Z4026 u115 115),Z1004,Z1004⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨Z1158,Z4148,Z1158,Z1158⟩,(R u6 Z1924 6),Z2736⟩,⟨⟨Z622,Z3832,Z622,Z622⟩,(R u32 Z1388 32),(R u44 Z2119 44),Z2820⟩,⟨⟨(R u65 Z826 65),Z3942,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1528 u96 96),Z2337,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3471,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2759⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R Z2167 u108 108) u122 122),(R Z2858 u115 115)⟩,⟨⟨Z866,Z3966,Z866,Z866⟩,(R u91 Z1573 91),(R u112 Z2367 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3304 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3988,Z911,Z911⟩,(R u1 Z1653 1),(R u112 Z2418 112)⟩,⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3775,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),Z2017,Z2786⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),Z2280,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4010,Z981,Z981⟩,Z1705,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4119,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z584,Z3810,Z584,Z584⟩,(R u91 Z1354 91),(R u57 Z2081 57),Z2807⟩,⟨⟨(R Z786 u96 96),(R Z3928 u115 115),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),Z2313,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4030,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1743,(R u121 Z2522 121)⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R u32 Z1174 32),Z4152,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2745⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1392 32),Z2126,Z2829⟩,⟨⟨(R u65 Z834 65),Z3946,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1533 u96 96),(R Z2351 u48 48),Z3199⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1812,Z2571⟩,⟨⟨Z468,Z3708,Z468,Z468⟩,(R Z1237 u27 27),(R u7 Z1976 7),Z2764⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,(R u107 Z2209 107),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z875,Z3970,Z875,Z875⟩,(R u91 Z1579 91),Z2372,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z926 91),Z3994,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3547,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),Z2687⟩,⟨⟨Z554,Z3782,Z554,Z554⟩,Z1296,(R u112 Z2042 112),Z2791⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2289,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z4014,Z990,Z990⟩,Z1716,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),Z2707⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2098 121),Z2811⟩,⟨⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,(R Z2325 u125 125),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3434,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1749,(R Z2537 u115 115)⟩,⟨⟨Z442,Z3649,Z442,Z442⟩,⟨Z1186,(R Z4156 u115 115),Z1186,Z1186⟩,(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),Z2135,Z2840⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,(R u32 Z1538 32),(R u112 Z2358 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),Z4058,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1831,Z2580⟩,⟨⟨Z474,Z3725,Z474,Z474⟩,(R u121 Z1252 121),(R u71 Z1991 71),Z2768⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R (R u107 Z2218 107) u108 108),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z882,Z3974,Z882,Z882⟩,(R u32 Z1598 32),Z2396,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3979,Z894,Z894⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2410 112)⟩,⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1846 u108 108),(R Z2592 u122 122)⟩,⟨⟨(R u107 Z507 107),Z3742,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1261 121),(R u71 Z2000 71),Z2778⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R u44 Z2237 44),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,(R Z4003 u115 115),Z952,Z952⟩,(R u65 Z1682 65),(R u112 Z2464 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3559,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,Z2692⟩,⟨⟨(R Z575 u108 108),Z3789,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1318 u122 122),(R u112 Z2051 112),Z2797⟩,⟨⟨(R u32 Z742 32),Z3917,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1486,(R Z2301 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z412 65),Z3616,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),(R Z2726 u61 61)⟩,⟨⟨Z616,Z3828,Z616,Z616⟩,Z1375,(R u121 Z2107 121),Z2817⟩,⟨⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3456,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,(R u107 Z1777 107),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,⟨(R Z1213 u96 96),Z4161,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1958,Z2756⟩,⟨⟨(R u6 Z651 6),Z3864,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1411 91),Z2161,(R Z2854 u115 115)⟩,⟨⟨Z858,Z3961,Z858,Z858⟩,(R Z1560 u27 27),Z2363,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3298 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R u1 Z1647 1),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),(R Z4084 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1850 u108 108),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3756,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1275,Z2005,Z2783⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R (R u44 (R Z2248 u43 43) 44) u48 48),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z4007,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,(R u112 Z2475 112)⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,(R Z2696 u115 115)⟩,⟨⟨(R Z579 u108 108),Z3805,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u91 Z1349 91),(R u57 Z2070 57),Z2803⟩,⟨⟨(R u112 Z769 112),Z3925,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1491,Z2306,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z1013,Z4027,Z1013,Z1013⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z425,Z3629,Z425,Z425⟩,⟨Z1163,Z4149,Z1163,Z1163⟩,(R u6 Z1925 6),Z2738⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,Z1389,(R u44 Z2121 44),Z2821⟩,⟨⟨(R u65 Z828 65),Z3943,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1529 u96 96),Z2339,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z460,Z3691,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2760⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R Z2168 u122 122),Z2859⟩,⟨⟨Z868,(R Z3967 u115 115),Z868,Z868⟩,Z1575,(R u112 Z2368 112),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3307 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z919 u27 27),Z3991,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1655 1),(R u107 Z2419 107)⟩,⟨⟨(R u71 Z313 71),Z3539,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1863,Z2684⟩,⟨⟨(R u44 Z543 44),Z3776,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),Z2023,Z2787⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2281,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4011,Z986,Z986⟩,Z1707,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1132,Z4120,Z1132,Z1132⟩,(R Z1902 u69 69),Z2703⟩,⟨⟨Z590,Z3811,Z590,Z590⟩,(R u91 Z1356 91),(R u57 Z2083 57),Z2808⟩,⟨⟨Z792,Z3929,Z792,Z792⟩,(R u32 Z1496 32),Z2317,Z3096⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3415,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1027 u5 5),Z4031,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1744,(R u121 Z2523 121)⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨Z1176,(R Z4153 u115 115),Z1176,Z1176⟩,(R u70 Z1941 70),(R Z2747 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3841,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1393 32),(R u44 Z2128 44),Z2834⟩,⟨⟨(R u65 Z835 65),Z3947,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,(R Z2355 u48 48),Z3200⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3496,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4054,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2573⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1977 7),Z2765⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u107 Z2211 107),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z876,Z3971,Z876,Z876⟩,(R Z1584 u96 96),Z2374,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z929 91),Z3997,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1675 65),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,(R Z1875 u5 5),Z2688⟩,⟨⟨Z556,Z3783,Z556,Z556⟩,Z1306,Z2043,Z2792⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2291,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,Z4015,Z992,Z992⟩,Z1721,Z2488⟩,⟨⟨(R u65 Z403 65),Z3606,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),(R Z4134 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2713⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2100 121),Z2812⟩,⟨⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R Z2326 u125 125),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1752,Z2541⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨Z1193,(R Z4157 u115 115),Z1193,Z1193⟩,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1404 91),(R Z2142 u58 58),Z2841⟩,⟨⟨Z847,Z3955,Z847,Z847⟩,(R u32 Z1543 32),(R u112 Z2359 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4059,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1832,Z2583⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3733,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1993 71),Z2770⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),(R (R (R u107 Z2219 107) u108 108) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z884,Z3975,Z884,Z884⟩,(R u32 Z1601 32),Z2398,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3293 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3980,Z895,Z895⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1847 u108 108),(R Z2593 u122 122)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3746,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1269,(R u71 Z2002 71),Z2780⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R u44 Z2238 44),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,(R Z4004 u115 115),Z956,Z956⟩,(R u65 Z1684 65),(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3560,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2693⟩,⟨⟨(R Z576 u108 108),Z3792,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1319 u122 122),(R u112 Z2054 112),Z2800⟩,⟨⟨(R u32 Z745 32),Z3918,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1487,(R Z2302 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z417,Z3617,Z417,Z417⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,(R u32 Z1386 32),(R u121 Z2109 121),Z2818⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3458,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,(R u107 Z1783 107),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨Z1216,Z4162,Z1216,Z1216⟩,(R u7 Z1962 7),Z2757⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R Z2164 u108 108) u122 122),(R Z2855 u115 115)⟩,⟨⟨Z860,Z3962,Z860,Z860⟩,(R u91 Z1571 91),Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3984,Z902,Z902⟩,(R u1 Z1649 1),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u71 Z310 71),Z3521,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1851 u108 108),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3757,Z527,Z527⟩,Z1277,Z2011,Z2784⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2276,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z4008,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1696,(R u112 Z2477 112)⟩,⟨⟨(R u1 Z376 1),Z3568,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),(R Z4117 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,(R Z2697 u115 115)⟩,⟨⟨Z580,Z3806,Z580,Z580⟩,(R u91 Z1351 91),(R u57 Z2072 57),Z2805⟩,⟨⟨(R u112 Z772 112),Z3926,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1492 32),Z2309,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z4028,Z1019,Z1019⟩,Z1741,(R u57 Z2506 57)⟩,⟨⟨Z428,Z3633,Z428,Z428⟩,⟨(R u32 Z1168 32),Z4150,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),Z2739⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,Z2122,Z2823⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),Z2346,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u44 Z1804 44),Z2568⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1971 7),Z2761⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),(R (R Z2169 u108 108) u122 122),Z2862⟩,⟨⟨Z870,(R Z3968 u115 115),Z870,Z870⟩,Z1576,(R u112 Z2369 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3312 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z924 u27 27),Z3992,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1661,(R u107 Z2420 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,Z2685⟩,⟨⟨(R u44 Z545 44),Z3778,(R u44 Z545 44),(R u44 Z545 44)⟩,(R Z1294 u58 58),(R Z2033 u48 48),Z2788⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2283,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,Z4012,Z987,Z987⟩,Z1710,(R u112 Z2485 112)⟩,⟨⟨(R u65 Z396 65),Z3593,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1903 u69 69),Z2704⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R u91 Z1360 91),(R u121 (R u107 Z2093 107) 121),Z2809⟩,⟨⟨(R u1 Z795 1),Z3930,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),(R Z2323 u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3417,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1031,Z4032,Z1031,Z1031⟩,Z1745,(R u121 Z2531 121)⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨(R u32 Z1178 32),(R Z4154 u115 115),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1944 70),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R u32 Z1394 32),(R u44 Z2130 44),Z2835⟩,⟨⟨(R u65 Z837 65),Z3948,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1536 32),(R u112 Z2356 112),Z3204⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1828,Z2577⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,(R u121 Z1249 121),(R u7 Z1978 7),Z2766⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,(R u107 Z2214 107),(R Z2882 u52 52)⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,(R u32 Z1589 32),Z2380,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z935 91),Z3998,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1676 65),(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3553,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,(R Z4107 u115 115),Z1110,Z1110⟩,Z1880,Z2689⟩,⟨⟨Z559,Z3784,Z559,Z559⟩,Z1307,(R u112 Z2045 112),Z2793⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2294,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4016,Z998,Z998⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,(R (R u91 Z1372 91) u123 123),(R u121 (R u107 Z2102 107) 121),Z2813⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R Z2327 u125 125),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1758,Z2548⟩,⟨⟨Z448,Z3661,Z448,Z448⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1405 91),Z2148,Z2846⟩,⟨⟨Z849,Z3956,Z849,Z849⟩,(R u32 Z1544 32),Z2360,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4060,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1835,(R Z2588 u122 122)⟩,⟨⟨(R u91 Z503 91),Z3735,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1994 71),Z2771⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,(R Z1453 u61 61),(R (R (R u107 Z2220 107) u108 108) u123 123),Z2886⟩,⟨⟨Z886,Z3976,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2404 u43 43) u48 48),(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
