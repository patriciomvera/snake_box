import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826572574827) (lf 286739) (lf 286739)) (node (lf 10847144907794660253730) (lf 3227975) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551833759) (lf 123709622395033)) (node (node (lf 117108525703317) (lf 9445818464107210014928) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 3178861) (lf 11879686315) (lf 11879686315)) (lf 12027736550504854511682) (lf 53332690051161)) (node (node (lf 7969822190145161560200) (lf 17114710206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482931) (lf 125355600674856) (lf 1482931) (lf 1482931)) (lf 6241755205) (lf 134705812644005)) (node (node (lf 123705863938201) (lf 3244315) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719529) (lf 1736788) (lf 106115288719529) (lf 106115288719529)) (lf 134705007206597) (lf 132506789404841))) (node (node (node (lf 13423149193) (lf 110621361578709332567638062) (lf 13423149193) (lf 13423149193)) (node (lf 1035927981531652258) (lf 3211601) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9445602264933327044768) (lf 104576584825608357357961242)) (node (node (lf 47832447049751) (lf 16376414386) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 3391859) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (node (lf 1387139475112755220) (lf 131953475846196) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027448519) (lf 13208364209916567371846)) (node (node (lf 3422904355) (lf 3375401) (lf 3422904355) (lf 3422904355)) (node (lf 9150449853405433594024) (lf 126458870415456) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 12617996333166656897046) (lf 8855486620552901755048))) (node (node (node (lf 5570207763) (lf 140203773452495) (lf 5570207763) (lf 5570207763)) (node (lf 101716168335497) (lf 3359067) (lf 101716168335497) (lf 101716168335497)) (lf 1017924579749298371) (lf 53332555767885)) (node (node (lf 963870386017198226) (lf 141303956283577) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1450033) (lf 3416479) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 2214846487) (lf 3227913) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (lf 12396716465226540220488) (lf 1071984270166999206)) (node (node (lf 55528357404707) (lf 3375413) (lf 55528357404707) (lf 55528357404707)) (node (lf 1581213) (lf 139653412798566) (lf 1581213) (lf 1581213)) (lf 66526963769431) (lf 109412288176132714901618730))) (node (node (node (lf 29139004465171) (lf 13577312605488510795824) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745468587) (lf 3375461) (lf 11745468587) (lf 11745468587)) (lf 125908377215173) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 8255266907) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 123155503644696) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 1318945) (lf 3522835) (lf 1318945) (lf 1318945)) (node (lf 66524279136297) (lf 123158724870216) (lf 66524279136297) (lf 66524279136297)) (lf 6107586627) (lf 62129454227529)) (node (node (lf 125906229469349) (lf 3440961) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070564040734) (lf 119311441764553) (lf 59930565189709)))) (node (node (node (node (lf 1335443) (lf 62129856897103) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3424585) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 9150562459341049888920)) (node (node (lf 954848893111279762) (lf 9445818464106941382832) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686309) (lf 3211631) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 1270064574955225115) (lf 141304358904033) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12282388643) (lf 136350717116456) (lf 12282388643) (lf 12282388643)) (lf 5436465227) (lf 9003074085041039229092)) (node (node (lf 1008894837821505688) (lf 3211553) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 136901614297257) (lf 125358687682646) (lf 136901614297257) (lf 136901614297257)) (lf 990910679573102740) (lf 136905372803301))) (node (node (node (lf 147339658756124) (lf 132507192090831) (lf 147339658756124) (lf 147339658756124)) (node (lf 31339370061863) (lf 3375445) (lf 31339370061863) (lf 31339370061863)) (lf 5570601027) (lf 121510733373595)) (node (node (lf 87421443301523) (lf 16443547861) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 3539315) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48933703852101) (lf 1013430876934635680)) (node (node (lf 6241361941) (lf 3260675) (lf 6241361941) (lf 6241361941)) (node (lf 31339772796951) (lf 105565330604086) (lf 31339772796951) (lf 31339772796951)) (lf 16040714439) (lf 13208364209366475784230)) (node (node (lf 12013838499) (lf 3506473) (lf 12013838499) (lf 12013838499)) (node (lf 1564843) (lf 1835104) (lf 1564843) (lf 1564843)) (lf 119311441649815) (lf 1925227))) (node (node (node (lf 3422773267) (lf 8855513644349823500462) (lf 3422773267) (lf 3422773267)) (node (lf 128105521160357) (lf 3277149) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 12839366271999003951132)) (node (node (lf 18143619768341) (lf 141303956185305) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 3441023) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 15772459235)) (node (node (lf 6375596059) (lf 3195149) (lf 6375596059) (lf 6375596059)) (node (lf 828762948696850582) (lf 119859653066816) (lf 828762948696850582) (lf 828762948696850582)) (lf 132506252353743) (lf 1908841)) (node (node (lf 55528894308389) (lf 3506485) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953493661) (lf 139653681234026) (lf 12953493661) (lf 12953493661)) (lf 66526426882073) (lf 131407411962059))) (node (node (node (lf 46731190542357) (lf 132507192107217) (lf 46731190542357) (lf 46731190542357)) (node (lf 15772000427) (lf 3506533) (lf 15772000427) (lf 15772000427)) (lf 125358554259650) (lf 69825498701855)) (node (node (lf 119309428007063) (lf 69827243532351) (lf 119309428007063) (lf 119309428007063)) (node (lf 864788446912544936) (lf 131951596797976) (lf 864788446912544936) (lf 864788446912544936)) (lf 129206509461699) (lf 13134568226422340206660)) (node (node (lf 35736342732825) (lf 3162391) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023605) (lf 131954818023496) (lf 66524816023605) (lf 66524816023605)) (lf 46734814781461) (lf 57731139051561)) (node (node (lf 1026919682631049378) (lf 3547567) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114341567) (lf 136904298930391) (lf 13429734148749316948012)))) (node (node (node (node (lf 1122313) (lf 69826438324327) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 3162443) (lf 100617059360931) (lf 100617059360931)) (lf 1441187618644951072) (lf 52233044189267)) (node (node (lf 30238247673875) (lf 1007667) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 3375473) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 12986944728738600517664)) (node (node (lf 14698127515) (lf 141303956250817) (lf 14698127515) (lf 14698127515)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 9003074085041038983332)) (node (node (lf 1335331) (lf 3391779) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 136353804124246) (lf 101716973658265) (lf 101716973658265)) (lf 9003002018649834291348) (lf 136904835899561))) (node (node (node (lf 1433759) (lf 132507192058031) (lf 1433759) (lf 1433759)) (node (lf 57727112224777) (lf 3490133) (lf 57727112224777) (lf 57727112224777)) (lf 6644359235) (lf 120960977551514)) (node (node (lf 118208171548823) (lf 2039929) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 3424633) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485861384) (lf 9445746396616225063072)) (node (node (lf 14832345243) (lf 3416479) (lf 14832345243) (lf 14832345243)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (lf 53331750412361) (lf 131407277777095)) (node (node (lf 15235080355) (lf 3244331) (lf 15235080355) (lf 15235080355)) (node (lf 1400987) (lf 131956697071716) (lf 1400987) (lf 1400987)) (lf 118761685827734) (lf 59930565173323))) (node (node (node (lf 12013707411) (lf 1974385) (lf 12013707411) (lf 12013707411)) (node (lf 8560081976655523119240) (lf 3342687) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 123709890928797)) (node (node (lf 18143619751945) (lf 1153058410180968664) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 92369177608216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8560262138234951729288) (lf 15504007363)) (node (node (lf 86441664369572614550798358) (lf 3326221) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558581) (lf 128655746220096) (lf 35737953558581) (lf 35737953558581)) (lf 131956429430990) (lf 57731273498665)) (node (node (lf 10773348927599370608674) (lf 3424567) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356211743) (lf 2031736) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865737) (lf 1071986469458690218))) (node (node (node (lf 10182981046451145187346) (lf 141303419363537) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15771984035) (lf 3424615) (lf 15771984035) (lf 15771984035)) (lf 56629748359235) (lf 69825364451407)) (node (node (lf 119309428007061) (lf 1720444884831944766) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (lf 128656686538946) (lf 13134568226422339960868)) (node (node (lf 10625612834976808796184) (lf 3375385) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953443865) (lf 117661971955796) (lf 35737953443865) (lf 35737953443865)) (lf 12544200349672429731860) (lf 66527500509225)) (node (node (lf 56627600613411) (lf 3490115) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 136903762043033) (lf 130307900350637)))) (node (node (node (node (lf 145140367032329) (lf 69826438324271) (lf 145140367032329) (lf 145140367032329)) (node (lf 819750800968704162) (lf 3293515) (lf 819750800968704162) (lf 819750800968704162)) (lf 12953526449) (lf 51133398278171)) (node (node (lf 47832447000599) (lf 1666398938913718322) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 3482023) (lf 3288719399) (lf 3288719399)) (lf 1035941177416278210) (lf 123709890961617)) (node (node (lf 14698111123) (lf 1157564758855778496) (lf 14698111123) (lf 14698111123)) (node (lf 1387139475112869924) (lf 123157382692916) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 7449731143) (lf 61029808365639)) (node (node (lf 6644080675) (lf 3309861) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184553) (lf 126458467762266) (lf 136902151184553) (lf 136902151184553)) (lf 52232641470487) (lf 132506789159081))) (node (node (node (lf 1204243) (lf 131407411994831) (lf 1204243) (lf 1204243)) (node (lf 89464347826477860678565896) (lf 3424599) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235326147) (lf 53332555817037)) (node (node (lf 118209782145171) (lf 1693419987324829752) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 3539321) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 1286293) (lf 3547567) (lf 1286293) (lf 1286293)) (node (lf 11437260579666835849238) (lf 128655075131446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62127843418185) (lf 131407143526567)) (node (node (lf 1351717) (lf 3211569) (lf 1351717) (lf 1351717)) (node (lf 12013887643) (lf 128658296356966) (lf 12013887643) (lf 12013887643)) (lf 48934106603593) (lf 109412288176133265261609002))) (node (node (node (lf 801725406134829203) (lf 62129856716849) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1400875) (lf 3473761) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 53332690034775)) (node (node (lf 84628054252200188107210760) (lf 1153058409375531192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 109961363914776) (lf 132503030849709) (lf 132503030849709)) (lf 58829040083011) (lf 8634112179769926238370)) (node (node (lf 10671579287) (lf 3260687) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558569) (lf 139650862661696) (lf 35737953558569) (lf 35737953558569)) (lf 5704933395) (lf 66527500755017)) (node (node (lf 125905692565667) (lf 3277119) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672815) (lf 53332287234073) (lf 1941613))) (node (node (node (lf 117108257235091) (lf 141303419347153) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 3309929) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 17181958382) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 116559507521576) (lf 3691405347) (lf 3691405347)) (lf 7315497035) (lf 125909316706469)) (node (node (lf 106113677910169) (lf 3490073) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 126458065109076) (lf 106115288719541) (lf 106115288719541)) (lf 121510599237829) (lf 128108608659657)) (node (node (lf 56628003266595) (lf 3293509) (lf 56628003266595) (lf 56628003266595)) (lf 17114325175) (lf 136903762026697) (lf 130307833233580))))) (node (node (node (node (node (lf 548883) (lf 62129856929871) (lf 548883) (lf 548883)) (node (lf 10847144912193109418018) (lf 3342663) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9371810785588483047582) (lf 136904298930329)) (node (node (lf 117110136316053) (lf 9445818464107210014896) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611234469) (lf 3195245) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 1269787) (lf 141304358969585) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 126455112319016) (lf 12148170915) (lf 12148170915)) (lf 7315497029) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 3277083) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288719513) (lf 139652204838996) (lf 106115288719513) (lf 106115288719513)) (lf 121510330671253) (lf 136904835915977))) (node (node (node (lf 368669) (lf 110621361574202983892762670) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3244369) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 104576584825608357357895706)) (node (node (lf 10256632915856673923090) (lf 16712114405) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228243495) (lf 3424627) (lf 4228243495) (lf 4228243495)) (lf 57729259987013) (lf 141302345474209)) (node (node (lf 6241361947) (lf 3195139) (lf 6241361947) (lf 6241361947)) (node (lf 16443187381) (lf 136351522422836) (lf 16443187381) (lf 16443187381)) (lf 16040730831) (lf 13208364209916567371814)) (node (node (lf 87650737709102135901454371) (lf 3408169) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9150449853405433594008) (lf 128657893703776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 12617969311018801217558) (lf 9150634525732254580904))) (node (node (node (lf 1812127763) (lf 140203773452463) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160359) (lf 3391835) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 53332555767837)) (node (node (lf 963870386419859607) (lf 136905641238745) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 35737416622121) (lf 3359103) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 7181459523)) (node (node (lf 4228128799) (lf 3293449) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (lf 12396716473473078771788) (lf 1044962122311188646)) (node (node (lf 55528894275619) (lf 3391797) (lf 55528894275619) (lf 55528894275619)) (node (lf 1482925) (lf 131957099724906) (lf 1482925) (lf 1482925)) (lf 53332287348761) (lf 131407546245323))) (node (node (node (lf 46731190509587) (lf 13577312605488242360368) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361732267) (lf 3391845) (lf 129204361732267) (lf 129204361732267)) (lf 116561655931074) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 1702429936633856090) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 125354526933016) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 35736342749209) (lf 3195157) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279136281) (lf 125357748158536) (lf 66524279136281) (lf 66524279136281)) (lf 6107586579) (lf 62129454227497)) (node (node (lf 125906229502117) (lf 3473729) (lf 125906229502117) (lf 125906229502117)) (lf 12953575607) (lf 136903762043093) (lf 59930565189677)))) (node (node (node (node (lf 1597587) (lf 62129856897071) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 3457353) (lf 100617059377319) (lf 100617059377319)) (lf 1441187619047669808) (lf 9150593986187843141784)) (node (node (lf 954862087519248530) (lf 9445818463007429755056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1450157) (lf 3285391) (lf 1450157) (lf 1450157)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 10671595675) (lf 141304358904001) (lf 10671595675) (lf 10671595675)) (node (lf 12282388627) (lf 1376296) (lf 12282388627) (lf 12282388627)) (lf 5436465223) (lf 8707908163813707907236)) (node (node (lf 1008911880453079196) (lf 3244321) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 136901614297241) (lf 126458199326806) (lf 136901614297241) (lf 136901614297241)) (lf 1098999269854716052) (lf 132506789388489))) (node (node (node (lf 1417373) (lf 132507192090799) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 3391829) (lf 57727649128487) (lf 57727649128487)) (lf 6644342851) (lf 14765744330)) (node (node (lf 100615582834835) (lf 16443547829) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 3252619) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877828) (lf 1153045214430691488)) (node (node (lf 10805813403) (lf 3293443) (lf 10805813403) (lf 10805813403)) (node (lf 34638307680295) (lf 109963377180726) (lf 34638307680295) (lf 34638307680295)) (lf 1071971074416656582) (lf 131407277777123)) (node (node (lf 15235063971) (lf 3522857) (lf 15235063971) (lf 15235063971)) (node (lf 1564827) (lf 139653010145376) (lf 1564827) (lf 1564827)) (lf 14497276102) (lf 67627415085163))) (node (node (node (lf 82814444134824463330082835) (lf 9372026984762365821102) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716705222793) (lf 3342685) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 123709890978005)) (node (node (lf 13745439023113) (lf 141303956185273) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 3473791) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 15369789635)) (node (node (lf 4228112407) (lf 3244301) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 123158187999296) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353737) (lf 62129454243941)) (node (node (lf 55528894341157) (lf 3522869) (lf 55528894341157) (lf 55528894341157)) (node (lf 105565197271196) (lf 136355548954736) (lf 105565197271196) (lf 105565197271196)) (lf 53332287332425) (lf 131407411962027))) (node (node (node (lf 46732801155093) (lf 132507192107185) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452195) (lf 3539301) (lf 11745452195) (lf 11745452195)) (lf 125358554284229) (lf 52232909938767)) (node (node (lf 88520954912905) (lf 69826438225983) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080961229026328744) (lf 136349643374616) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 129207314800843) (lf 13134568226422340206628)) (node (node (lf 53328528777241) (lf 3211543) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339638497305) (lf 136352864600136) (lf 31339638497305) (lf 31339638497305)) (lf 48933972254741) (lf 66528037642313)) (node (node (lf 1026919682631073957) (lf 3359043) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691372719) (lf 123709622509721) (lf 13429720636300764741676)))) (node (node (node (node (lf 40134926082057) (lf 61030076833871) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 3195211) (lf 127005338427555) (lf 127005338427555)) (lf 17248559295) (lf 52233044189259)) (node (node (lf 47830433718291) (lf 811091) (lf 47830433718291) (lf 47830433718291)) (node (lf 1941677) (lf 3408241) (lf 1941677) (lf 1941677)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 10671579283) (lf 141303956119745) (lf 10671579283) (lf 10671579283)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (lf 6375989323) (lf 1892455)) (node (node (lf 2617548835) (lf 3178789) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280873) (lf 1753174) (lf 136901614280873) (lf 136901614280873)) (lf 1761367) (lf 128108474212521))) (node (node (node (lf 1695903) (lf 140203907735759) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582308) (lf 3539285) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97322144410151951708749891) (lf 14698496154)) (node (node (lf 118209782161559) (lf 206716307046488) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 1859683)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947558) (lf 123157516910646) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62127843434569) (lf 131407277777063)) (node (node (lf 12013887651) (lf 3309867) (lf 12013887651) (lf 12013887651)) (node (lf 12819259563) (lf 136354743648356) (lf 12819259563) (lf 12819259563)) (lf 14430027926) (lf 61030076801099))) (node (node (node (lf 10403111059) (lf 62129856946281) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 3375457) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 123160135155868)) (node (node (lf 48930482233365) (lf 1153058410180968632) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124826914795126824) (lf 98966247473176) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8560262142083443769480) (lf 15504007331)) (node (node (lf 10805829787) (lf 3162383) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 131954281152576) (lf 31339772813353) (lf 31339772813353)) (lf 5839167571) (lf 66528037642343)) (node (node (lf 95119098552483) (lf 3473719) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956087) (lf 139654620758136) (lf 69823350956087) (lf 69823350956087)) (lf 48933972287513) (lf 1071986469458493610))) (node (node (node (lf 10182981059645553156114) (lf 141303419363505) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1053937981860438178) (lf 3457383) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 101715631349897) (lf 1720444884026638398) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (lf 128657491869899) (lf 130307766132963)) (node (node (lf 10625756950164884652056) (lf 3408153) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 66524816023593) (lf 119860995244116) (lf 66524816023593) (lf 66524816023593)) (lf 12544182333624451366932) (lf 108807751488355205353373736)) (node (node (lf 30239724216359) (lf 3178821) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117023) (lf 123709622493385) (lf 132507057823917)))) (node (node (node (node (lf 110512261243017) (lf 69826438291535) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583082487970) (lf 3342667) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 17248559289) (lf 67626206978123)) (node (node (lf 30238650327059) (lf 2007267) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 3506545) (lf 4228259887) (lf 4228259887)) (lf 1035945575865450695) (lf 141302345474265)) (node (node (lf 981871590655615122) (lf 1157564758318907584) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387139475112869908) (lf 125356405981236) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 7449862223) (lf 61029808365607)) (node (node (lf 2886000675) (lf 3162407) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184537) (lf 1785946) (lf 136902151184537) (lf 136902151184537)) (lf 47834326425623) (lf 136904835670185))) (node (node (node (lf 1543675923) (lf 131407411994799) (lf 1543675923) (lf 1543675923)) (node (lf 101716168335525) (lf 3473751) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 118209782210711) (lf 1693419987324829752) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 3187075) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 6778806307)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (lf 62128917192781) (lf 127008828350631)) (node (node (lf 29139809902627) (lf 3244337) (lf 29139809902627) (lf 29139809902627)) (node (lf 104465551409306) (lf 131956831289446) (lf 104465551409306) (lf 104465551409306)) (lf 66526426882133) (lf 109411845445267746617638954))) (node (node (node (lf 1220629) (lf 13577312605488510992464) (lf 1220629) (lf 1220629)) (node (lf 25841543503907) (lf 3490145) (lf 25841543503907) (lf 25841543503907)) (lf 117111478853827) (lf 53332690034767)) (node (node (lf 84628054252200188107194376) (lf 9445854496202495295672) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 116558433779736) (lf 106114751783081) (lf 106114751783081)) (lf 58829979623499) (lf 1876069)) (node (node (lf 12819095707) (lf 3293455) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558553) (lf 116561655005256) (lf 35737953558553) (lf 35737953558553)) (lf 6107619411) (lf 66527500754985)) (node (node (lf 125906229436579) (lf 3350935) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672799) (lf 66526963769369) (lf 62129722712165))) (node (node (node (lf 117108525670547) (lf 141303419347121) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703013) (lf 3391851) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 140754603065534) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 117659019165736) (lf 3691405331) (lf 3691405331)) (lf 5436448837) (lf 134706081112293)) (node (node (lf 123705863954585) (lf 3522841) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107974313) (lf 128657088397396) (lf 101717107974313) (lf 101717107974313)) (lf 134705007239381) (lf 128108608659625)) (node (node (lf 56628540137507) (lf 3342661) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 119311307448473) (lf 131957302001836))))) (node (node (node (node (node (lf 548899) (lf 62129856929839) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 3375433) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 8892402629997261095088) (lf 117110136348821) (lf 117110136348821)) (node (lf 1417387) (lf 3309933) (lf 1417387) (lf 1417387)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 50029859659795) (lf 141304358969569) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170899) (lf 128654135607336) (lf 12148170899) (lf 12148170899)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 123708011454617) (lf 3522847) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184567) (lf 119861129461846) (lf 136902151184567) (lf 136902151184567)) (lf 134705007206549) (lf 136904835915945))) (node (node (node (lf 630813) (lf 132507192090855) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 3342673) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 104576584816600607743361050)) (node (node (lf 10256777031044749778962) (lf 16712114389) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449468967) (lf 3473779) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 141302345375905)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (node (lf 9002839869819446395028) (lf 1474612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 13893198023) (lf 13208337187768711561254)) (node (node (lf 11208532131) (lf 3424553) (lf 11208532131) (lf 11208532131)) (node (lf 9150449853405299277976) (lf 131956428636256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12617996333166656798742) (lf 9150666052579047833768))) (node (node (node (lf 3422740499) (lf 9372026984762366017742) (lf 3422740499) (lf 3422740499)) (node (lf 101716705222821) (lf 3178845) (lf 101716705222821) (lf 101716705222821)) (lf 46734143692867) (lf 12839366271999406604316)) (node (node (lf 963870386419851410) (lf 136905641238713) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 62125695688745) (lf 3383707) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 7181459491)) (node (node (lf 6375612447) (lf 3326217) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552530086) (lf 116561118134336) (lf 855785096552530086) (lf 855785096552530086)) (lf 123709085573321) (lf 1071984270166769830)) (node (node (lf 29140078370853) (lf 3424565) (lf 29140078370853) (lf 29140078370853)) (node (lf 1482909) (lf 136355146301546) (lf 1482909) (lf 1482909)) (lf 66526426882121) (lf 130307900334251))) (node (node (node (lf 46732801122323) (lf 13577312604388730732592) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234467) (lf 3424613) (lf 11611234467) (lf 11611234467)) (lf 125357748953282) (lf 53332690001951)) (node (node (lf 101715094462601) (lf 2089087) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 126454038577176) (lf 132504104607917) (lf 132504104607917)) (lf 12175328519692063703115) (lf 57731139018789)) (node (node (lf 53328528793625) (lf 3227925) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953542185) (lf 126457259802696) (lf 35737953542185) (lf 35737953542185)) (lf 102157552558725185994768402) (lf 66527500738633)) (node (node (lf 810742502202319010) (lf 3506497) (lf 810742502202319010) (lf 810742502202319010)) (lf 12953575599) (lf 119311441764505) (lf 62129722662989)))) (node (node (node (node (lf 1597603) (lf 69826572574799) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 3490121) (lf 127005338443943) (lf 127005338443943)) (lf 1441187619047669792) (lf 9150593986187708924056)) (node (node (lf 954862087519273109) (lf 1007715) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906250925) (lf 3309935) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 12986944728738600517712)) (node (node (lf 120407194837147) (lf 141304358772929) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 139649252048936) (lf 1466531) (lf 1466531)) (lf 6376005711) (lf 9003056068993060733092)) (node (node (lf 1008911880453079192) (lf 3277089) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288703129) (lf 128657222615126) (lf 106115288703129) (lf 106115288703129)) (lf 1098997070629994644) (lf 132506789388457))) (node (node (node (lf 1409180) (lf 140203907735783) (lf 1409180) (lf 1409180)) (node (lf 31339370061861) (lf 3424597) (lf 31339370061861) (lf 31339370061861)) (lf 5033746499) (lf 14765744282)) (node (node (lf 118207768879251) (lf 16443416757) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 3375481) (lf 11879702695) (lf 11879702695)) (lf 99135754527523827993837576) (lf 1153045214430625952)) (node (node (lf 10537361557) (lf 3326211) (lf 10537361557) (lf 10537361557)) (node (lf 34638307680279) (lf 116560447045686) (lf 34638307680279) (lf 34638307680279)) (lf 1712209) (lf 128108608643271)) (node (node (lf 11476983971) (lf 3162411) (lf 11476983971) (lf 11476983971)) (node (lf 1466539) (lf 126459138850916) (lf 1466539) (lf 1466539)) (lf 14497276054) (lf 61030211084363))) (node (node (node (lf 10134659219) (lf 9372026984762097385646) (lf 10134659219) (lf 10134659219)) (node (lf 6789194545579406164104) (lf 3277151) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 31337759301653) (lf 141303956054201) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446957) (lf 3506559) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 15369789603)) (node (node (lf 6375596055) (lf 3260685) (lf 6375596055) (lf 6375596055)) (node (lf 855784546461073558) (lf 125357211287616) (lf 855784546461073558) (lf 855784546461073558)) (lf 123159329751240) (lf 66527500755045)) (node (node (lf 10773132750418941878306) (lf 3359031) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564735) (lf 1966192) (lf 1564735) (lf 1564735)) (lf 66526963769429) (lf 131407411765419))) (node (node (node (lf 46732801187861) (lf 141303419363561) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 3359079) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 69825364451415)) (node (node (lf 101715631349909) (lf 1720444884832075870) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564880044) (lf 1245208) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 129207314768067) (lf 13134550210374361710628)) (node (node (lf 53330676293661) (lf 3227927) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279119913) (lf 1638472) (lf 66524279119913) (lf 66524279119913)) (lf 51132995510293) (lf 66528037642281)) (node (node (lf 1368103) (lf 3391811) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 136903762043081) (lf 132507057873125)))) (node (node (node (node (lf 145138219417609) (lf 61030076833839) (lf 145138219417609) (lf 145138219417609)) (node (lf 127005875298467) (lf 3244363) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 67626341212251)) (node (node (lf 30238650343447) (lf 811059) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 3441009) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 12986944728738332016672)) (node (node (lf 120407194820755) (lf 141303419248833) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (lf 7449731147) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3195173) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (lf 52232775721031) (lf 136905372803273))) (node (node (node (lf 1695919) (lf 140203907735727) (lf 1695919) (lf 1695919)) (node (lf 89464347826474012186542088) (lf 3359063) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 1810525)) (node (node (lf 100615985488019) (lf 206716307046456) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 3473785) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 1319069) (lf 3482023) (lf 1319069) (lf 1319069)) (node (lf 11437260579666835947542) (lf 125356540198966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192783) (lf 128108608413863)) (node (node (lf 15235113123) (lf 3457327) (lf 15235113123) (lf 15235113123)) (node (lf 12819259547) (lf 1867876) (lf 12819259547) (lf 12819259547)) (lf 1777753) (lf 67627415068715))) (node (node (node (lf 12013723795) (lf 62129856946257) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123400) (lf 3408225) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 121510666338460)) (node (node (lf 84628054252200188107210772) (lf 1153058410180837560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124835161333661736) (lf 100065759117336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8560262142083443753096) (lf 15772442819)) (node (node (lf 10805829783) (lf 3211535) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 136352327729216) (lf 31339772813337) (lf 31339772813337)) (lf 6107603027) (lf 62129454243913)) (node (node (lf 125905424130211) (lf 3506487) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823350956079) (lf 2080894) (lf 69823350956079) (lf 69823350956079)) (lf 66526426865689) (lf 1062978719843958954))) (node (node (node (lf 86321931657363) (lf 141303419347177) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 3506535) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 69825364418639)) (node (node (lf 119309428072601) (lf 14093884496544365527102) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557187619) (lf 105564391079976) (lf 3557187619) (lf 3557187619)) (lf 5436448843) (lf 128108474425541)) (node (node (lf 10625756967207516225564) (lf 3424537) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 66524816023577) (lf 123159530176596) (lf 66524816023577) (lf 66524816023577)) (lf 12544200348022960848916) (lf 132506789404901)) (node (node (lf 56628003282983) (lf 3195205) (lf 56628003282983) (lf 56628003282983)) (lf 12819292335) (lf 136904298930389) (lf 131957302051044)))) (node (node (node (node (lf 11275534473) (lf 69826438291503) (lf 11275534473) (lf 11275534473)) (node (lf 1035927981128999074) (lf 3490127) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 17248559281) (lf 104576584825608357357961290)) (node (node (lf 47830836371475) (lf 2007219) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 3539313) (lf 7449485359) (lf 7449485359)) (lf 1035945575865442498) (lf 123709890961569)) (node (node (lf 1286173) (lf 1157561459784024256) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100949364644900102929465414) (lf 56631493189671)) (node (node (lf 3422871587) (lf 3227943) (lf 3422871587) (lf 3422871587)) (node (lf 136901614182553) (lf 139652607492186) (lf 136901614182553) (lf 136901614182553)) (lf 52232641372183) (lf 9150666052579048063176))) (node (node (node (lf 1812111379) (lf 140203773485263) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402149) (lf 3490135) (lf 128104447402149) (lf 128104447402149)) (lf 15235342531) (lf 51133398294605)) (node (node (lf 819742003801809042) (lf 141303956283625) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040583343) (lf 3219847) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 7181492323)) (node (node (lf 1810589) (lf 3178761) (lf 1810589) (lf 1810589)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192777) (lf 131407143297191)) (node (node (lf 55528088969251) (lf 3309873) (lf 55528088969251) (lf 55528088969251)) (node (lf 1581237) (lf 136354877866086) (lf 1581237) (lf 1581237)) (lf 48934106603545) (lf 109412288176133265261412394))) (node (node (node (lf 29138736029715) (lf 13577312605488510992432) (lf 29138736029715) (lf 29138736029715)) (node (lf 1342097980676988962) (lf 3514795) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907571876035) (lf 69825498701915)) (node (node (lf 88520954929301) (lf 8523833451) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 117657945423896) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 59930430972003)) (node (node (lf 12819095703) (lf 3326223) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023607) (lf 117661166649416) (lf 66524816023607) (lf 66524816023607)) (lf 5839151171) (lf 57731273269289)) (node (node (lf 99517413531813) (lf 3375425) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893667069982) (lf 66526426767385) (lf 62129722712141))) (node (node (node (lf 117110136283283) (lf 141303419314385) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315267629) (lf 3441003) (lf 7315267629) (lf 7315267629)) (lf 12027664488512367419458) (lf 105785658228184424395685918)) (node (node (lf 7969822186296669536392) (lf 17181958334) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11289650596080848748562) (lf 119858042454056) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 123708011454623) (lf 3162395) (lf 123708011454623) (lf 123708011454623)) (node (lf 101717107974297) (lf 131955623329876) (lf 101717107974297) (lf 101717107974297)) (lf 121510599237781) (lf 136905372803303)) (node (node (lf 56628540203047) (lf 3162439) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 136903762026649) (lf 1957999))))) (node (node (node (node (node (lf 141841429446674) (lf 69826572574823) (lf 141841429446674) (lf 141841429446674)) (node (lf 100616656707747) (lf 3408201) (lf 100616656707747) (lf 100616656707747)) (lf 35738356228129) (lf 8265118743802991411352)) (node (node (lf 810733705035423890) (lf 9445818464107209818288) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218155) (lf 3342701) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 53332690018385)) (node (node (lf 1270031589472165906) (lf 141304358969537) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1499315) (lf 131952670539816) (lf 1499315) (lf 1499315)) (lf 1695823) (lf 9003074085041039229124)) (node (node (lf 864779649745649816) (lf 3178785) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 101717107875993) (lf 123159664394326) (lf 101717107875993) (lf 101717107875993)) (lf 1098999269854716100) (lf 128108608430249))) (node (node (node (lf 630829) (lf 140203907735787) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 3227987) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 104576584825607806998102042)) (node (node (lf 10256777044239291965458) (lf 16712114357) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7449600047) (lf 3506547) (lf 7449600047) (lf 7449600047)) (lf 44535120453641) (lf 1153045214430691536)) (node (node (lf 6241394717) (lf 3227907) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 13208364209916567142438)) (node (node (lf 11476967587) (lf 3457321) (lf 11476967587) (lf 11476967587)) (node (lf 1564851) (lf 136354475212896) (lf 1564851) (lf 1564851)) (lf 12617996332616565440534) (lf 9150666052578913616040))) (node (node (node (lf 5570224147) (lf 9372026984762366017710) (lf 5570224147) (lf 5570224147)) (node (lf 101716168319113) (lf 3195229) (lf 101716168319113) (lf 101716168319113)) (lf 55530236715075) (lf 12839352759550854397980)) (node (node (lf 1253401) (lf 136905641107641) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 3408255) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 15504023779)) (node (node (lf 4228112411) (lf 3178765) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552530070) (lf 117660629778496) (lf 855785096552530070) (lf 855785096552530070)) (lf 132505178595529) (lf 1071983720075411622)) (node (node (lf 55528357437477) (lf 3473717) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953493677) (lf 1917034) (lf 12953493677) (lf 12953493677)) (lf 48934106505241) (lf 130307900137643))) (node (node (node (lf 29139004497941) (lf 141303419363565) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204227498147) (lf 3457381) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276696404162) (lf 69825498701903)) (node (node (lf 119307280507017) (lf 69827243663455) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 128653061865496) (lf 132504104607913) (lf 132504104607913)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 53330676293663) (lf 3277077) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953542169) (lf 128656283091016) (lf 35737953542169) (lf 35737953542169)) (lf 1744981) (lf 66527500738601)) (node (node (lf 1026915284316102818) (lf 3522881) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12953575583) (lf 123709622509769) (lf 62129722662957)))) (node (node (node (node (lf 13020446866) (lf 69826572574767) (lf 13020446866) (lf 13020446866)) (node (lf 127005875314855) (lf 3539273) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238511067168) (lf 1794139)) (node (node (lf 1237015) (lf 1007699) (lf 1237015) (lf 1237015)) (node (lf 1417381) (lf 3342703) (lf 1417381) (lf 1417381)) (lf 118211393151171) (lf 106389051217826615441096736)) (node (node (lf 10537361555) (lf 141303956250849) (lf 10537361555) (lf 10537361555)) (node (lf 1466515) (lf 100067638165556) (lf 1466515) (lf 1466515)) (lf 7449747535) (lf 9003074083391570215076)) (node (node (lf 1008911880453062808) (lf 3359011) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 136902151184565) (lf 131955757547606) (lf 136902151184565) (lf 136902151184565)) (lf 1098999269653250196) (lf 136904835899593))) (node (node (node (lf 148439304618014) (lf 132507192058063) (lf 148439304618014) (lf 148439304618014)) (node (lf 57727649128485) (lf 3473749) (lf 57727649128485) (lf 57727649128485)) (lf 5570617411) (lf 120960977551514)) (node (node (lf 100615985504407) (lf 1117027413064843444) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 3408249) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485877768) (lf 1153045214162190496)) (node (node (lf 1286299) (lf 3350935) (lf 1286299) (lf 1286299)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (lf 53331750412365) (lf 128108608643239)) (node (node (lf 12013854883) (lf 3195179) (lf 12013854883) (lf 12013854883)) (node (lf 1466523) (lf 128658162139236) (lf 1466523) (lf 1466523)) (lf 118761685827734) (lf 61030211084331))) (node (node (node (lf 10403094675) (lf 9372022478413690945710) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123428) (lf 3318163) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 48930482233367) (lf 136904835801273) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446953) (lf 3539327) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 15772475619)) (node (node (lf 6375858207) (lf 3293453) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 126456722931776) (lf 1515577) (lf 1515577)) (lf 131955422773448) (lf 57731273498697)) (node (node (lf 10773348923201055662114) (lf 3408183) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356211759) (lf 139654083887216) (lf 35738356211759) (lf 35738356211759)) (lf 53332287332377) (lf 1071986469458690250))) (node (node (node (lf 10182836931263069331474) (lf 132507192074449) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15772016811) (lf 3408231) (lf 15772016811) (lf 15772016811)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 101715094446217) (lf 1720444884832075838) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080969475564863656) (lf 139648178307096) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 119860593516738) (lf 13134568224772871192612)) (node (node (lf 53330676293657) (lf 3277079) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279119897) (lf 139651399532616) (lf 66524279119897) (lf 66524279119897)) (lf 12544200349672429731908) (lf 62129453998121)) (node (node (lf 30239321546787) (lf 3457347) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 119311441666201) (lf 132507057873069)))) (node (node (node (node (lf 145140366901257) (lf 69826438324303) (lf 145140366901257) (lf 145140366901257)) (node (lf 127005875364007) (lf 3260747) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 51133398278219)) (node (node (lf 47830836387863) (lf 679987) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 3457393) (lf 3288719403) (lf 3288719403)) (lf 963883583378350274) (lf 12986944727638820388896)) (node (node (lf 14698143899) (lf 1157564758855909568) (lf 14698143899) (lf 14698143899)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 57731273252903)) (node (node (lf 3422855203) (lf 3227941) (lf 3422855203) (lf 3422855203)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 52232641470535) (lf 136905372803241))) (node (node (node (lf 13825851550) (lf 140203773485287) (lf 13825851550) (lf 13825851550)) (node (lf 89464347826477860678582280) (lf 3408215) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 53332555817045)) (node (node (lf 118208171532435) (lf 206716306915384) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 3506553) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 7181475939)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (node (lf 11437233557518980268054) (lf 126456051843126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 53331750395977) (lf 131407143526599)) (node (node (lf 8338730055520019054755) (lf 3178801) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819194011) (lf 139653278580836) (lf 12819194011) (lf 12819194011)) (lf 53332287348821) (lf 109412288176133265261609034))) (node (node (node (lf 12013756563) (lf 62129856946225) (lf 12013756563) (lf 12013756563)) (node (lf 8560118009301034107016) (lf 3440993) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 123160135106716)) (node (node (lf 84628054252196339615170568) (lf 1121530463204868280) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 15772442787)) (node (node (lf 12819112095) (lf 3244303) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 1572928) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 62129454243881)) (node (node (lf 99517413499043) (lf 3522871) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 66526963769417) (lf 1071985919098699946))) (node (node (node (lf 99516071190675) (lf 132507057856721) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 3539303) (lf 3288703019) (lf 3288703019)) (lf 56630687899719) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 141304358887615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 109962437656616) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 130307497681093)) (node (node (lf 123705863954589) (lf 3473689) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524279021593) (lf 125358553464916) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429617172) (lf 136904835916005)) (node (node (lf 56628540153895) (lf 3227973) (lf 56628540153895) (lf 56628540153895)) (lf 12819292319) (lf 123709622493337) (lf 131957302050988)))) (node (node (node (node (lf 13423018121) (lf 110620845065368920025317422) (lf 13423018121) (lf 13423018121)) (node (lf 1035927981531660455) (lf 3178833) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 17248559265) (lf 104575551798932480008470554)) (node (node (lf 47832446984211) (lf 1859763) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 3359091) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 141302345474257)) (node (node (lf 2214830107) (lf 3162371) (lf 2214830107) (lf 2214830107)) (node (lf 1387137825643986964) (lf 128654940913716) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448523) (lf 61029808136231)) (node (node (lf 6644097059) (lf 3309863) (lf 6644097059) (lf 6644097059)) (node (lf 7084382990303170461848) (lf 125359358771296) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12617996333166656897094) (lf 9150666052579048063144))) (node (node (node (lf 3422724115) (lf 140203773485231) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222823) (lf 3539287) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 51133398294557)) (node (node (lf 963857191877664914) (lf 141303956283609) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8781505959783715651750) (lf 3342715) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 6913024067)) (node (node (lf 1302559) (lf 3211529) (lf 1302559) (lf 1302559)) (node (lf 105015777091735) (lf 1490998) (lf 105015777091735) (lf 105015777091735)) (lf 12396644407632502292552) (lf 1071984270166999238)) (node (node (lf 29140078338083) (lf 3195187) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581229) (lf 1884262) (lf 1581229) (lf 1581229)) (lf 53332287348809) (lf 109412288167125515646877738))) (node (node (node (lf 46730922074131) (lf 111225344864161882050265136) (lf 46730922074131) (lf 46730922074131)) (node (lf 1342130966160048171) (lf 3539297) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 8523833435) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607919) (lf 119856968712216) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 57731139264549)) (node (node (lf 855771900802187414) (lf 3424531) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 31339772715033) (lf 119860189937736) (lf 31339772715033) (lf 31339772715033)) (lf 5839151123) (lf 66528037642341)) (node (node (lf 125905692598437) (lf 3408193) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719620923834398) (lf 123709622509781) (lf 62129722712109))) (node (node (node (lf 99516339658901) (lf 141303419314353) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 3457387) (lf 7315234853) (lf 7315234853)) (lf 12027736546106405347394) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 140754603065534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282405043) (lf 123156577386536) (lf 12282405043) (lf 12282405043)) (lf 7315529805) (lf 134705812644037)) (node (node (lf 106113677893785) (lf 3195163) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297269) (lf 136353669906516) (lf 136901614297269) (lf 136901614297269)) (lf 119311307415701) (lf 132506789404873)) (node (node (lf 10846928735012546469922) (lf 3211591) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551833775) (lf 136904298930377) (lf 62129856929895))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x293c5464de3886e11a26f0c0550179377e1c08ddd841e09526edc83104261d026ecc3810689375e47c88fd07e6316a6d4c4951b51374e2498dd30e7e16cc418882f1bab02ec01b4dd3801a124c6e8c73f0e8620c410c4dc99b92374457b876316c537463b787611601373e41888889b9337245d84dcd8d8e1c326e5c36b0026036a6e4cb690ed22c1a6e3cdc716ca1da45814dc78e9e1d4457b4dc5891e11026e1c5270a3e22226e0c6010d5d36fe245873e9b17362c4e14dbd866210326ddc5e50b5d36e63bf87409b6f0da445b4db5989a22ca6d9c8df1b0d24c64988a550d2136c655788b29b5f2b246d6cd0d1165282e54c8a0a9b5712242d84da9905e1cfa6d3c7d90e0d369632c86909b47367c45d4da183da0cca6cfccbb155d367649b8ab69b370f4c4774d998d66365e0f687409b2b229c1ca88d29b271b3c39f4d9183da0d226c7c93b146a167a6c6c82718b1362e56089a29b13198c6c3c3d311e1361623b86631a8a360e649859e94732acc51c4d819866167a6bfcac5146934ae1ca8d2a9afb0b3c11c4d7b98fa29821eec02f07ba35e64ac8a8b13b135de0f687269aeb1af43a98d7388ee1c826b8c07d023201626b7c8b7193e2aba693c50d1a4d2576528892f805e24bc4ae4d6d881e216434a4d6b8a7a1a526b4ca6d158a28126b3c1190c6534ce69985769acb28ac5608a549ac7225c2b94d61886a12626afc2f3063935761bf88d69ab704641dd49ab927226aa6acc81b11d9269655989a49aaf32bc5304d558cce23ca6a9c4610e0d35464038d4f8d6a1c826a6c4771a971ad43924d4987c633ea6a3c20f0e81351633188f09a87210447c4d41891a1cfa69fc6911a7b23b469dccaf14a534e606d8d378642347c4b94d35857200da699ca2d0d2e24ce4998a56985b30b45614d318efa2342697c46d0e4134b61bf8d2b914e2352694cd1f13bd349e28788ec9a4b0f04691c3bf00593486453838f11a9347e56089c29a17342c4764d1d940e298e5608a629a3730344d04d19956e25e652e89789a2f2fbc4038cb2992332444774d158f2a2342689c48d0b61344640887289a1f273456289dc9a1b24cc5584d0b99622fba4becabb12f934262068ab115662782683cac3127627742064d058f3632e2681c8f10a3623ba4bfcabd12fd34062cf851911d933fe40688ec99fb0e2467dc307068d33e655a8c450e4533de2a9857299eb0bfc1bf8346934f271c11a8935926a269a679c89913822b1454f4cf189d618ca677c7850732234a676c82d11f533ae2f48ce992262342673c8a50bc6235a672c5e311a9338e45285e311a133864838cdf871e234a66ec5ed11a1336e60689c099b324c45374cd78cba23c266ac5df0b59326664c823499a7273449d8aad116d32961c48ca499a313b43194ccf8c9618b24e5c939139533361cc82e704a9332e49d8ac311dd33265578ac113860c72663c9371461331623685ae99871bb4660c57314cf299c54c8a2e997f28c452e89c8997b281c65dcac1145532e6453839311ad32de61c89c6996b201c45d8cb391de32c65568caf958a2b0a656c721195731f45564ca995622acc54a4ca788ea1c82652c3070691328e561893b13820c824cecaab133932861c288d2993f24c44e18320993332644d34c9d870a2352643c48d190d255650689a8924b00bc4aa892512fe041a64dc77711a1283649b8a0c993324d455a88ba992f17e44684c9588f6167c28d8720992728e4648cab31591323e1c7891111a5323624687429917255c500caab140132262ad866b08f6167a643c5e10b5d312e62589c2990b0bfc1bf834899071df4640c90f11a131fe179835303ee0c7439289c118fb2b145364c7b8b1631e609e802c98ef114c3764c758d6a1baa639c13d0ca531c62f185ac98df0bcc5618ac9127624cc4e089dd13a20c6c20680c9066931b614b825c9423284455d89f298d71c24634c7f30059319e231870c98b714a462d4c65908614a401b4c6384e21f5a630c6b70fb61ee262fc2090f0a1d0a62ec8a71141316e15e803698b3240c47c4c578d6e1f0262ac3510e96223416781f703921c8c1198c5394da2b144d04c51875e18b2627c6cd114131365318c4b95822aba624c0a1013e310a623c9d3188b2a645394c4383f607f4620cbfd000d30fe1d48900987b0ff44804c3b823218b261cc93514cd30de04c8334986b07dc1994c33985a28d2618c6cf114130be4988a2b0ae130b649d8a2898571c3c383879103c9304e00381cb182530a63e88c27852600b2612c2b9036d308e4aa8c21805225264928948983f1ffc3914c1d9242019460dc91f000d306636a84ed0fa9305e0368c15800e304e014891f1576251a608c333181f2ab4606cac51399302e3af86ea981313ac3154c07913e2fb2602c48d0b55300e44d8c0189062ffe273844097fb00bc4918abd12a92fee4aa802e97f32a7c5628aac97ef10e421b87ce97eb22cc45b875306ba2d4a5f9c38701fd2fc605985ae97df1d4c45a4bed841e1d0a5f5c30711412fa63af88b497cf020c2c64be58ea622ca5f1c36916512f865f08b870bae2d725f0c5c10b8a2d825efcbdd16520da45874bdd86ae0d745884bdb97b22ecc5de874b17952f665ec8bad0ea62ec25ecc74d0ebe2eea5ebcbd717b22dc42e08b7497b317342dd8b8697af2dfc5c885b7174d) (q (ReplayFast.packedGroup 6 0x181446c4fa9809e04b40454fa7834e07a27d2c01b01ed3e8e296846d09a53e86561885c9f3f006c30280fe9f3b18d43484d7980361352558cab111651c460fd86c10e451c2e385889b0e210f7e404880b005e35e41ef4f9b8f3617b446c4f99902223b27cbc8a311ad3e5608b815e9f173e2c3904f9391461e444694f919146234a761c85b14db3b0c5364f8f8f3623627c6c55b16e53e2e44985a29d9f24542a5888895632ab45628a3515622acc5648ecf11d93e261dd812f185127f655d89fc9f0f1bac37886b908ad3e1635a88070e453e0e10783449ca3394472a4f818ec6398a7bfc21506993df61ed8f7b8cee23c271fc6d31c7d3b2604c85c70b4529ce44888951e5a23ba538c72714e229cc5598a991592274c76488ee9ef3125c290852911093dde1fb8c5a9eeb224445b8f7398960c627b8c6610d2a3dbe285859e8827106c2094f6d920623427b5c5b71cbd3da63a688b519561c92044c325027202227b3c3ed015e0d1a6f2c6b51bc93d963cb8e48951b15542e58a8c95432a8444c4f6383aa1c227b0cd1d09593d7e41a8f5d87f623ea730c5cb0aaa39827adc5ed1a293d663c487109eaf178c2c54f5582ba16ca7a9c6b50d6e2ee24a9cabb12a53d4665b83189e9f10dc2784f4d8e4235ec3744a2b913228ac2cf4f4b920223e41f4891c9e9300bc0518959151625ba7a3c56f14ce1bb265ec74b08a612ac65e856e9e8b03247234f4385e630da7a0c7d91e7f0b3c4324f3d8e961ba279dc3cd069528b65598a2c94cb2acc5324975956625d2796cf2d15953ce648388d49e6f24446984f35873e235a799c9111a413cc62068d0f06693aae35a87511d5528265598a089e5f178460249d793d2275a796cc450e413cae00580531c753ca646e88ee9e4f002c24980bd0b65270e4598aaf1582270c1798de69e4b0bfc791c8ab11413c8622985769e3f22444774f1d879a103a78dc2a712493c6623b8f178b3e1c8478acc4514753c4e4598f11996223b2748c5bf1d213c3e74588ec9e1b08243a0441388260d12785c3cd06893c2636488a09e0f1ddc3a04f0595963c0e4318f0195322a5a77fc5bf1dfb11dc29e84aa9df71dac2e88ef99166367c2b74ef78d8e07843bd870c9deb1f6c7764ef3900e11dc778cd8311d93bbe04c835b1cd20f4c73e83349ddb1adc3754eeb86621c9a774c725112a0cca773c33518920cca4abc957005d3b9623b85a2995b32b44594ee38242041a770c3f911f92ff600381f317f93b7e1f488fc9dbb34ec3484edb9d1a0cd276cc16f0d2224cc45d4cd399a60cd276bc69714b7297452d4ed58016046471d4ed38e0e1cc42204ed18ab639a2767c88f0b413b361c284209d9735fc5294ec991220cca672c8a519c93b1e40388ec9d8b272c18c4ac395863b0e5628a909d8321343e74ebf8106040275ec8d111ae0e1448d4ebb8ffe3ae635e87209d3f175c3b58e9f0a7a175c3464cc5811e3312759ceb3081d3ade1e688fa9cb711b472d4eaf80b63aba75ac2f306313ace1e687fd11f53ac60598dba9ce7176c7394eaf88861632756c1c918e93aae0e486ec8f971f2c1dd4ea98be234aa753c5cd11653a963678bea9cab237472a4ea38fb21ba2750cc7d1451322e645802e9d3f24cc4594e9d891a1e0c2f684d29d3717b446b4e998b9a2f92736c5cf1cd93a5e035831c9d2b07dc3914e938b963a4629e868c99b307dc44c872319b22a82747c3d31b0e0ccc746cac913a32acc4e84e8b95923a265598a709d0f09c43ea4e85959a331c2b74e838d9e1f3a740c0b301fd39fe2ea8375116d39f651e8a5d13a939ee004800b0db139e61f488fa945728dc5608aa0926324c45154e778aa611dc229859f186615ba73ac6c7114139ce1ba816f116e1a44499c933156136066c08e469ce307241904e6f859e08da518c46d099924ee04c816f0b4228d449d8a530d2124de518893713920c6a736c16f0d2139ae6bf8aac9cd302642d04d9d947a367445c4e579cae0c6a733c43f09dd399618088a09cc70b3c42e4e6188a615ba72fc5530add397632c868c9cb71ff43904e598712377272bcd7f1381395640088ec9ca71ff44764e519aae1baa727c3af114139363fe88f89c970e241a44db58eca36d463b4e498726234a723c5530ae139166da86ea9c8731343754bf991322fe445c4e41842a1d1a71fc2150e8538f6278862a9c7713c431949e78db2228249cc93913cd38e640887209c6f05bc1b884109c6b14f442d4e338a7a2192718c74d116538be23b87249c5b20443914e2b844a102a714c4510dd1389e223846f095938962ae89209c4718d4221858e9c43155c2ac8c149c3f1adc3f084550dd138764e68ac512e132461998c9113a1386e35b87db0ebe1ba270cc4a501ad385e0b4806701a9248e55e89229c2b05b4611cc23005d384e23685a29c2302642d14e0f84f61042706c2f700c60c6a705c2f3066938263e087b909f21382703c8dd1022366a702c16707a2103a701c067063533de0358cf69c0329b449d8aad116537fe1fc88fa9bfb023c2d94dfb83da1c8a6fcc7870e7d251e4a380289bb3083c6ec4df78aa637d603585709be71d946f8c4530dd137be1b788b69bdb0bdc4904c1b99821ba2490c921183537ae23b859e9bd32adc66385709bcf01ac18d4de588a62a363748a670add207e017881f12b6) (ReplayFast.packedGroup 6 0x14ec42d50898d6e1f843dc502f8d6e2064817508783921bc2842c28f03c937a66f488b6a1071b046205081903223ba83fc8250e7d41f62f888d4a0f7190c3208c208ad30c7444985690dd941e606b897b14ed41de2ab8559124141d629e85d90d1937d62e78df4a0e7023c63850718ac6249a837c7e900522a1a240c425090141b63b88b629d5f298c68f86ed1d5e0c72835c5e520d302cc2d650678d8641962b089eca0c707d40f88c40a0c33c4445a45378c7214dc346505f8e1a1c1c14881e4a0bb0b3c205505b81660d1a82cc239046e064c101505793fa27ca82ac2cf1c6d414e0fb8e2ca0a30b3c431504f8a4e13ba812c5b70aa62b245668a2d147240944c8504d9aca15ba6c7cd8f1559412e4038d3d1d25412622181b91b99411e10c9045801a06946335043a0862dd42dc8b60a08716dc2df8b5aa083324c476503f8f121c2246dc39b11b540f635e881113da2b1c476503b8a52125a81cc6c70eee1cfa81bc45f088140d63638706a06714842a65031858a218a817c6eb17f61f84610496780e224a44b3502d8efa234a815c5fd20530e2c46a501f914a17f480f50278f062342812ca5b0b3e406c346502388b2408600389faa03710c428585710ade019425084fb2035407e1cd88d4823f0504021811f020d40761c588d2a03711644f989fd12421b0423f501992da255a80bc309043540564f68ac6a027001c50150118c8211542b7500f96ea2dcc32c8b70a01b25fc5fd500ba0160dcc1b48af0a0172bd41b68b10973b2e741b0836d161d2e76578835715e52e5e5ce900b172e19b45c3500b8cba198c5c24b9d97562e5432c8b9ca013098c3e9500784e23e22802c53b0a6a308a801c0990b492bfe57f85d715ed40061bb801304713ffe15b82bb036d3ff610987469ff709c47e487d09ff33f243e74ff78efe1cfa7fac16f0d2538b635e8e2c9fe71ffc3db4fef8d6e1ba27f6c53d002612ba7d5c6d7060622827d3c6d5114139f644788910b4239f419b4e779cee3e9c2eb85dd15c13e9e5b085db15b139de5d38aeb0bb22daa559cabd1565374e368873e9aa31d8c3b68bb29a1f343c579835b15a1343e1b8835915a92af655e8b870b922b8265ac00d03662b1627787d69583163409d8586957f02e41a34abd8b82176c56e4abb886e3f62552c8ad00120c145524ab3974e2e442e18aea95572c6458b85c116452aa635a81f713da1c942cdc59b066d29760d38a5c954f1db445a4aa580fa079e192828f03cd2a8e45285f915431e0c46b4a9f83920c6254cc4ed08812a2e45285f915071e3c46b42878f9e0a1c3eb4a5d85060792527cd0f0815291e0e38c7494870bcc7f74a418da2374a51ec7531969289e2dc8e76943b1d2c6a849db85563fb2014c9db0051001e4ed8006928b276c4a2402f949e00ba495ca4f125528665278a189287293c4a1494d95162532496ca8b125924a65458928942f2a2c50b456595561592493caab124d265e555899692db2aac4b64965955625924a0caab12810bf655e82fc94272af454149f1957a291a4f7cabd142526be55e89ae932b2af44ca4963957a258a4d6cabb1359266e55d899a92d32aec4b4499195662642025cab3009527b65608aa092c32b044b041a39582068a4f5cac11485263e562898e92b72b144ad4959958a25624f4cac5148105464f4815092a327a44a8497b93d225ea28eca5d0a39257e52e895e937f297451e4433953210ca154ca990551238e55f88e291332aa444c49b5954e22624c8caa31131263e54f8898930b2a9444c4565944e159228eca1d0a3910ce4f7843292c327b4219495f93e210ca4adc9eb08650bf64df82fc855326d415441a39322068a4acc98f034505464c281508097257c025495192c2012a017c95b005d25364ac802e80532544014494b929600a2496c94d0051001e4968006925724ac00349299252001a493c927000d318e36b8c62939b0d8c4e64c6f86aa31ba1efc80707bd3d3635a8f4c9bcb1d3c6f24ed38da23b4a615c8a318553da635a8f689c2f0d9c70b4d758ffe35d2688c6bd1a213e7e1ce8faa9f0b1d2c7c24f918f223e427bfc3091efd3d9e1ce8f9e9eb3228c7ac4f6587063d9a756c7511d593d5e4538f649bb71b4c6ed4db78b8236da62fc6d318bd3bde1418fa69c2722947ab4c6d91563bda13bc27718d928d63c88f96939b172404c88b7155a2b144e68a3506720cd40f688971c261d1248fc6b50d7e1b0400381cf123e2aec4c94ff18b9239a27f7c89505f207343754fed85020bb27f5c3071f053fa60b7836708193f9e09e86569fcb006c07f4fe3892a1d1a7f0cac311dd3f7e27587ce9fbb220c291888a9fb713ac36788390f9d3f663eb87cf04d21fea7ebc01b09a53f56275852a9f230e647c84a7f953229fa7e9c01b02013f460f6846d0e853f3e18c89c5956627127e6caaf14f72b0453d4fcb8ab62dc27e4c7ef0059254e4a9802e9d7311dc75c4fc78a5a1a527e2c27f06313f0e15382a506653f061ed8fbf8cd223c24a7c029149e253a7dec66d0ab6167a7ddc8930dd13ee622184aa952f2a5c54c8a589f6f0bcc04c8355066e39f42d24fb5811e0cda6fecdfd066d248e491800693f3293c4fc494985a200a44a489b893ef2aac4fb4fb385360a641994fb18ffa21727d7c05b06353eb644b8e6893eb2af44fa4fab8f36))) (q (q (ReplayFast.packedGroup 6 0x72485d831ca33f114c63b831d1126467a92ec39d11a9496e1678232a4b3378401984989393272418e525788ee3aea72bc5530b7a01ac72b8e68a4ab27842054e8f91be3a3a929c10101fa05540c552518aa637ac7658e92a26b134489a84d4a49f16dc0b789311bed493622981c91e8d492e68f8318a4930fa448388fca48f1c94922c09720c5490e3cd88d6a48301b491fc455089a3052619c5b70aa639a46198df4a47b062c0a9862ca477177c2c54eed83963bb291cc7f1005948de0fb86bf066e027c49347f980561fe291ac5a324673c5439252319ad212ba917c1f7013211dc3ae80131d9228ec51f893512f6275c11b80d908120ce2916c79509a948ae23c847b1881460e2a985bd230548a62a584d2a44f10d424e5225850a0eea911c85b195222d214fc29f03360972910c8ab03c21c2290fc2cf0eda218a90ec7630d6e2004374921b9f0248665318a929deb1adc8cb8ef4a42f0cd48f883d112a548563759213912a0c62908d1a92257192c895520f89ee115a906c4530aaa482e8cb86e8a41331e431652078d760bd44c84c138386304a902c401017d3c2e0f68f0aa0ff1b3c83f52038d760bd44f6520186fe0d128ffcc2123e932fe18d8cbf0ae147f64208900a3f7056405e51f98da247de369800ea3eb145c8f9c14f17f547c619a82a3066d47be107838904a547b602e82f7063543ce48890f2a3d71e4c8f4c01b09a1307e35e8c1ea3cf1d9c45a51e5830a04028f1c6711ab14786231870aa3bf20943a051dd8aba248a8edc5dd0b8e2e42877c5f521dd476633888eca3af155431051d5809a021a8e9cf2f172547463258b9aa39f17540358def1897312c18d51cd8b764262778c80d08e63bc28e5c75f160147260cc81cea38f01ac06b51c59226407a8e1c0d9238325ec51f51bf922632728dec28b05d546ee45491a8a37315cc8dbccc7136946d635b8990a36706143554de786ce379a8d8c51f0a9d46be25a91ad886a11928d5c5b916d9468e8d18bfaa353192c2c551a7824e05d28d2c7631de919e64ae8678a34743544c751a18876149424b517d9d1228e42e3917c9deb072477a519f997e15ca8cec8ed1caa201c5dc519b943e14fa8ccce1b1aae39528cbcc391309465640788eea327113c2555191927a005a8c7c6bd13d946360148a24a3170c7460e8946a31311543f29086a20b1b1c8824a4d929a2fec52686790aaa308422791878c7a15ba8c2c36d06ca2d528c1c06b0ae546062f9864b21d545fe2f38c04a2fb11dc8bdc7211126167a8bcc77d11ad12062ec8480a2170c248855177859621927a2ca39145a3d1484c51758b6e167a8b9c46111521c1a8b8c37102de103a87fc3ed21fd35de2368d76a2df17bc834516d8fce21728b5c6c103e21c8a8b4c43708c9459e884858e9aa71de46a951659282252a8b1c16f00e1450e8a184aaa2c31a340a28696a2bf14ec281885aa2bb15542b7515b88de45128acc16d02521a428abc05b0b1d455601d80a4a2a70a6c11b51518a02421a8a7d11102e545363028a82a297228c384870f0f1e118a8a4c36b1bcd3cb640d84751e5a35628a3c4610b1945162ae859ea28735fc5024f978eee3e5a541c8a3150545062a9859ea27f1e0c6a0513d93fe11f2550c605154144ee218847ea27317b460251378d2a14dc0b28c22a26b14842a85133866a2cfa898d06b15d944be2fc90eaa25b384c895d1090c5944a63f68706a24f14d4271512594ba1f52891c6b30e45448618588a0a23f11b4758511d8b7e14f474881270d29446e4008ba4a23314e43ee885aa22f0c2488ac6d71141444e00984aca20f205c883417182e244464a6898ca21f1a5427e8690a21b023c06b510b84220d12884c12d009e021a240c013095e1204258510783921d9c81751058ef23502881d07b17f5440600a84aea063203c81845318a6211cc25750ff87d600da6a9c6c71aa540ae452902aa1fb053c3308bfaa1f71ad43a886eca1f3176c6f750f794b61a424b4c969014543d601d855f0b4143ce4518789194143c62988694a1df0e1445288d4a1db118438549c9939225e406b50eb915211842c350e983763052021c55f00861682873c45f0b0d43962f89068a1c715640328570a1c331144c24d018cea340286fc5190b3d360e33a8d831ab142ce33390b2a1af254c86b8bfaa1bb1b3c3a350db80d2036a86cc77f1a81435e4a384491245435635d86b91245434e3319098a1a341ec6fa90cf8aae156449150bb939225e466389c7141630e403585cf0026114c85d8dcb0d1612c2866c4430e19432e45186c72072124c63350c992a62fec4ab8927128e41ec22450c7939e0cd4862c08f0b59429e30290a6a187154c5ca50c1926e391a85fc3090616003a689c0b30bde344a85ec495006d42ee22987690ade224c63b50b9853a0a9411950b78b9a22dc5578cbb12a6255c5fd894720f6112449390b58ab201946f444498aae11242b75019866a3f0c80c80a4a167349c34650b18b9a22da857c4530de142b62f69026a1572ec44008baea1531adc5c650a78f1e2342852c1ed1c5941f61cd907ca147181481350a18bda135284fc5570d86264284ec06b1fd2426e694831a84cf1b5c13387d0a133154c2d0509782ce103284ac06d0635424e0098236a1231b243f8870ea11f004c258508d8d8e1dd4384508b8fca) (ReplayFast.packedGroup 6 0xd2a67dc3f919f5500e0f69378a8030fbc47e53ff8eee234a86fc9a5047119ee4978a510cf5340604b86770b41146e28d90de92bb35fc6578d0091d32574474415187ae05429fec76f1afb004c1b88d7c9b4f110c6d353fb8a1a146c42d53f987a630da9fbc4ed0c554fd63b588b297db1dec5f64e53995e394a9f9ccb11e514fc63b68e62a7df32bc60688f1112230da9f6c7db1c894fae192804d01114fa61b791cf00d6358a9f3c43d09314f961ba840ca7c710f424e53e184fa102a121c34d04860d1a700c8b3189a1bb26bac5c51c0235d29efc16308194f7630e87ad11d946368c68540a7b724e482a53d98aa63c629ebc43908d137c63b08df0a7ab046431853d38a7a114c42d92190dd14f4674588eea79f10e423253cd8ab6405498853cb80aa22829e4cd7f195e4aec40693c7911e23b29e2c63107621f529e1c05b06414f0608080ff009a03129dfc5410d294ef63318e72a77722b4041858aa7731bb444a831ca76f134c91384d4a76b10ec3e753b38f2e4ec61c488d2a75f1f6c3db459b912e166a474c8e90cf54bde1a492f7068d4e969d28324a75b0f0c9d5c3c500594ea645583030d9a4e9e1928709274b04e46134a8f925e2a3a28cc66311da167c28c847ea7471d7c4594c258dae1f0c1488c251f114e86186939f861e003a9cec3fb107e24029cdc29b23294e663c28cb8a48f31f46bf917b0b3e169440d88930aba157c923517b98fa35fc8bd539787260e5400e539585ee30526fbc5bd1bed4e4e654885ca723171c78c4df18fb637c2838c8a50bc6161a78dc56120e124964f588df0c3a475c4788515028e00f40908f1a8247189c30e8147024624929c7c54b0be61a9a9c6c781271708343a05389806e0fcc47e538790860fc447d5385920e33ba9c1c6cb0d9a003a358c54b122a1ac29c0d2eb05f2249a9bfc6e124254df65f48c4d1c354dee2db806d26ea35947234a1789c6285c4c1537985e60d4419953778a7619049ae537582da190c34853738272021a9b8c4c308c54dbe206841105364db61668c22a28b10948a250d180d605bc9a8933901b6434449f8018a6d704e42c5536991be19b447653678bf6021a9b2c5fb01f14d8e49c8410a6c30a2c17651f38a1a47ca9afc67707ae23ca9aec6630d19304e22a844d18254d6635a9355037a42e49ac535b8b46145c2d041bd98ea291c0de5359a0c62fec119827d184142e60fa90b90e454d5e04b85a1028a0352972d2e501a94d560e381bd837a30529a9c38107c63faa9a8c1c305ea0c729a7c09901a94d363ca92a8a69717fc8134dff8ffa37fa6cfcd9f0ae54d260358cc0a68f02ec1a353458f2e2362877c91321dd4d0e367883b24d94d063b388baa67f056405f533d8cda3952434c8690d594cee3c08d4699831da42298cc1233d4ce60e58320a66f11dc99ac55b0cb2167a999c0bb0b594cc6047834ca65f025c3379098a65b0b240e38232a633004c98c532b8392327a994c06b06414c9e05d834ca58b086c15d92c4a63b156c98e519f8392467c44a8c76a64b20447945323888e1ae437652159a3e4852990c52d099d36460478d90a63f07b4129531d8cda168298dc16f01a94c6623884aca62f42544a35315879a3fa2987c08f261d4c4e45285f5120a2352988c8df0cda23c2987c3cd068d4c362ad86590b414c2e23b9234a61317fc26851ef8f0a47ba983c83d12014c160a1814511e14c0e15782eca6030fe497fc90110da23f2977c38325dd4bf60599272a5f716ec45b52f99e2a168a97bc2b90435276615d821a87c327641f052f585ee27b2979c6b30e414bc60a783dca5df02cc6a452ed85464bb296cc19d25b14bb614c840aa5d70bec2ac89eca5d3142c2a152e783260cca972c1610d594b8e4818d30a5c316f473452df859e4b7629e8862a5b7071418c4fb39f66102a96cc19306314b5e18c92d584f6102a4a8c06512a14b4e2e0816d1a114b46413891ca59f1e043a052cd84de0eea965d16500294b2628b8720a58f174445b52c585661f420cfc19f133a0802961c26f0fad4b0615e8402a57f09bc1fd83ba9c570f4c179835115922b3c4e289d112720c647158332a57b0bcc1a883d101420cd2874c1c521d1342668488b6a57719d4239859ea573058407c52b790023ca295ac39d25671e1446b52b187a628f2957c66121e14ab615b83ba926f01ac2de89371bed3c862e98f20a17701ac85d52ab81ae387419b52a98bfe2342953c9110f2a23628cfc1c90ed2467a952c81712a54a8e2928746a5430d5c1798f7311694a7e1ed8335029a23c294ec03d020d4a6e1ed809506694a6673585a28dcb26d444c89ed198e272c5578573063a1b9445c5297866a336e66d831aa3cb180c8f25295884e1382949c9d7066d4a4605085a0a51f39ac7f8528d87e64a2e48688fc9deb1d8c77a5289988a2ad45f74cf9931e2ab2553c1f706c233e455352878bca02f2942c7ff0d7a3362941c3cd120135564068d54a50313ec27e8e5ea4ff103409381251c8d49f60b6840ca4f72adc52d8ab51e02218c2048696a4f30b1c7e1885c9de319d477852778cb23a4293ac20b07d60d2a939c5eb0b5949c60e58318a4df0f647e188eea4db09bc3e8526b87a60cca934c16b0d2d499e3b381c924cb390c45a52638bd234864898d20a4c341dc4c981cca4bf1ae435d8920a177)) (q (ReplayFast.packedGroup 6 0x28bc65d8d7f1872295498686910d1a023c0b0852d1ece132c58584431d55437e9278aed26f616dc7b590e30886304c26884cb0022006c2968b0b0d1a0b3c1b290df14ad45d62aa86370e961ad42369175167e53845c985b70cb24dec78b859f146e28e45318cbb14ae3dac871868d1826215463a54e18aaa18dc2d69069011e53828bac46d0aaa18dc3a586b505e60d44a728bc722ea24041e683fd29d2196432f8b930b5a023c19a89cf13a627441fd8d1f188a278401b90950e424b5ca5d880b200a2db42e58cbca9d30bcc1fe83cd06a218dca748b930b5a023c19a89d507f6296c01b8e9329762db2a74c5550c6e1d2c35a85b71e2e167c4048a37147e32ec4eb8f6b089a3b9a8bac46d0aaa18dc3fe8529107e1c8401b8a6f14ea32ec4df8df515da45d432c8b9329cf02c42d65175a9ce16b48ba8b92a9cf023c05885a71725539647094e3a1c23aea498c5cf02de24c46fa54e195da173c6fa949b2635537e1058344a63701ac1b3931a831b062c0c68133003603f2a6ec89d113609bc7c454db82720f2aa6cc1c30631315662a94d3a9a623f2a6bc389077606b410d54d59cd22bb2a69c8f9057a20cca6054d18aa616dc515889908f611e44eb8ee698ab531462a54cf9dc22cfaa66d4c9295a23f2a65d4c111f9532641e88f8a98f20fc47d54c591fa530e47c82bd107a53061fe8036a28716dc2a9874b08ee114c29e91431bd5315647e88a3176a2f345e387db177e1ffca5a8ba90d6a229c59288a517020fe459f8c5517264f4c5b685ed297623e4a5fc2bd109152ee24485aa98ab0f3462a83e916ad31562a982f30fb61ffc35a93d316da52f457694bb1f3e29845858c55131d52f61a885b705e60264035816f186e387406a54b5977e228c5da88a7164a22945c0890529662e4ca5c83cd11f21ff415e83fd006e141c41e88330a462f1c5e694b50e961ad417992e515da180c357818516ae0d44a5d8a6118fa303439084791dcd52ee8d28df116163e7c5b652e585e6154c04c806b0b7a0d5461b89cf13aa32ec4bc85710c6a4b9266dccdb186d52e648288fca96f11a426854b3920a52cc47e54b587f22cfaa59c5e9296316b447c85ab295f057462d54ad88020ffc01b54ab88861342a54c01b04a94fe615d803695531d44554501b9126406a942c757250942ee1b590baa45f171c917521d8fb648728e7c36f239d432e1ad93f89caf0bcc72b4f438eee432a76cc5db1db13bb61aa8f42957f1f8c776484786162afa096c12d005921164228035108d4e0644a9380a7a71d849e953e98baa4fa28cfc769233d42ee3b490ba954f1d6c553522f86b248ba7a2c5bd1e8940f646e903c9aeb1d646ba4db58ba236d2933c36d24cd395e1aa8e56a19744148654abb88722aea65ac89f19693b661ba8ed8a75f1adc9d752af8b7e4aba997c5bd265d4b6e1b292daa3131d8c8c445318b7e14c2523c751148d419e4709066a0031dc48004e398d7a38e2a37c8a728dd323e4538c8ea4af1d5492b4df18d6e37c29c6c8312719529e2dd8e46a3c7237c8f150a79146429a7fec6d31ff93a1e36b8e86a94b20dc86e5275870249d26a9c8a91aa5326e4518c9aa41f109c90750378d9640daa0ec52528391bde37b93cea3f7014c8fd54a389a2148426a4dbf9b7e00daa50c84118ca34d43a1533f80a64cfaa4fc07900b152765c08bd521a62e4a8abd1570639526e4bd8a32a9330e2c8a65497911a23b2a4ac1b908861c2a998d3310b45524e455800903b60222a48c975134a03646c88234a91f0d4475a548d87a607dc9bc548b861a228270ac1671c29522665488baa90f175c9fa4dad9b5a216aa42c30f1141520e2f8839511ad5206009837104713b0e29e87550ffe3b0c92b547f919e03e2a3ec6631ca936b66d68a94a8730c1ca1c547b8b4a324c6a2547985fe02cc1be8348a8ef002404349a78026269c74b51039016440aa3ac2ff01124fac00492f6a8e7175c45954718cce33faa37c789191d51b60358355063551ae22f858ea8cb1e444549464a8d3199c6ac546787220c92a32c5fd28c70e7446b546187a64de2a2fc3071e1151760d78218a8b7166c7345459a52629da46dc91111b5515e483901ea8ab0fe41a354538b824c32a28c2710fa13eee65d8a631f75513e10383449897312c45a544d8012022aa25caaf242b298c90a544987a21032a23c5db11650a6e206841105360b4aa22c827121639e2a21c6e706413eee7dd856ea883176c45b543f85e60cdaa1ec6bb03261baaa1dca8f104550e61fc8344a86f21749b18a9ca7db1d7c35b93ec9b7320b46dc5435891a1dfc83f543393820c6268dc3371a3608d2a18c00b010d50be3b4801306e205bc167853d0d2a295c52c89a514123c0411c908f0dce38caa16d22d244e134aa15c1c9193e28daa14c27d0821509e28284ff0d2d43c633390f0a84b1ad43915423871602fa900c2ff2401434e2db90d2a3cf0dcc8f354218fce251a78fc35907a61ad43a881f70e4629dc62289d715963c7c935541f83924a827f0c8011fc23e021dcc3b9114136ce32e8db2a83b10ec24c541b8bca16b2a0cca3915923622a0bd07b127d505648d88d0a827156c3368dea9577117c55d541188ee3e2aa07c8f1281b052c2d0540b8586102aa04d2d71845501e1c588d6a80b0d7419c536d858e4db280bc347202e) (ReplayFast.packedGroup 6 0x5864b2583ff080242f2b25d6190616240439e9548ac13582448096331efe58d42d9560987fe100447b9609217a003c368963b06861d1ab24c6371be9591e2f094baac8b070c49056438b1a2b0404356418f0e121c6035639870e58e2b1fc7872b2d58f63b288baac7700dc24785b2ab2f2104acb5639880258de057834aa59f20b496756358926003ab19c0bb2bdd58c62ea85d115b14c9e2009326ac5f0c1c1a2562d870e008407c562b87ea00dab14c4952c4f0fd41fb803697db1b1c5f656258ef61d0ab11c3ed07d642f2b10c4930e8d587e09c808ca21b44341a6561da95e3762b0dc2af110d436e0b490daac3302e42d956178a461332b0ac83b107200dab09c82f106200dab08c88911020a34174560f932e252ab06c0bb0e7a16cab05c2ff06f63e0ab04c2150da600dc4208fe2ac0f04d40c35605842e580e85e85b2ac03247447e55e1906a5782974c4ad25d212c2affc03707fe4fe448055fd84aa094c14482ecabf704cc2a786a89a330ddc00988bb1a32035aafcc37700263262afbc741042e36faafac521092d57ce2fb95630b1557c610b83ff068957be4208843006d57b648e88f8abd70fe448055e990560b7444255e791525552af2c397030a03eaaf1c74d06ae22e2175c2ad05d54a9640c92a4a3274a048c952998b76154c94c9588abc320cc01b55df841e0d22aeec60105fe51e4059905b1eca36ac69a43c98baa37ba1e3c3c9078e00b2aedce132bb304e401655d78c5a5756088802caba727444c895d18d7e3b9aae7c37502de3422694c40b1a520c62ae6c38b07120072ae5c5e30b555726452879b0bf20e2446b55c7ab8e2b5c1ae8ad4ab8f0dd41b18b28ab8b081c00755c38bf21e547b6504d8c6e114c8268e5cab8320447878e2cab7f1ddc81c8741273a06b43eb5171859e45c281dc74120761d0aadec7d91c6909b61368036ab0f1af4ac355bb908623eaadcc215040e1e92adbc87d0d5556d63bc8dbeab67136c61155b185261feaad7c4770cda2d7aad6c8ef1a06207aad5c35905f207bc93555a99052569e4158036ab4b5694580875b175956963a687671605568e5da8767161556865e68aed16da2d5c58586052689567e5da88a317a15676a7e8b2311562eca67cc55319f24bea2abc5570ab2310aacdc75b03ee304445a55998efe20bcacbc48b0e8956565cd931117a936e64168db90e7e122c69a55938d6a1d343744e81870e3a02ac8c64f0059563e2f2858cab1b0dd42e488baab170da45f755898b7622ca772c5c51dc9561e67c8beeab0b0a3c0f45583860e33542ef80b9017624042d58529006e0adc1dd812f023556061c3905aaaff0d9c8f6557d8da2003aabdc92318420bd496d53a583c222ac9d29220aaf32f3c1e98b52aaef31f46069553112a0cdaabac54f0d5d52c6a5888fcaae7243c7ad498992c62622ab8c783099e132c302801caadf16ac2d985ef017921a64338868a95f0d243a194af0e8155b602680bcaad70ef45ab4f5186a61d4435a81c91ea21bb2ab4c89f0e86374cab3c2bb043155962f485acaac71944016538191224e02ab0c5bf1bd5557e1e988f2aabb224444786631ddd556e5ea955991be2e6a932c75f24c945b6166916caaaf0d74773555588c21c1c3868ac1052200b29e3cc45159629d44df88070b7e198c9e38deaaaa707dc3ae8724a68b0e644889344aaa31934316554f801a13a4139554d805a1934086862caa971e143a04c8d8f0e3232aa4c0b90699551e0ea8ffeaa8b0c340075543806200d424b800b017d5506421890090f31aac43c86a8aa7f1ad46f9553d8266061aa9dc7750e8154e63cc94a8aa6f0164007553590162172a99c1f703f60732a98c53908a212aa0e8c99703a154be4958998aa5b189430e8149253954ae41988f8aa531e64445552783da5092a92c6b717f102de05b800eaa47057402c55218fb214b4440551f815a02c4007942d842600da125d42d04960072a8ec39d1fa5546e4f690c6aa33147c2a6551782b254560ae83ba815302a40075513918622f435355118a9e1a9aa87c3fd11f9543614082e8aa1717b4a0e55098412094a86fd0df0c65541e2f485aaa9eb114ca7a5505842e1d02a81c28f1ffd540633b88f10296169a612c4ed022204640168c25001d098e131802c8a2b32bc4f488f111da18741538515103d53fe44e889b042606daa7ec8a7164953ee14981e8a9f3114ca7bc47729eb1d3c7a654f38f2a17fc2654e5d8b6e3972a78c35106ca2bcaa77c02b0cad52d647e94af11f14e76292843b09dd3aae3a7874b16d1315635a87210ea21d2c583495b914a228c4538bb5177e2e0459286b5296a2ea462a8907120622f445f8b57179a1d2c7558b9b273a2db42e584530a7a256c5c985ab08da5074255862b140e18d45318cbb1f7632f463b90e30aee1f9c3f294eb8aae070c60b539d914a52d462a8903177e2ea445e88bf120e2d5c5e68eab173653a445194e1099645d4292843b093a16b4a75862d02b200dc9ce84f0a9db0fec48054eb914a3f9aa74d17529cb147c2a8495b8b6e154c3a586b508ee114c29e84ab197a281c50286350c8619045318cbb0c561bb42b984d70386072c032895b182953866f191758c6618ac86fc1310cad3aae4518bb50e96229c59288a5170218dc8ba85ab172616dc32c8a27249e2db457690df1452)))) (q (q (ReplayFast.packedGroup 6 0x3a804d6932eaa5ccc85497752b22160c9b884430e9246bc23284c50f0e0efc32595910c9e4ef49d696952eba1b5c44f85ab2012100c0ae81172a6d40261e6969500620af4804800f031618a402c808f01863f4c1a796fd155a32bc6068bd52dbe2244899569597a2573eb4b9694a77b192c3278635079a0fdc2d5818b2e36573c5e88ba917262d5c9de8aecab9f2acc5d58bd316b2573c57757758f1a1e642325773971a198c5d150a9a1525a4cbaa976d877e5642854d6932eaa160485486f52d415d8e76a800ea1535a4cbaa85812e664dc432597632eda4eb4221874908ca1e7c79790a92ee31b3cb50d3a1114142a65ea969523325d0c5e68be32d42198c8548b88aedb0c1cbb6976f8dea2282bb6c30708861d248d7879f0b56228435986cf2e855daeb6d9769956a3114b9556d996822c9c17996d8aec75a4cbaa85812ec65d9e37a83a6aec75a4cbaa9591077e5d8abb2d1fb0b615d8eb4984650efe130426291af2e665d54ac885830c9e192c2c093710e922464b0d93ad0b565d8c201815d022e5cfc1d3889f0dae54dabb1c3cd07ee062cb8d8ab32ec609a401b95a909d61f4abb1d6b917a95d862d58c5b11f15ccebaa97330dea5a4c2c083a6aebf2e4c5928b3f1dda2bb2b99d6932eaa192c2c09371088646bc23284c107f216ac1fe83fb0e924eb41d397332ec21e1cbaf8fd5806e20f47ea5761913e1acc3a4879f18625d0ab99c77f2e655d7e7a99742874f0e9c4505755ad2611a423186ff0dea1de43c9878b2eaa3f9c326802d2d8a5d76b6e82692eb71f443ea84eb10995b165f596c4aeb35d1c5c9575782ba00dabaac46908c61e2c3c987790dfe5d541d38f08aeab0fe4b6257478aa65d1a9b8c57926e1566e1b0959aaea7193401657519702154c5c9574f86f65c5aba6cbc716da2e4c5df925717995d2e2ea85bb15b95d266d18e5eae8f16ec77c574586fa5c5ab0dc2bd2c355d0e5e8973d155e22ccba0cba90b822e4ab9fc03302b63d3c31956e196065b845d6573d94c65b92b9dc45d001d5ce69fb97379876003ab9ac45b001d5cce3cc96b4ae630d7445a572f9d164c92b96cc3b2e3218aab95cbc7167e2efc8298b0aae5316cc2d585f123f55c9e5ad85c516e15c962e285bb16b55c8eb8f8b82ae4310dc23157118b5a5c442d5571f96de16e45ca571d97a62f145b58b91177a4c9423b8e8b1c715936b268b6cae3703e419f8100ae3310dc007571785fe0c9268ecd1d211d5c4e2ef9712ae2b11dc7a64c9d92223272b89c5ad0b5600dcb88c0b92e1f123c007570d886a125ab85c053017d5c265e38811177d5c1e6578d7f11e2223c5d488dd16ce2ee4ab08b8c970f172c5c357058232003ab81c79508d55c060fb8c1e97c72f8c59e835116a92f8e5ee8be2adff56242e88b5cadfb22d45e848bd917a2282b72d6e517695bee5c08ea717515be65c0958917255bde5b385d116f55bd6260846aade756245bd56f195923434b6d56ef96da2f1c5df8b931aea2f32b76c15b0c595bae48d88d4adc75b8c5da56e984d606dab73c3fb29815b9637496e3978e1f6c5e6521d97662c245e2921d16a95b865dd8bb9243a2d3ab6fc8f111de2e3c40396b0adbb0af415a87d0adb72e7445a56d9961a2f4c593836d161a2f045e9959b16815b5eb618bd4adab245444356d397c22dac5c885bf174d38be5ca8bc11c5e2dbab68cbd5178e57045df56cf976a2f3470d8bc6ad9b1d1c0d788a0ad97367c45956c981fa03fc099808aad8f1af439156c597a22f345e38b0b167e2efc3ff86bd154d57b61f795ecad8723745e356b997a25ae4b60caad195e5afe5e39325177d5af65d7881117595aee48486a6ad73402c45d56b7977a2c0c5d681c91c015ad65da8bbf16162cfc5928f5185e63d42b59cbd51726198c5d456a5ad4a2e22b58cba10cc62e2a5c7cbcf171e198c5d256af8da622827a9cf53175e1af45d656ad8dfe5aae366948aad532f0c5838bb117962c8435b9266ad4f36bc4784d579aae1ba2b52c663173d5a8e35b8e00a3332f345ea8bd1178e46645da56a1973e2e8c9be8ba6ad3f5a7cb508adb0b862dd2b50c5b70b7a2b82b4fcb8716e2173c56e569d927229aab4dc2f306655a66179959aad2b5a545915697979a2d5c5e38bb506d24df2b4acb0f16422c7c58d8bdd26f95a4e1d5862c9c23384403756918572100ab47c15900a60312b46c75f0fb61adc905568b88ee154c2558a0d13695a260808a3500415a1e0e4836504695a163a694252d0732ac45a56818f1645cab3fc36f0eb222e2b3ec1f52cf7205439154e38d7a538aa75c45314c632ec70f8c7721c615dca75856ea8b728dc4e7945aacf33d3c3185677910e220415582810f1a0ba2b3ace5f0ade15545c24dc18a963702b39c55b0cb217042cf5671906e2402b37c303060a003ab12c6c704125892b36c6c70e7e1d1c3bd8218acd71b1c3bd81d518cd59a618283032c69369e7808a0b10b6369c25556678b5616b424a9665816200da965c16d02de4b2ab31c93f0029598630e89e91559597e45680832b1d59762eb94891c65596e363877b0e8141761b9905cacb30ae410c56579bc6133ab2ac73f187a42f2adac6c72b69594e05583a4aaab22a436387792aa959468d287db2435593e1dd828504e55936585964b95da2f347f68ba8ac13592cb048ee0ac97) (q (ReplayFast.packedGroup 6 0x602c7a985ab2e856046b5e84672b223f5437a870308c2117c9d698092b725c14c065809b0125a52b5ec4670af25af4bb7980fa35e16aabf3cb57177e2f1c7038b3ead7b119c32595910e925af422d96d323b610e4bbac4372d295af669284672ede192c7ea84430e924eb4bba980b1ea62f54b6b8bd12d7a5ae4b528aaf14c65f9ac06c633300248941879718b0175644134980b113e1b5cb829224b01756443ea98098c524e7abb7c45f2edd5ff63bb97fcae071e24b814b778a7a2db257ccaf916f62ddc5a2965116293c0e7818a58b00f22845f583012d6960161348c18aeb35d645e8580384d256429cfd801273e4892c00c30d04ca0eeabb7d3a12edd119e233800d2e595ffebff8b24afe75b8cbf98bccafff2db45c08b0b176a2ea485d8aecafe72f1c5b68b81176a5fcc5d457fd8f0611aabfdc26105160afabfccb67160a2e3458f8b7b15ce154c9a497f78b7216f456c50a5988a4292adbd5b70d515fd65ad85d716e95fce35b880127a55fc604c943eafdf2d346c38b34afdb082c15f57ebadfe22cabf4c5d116c15f965b38b7b171a5f947359588afcb2dec5dc8b8d2dee5f862a98deaa6e70d741b08af49fb72d446c38b3888cf3f6c9d68fd5088630ec315972d18a2119cbb784651bc6130c3cd88a50b1622849b981b12f625ad2becc9031ebd119e23388a52d5d5dbe37f976eada35b5cb6843b987721f52be8c30d2fa13f6e7ed95d70c5a045c31584eb1faa30ec628828f001e1b5c8038fff006d5ade53190faab9f31447844fdbab9e3f6cbf0972d061a5f649d68fd508861d24232862b0c5a575c26184c10f32378cbbe811702220a3c14583bf2dae2f5444389190d52061cb5a8bd12d725af483496b703da5eb444d97e4ad7b5ae45578a631ea65af4bf3d3bd0dd95ae680588b4ad6f3d4c5ea8ab5188a5adc5df8e2d0e4a16545c656b79ea62f54b5c88eb0e465adc58e57e59142162c0d897b0ab9f3f549d68fdb2fb25cb4bf095ceafc7081c1a28249036d5f7e5e188ecab9f0c34315862d2bae378c0888265077e2f443cf879d0986110c3a495cf11365e340f682072fbd573e00488a10b1606c404397b12b9d5f867ea9780ab730c343a497ad03da56e41df8bd12fbf5b5cb6f88b5156a2ab46228caf17aa2f0c47797d32d8e5f7659c83d316a15f6e8059060a43b4e7c4504fdb9faa48747ed93432e6e0c3413897cf806e045c1dd57558efe1e04baa577fa73e3c2290ed7d92f9e48728eec55f23b95aa69de96a2a83f2f145d78b1f160a507c59c521dafb24eb47ea862d02325e04007921d0f0e11927d0ce5510023e8290ec6d3061a18b408884430e9200b41df828f2dc62f54bd682152d525dfc90e542d861a1b4ca1696e8afb31bfc37a862d02325516aa288a09d435d34750978ea50b0bcc94257d79dfa35a4ba654e385e6538a233c7770f06119a9ded3bd16153bd61798ef4afab2f344008bd4aaf355e459d57d3969e0f4c59b4d238222348abe8c27107755f3e3bf8464a3b72f445ea8bbf17262f1c5b688b30d7a476abe2cbd116162efc5ab88112f895af65d98b01169a5af4be257cd806e0844b7457cb95923a24ba656e9add200dabe4cb650b8a2e2abe3cb3d16aa0f4cb8e57c586e64182be1ce87001d5f063e7979510995efe5df8bb5179a2c2c5ab8b3f100e3c7abdec21706895eeebb392f69c5738ac6cd57b995e23a545874ec1af2a3024760504385fe0dfcb8b88a10356079a5c3d04316ba2e1c5b857b78b56240429484989dfb2efc5c98bcd17523bf45b657b5815e00dabacd75917015ece57d958915f15e865e98bc917822c345b78b41172a1af41b085c508ee5e8445c52f18a2e4bc2bd8c34501be0d328edc811195635ca56ecadd23b617245ae57af8bee4eea029c053001d38be5e98bc9178222cc35e8ab5188a38babd6c285036d5eae505908ea187430c5c155f3810257cabd4c68310c55e9e00f83a304995e965c58e6915c909f6431827d10b55e8e56d8af920aa2d12ba5d74b17222dfc2de8aeaae975d2c5b885c915b55e8655a8c452aa55e7e1d080f6af3b2cac6f58b36af37583c0e65799ad9604a477c579783fa027c91557958f9e0adc3ea579386ae0dbc56a5791966a2c6c1ab831aaf1f2e4c5c08b2519ee2bb2bc6c1d3036d5e2e9b280fd072e062abc4c03110995e1e01b978584160d141a683872e155e0e2c08468aeff5dfcb6d578192025df4315577f955e298cb67577d8a4e3d3abbdc099167d5de60be86b0aeef16bcbb3c04d001d09b636b826d0fa1594e1a683452ca6003abaad1690f462094741573384ce003ab8dcb93177e37ac5b648f59d1623d256ecadd0b8a2b62b6ac83105be5b52b7ecba715d6173c5bf56df97ba2f8c58745998b3227b2b49c4c309821a9a9dec1c916494dc6325846897872f0c403880117712f0e5dd8811178540267498b429fab4ef4b6f93712d264024b7e8443235e11a4232959109821e6c3c18fd52eba1b5c6b384eb275a589cb5a4d679ace003a7eac3fb07fa3f529b8d3712dbf1bfcbb35371ad264024b7e937108861d248d7846908ca192c3cd8783275a5b7c1fc96b4adbf5b5c7a983cd2e7a2b1c2d596df17a95bf63c4879508c95a5e3748a63152621745e6569584d21f52804d009277b10dc899c3ab0c654026b4997550b025d9c80450a9a93e) (ReplayFast.packedGroup 6 0x49b25cec78d08ce359c5ce8bbe9acf1b24b5688a90e1e29743e8882b23325afa5cec7490d921e2c3c684672e3a5b146b3870f173a06e458992a116555b16b5696c52e460f3401b83e707ee4f5ab8ec6c92e7a5c743875743a5422cfab9ed6ad2e4600dc08b8633283a16ac2d980b10c195c8eb6e96c0ae3b5ab452e87d110565c2e01b9703822e5bfe7f3862c973b22cc5568c0d0d925ab46b3870f167e2e740dc8a5d16162c940fb82f318320cdcafc8499011e5bd657685eb0b615b86a0e85b2ad8b2274b608037022e5546aa8922500595b0641594dcad5b13ac41487cead530a3caa653198c96161a78cc5b91e31159645997b3116a5bfc1b68b1488532f54b56878b08521592582c5870b1e020c3054565ada65aa2214d3ad0f162c144548d670b265ab42b396d70f1a1d2430796c1177a2c245b58bc516462e9c59e86bd06a60bcc0fb90532b8229bc53a8a770cce19a44f68a0d13ae50fc199804707b2255c4b68565014a10a42ec9318ad831e2c58288a91ace1e343a4976a9acf2fac36586cd1ace5866b0c9382ad7f18b4b5ec28f2b215ab658288a908ce192c6678c3b0b0e163c2fb910927061c3c0f1812cad531d248ed41bb83760bd40f88958960b3494582568d851e00b2acec4e7006d38aebfa85cd2fd12c163a4878b160a38ac5eb91da9c572c143c5878d08ce1d24ace8c3b0c5618b4a0e81111c5622ac83c93830e1d38aeb6b85b30b5618340598bd52d1a2ef45848bc516aa2c8c59e88111c5556765828fe6a3ef5b04b5c4b059a4a2c12717c5eb030a56da582d1f718761e2c3c68b052b3a38bab4cc1ed2d2f2efc7168bc69c5f1d24b4b83cd1c5e0c1cbd0968d2f8d5a5eb8e96b9155a32bcb5f8bd49c5f38bcb4c8bd09c5f1d24bd097231c5e07b4b4b56998e925ae45568caf156a3114b5f968d2d2e07b45df8e2d171a5f9447596bcad2f0d141a683a501d2038cadb568daed25ae2582d1f718762c14acec8ab060246169c188a0a0f3078c0164b05a3ee18b408b878b0c56507461d878d0db61d242d985ab011e4e0c2da85eb074a02f41838beb0e022c140f68345076e0fd40db803717a7139c0074b05960a2ef45bf8b0916d656745e98bc515d64614716801300d641e2582d00b116a2ad46228b0517062c345b78b272d1a2bba582cb05163e38b458e4b05ad2e38b45b38b0516f65a34573569796062d945bc8ae52d1b01ac68c53d7977e2c2c5e88b57167e2c941b99698a73f0a3c1e551f79a4a193401682750c6a19fcb6b878b0f1a1d245c08bbf178e2c2c5e88bd516da2d5c35e88112f8a0dcc45a85d1155e2ad455691db1976311465785931c7259f48b5932508e211d48fa83d71246433c52680631bd1359ea0e8d669fab18cc08c826504c2003c24786fe89870e3c0f344678116130c23397fd0b021ddc3c1980489873f5404584c32ce22404bbe88412a821bfa8ccc117006d1bfe01b81170c65130e2338fd5098656449eb84c30116119c37f91af0af216ac3259591088618cc08c939f233210e48fb51998e925a54b6b9743112a224c5e88bd523322e3cb52968d178d4e7e261808b08ce1bfc8d785790b56192c2c093ad08861d24baa877f0f022f549e796d317d634945e896d711662ab4657939f2d522f1a9cfd6a52fdd130e37f8467235e18d4221874908d6130c2d597588dff119c7ea86ff2b224e7c9ebc62930194e7e37f845f2d5a18ca37fc08b0ef21bd437f84670c6a110c3a4972108c610d431981310cae18cc5f581172eb216ac2f58f2681174e7c0458fd52d8a4f5ca5c94e0a7af4e7c233808b08d65b143cd97032dea4f5c6f191af1faa110c3a494e10c66193408b802d2d2a2114295803704c2349442296e31ea62f54b9e8bc32dc229bc549872303da0afc160969710ba2ec2b62d39f08ce5dbc9cf808b08d6130cc07514b8cc2312225ac0212f3d022e9cf84671faa022c25a878f29725c8486f44b5a73e119c22187492296130c25a85ab0c6a5d628a5c08b273e119c31a8fd508861d24b908463086a18cc09886570e065d62750d70b17191c0e47e86a18d3616aa045d7df0e061bd437f939f08ce3f5422196c50f221e3c8a59721086a2fac3198131022e00b4b4a93ad026200b432b95072d1e2114006821d0016022c350852b2ff600da350c0210d321a8407c8b811d425fdc5c956c588ce31e47ea84670dea5f7cbf3845d30121e4c37a86ff2d895f9e9cf97212fbe1bd4b4a8d25275a1bfc5f596d725632f445c08bd5179a2d5c5b68bbf167e5b7c2e892b0afbf3f5497f939f08ce1e2cb90863302621bd401696950f1a1bfc3a48beb1a4a2f54b958e8b2fcd5dbe31a84430e925d62b85cbc52e8e2deab5ed6c70e4e11dc5b3539fad7a119cbb791af2b965f7c7ea88fd120e232c32595910b06193c2bc858108864eb4c0284c508b61e6c9cf811703160404b8583af068e5ad2c02d169279e393c31957dfad7a119cc0d91af2b96192cc038fd508861d24c028f532dae2f54b9e8ac72d665f7ac02d591300a602ac0dc4672b223f5422f980d2d5b0464b56800eb00f5af423387890f2a1e5c9e785810886601ac0cc6b51ae5605e5c98b6d1ae62efac09c82717ed5af6b5e84671faa604c32598159a4a5802c09cfd525fe5af2c08c6bd0e495af6233864b0af23f5422187492d7a60448d7879d08b6))) (q (q (ReplayFast.packedGroup 6 0x23c06a4a998daa2a620a2c145081907d60fa881d284944c65c084552eb2425e28286e88f4b1e945944ea38be64c62045c74908863a8c04550899842425c5fd41f1978e07c45df4c57a0f620460b6869686f3144c94a41f198ae10a43d187492fde07c458542279022237445a9685155e2ad45568c45195e38e49928e070a2e0f540a7802f12ae267c50081ff085e06744f641f19ea6127c8448f5303e20ddc1b9881111ba23b4ae08ac9044e29947448d0d0dda5cac5ab8aed08860de417ec8ad2f8107c61b98b5703e229bc55782fd116507c61b9836116ae0ddc1888f53093e183c0f888b30b6a2cfc576906906f25864b5942fd86ee38e42ca8b932e5644c41bc41f1956a2ab46228caf1c5a38e4992814f0a2e29ec0f881f703ea204417e5089916a2ab46579325156a311471c8aaf10225a140f881f703ea237483083110c1e053c28b8a7b05fb23748fa8957135e280421789ed05fa009c12e9088885f145c2cb842f08f90bf64f789af05f95fbe2148bb4a5eb37b418e4a8183920db445a8aaf14c61bb422692670a062ad4622893521722ae449c8aad195e347c97a881b15020f5c9f097ef0fd222445429095129d2a061b6895315021fa4011927105ee4d62bf7d3e10fd22a04bf78952a5eb07241b688b5155e298c376844d156a311449a90b91a3e4bd44488318a5eb0db445a8ab5188a45ac3908723155a32bc557906111de145c0a791f520c6433c97a57efa60a1032bf4c1532fcf04ac0c351f78a96179c35342fd85fa000c27087b70f821f8c14f4c5788521d24b6b8c57080a2efc5da8bc716165c24592836d116a4184b428ab5155a07d40fb8c45195e47dc71c57c593f6115a978c64b271d47de978932498af5b5c2148f530e92183c8fb96b9155e2ad45318a7b188a2efc5da8bc716ae2c2cbe29709164a38b471c93bd07aa2afc933851723ea1bb43f089af13de109414f84e118ad5f962f085aaafbf07242b68320af8f023c06c56318172121400755ddac622b6c2ee8b5a86f30de458596fb2df20ddcaee8aecaf8317ec5f357b38156003ab79d6f317195ebe35f8720aedf4fec28b8a951d1238e2badd2c52ede0844bad44bd8b6612f42d657a1826218ca880c94122013bae2e284771dd650428b3d7552b22459abb9c05d20c55dbe0d692c4aed70db41bb8ad2a2a707d48a95769829e418ab0cc64b2f5d1beeb0c8f248de71bf4045442988521bcc37d93ad17d610a4bb592390fe25da4bb787931a4a2f5459f93d707a62d5abb7cbd10e9234945ea87d92dbe5dcc48b81110c6213ac2a7976eaf3f2f345df8b3f16ae201caaf576f826a1ab4bb75773aea62f54bb7cbbf16da2f345d488070a7a488abb5c4292ed20a4c3fb576988525cf46345755ab2218b2b9ec1112e3b04f43165707a75a1e3497f83cd07f20fa49eb56f182220f2ab6cc441001d2f4e5e9862aad632db423b8b92a0a729743e84e8783ee414c1798c4724d52f8665797072d624c94bb94565861a0eec15f91988853119c21485650d922f84364830d1d0e09c4adc84eb0fa20764016884d02225b74be84be1abaa2f8400756c5ab72003a5f0c30f02324eac61d86332eba5b74275802d17c200daaeac4ed08821f3c29497c0ab733a1c13881b709d61f4415d884c8acb2f549d685648e031214220456588521d242b287930e022f4444f8bc32dae4e0c08c93ab0c660f34a0e88ef15923a2468688b30b6a56e2380c5650f2610a45e196d70e921c041e688ef15923a2468695d517a15a66aeb95912ea638aaaeac8b30b6a0eac319941d2b7316acba647a5a5fa2b5a380c56508ce1c0444e870f03be0ebc904470197a21e9438088a08f4b1e94233870f2baa5aa2958c46d1d7537165e38ebb17991e962b287932dae10a423381df2b7248943878119022e22a41d883bf05163714958820b0f49371642282bf0f4b2efc5e38bcd16da00dc0078d7509ce37145c9456588521d242b287a52d2f227c9c193ab823230ec91295912ea63f9a601c6cb001d1e963a484290aca119c3d281172d521c3c52e9085061a0eea2b2cbc32dae15945e847a58f4a0a3c0f2830d14ba0eec097802c9803300400747a58852119c3878bd10f4a575490447a58e925b5c5e185650f4a21142338c0304c23494b5c828b156a0afc6229698898f1ab426386aa98072274b6b8bc30aca489408c8c0304ca06dc0f683bf2d722ad46229696980700dc601800e8acb0f348fb88ef07c65bc2214c4670f1a10a42b2926d0d925ab46b38037022e4eacbe890850e1e5aa644e862d244a31e29d5c3cd07ee5b6295dcd67006d15962b28bd0a4db22ac1808f0897c305745f0456588521b24233856511561c3c0f193aa97c304ec02c4b9d8aa63b922b2c4290d92359cb56878b0f1a119c3a48b9d25762f84936889d1152159401b81170c5a5d4c13492250fa20f343fe96a8a4db1b24936870ea5771b244598aaf156a2ab465d8c451afe49b4387889d115200dc09f81170c5a18cc31a84ed177e2c2c5b68b2517262e04bac84771c8e154c94c90e3088a016cb8d92bb011e418c02c96b30e4e003caa687fd04cd5afeba995d6ad532ab46578ab5188a23bc4469816a4db00dc08b96a90c5a5afc7f34b9d8d921e2c3c68467173a16d4936826914ba575c38795912ea65cf2936d6ad183212642d54d679056) (ReplayFast.packedGroup 6 0x5a145d486b5093e23b451e94710cd25acc11383cd07a60f540178bc71556267c0f8800f032207fa0a9cbbf176a1d2435a8b81179a2d5cb7d8ba9100e2abc55a8aad14c632ec7808c45195e35fc0458a1d1f0a07b40a9949d2d66023cbcf88f306f63cea0a9c30103da2f34403908b0b9a127c2c9815311e623bc6aa8669111e5b0c0f880630c6a30ecaeb800f03ba09a436b81b680c715c477c844d08fa27fc50189fd125e0b1c0fc885d12461f9c031894682a70f341e98b3f06f60d12076c12b122e10a45e8879d0f3e12e42f9864b2d26131c3538ea30b12151426488ad199e04cc027808702a604b40768bbf176a2f345ab8b25006e201c1b482d72d0a07b4147824c89732efc2148bb5275a04ac2148bd10f3a1d2435a8b810f4a30ec25c8b932b122abc55a8a631a3e31145ee8891179a5b0c50e8f8527ee2d5c8988b2508f207b4007836903220c3436b8271036e49c484a81b923152f7635a9589156a31145578aad195e154c4f68bcd16ae2c944038a1d24060bdc47788ed08f2248c1ea91f489731d24214812b0f3a1e9448b85e70d4e12e42d547a58d6a2f4431a975304ea1e945c995890b765d1c5578ab5155a11542268cbb188a32bca538a81179a201c7c28b57164a4d7c871806d128e24840fc89528f4b2f44bf288b3116a17545ee96df0f4a4bf41b48ad2afcb179c55a8c45179a5f6e50e97ad88da16aa960d2c11fb15c9e0208070ae470f0cac8569991365c8aa42cd1f291d04ae0958bd4a3b70c34bd646578276195a7ccca63011515a65318d1f0ad227b2789ce7b290938be14f8e089b5f23747cc4267927e4aea095cbd10e9204ac3cc82671b5e2db45c985c523b536be1338e2f02561e643a48f130e925b5cb4c8b6d2e122ea447685d71b5d3c4eb6b8b6d17025c242e88f12a89f0c24a27426784ce2f42582c8ad16095b6e555800ead33192c2ef961b8c5650742d555c1862e15ca717ce2f17a1506ea0d97a6aa7f0f0c47353aba84a0a8c4774e218aee15bc0368e209c5f10a45da93ab04ce5b5c2148f5302561e643a4860f177e2f1c5b697092a7e22cc45a85c50bae17745c98ba915da192c717961920d65b7aa9fcaaf156a2ab45318a7b188a32bc7168e39264a0a8c28b91f508e226bc4f78e09053e1f8c13c86eaa75710a45da842904ce04ac3cc87492a7e099c2148f5302561e643a4961b155e2ad45568a63188a32bc5df8bc716da2e049d58e2d1c724c946da84531c3e17443f195c0ac371e643a49699116554fe13a8f532a7e19fc71588b3155e2ad45568a63188a32bc5df8bc716da2e047168e39264a387c63b84532b830a8c0c991ff23ea433cbcc553f8c1e2efc5e38b6d1702174445991db156a2ab42c98c45195e38b471c93250546145c0a78678a577005425848778daa13b41434267885204ac3cc874904ce1f6443a88770fde3f2447392bb1c5622cc5578a632a4f2ed49d5cbbf16da54fc5c052bbaea604d435642678852099c5da4887827600b2133c12b0f32549c95d8bbf11ce0f0c13488870dae0c34133978d1a4a5b6a443c8e707860b8cb93800f02320c3c9d58633077e0a3c27589190a9a221cb0d95a92a460fdc03c82212f4d4aeeb93864b199e302461d81172576003aa93c74902561e64ae08e2b11662ad462295272e673f9caeb5523861e4eaca918036ae4f1b5427696ad1ace1bfaa93d4ef27ee30ec5df8269001e1b5c18682672f1a1ff4a9355c1977e04ac3cc8749275a5afc35a826918323494ae08c3b001e1b5c0e9830d04ce06dcb6dc7fd03da081cb6f9684a5771b5c95d55c18c6a09d41118b6d17022d5c59285d11b6a114c1b488b303863be45578ab5112e41dc68f8fbb141642548e7893d128e005427f84b0a5eb5facb9388b2825704ac5e8426da6ea09b44a3856d25e909b69ba868d1842142c510826ca3cf045c803d2252ea93dce36b830d200d2aae18793aa9503206c23d87208e0307b41a2426d97f615040b38692825710a40958bb483e31b54276870082572efc3a481f1150209b409588511a4a2c2c5558567275a5ae480597db155e2ab455c881b103a32bc49c8b5711e2347c53186b50f520f5c5fd896314262ea459293bd24ce43ec7b9850305ee1fa401182c9267238dc0384d2f82520c82555c89116162d5c9d68b25277a3dca095c42902561e8a136cbbf03e22a0413687ef11cf5644aeb426d88521e8c0f88a8102561d2413688e716165fd435a91e7156a4e3c6228d2e84db2c2c21487a303e22a04095874904da2b2468691e7116622d41b0836d06ee57041e396db2ed641ac555426d88521e8c0f88a8102561d2413691e7116a0d841bb8d252b8109b66928749156a311435a84290f4607c4540812b04da23ac390846d271f5f94b59426d83e22a0447787fd04da4fdc61d97332bad09b621487a302562464ac8828b110e5acc25c97e4825717cc3258ccf271e56dc60493f710ea21b448a812b02a6119c0c3826d0b12602603c800e95032a045df4f7386e63dcc8f358078a161c82c02c28b05d12a062148bb515022c2abfeca1f0a815fee5ab97f7878e2c92540c1f10e922a04bfacd2516ad2a064288a8117015fbe9d68b2495031ad43d493ad15022c92be0cab714b62abc531816f0bb6509c34b84fb2b255cae599916f15c157065a58b2915ae198c8b78b46a633)) (q (ReplayFast.packedGroup 6 0x154c35a8bcd16da114c23b853d22863bf465e86610cca281c5028a6318fa31dc374981904fe440ab95c90728015c1e3019028adef069400756f386fe229c7d582ff2086228497b86d52ecd5b7e65d96df1cbd5b8617889ecadbf5b7c2b94da38b76368ca5356df8252089a609c06d18254a5e04f8065252d5aee29384f0ad5b0784ba750978a02425ab49c37d017d57b629485272db1549e0198031109153ae4869400a83f17ac05e5373879a41727efc83d1fbd43f635f86c1124648ac87e859e9fe71af47f950919152193cac8923921220a0c3e8530189d60a1a97ad5ed12014b9e47e82bd26e54a1e23c8c48a4c3055c0ae80fea317462c16851dd956a562a1f9c3f107e600da518c01b146144c65c08b931bee2c9217ec2fd2e0e018a750c3fd2db52c7e3f98c6902225d5255ec6c92d59292e275887f2f423022264c4eb09910bf617e8bd090ff3f24b5642fd9a4a0bf2219cb810b762e4a17ed3ad00c60bf455e972b1ea61d242198799178e4c0443f44338866018c17e8abd2e563d4c3a4860f23ba19fc5258b1f17692ee63fe95ea963f2db497a8aaf25ce298c5c09527172644c42e884530aa61f8cbcc822694973d4c5d78bb9163e2decb7b8b67171a5bcc6da84530aa611dc5578ab503963a84bcc8cbb1416464c11344338e92292c3cc80632e5610cc41996929497018c17e8abd2e563d4c3a491dd0c9649849438ab5188a292a943c749116622d42da96df2d7621bcaf55261975e2ee458f8b5116ce2e341b488b5156a31147269818a3bb1d2403182fd157a5b4c4598ab5188a5cac7a98bc714972efc5da8b5716da2c945c9981906d21ff4af58a4a955339346b94a478fc6291a3d5cc430e490bf69d68bb500c65cac43682fd0f321d2421988af155257ac3d5941e955357ac61e89012dce1224789956e886757aca0f8433176a1eae7a996b9155a303455a8c45155e402c3d5487fad722ab46068ab5188a2abc8058bb50f572efc5928b93167e2c2c1798e9524ce1eac55444339202591cb7342fda75a0bf2197c725065e263a17ec2fd0f46018c43695eb10fe5cac7a987492dbe10cc4578bc723ba30ecaf58c3d120218b431583fb076a5074b708037114216ac05e8bd301d2039c0d581b1049910ce031874910da57acb6f82fd18765cac7a9862d0c56045ca0e8433178e47765da8b25149722d45568c0d156a31145578bbf16ae2db45c98b3f303211dc17992bd09b23f0c409872513da2fec0fd91dc88675b842d595eb250d0bf63d1822300c621b4484972b1ea61d2431a82fd149638ac5578aad08660c449308bc6a5cf2e045b684532eb149866068a63120257ac1e68bb516ae2e045b69527167e31dc22987e306ba3be444b92e724c110ce7a98bb5178e298c5c08b6d2a4e2c943f194ea85fb21d4233887f10da018c484972b2b2209d4c0782fd275a10ca9c7cb5717522cfc5c9938f15d910ce5568c0d08662ad2969c9ed0aba157c62144d9956a311423b87253032204c5568d7f155e298c44787ab1dca1ba42238c48886724244368f532bd64bfcb6f83cd07f60ff45e38bb5177e2d5c5d48b6d006e2cfc5928b9308ee4b4c28382f3257a4de40fe8ee712a6111c2ae843309b2251ac07d59100c630f448095eb079a0fec9d687a30e925b7c45a8aad181a2d5c59f8b2505e60cd49bc808f03da5b842d6963b0c66179408c97a703a6003a9b9c401006d2af647c952b25fe20d401b815d02b65b8431942fd8e9222cc55e96d30f320bf4b5c4a4b92121d2445988b5149616d49b98e2aa71f05bc9a75373947a2f5c3cc938f20d24dcc59656e1897a5b82c05c39708415cae031972b2fd721d441388f8afcb0fecbf1cf73001d5e7e5df97e117014f1636a84ed27895caeb95802d02225e7abd4c7d1113e0eeabcfc06325fe33c4b73572b80c6209c13487d309d65a4eb7392fe9497292c459553f815a003a9c7c8b3116a3a9c5eb93732e5547ce6228f011016509414c885c8dcf1f944a39351063a41dc3738572a2c3202c42a916117f5304e0328c12a31728644de4d079a0e4c9279dc8972129355635a8c7518261ba25eec9ef23e5054e45a8aaf1976298c93286e90396054a558c94513f5054e22a8c130052054c8714a4b947a2b6c7538ae0947b176c2ea8b7491cf023c07f47a58c020e4403f81811fa5132614388e6898f0a4cac8406380c62f5225ccba90bb62bb2214c3572fed089e014815394961912031cd2500c504ae1ab8e0a81db09c40db4063825610a45e8879d0f3e03b40318bb5177e127c11187490d6a2f345ab8ba9100e54fc59283692b165a145578ab5155a2adc0f68a631a3e3c046228caf12f2296c045908b143a11b40a988912d8649c49c7979f11e60f341eb83d5044e2e4c2e08ab11502023c4a9834b127a251c1c3801922b205b406d8aec844f0c1c0f88aab001e1b5c13897e282a74e3c476406388522ed4214812b0f3e1e745e880ed02a622bc5df82230e921ad45c08b572df62c945d48aaf156a2ab41b485cd14c632ec68f8f01188a32bc0458227179a28745d4880721162d5c59283692d0a1ad444788912d864254938894700c65acc5c988f315024d7c1ea895280c707b4403849f0b2607c4031979f11e60c1c5f583cd0dae0b5eaa4800e80c7201c84585cd0cce19a44a98063058e5ea2113cbcd100e) (ReplayFast.packedGroup 6 0x53f44ad826d29c2226c5258bd52e6622745d48bbf17022d5cb598bc70b6e154c6d78ac9159e28e449c971b293a167c3ca8547011e11b426784cb2b9a18141a3931515d95cce13680350066256ca7e889b08065aa4088887f1ea65b5ca688bd484db256ca7e889d10a222c4b81973317aa00dc14a83f52d325aa47a996d72f0e2e4c5d48bbf17022d5cacf97092d662f1c58593bd0b6e154c476903d06ca1d445648acd05ea4f6478b8a65138a296c23c8e1f148e09b43765733ae06256ca7e98b3006e5a647a996d729a32e4c5d48bbf17022d5c59f96b307a60d4417994d0ad335a643f79732b167256c5ea58b18bfe2a0ac57c8630fca14fac56c1e1275262ae12b8253055a0882894c6c9225162a63ab8b0ab14f29bcaa95855959228e486956f3b0aa5bcac52c74b1f0229b474a58a3981a35fc95e93790b3e62860fd922a9f1f0e647c7589f99265f82c4ec7551ae554861cc9520b11b0b74c46589b912622345ea8bcd1de62db2c4cc45901264082a63c54d11110fc61f894c6a54f0e6c30292a6b12f1ffcc2e589586ce2b52c49c39d1f25259e1a8948f0636070c4b358918f364ec2c47c7950c0a3db27ceca5b1f3962363cb8882a92b18d4ba9857121c609d460b431f80d6460ca4a831eb117193491c4fd78c02152c7eb588980da190c2b85887a0226064610907b310b01b42b858198fce072c63a49258aaa249287ec89321f906f63a881bca46f1b0491b4eeb8eb23baabc5c01b2f1557fe05d95fea09b16dc8264fe18fb63f829e6c8df279950be2ec942e99b70bcc66d4d198bba3462afcc7712bf15c063a79818adbf1d5cb80495185ee2542aedc8512dbd552663c95da86170c2caa45873906e23e215ac2b5273a1f5a9acc75126b11b9e3f386e6a1a30d9c868451591be1452817c817205d14662e08518aa470464a91578b8bf65e2a826c553209956fe36995be9fc323747f0509d86ce4272527c351149d36162df8d84a087229c82151938b72464a4d3c36b134d4f2633a93c8a4a3172c9284d8388f6360abc2c5b730e547ce3a591f29d0f0d9474344c3914e130aba4c0312f095b362dd9748ad131b4cb664d198ee23462afcc5dd2bf159763b5965cabf704ecafd4c25a29a5a223e3c7c7184955de0fb9576a6f7190c9bd53778b6e4ddac36c6c130d94246364909083eb1d440fa57cd86125f32b74c30d2dd14d262e99348acd70034b35567d8d7a59f2b3fc5dd2cfd335e46f8cd6ac5b58b407d55318ec254c298dc5cf263555a600695689cbb18dc72e558387f2560a6dcc77f1b7155762e1955c92a315644a84c7b915231eabf0c5b92fc15f9641f97e4adbf1c4cb6f4be7915a2f9a0ddc6c10375620e2ef85aaabb70a4caed58818aaa5922720c6d31c8161fe3a688b8aa8f1b34aa353378b7e4cdaa79c54b29e561f610b90bc9ff71b5c7fd584b880a612aa49c8a529250de627b837897c70c445f14add91622b72ae1c8a52b85553e01a954ea52b13dc94a587b886e13ba63cc29318f161e6610894717f661b44905877a2be1162c3ac06d0c86529ac39c06d0c864302c1bc1670d1260dac38c66530df059c348586d901607e4391586b90164bb4391586990122feac33c3d5103a23cac32c81503fa5b1ac31c6631b5d2af63f68abcaa1716b4a8585b2a64311b499057a596322b4c587809921a52cdebd28b36ac6317b42d696310b5561862f888d6b0bf2ec45908ae916d242ec5835825b04a2edac2ec7db27a5616e4458fdd0a99311e6238726b0b31d745854d0782de341ac2bd8570eba1d54583585796d21d5c57b4e258abe3892c2ac6c91e494ea60ed93a8b0a7241c4694cdb80d60d5466d551d8c0a5472866c603309933de03585bd145a271467b90cd064161463019406b09f06e4a4757e78d5a5f9c31751258d921fb438387092e424492c26c39d11b1612ec1c835b15a5612649a8232b08f3db4481901d0c0d61160ed8c66b0870e548a650cd83724332c20c39d22994dc63a88c7ea1c3243c2a5937111b137062dc85530d6a4382125c90f0bfe23646e0824ab07f244c301839b11b1337e4538cdeb07b229c1bf88d2b07711b429684caa6e3370435786a7026e05540c34dc1921e152c6e086a701e648b4269843526e1092e487854b0d5e1a9c09b9753030e00cc018824b111622243f7884ea6930dac9a4552185ce095412b81a52b0943868709520a63f06e498f583986a20d5456b568b977e2f343a585f10c0a32f2a90c5530d6a261461c84530e9e6064b4586e90ffa5482c1bd22b0b3d60d600681e8b0672e4cb598b573063493c576582f8d6a114cc11582d8eba2c025c6d6b32e352c5e5c48b17168e2becb288b8cb057235407b8606b053002cb5d8632b04f0dfca3a5825964e2dbc58690bb15dd3c866168f20a05318148145823a36e15bac10cbc90fb63e0490c8c74b03f0b3c694581d86a60dac56a4a4f949e4de2c0dc9130c0606141cd957500664f02c0bd0e11ae5603e4dc82d0afe718b4315941d2e51440e5e68bb516da2e4cbc49102af435fcc5ea42b985720882bc4cbcd100e2f52bacc0332f115d3e8988aecae2b0a4c3874f39914e0e3c79c56df97861ffc5e454938c9617d42c35231a4621c828d8d1b10d4d0c0e1819492a287030c02c51038aa6114c2dc98192e2a29bc3f387e52dbd32f65d48b930b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c77e8b0b06ca6264c628b3f318607dcc63c09f287d63167448a39060e0fe41c59499068e2db40479410b1333a248b585b712ea28b4576974f2f1e01ac0b7931b0c8210ac6e598989dfb2ea42db8e89147228244ba8553306e0e74c208b6d2e363bf423b94110cc210ac3938c49316b07b4a1c8b3eb06f2ea4576806b06ce4c6c9c7808f060e0fe41c48346a2471b6c811916b0e2233de57b949915e510ae23c842b0e4127e61c4943917d607b48914231964a60dc67b8ba904da2e044fc875d0aa616dcc5c86db147216dc5168365138a25d4a4e96b315da5d3cbc78093228a01ac0b7864108b2036c4f9823112420bd474b49f99752154c2db98b90db622c42db8a39145a154cb59974f2f1e55848a286410ee611644fc8a78b06f33dc5c0826d114662d4c1b91258e922f3458589030eba54ac4698b6d311e0e7c9738c5895d34c545744cfb99f62cea67bcb2517522e04892855304da16dc67b98b994722744c5c569f91461e248944cf79702154c2db912519ee09b451c8a2d11462f34a4e96b315da5e3c5858789012e024c2cf9145088611ec83191292da14496c5a826d19ee3a24b4f88a3179a1e24c47912516da3ae45e358c39d1245ac4e881f7257a1c9c9bc98c1879e48aac5ec11107755a7e5c0969f317a2e94bec89032a565c2ac5ec975179a2bb4bec890300d60d9c98d952b271e023c01b83f9316f045ca044cf7964a62dc1368b8119ee62f45d458bf8d662faac5ec5b7147227442a998b997aa5acc5c6859f293211ec23c887f167d33de5c098b704da1e4451688a331722b841b38df719ee18d4c5dc6cb0d9a5cda6fdc6b31bf562e6b4f8791147228b44518bcd293a5acc576978f011e02642218b3f225232940f696d0b16f2e041369837316b4c545905837b06e621ec498903179960de4ba88a32d3e2f34576890300d60d9c9d9938ead17198caaf4f038a763c0c8874dfb9bf6329290dc2cf0eae0d949bd85b70aa628b44e28a391d12167c8b5847924362b2c5668acf1e02296c49c886310ba4ddcb4593e128524b6c1ea82f7306d5a2e4a78947150a24843f582f72079486e23d85b726be619c476922b17f6224487192db20f505ae0b5869098af295c54a8863058e4704334866717f6315c9b651c195922a5452b91c10d29481e21286eca38323cc2048862a2db0c1c1c583489023204461050b994c632ecc4350298b6e4c6c8e090989aab201c65e87e5059e0d943a586b514ca269474486ed21722874540916b084a115c4f9895312420f5c17b8d28997b486c756487f85e60f4c1a88ee6853f39ec890426d964a09b4903829f1752246c5c98bbf17022d5cbc48bb5179a2f54b5985530b6e1ad43a5937b197a3c5c8b6847b08f2271451c8e8910fe52747c28891011e31240f68b3f060e40a4c48834915da4ef41a78e96853f09b43078b9317522efc5c08b57176a2f342a985b70d6a1d2c65e98b5178e5b8cb4587ff14fa2a54845885d10b60b341638535316e19949bd8f17129e00a423c89b3143613843dd825d053e00043918d7b1aa962de29a87ff0e961ad42db855317f640144d789ef00da4decc448c1b06f228a43dd8c7d053e307ac5ad2973141628e01b83fd30655a2e74489c512ea28b4532849f176a2efc5e6874b0d6a2ea42db8bc72dca469475d844316164344236879b15da5a2c8f458a1adce60cc01b9395a72a0c3c08c92beb067045cbe897e58062534475055a78c0a518e3cd9462a9a313b437f5395907e09bcbf286d509da1f5a94bd30709d620f4315863329de1fec1db87d2a40f09b4458889d17262ea45df8b8116ae256cacf9789179a154c2db86b517aa5acc3a5937b1e2e11ec23c887f112245b44e28a391d1252747c2808f03da312459f8349069e0e2c1c48aed277a3a5a8b6c6b50b6e154c3a58f1708f6295c54a8ac926ee619c9af895322da251a43fc74b0d6a23b45648a65145a481c4c8981920224e52414d4ef0ff51ede1fd883f29b909b65929297262a09b45ea8bbf17022ed43db88912d8613ac4148c6329a218d461d8631001e044436a887ea9a35acc5ab8ba917aa2e4c428983331422cfa3dbcb5717022ea45c996b326f6154c5df86b50b6e2f54283860f29a20c1cc1986350c8230eca6b9709178e23b481e8ac9158e0bd417b8a3914f61edaa6bc4eb10523e9c631800ea8130c1c1a394d706994a5e592931504da2e4c5ea8ba9177e2e045ab8bb52d6662d444896c3252e2cfc18398331f4e18d461d800f2c4e3dccad397d0a52f4dec2db855310a20f4c1a898a10c6a190461d93f7001e0644bcb89e11592619c479881b252e1034c51816713825022bcbc35113a228e495e9379066a5e5c2cf58a186a20f4c2db8553144e628452b8ac90d1a61c4c3388f31036254c50f8541250228a460698a300063b9ac50c553145a274451c90e3257a4de42cf81fd314162d65c08ba916ae2e4cb59937b177e1ad45ea94d1060e60cc31a8c3b316a2b24c318bc731663e9c00758b59702190418386b5172616dc2a98a2d138a28e49038991293a167c17b808f08f224844a39627068e0d3c1c593390ada5e3ac19d6b317522e4cc198a2707165ccc5b655a7822e569ac59c8f111da0f343fe8f72ae6718143ca88d6a62b240ca9589032fb2532a3dbc59f08f2249c50a894b09c21f8c3db426d9726) (q (ReplayFast.packedGroup 6 0x2c645ea871716161d5c2b647178cc623b447996c3179a2cfc57683cd0d921fb455e8d67205200dc04798b68adb2b2454a8a5713c215b438b85b71592295c4f0866326be4ddc8e0937b16162bb429a936d1c6d1c5e586905515dd15b636d80c719ee15b41b28e63059e198cc31935f11da619c9bb886326f6224429a802f12a62a143f58231a5b6362c76b4109879e0b1c20740cb964a09b40258ac91702032c118849f0eaa1c5c3b98109310e2ba23b9c7911146621c3038a351eda0e2459d471788565acc4518bd5167e23b4a2f96c28463032c5c0826d0e2e0634118810915d908c62db823115da228c6fb8b3f0c6a0fe41c48beb1876513c60147178196012c5648a5713c22e04136871712fa04240b7836700d6088c2db85530db622c44cd8a29146635fc4bd8f7126364d5c06d808f003224f44a1895314f21dcc163840f079a0f5467e8b409337088c36d96b3133504260b7836700d616dc2a98099269e40a44b88c0d1afe04242d1499b9bee19048c185b702de0d9c035902901262b9c06d8ab113363c548a24ae792e625c468f8d7f228a408c17a831a93370064558893d000a11e435f899b0e524bb40ff471784da012c5648ae71631042638b859d287d032e13687911702012c5648a951146032c24f8b8f0c0e30747b68a3507121e442db88a302122e3459f4b8f88ee1e442db88a3073a3074c49890317c228a463e8d7f22f6448c3938b8f1bf52f8623b85b70aa6622467d8b8d14ea29dc50689bf13ae464cbf092bd0cc227e45e64b8d88ee16dc8918d730e4e2f8435985b714762e345e64cfb8aa616dcc4484771bf629d450689bf23265f842d186610cca023c67d89f98a7a27e26fdc477316a1c9a60ecb6717a92f86bf08b8fa2963e2a5c6c53d1b4d2d9e2db8663292e4f62065c26d1702012c52b8a95159206340654b19967e52645b64ae7b0825a2c5b749f9a6da218a215cbd52d66557a0c6d84116d9032e11185b7019625f4035836702de06345148a3318fa25ec4e591232636036c0498019127a248436082f50e46064c74b418d92fa05bc1b3806b044616dc36d818d147628fc622897b224610aa4bec8a315de198cc3188f315ce0f4c3648beb15a906362db82230aa61b6c576806b06ce05bc6fb91830c6a1904221897d1ee2063453a897901b60064558893f228a41ec341827d171d06360b7836700d6088c2db855311461b6c8918ab108b2036c4fd89731a3e06344fc98bb17d527e65a086631a02619c497497dad3e2f54c318bc6831b0bcc6f340cb8b6e032c0c68a3e819716dc0658231946606364bd9836819716dc065810994ea25e4c1b40cba62a154c2db88a30db6448c4fc8aed06ce05bc8c18bcd306e2cfc7b8987712e20bcc04c89f3181a485a025cb5714722e042a9826d114608c44288efd00962c6459385b70cc6434cab0859f011e2c4c236878f01961d5c578818d2f4a246cc4840cb8aa628e458c86632ac22c4c4288e8913a21b6c0848af101962b4ca4c8b0f2f720d640fb889524d5032e744916b059e16dc51c85530cc6167c23c847b2ac2434c4d28a2d02de0dc40498d011e06418c8118237019615ca084c55314722c64331956116261e3c2db859f08da434c0478e89114606346fd97a480972ea4118804b0eaa1d5c5c08efd147227444ba8a2d0aa609b436d85b702122c34331859f08f611e443f8cf712fa01ac1b3816f085737dc8c180db0c822ac2084cb810aa628e42db8a2d0462012c3aa874910a23bf413688a30db610ac1ce81090ada198c869859f011e11b423c818d16560c1c6528347040e0f345f58f0917c21b2c5b38a53001e40f49bb803918760bd431a90230add06361ce801b0c0a3d9c269818d006615422b6cb6f29322d02084c5b70aa60bcc1a8810930822dba215cb810b6e08c477e88511472154c13688a31719042651c89d10cc649ac38b859e80972ea47449123170208c477e8a3904da1b6c30785b70ada486c4be804b08ee5f84a0887270cc2198c04781ed189245b45a0404b8db6486c4be85530b6e28b4c448e89224626940258cf702120d94167916b0c8210ac76b8c1d0ae5448e23c97ae9daf24f44a38017038a08e2215ce89138a1b6c2158459224627ec17b92db005104267448cf722d60b3c1b28553147216dc51689a50db615bc871842b1dae24844948167127a25bc00b80a3046e4d6c831404b8aa616dc51698891d12274436d82f3257a1c44bbd8641009615cc03298c305e60424586577b8db6486c4be85530b6e28b4744856f21c610ac891853b22be630c54d8b0d14b64d7290dca390b6e28b4744897500d60d9c0b78df72636460c06d8641012610ac90d97e11b96198c586521b956245ac811497d95de2b44331921a8adb09b45c085531dfa16dcc5c977a8213198c1e9979680973a243888553085615b422c902313e6027c025897d02115dee11185b71d1228e44ba8a2d11461b6cbbd806b06ce05bc6fb9183269e036c320842b15625f846b986630d662fac5a04ab180322ac422c577b8b6e3a2451c89d10aa62bbc33190d30b3e023c23d847910fe2b546fdcdfb17d52e3648d8b8d15da5274c48977a9dfb3bf45924fed88ee3fb276bc92113e6408cc3b853b1dae2a6a77ec26d046221444ba8b81175216dc77e87570eaa2c2c5b69841306d3bf65d485b713a2) (ReplayFast.packedGroup 6 0x431c2b489ed03f6298c68f81cb20ee387c98b4b7b977e2ea47908b4516f62b6c5968ba519f53c860258f210c6a5fca790d6d715da2c945da8b57167e2db4b84806b07a63c8447750a5a202226cb4c90a4a2032e0402587971f361b9c5d44b67861a4452373caed164a1b9c5ab45a9977e2e040259125011e190c1c48e0b0b52226c45390a521ca195c5d48b67159225d4880512587120c1c65285b32a160d1c103863307ee34d408c970ea14b292cb8545a9a75a16a26bdcbb516da2f1c3a78c771af638b22d4cbbf00962fac32187970712235c42386571cf616a42d9808f21ca2ea48528ac912ea2e04880cb5715da4c6c59250a580962fac32187970712235c42386571cf616a487285b3011e2e045b3cb572dae5c245768b25176a2db45e388ef26361d3c1e68977214a58ba32bc04b0c861e5c4518f9b0cae2d9c2f690fd18ad3f6e7ed97d311e13d0603580da98af16ac2d68c5709123d0287ec8a32d3e3c2422e93a096cf012c32b8b66a1a343445ad85cf15b143462e585d915b542762d585ad283a30721dcc8a30d925a7c3f69721077218ca814c16f15d93f6e6d78fda9fbf31a43834f9b873a618232bc8a3060e2fac36586cd001e046405c80590cae30ea7cac55109a53e4e4539482974b2d1456d835b16592e8e3c8839331592e7e5cf8ba516c237c45d14f2b8712490a581d85717762c0c3b78b649c6f2f1c5928bbf16163a1c59f46438096190c71b85ed2f422cec183804b1c6e17c448d88a317d61b2c366800f023202e402c8f1f25ee0dfc61d813b01193c7e1c48f929c6f190c71b8f1f1e5615b27a0d1fb1c753cae3218f1f2f4238dc48d804b1f3e2f862d694bb1e562f8278fc91b0096228c468878f0b56586ca0e90de9c6f190c48d884500963c7cbd08f411c6d3e2e5e38b2516ae2f34b288b0a9c6f16ac2d69631091202ecb13803704d6084471b82be9e830e247cd4f1f91462fac78ec6cb0d9a16b478ac0b9001d3c0ebe385b28b5316a421e95c519493bf62e790d095f32be45be4ec397822d645db8bcf161a2f24aed874b2ca2608459381b9304d3b062688439296d38de14582ee9c170c1c1fa94de9bf75cbc71c4df786a20d645784d8b961a2f24aed96509b030d447054d6383be1c2a69dc6951a7636ba683c11921ca02e45c64cfb87a6341a67bc1df0e11315e2d585ad087630768fd86328c874eb43218b8097c316b4b8180bc971f3f9c61d4b8dac3e01625b3c04b16773f9cbf94ab185620952547c2930795190e547804b15622ea45da8b57177e2c945ea8bcd08562c2c35a874b2f120d9465e87d921ca2bb403585cf02de190c5b68b3b0dae58c259dc307009658c4adc8ae9851e07aa558ca8f00962ac45d4891b176a2d5c5df8b2517aa2f3457686b50e965e2403583670b9e05bc3218b6d1f360e24373cb3f05e60f4c84e464388a614f49e98d330fca1f9c3218c57145a27146b186e6908f0c1c5f583891f4e1b5c0078847023202e41fb8cf115cf34d41a44ab18446031c1ce891b176a2d5c5df8b2517aa2f347cd86b50e965e245b68ba908a6172c29e93d30fca1f9c62b8a65145a282463b84b103860054a0b8e20951f228c784830f061a003c27690df14f31b247608937926e18c24cdc421031304d40c4497da36e37d24a1c4eb0c61012e692804a926f044491c48e387364532410d7e5006d1dcea9594ca8adb2f54b84856c8e2f240c7ab468b96ae2f1c59f8b0b0ffe6292344c5531b0115b65df8b57176a2f545858f1f167d10aebdf8bd484db2f345b68ec3178d08c601587f680974eb402540f58e1e119c384404b80962e4a065c75525b9012e5df8ba916ae09b40258b8101ea032a0c6c68d0a1e2a3c41040f58ffa03d462c8bcc81eb2c9447285b70ffa154c451860f0ffe202c4048bc70d9203d459f82f306a206344e88a39257a24bc47195d313221c6487e809f0b45063659288a3178e1b2407a8b3f08562bb41a8939511ca16dc30789e114ae2a542b6987112ae24bc4a088e3031a1dcc58582cf046224041e683fd081e00dc3448f411fbd08c62db925104621a320c6c42b06a20bcc2db85530446063400a84770eaa14f42578901140e28141e689ed181a57422b6c9e1164a10ac576835105e6228c32086430d1615b43b98b0b059e07dc7028bfb20f64b6c0e29849138d15b652b8223031a1d5429e856c8d171994342890126da3c722b6c4770b6e5f8434a8a3b02ce282c880895688574a0ca5e40f5860e0fe48908fa72fc5032e136804b2f122f54b8486c90fda2af46b3970a80972d5c5d48b2504da10ac065804b152a2e04451856d0d161dcc1a882f308ee154c4518b0b245e07dc96f8aed0e4e2f3453b87891eda5f6448189d72a56234c199803701d203d41e68f948d17127c451868b0e921d74c2b984715e51a2e24f88a316162cfc96f8717179915b6136842b0196012c5c088a30ada1dcc19388a316162db43c7868b179a240cc4788f3873e234a345c35105e62a544f08e63059e3814431868b126e08c629a853b06a20b3c70282f32f0a102c1e7895304624012345c6430d1650a408490048adb09b421580cb009627842b64773b152449238bc789308d15b65858b3f16320fe45769055179a240c47e442b964a032c5c0804b159210ac5ea985916cd10ae5c080cb00962b24136842b1592))) (q (q (ReplayFast.packedGroup 6 0x356e1878d5aaaa35cec82f553984de1b247c4830f2a715516186950b2dd154e613786c91ee61f5cb8c905eaa57526410f878f29f200dc5559521126f13ac49b864d291a5d4aa90d3832a421c343838231273d548622e93a1001e542c38491db0fed542e52e98bd273d53e608b8aab22964e0cba9980d220553c6a4c878f009617fc00d839d29e200c455580c52d9153c6afe822103aa4d8412b44158a92222417284152ea61ab28dbcdc7236e2d8aa74c3b10c61537ebfc8bae83bb34940ee54d1921e1e5ca9090cd003d07769d681dca36f60b45d64439869a4cfc1dd41dd83ba10e4373804b236e10e40ee890f2e0e1a723fcc7f9151d23ce47986030d4d1a765c98b81176a2db45928b0b0d3a2bb2a5ecb9317022efc5da94f916d91a762a9934883bb012c8db890f0f2e433400f869d05ba52f41c9825703ba5afaa5ed1b70096243c3cb90cd276652f48db869d0096243c3cb90cd003e4ecc21c88d129a2044454782dd006200d4025890f0f2e433400f988d10564fe47ee96d704a20bc40dc8f5317262e042a9898f138242eaa68d4d118f218b2a68c2dd0f2e243cc46888b1fba1a646284fdd806200d415b93f907760944088939e8d3b4eb402591b7121e1e5c866869d006e1524479864d2ea60b8c5478fdc8d3b012c8db869d009646dc4878797219a4ecca5ec3cd167e52d65c98b81164a336c576469d822e243c3cb90cd27662aac060815f0d3a23427acc00d20bd10e68db87890096243c7ac84390a9252f4479864d2ea631a41458fdc91e7581c3564439809646dc7ac8439296a4eb4479426184c2575a479d4bd0f12243c47954bd8f12243c30188d0a96b012c3c4890f219a007c01b94b50c9a044431654b585ba1e24634802d311a077c9fc82509eb31e24025890f006600c44688f592296213c326869918d222027acd69f2382118a21cc04b236e243c78f97070f12195ca5a80350a92584429397e70c9a5d4c634888b05123d64635843908c552d602586572c56525e5559376a91b1b2413492390fa9520e301925d0f422342755c04b0cfe183c755546d85e651b28dbcd25236d24de9fb8c3b126e5f0aa11c4ed27ee5d4c63c9694a36f012c33f860f236e3aaaa04c307077609ac0d69409284658baa08c34d282258baa0bc3071f4e2d9c0078119155618cc98bc4eb2c4d46de8db83cd262e5b5cbe58bd5178623ba8dbd31715565aac9bb800f0d9622841788bd52dae2f0c8db97d32af25f7435e8b9317022db42a98755302d50461c5933ea7b31d546fd5377ad56300c5f5531780961b24ae7864d2ea648e4b4a975d2d5613b4b6d51038e1a0a443834eab9d562e026cdcbc31b353aae5df8bb51d56440c5df51b7978646da34ec69d0c594b765b3977ea45f2e4c5df8b6d15da2c2c9178b3ea437470408b8aab2fa2003a8e0c031006653428dbd7cb11dd452e08b862c95cf0e7451a4657822e0c1c1fb955087d75d4c316404b80962b9c924914b07d617b42d585ad09121214a5a890329d2445401b83fb272a240455593f9001e0c34b5594e12dc63d4c32b80bd214245b65da8bbf0d162f32850c79b1f35195e2f686571e5650e400e88cb2141452e4ad8ae6a24b18cc59dc3ab12010fae02583eb167544560198c3d07fa60cca9343eb80962b9caf58beb2e060fac4cdc52722e90fae1fc88fd2bd64fe49f39439119a16aa16fc2df07d6266a3fdc02b0ff544065df8b0b167e07dcb6850fd8bda16ac2d68489090a43f418686d704e22d9ca8b88a7114600dc1f294dd077e07ac7ff50fd801e5d9c55583e52a4542ee5928b3f05e62c9459f8aed214b0d5474b4e37873224443cb88d29a0f17b49214ae79a4a07c232bc0b307162b9c82d464385ba082c12a45a9977e2ed435a865687731e5c7cd41f18c8616a40f894fd114e228c1dc8bd50ada1ea44288b5729e238da1dcc1f10772012c2d488a3114e226c2f6963129765c0c57497cc83e34eb468383b90c86012c2f6879511ae16a41cf81f10ada17b471e4f21977e2c945ab8b0b291a2cfa71ec5ad0b5602b424293832a8907c602583b90bda190c3ca88d71a0e16a41cf90fd16ce53842d681f12a7d38de5c08bbf164a2d5c5858b3f2d6a2ed417981f708aa49ac4e78a631a3e3ab484a92db20dd341e02583b90bda190c3ca88d717d60dfcae68d071c6e3b0424484851fce38f271bc3071c6d341e183804b16ce3e9c68343b98b520ee445388a30dce0ee445188a70b52012c8728cfa97c30fd4b604b4d887e10f45bd43b9a75a2f542d483b9169a2f845f585a9060e012c67d8e378d961b34683cd07001d2f862d483b9009643945a6cbbf16ae2c2c5b6875d1c6d0ee62d4864307722f8467d4b4396522d0c56b8af5169a2c4417990ba99f72e0457697ff164a2ed45858b6d112e4d225f0c64300960ee42d490e50dcd2e9605685ae8dcf2e045da8b6d08a65ad22d4cbd50096190c2d486e7108e17b45f094bb0b5616b41ce9703090a02b401b800f05ba0814a9c46e78096190c2d486e70bda5a64a5d970a908f17b41c491251c1652ec6ea46e78096190c3cb85a90bda32e47cd884717521b9c5c045a997aa4eb42d44b7bae5218ca32bc74f18ed16a62d486570c861e5c02588b1214a5b5c5bd85f1073a6184a7e8b81177e3d4cacf8b57167e2db4b848bc70e9e0f4c17983511922) (ReplayFast.packedGroup 6 0x228c453941d050e42745c68633022e226ca7892c11d550a1e10f804b0496541ca0e8633022e17a4b0d97531faa193423688a321ca061c143890f169a1abc7a9852d0a9210ac8db8b6d177e2f545c0970916162bb400985d324610a1e10f804b0496541ca0e8633022e17a4b0d97531faa16b445188a7113a226c5c0849b2c4e316c1a19711050e5e3449b449baa0e11b445188a71d565b8ca5a424b9a4a092a241cb5914cd10ae2418036849710ac10f88a3114e012c125849b0dce126c025821f114610ac12586a52dae243ca7e88b10f2e567c59f8b6d17262efc5c082f31b81126e025821f0856228c125849b17c222c445386a51ea646dc32b8549121e23cc31a959f16da2e4c5c093bd08a6154c2dc8f4684971e54125449b843e2274451804b0cae00dc1fa8aab2d5210ac487889b09362e545e197e9267e231c355834d0c52084423596d8972b2f8410f88a3236e2274352804b0cae00dc1fa8f530716442c97b962f011e07b46bd8bc117062e54861971f26162dba6bdc21f1146229c4588f532b3e2efc5c093bd1af52f86025821f0cae10ac48788a311361e5c2418b59049600dc2a48be102325fa499f86ad194a5d4c103846b05c657b44444be18c5a18ccba982e31b852f0e44e96a9267e0d1a352c42b043e228c453889b0096292c35296bf04d21fbcb4a8c191bc61274a798a67171b1b9c5acc90f0f2e4332352c04b17c2195c01b44838712382a215c21f11462e04453842b09062f5459f8f531726154c5c6448388562114727821f1146229ca7e804b0cae1a941fa96270906362c5e18b589b17012c10f88a32c4e15142ff889d11361e6c87e8119076e362c0078525040e18acbc69752a1fb18b431997832143149426546a58096087c32b88a30856211472788a7113a5aa455586a5126d362e2a285ff114614ac6f186292a26132a5accbc1179e2d646c58bb68d4b0e24bc39749289e120c007442b843e228c453889b009610ac3528eab913a226cb548aab0222508c547939f2d8910ae025821f0cae393c2ff88a3114e226c5df97891d56589c2a28c0909d618d4ba98fd92eba316c3ec8cbd0f36132c2698443003610aa755c21f177e5e2402586571c9e228c453889d11365aa47d48eab197a1f64bad94109d5717fc44e879b07125e1c46c834718121a8ca8e933e9c9f087c4518eaa8d4b56c4352421f809607742f4821f122641f48df8ceb213a1e6c87e8c56843f012c0ee8e4f275a087a727c5e90b5a541c487957311aa507431990a1213a038c357854927ce393a850d5072ae65074319890f0bd22fac87293e72fd215243574b4dab523f243e9421f809607742f485ad2a0e087c5c08b25169a12242429417108a3c4c007830d114206d40d89517006e15941e683f5017a42846fb4565861a15941dd828b2de1505e0478b67282e003c59f8aab015a60e417983cd066a273c68f946d15d92d360ee804b2a0e11b410f8b4d29e35b8c5c094b597aa5c24a5a4b4d80960774a83941d0c6604642f4961b2ea63f5410f8b8108da2d9ca0b800f169a30643eb87d90ffa52d65b68bbf29ea2ed210fd5070bd25aac10f8e3d090a58c4bbf8c56843f5aaca8385e92c3650743269753291a18cc08c800f270610d45f591030f22366a0eecd25009607742ff821f121e3452a04c1570d5d3f8635e87b89e7b1d5c7314d9badae2efc5ea8bcd16ae2c2c59f8bc71b363a2cb6f4ec397aa2ed45e68b5716163f845e346a5adba5d74aa68402843f4eb4761821f079a1a946fbcbbf17aa2f345ab8b3f164a3c8458597891bee0bcc4e9875703ee3114391888d19211a9602581dd1d86087c53385ff00360e749308403006a1a92761c04b03ba17fc7958f3d2812505c5e18ec2a813012c0ee8f3d0bfe3cac00e821f07ea0fdc1e6878f28be2efc5ea8bcd178e00dc58585450eae134c2368dfa9e7b077402585ff1e565264a0b893697875b8c5e18cbd977e2ed45e68b57164a32f45854b8dad862d5c5928d9b14f30bcc80a46a58bfe1e6c00d90cd073a4edc35293c0843f087c53c8a6797aa2cfc5ab83d32969120e2a284832b3a14aa215cbbf176a2f34ba786b514ce3cf210fca79043e0774215804b0bfe518a53cc21f009607742ff8f2b14f22e34a048ec31786502402585ff1e5653a67c58bb4a8130c1c1378fa7077604645b3800e971b0c1c1c58347221602ac0078fa7126d29e62ff8f2b060e29e432b8aab017e0d3410d81b1291529e62ff8f2b060e0e2c1a283470cae086c055940903620444547975b126f2ed45ea8bc31f15087e02581dd0bfe1e3ca748a79003a234410f8035276e1a7c61d9544843f29e40ee878f126e525c10f8aab2a4124de49b804a94f353a402581dd0f1e17fc79594f10062030c53c94f9061e04645c654f9a70600c401a94f9001e08140ea96e8a9f31174970c70722061fda6adc55325c129e613794f914f2356c0074a798d9213b422e95d5311629e2a7cc30d2a8e3dcaa78c1dd009617fc79594e90f1e24dca78803715564e0ca958f6329f154ae1188a8ea9f35cec60054f18f1e17fc08b8aab0182057c46886a30c5924de90d8937006d53a602581dd0f1e53c4a7c952b006a54e4aa2800b061e046491283bb2ea613c4a745545a7065544186826b0776542c0888a8f0e1154e601a86c904de54e415d95452aa2)) (q (ReplayFast.packedGroup 6 0x120e692804b04261df404486e71daa126c00796bf118a2ccc487828b18f2220c44588310d3200dc37f88d1022e10ecb54874307ee120c10c46e7904a5afc25fc2690fde1f42109c8c3061a0034044893700962cccb5788a31c76045ca1682130f0a2ba2109c00d1c76045c01b8213285a0c34b5788a316662cb45c688f305621b9c1478913307e07ac1cc825511b212fc00f46e7801a13c431586330c9a045c37348c38112230c1df96be918b58d4a8348c39b82012c49b87770f0a230c1838d7a9187012c3c180890a9e24dc3bb8785114222f446188c52a2655d4ba982851af6382c1dd97bd2331382e1fa8157006d370649b808900962cb476a800f093610d421d84872ea61bfc3198031171a37041df80890c9a012c3a087fd166622c41d7939f11422d0c1588fdd049e0e7400f4de39146440a6e0cb33042e083457c83bf1af5362e8558bb69af72f5459f8b5707a63b0a5a1cf8b2b3d2be6451905e926f0224025893716861e0c57c830d2d7e5abc45e88c32aea055c01b942d05224d0a57cd21b15f12d0e49b8271061a022402588b12d7e2cccb5794fd16860f345c683f707ce0a3c0db82091b812d0e90d8b43052250b249bc04b1af61e0c3bb80890a9e362c49b8c3b006e31e49a14937926e003c2768fd89b175afc0158b330062470490d800f2a46055c187808d117a180c3574d7b8112012cb5f8b330056362c01891c12436003ca91815d07ce02346bd8dc38be216b26c5cb8d15562d0c00787f109da00dc41d8fd89af7012c0448b332d7e00ac6bd88b10062470490d800f2dda548c1e6815d02ae0c3c31a805b011a2284a7e8d8b0e86125c7b38dc1ab3e2f3459f8b0b16ae4ef41798351303d362ea7e82191ece2e4c5c08b3f16ae2db417983510b7243026bdcd0f171a2a3c5a14d0f87ee486a62fcb8118a32ea42db8b9297ff2e3c0074be187362a825e1c8a304950f961f383e5006d022604483ab2dfd2e363528d3518b61d02102c2bd1095022602582050efa2aac04491f91b522e341868ddb2d5e00dc08b96a881130814555804b0efa47e40448033006a20bc2b28dbf0e7e1244007830d041206b41dd81111a4a1df4c028f7918ba2a3a5e0cbb50ae6114c5b64b95ad662ea45c98b57167e50642cf40899a4a2aac025877d171a00341868ddb006e045cb5492250776069c0d68743092e5c741e5920101120e540c7c0c1031e057a044d73301112e36555804b0efa3f9c24dc62b0c5a045c24d86a49713122cab84b7b8096003ca708b4d89222ffa599c30118b92c5e5da8bcd167e2c2c77a8b24840b3494102426183b200b2102c04b040a3f9c61d862b0c5a098424a8b170a4e5ca4720800e84c330ec31691f904c2229c088811716664e7ca1696350b56230c5964b338c5a044408b8c3b27ee003c373d39f285909864508beb061a58d4b9442058096081436886d32db5081613080350066081402586e70f06122c6df852315562d340068b32969b53846004b3398be11a4ab84a4f859e293a373cfe7040a012c13086e72f412c5e01a80332b3a18aa414cb1b05e62cd2373cc3b10724fdcbf142619fce012c41487830dce5aa408888a72e062aac44d8b17006e2cb41308487001e4e7ca7f48299fce081458b97a08dcf012c55591f9040a012c3738829169a1e0c5a18b32969b081437388292f42012c5a1d21b16734d0c01b46e780962c5c373878316672cb424396a0965b1d0c39f82bb10951b9e3738497165710ec31546e7840a2c5cb71891b00965a84aeb8beb114218b401582f1060248f408b968f1f5200dc59580212ad21b9ca3f982a96571e141068742962f2aac025921b27ee003c57ccf73126f20ec01b48f38e82084c0d697ce8dcf1b9c49b88f316fa20045c1493796a2343ca6f48f391e6446c5d548f3b04a2004c2f46e795f21b9c5a18b4a8dcf2ea468794df170e6094c2f88dd162e1b9c2a98d8911e646d456448f397122edcb528b351dde2b8a463cc511141211e1c48fea8dcf2cb45998b2b16722cd435b93d28d4b1d0c9fc873e840b012c45186c70eee08145f596ab11420c3c00796350e861cfc5bd9569041a149c276884a840b012c3bb86c7040a15b48ba42059146012c3bb891b11a62aac10290a70d4a1b9c422d3ad073d1b9e45194968d4b3f9c555804b0eee1b1c451862d022e00dc10696ab0c561d0c24dc43b001d0816451804b0eee234c64d86c70c0e0e54c49901d040a003482f849b114108163638497040a319a2b6c5270a4a1cfa2b2c7410a521d0a24dc4632e1a55a2102d6f70e85012e102804b120a23e4a5c96e7076b149c899426b840a012ca5c83fd120a23e462d924904d617fc46888d50f1e1e54b738545107a1a9c35787f50c9a119c0c380f3099909ae1029315009608141358905297252cc47c87fd2dce20f4b7194bc850f612cc4a426b80960814a5c890511f25b9c293824b8c6604641da9184840b3494102421f8a421aba102c21f0096092c2f485ad11460a1c102879521c10816125804b0bd2087c14394bb0b5a195c01b849b2a0e121445188a7113608141e69691055e09ac62b8df70f360e74a54426bad7e5d740158a8e840b16b432b803715563aac007884504d61594102856c8caf045c0ae96a88937229c44e889b2c62211c05d96272a165f32143c24b043e012ca83846d0bd2) (ReplayFast.packedGroup 6 0xa7c93086f392021ff4a74429fa19a4f02143c26d114a3a94452826d076a0a1c1c5838906fe0a7c36391211dea003a14fc287053e229421cd3cf17d50a7e1bf838b04da22941fc829f119a350ca878439006d0a7e5559642850f22941368287053d10e61ff95ba876b0c24b57429f87f22fac18386d3068e57c499f964e850f22942fe88d704da22941fc8beb0e562402136d249114a0ed4481828704da31c414f96472c625724a5695ff189e445c48092012dc61ff465e429f84da572c2f18287114a0fe45f5843d2f6d09b614383b512062414452826d0872208414f44398bf22a0c3c784612b9a528c7fe429f850e09b445286f307160a7c22d83f917d60c1c36c81b5036210e2379c28704da572445286f2853f2294143829f04da17e46b896428de757ac5f5943903622762136d0ab076a24145d48903179a2db429e8bbf0eaa2e4c2df847724922d5c14388a5178e5d3413697d70ffe1af474496e3088648c454a86f300224b7c0658b0b05821e441c4825703c238f27eec3ff120120861fc939516ce4c1c4104e7b86ca2b4271ed16703be095c146870a989f0c2462746f3850e22942fe838b11ae1bcc2c6807926ed35c614388a505fe228473d8d710362003c21f97230c5535c61bf82ff190a48141a24287876a240c4829249114a2d5c5d490ab050e178cae5846d1ae2315ca318e3d1fb935c65e68bbf178e1ffc5b6909d0eaa14f475d8e89152a216c96f96e315ce2c2a143c3b52156240c48292491ae217e488d85f917262f345df8bc70ffe1af459f8ba916ae2294b718f13176a3f743a58fed28c62c94143964315da110c2e196e51e9a2984534847908f631f46068979284a4af49c7805d188542ae452939516ce43048554d71876a24145d48903179a2db429e8bbf0eaa2e4c2df8477167e49245ab974d04da2f1c53a8a771d125b8c3ee87df0d7a1ffc4bc8a5b13ae2a546b8923125be2c949658b0b06a24af434b92af28ca4e3c09489f8a2371e3c23095e71ffa4e0c08c863329ca42826b8c8a52d560c0426388a10d963a849c180c31ae143f641e84eb099218cc870c6d52e0942ae85580370daa20f426450cd831604cc09b858aa18300ccbf250aba72a3a840078037023233c25f3c6c92bcd2ac601b93f91561131e2fe93bb098e17f4452839517ce119c46b4ffd8bf21184af393e30aa2132a798c0991e613fb62fc8d049fbb5b8c7a9916c9fab3b2c34a4f8b914a3e2a760c8a51d813de616e8036876b3de447e83b511f13e2e2fe925c94db29b496f4f799e6a532a7aec6f708cd3cd67ae82bd11f93bd6452845f15f2233cb214eefab0a0942760c5f90f36234264bc8a50f1e325a755c7f508cd393e2e187571fd9392622f8af89c8311dc0fb835f01325164aa9483b90764e2a705c4970d4937064538e489abb118c57c4ca5914e35725c7c20f071252bc7c14b898ada10ec3524b7b8fb21c1cb714a6790761f5a07bc08901ee0ff4a5c970281ef02240258ca514ce03dc5c48b8f16f52e261fc86d3042a57bca1c8741119623ea5bdcb7b17113296924808898bb2d5c5858b6d175250bc5764bc3801a00dc24b88431ff922f61ca8aa081ef299c044804b16fa2e3c07b8b7b0da60c3401b88bd1a852dee025877714ce2e3c8fc8a67171e012c0448b7d16f600da5cac6b730b92df61fd954081ef012c5c486d3011200dc420856d12022f0c5c4804b0da60c3462e80f68c5f2dd4bd18b7c81ef2e2401b804b0da60224420873f092a03142b282091b7e00842b68d4314ce2e54652862f02223ea46e0818b119a03da317cfe70c5d37060888fa9031603e2652c6071e692e5601088bf11825b2434e4b898112012c8fc8b43801e2ba45c69541006d2ba642084910e7d299e044804b126f2414a5c8d432dcd23ce4888ca08b5f1b1c44d848d0bda3b042d788d701ca0072462c9d11b010cfe018833e8dcf376c01b469b98be2e52235cb5707a62cfa20ac80118c10cfe9d0964e867b0ac4156874084270acc15b87408113012c04482130da21b4c367846b0efa243c19e9763001e20bc20a8aaa867b243c44d877d11a61b3c36986d10906243c3be8033006a003c417854915565844201833d067e3292235c0890096084c36786c70da61b4444f889b08d6244c6778483009600cc479800f02322aac61d83e30c9a11a41de88c50042606c046914288d7012c10986cf08d6120e76a91f888d7022402582130d9e1b1c36986d1113600cc01a800f02322aac61d8633079a100c293852508d61e14761446b8e8a0cf4469869b11ad084e044804b042611ac3be890f105e15242b6888911020a34241446b9a4a11ac186804b2d5e084c0448a670dce18ac28f95128dcf084c0258a670f0a0224235830d2d5e228c59986e72ea6099449b8ae9036d299e0258089042611ac18696af11461b9c2b28209126f08546bd48f3892a541a462c545171111ae692846a906360fc48985ff09a63e3c00e446b8096084c04486e708d61ddc3fa8467169a003c02587770f0a2aac1e68ec288d7022402582130dce15942b686330232003c462849108821cfc291873f0ffa2ccc45883af1142228c23585ff09a620c45a148c394ca1bbc18b89909063083c00d8a668dcf13ac41c930109075d4c31542138112012c109877d0dce120c0068ddb0fdf00dc34cc1171c75)))) (q (q (ReplayFast.packedGroup 6 0x149cbbe93f9068a5e1c1a683a501be17dc2c447ef89b213245df8b6d178e2e4cb7786bd0eb2171448488b3156a311455444d980ae13645e844a788da129c78144d9a75a1364bb68b0489b32c14ac884c909b21fbc6018bbf17522db45e38b57164a175c3ac836911722abc55a8aad1a3e3114606887298070fe48cc4873967e613c59f84c9177e2db43ac8b2516ae015c17e8873079a4f5c9bc812b05c607b4047941a90e72cfc2648bbf0d7a015c48088fd0ffa21cc39096c71d2a11b40f68b0b0b6616acbd380e9049d1fbe02b891d1e96445447e83f9297e316cbb085270b66179460e44d9960a56441df93ad160a300c2c080572da6564426487ef05fa38f41e683f917be136445b8b1f08be2ab459d8c0d236946de08c8ed5305218cc28f828b110946d65c98b57167e2c940078eed1b020c3c08c8aed011e527a71ec4c900ae0bf4555919909b22c7c22f8b3b001d1fbe26480571c7a0fe43f74e3d80ae5802601c0572da62c14ac8864f236a300c1fc93ad0992015c17e84d9163e38f226ccbdf116e13648db4c038992015c17e8aab23324eb46015199860e57ac912883510664662601cbdf116e300c45489010ffa46da601cbdf180622da26ccf53155a30345578bdf177e2e4c5b68bc716ae2cfc5928bb51a46204c95e847709b20bcc9698f68980724043fe91b722065aac60151b7956a31145df8b9316da2f1c6918eb8a36b015c264891d11fa0fe49d687efada62f7c3f788b6a30b242c76f4b3b8d9a07643844b05960a18b408b95e11675348e3a6875916c52c163168d2300ae2474582862b0c5a045c01b8527075623fa6b8c30708252c165828d230c592c16264862b283a18b48c28835160a586c2d985e512020ffc8fd4b05a30a132402b82fd0c5600d47a7862d160a20d401a81111ae1461602b891d1e6931367188c4d2b2535c62a68d71005945b66348e3da73e1c2a6b8c2d917872a3c4424b4385c6095c148888487230e449d247ef956a3114ba644c989921fbc5e186c722da20b43ba89011b522d0c5c64bc3a2da1fbc416805716fa35c461e8037092a16cc2d585e51e4e47ec05e9755001238f49d687490f022f0a8bccbb5164a499c5855175822a38ea8b6c7ef050e3354667988302b212546329167adce24028a1c88d0f7544ce363856d1e9e4b8288dd5c7116d43063b58b62968700cc5a14bb38ec22eca855cbcd0ebe2ed2816cbcd1616398c5ab46fd8dfa119a7fecbcd178e4fb45da4eab979a2f1c9d78bb4954b2a943a24dad979a2ea474f8b6c919f1f6c6d647ef8fde13263678837272a1324a6096708fdf015c46787490fde1dd43c08d71275a2f0e5e88b4d967e2ed459293bd2541231e3688b4d006d1fbe02b8b7d0fde22a436388c70c963d2c42080571ff91fbe4678eab119e015c3d38b7d0fde192c667862b1876045c8fc959d001e2f0c104884125451fbe02b8b7d205a3d2c42087eea05b2df402b86d1169a3ff601b950f1deb349448e4ea191521b1c22f96ab2439233e02b8b7d1ae2233c41688f91202242448583fd006e2ba4750862b18760a7a750c0372da60f34ac88e3d0da60c344508741115a2c940f68be317a222dc5568c0d167e4de45ab4e3d801e0464319851f0a4a1d1410c82e305262212574c6d115d1233e46782869ae32df4af583f9060e21048f38036919f2df43258ccf0c5630ec08b959d053e13c21d3c8a90d8e4b8214fc56d0da62f4a143c057050e3d2c4208b7d2eda4664316428780ae3d2c4208b7d123a532a136c7650ece2bda061d3bd06390166106965a80af09b402b8f2f114a015c2fc826d0f06234448295c315461bcc8558b7d050e00cc420848b2b2e36fcaf58dd30432227cb9b800f28c6090408c80c309a2160c02c42879daa5cd40078551010f121c265405780ae09b4ae58493092a229437990ab2ec5015e8558057050e229413686c711421ddc3798b33061e003c22f8de30e1a1c1c57c9591047651942c792cf0462021a143c26d114a0a7c971828722d209b47558b7d08ca1b4457486fe853f09b4143916900ae233446785791a86543c9ea970d23f21a92143c26d074e2294a498057069e0a1c924829f2dc635c4263839d1b922f345ab8ba9167e2db45858bc7176a2c949de853d1e7e1adc1798eaf152535c64529493053e163402d924900ae0d3c143826d1ae20e4cb218aab079a2ea459f8b9316da2bb459285bf1dda38749c74d71873e2ccc03e91f8853f09b45be8057119a208202bc26d114a0a7c6b886c70eee3e5c22f88a10af218b402b800f035e1594b8687429ae30a7c452826d0e5635c42bc86f32e5935c675588d6968724040ad8e3b0c6610ec6e94aa58da2125a395c9032059126e62e8bb4853f09b4452829f0d8e1ddc7cb8b331bc617f48b3429f84da0a7c1d3c82d18b10a7e143829f003e1cac24d826d074e2a0e5998aa523f10e9e452826d0de60a1c92489d9074d1bce18696ae874f1bccabe83a69043350ca65449b84da2df49899249114a1e1446989032bfa08244ec800f10421b44574864f09352766005830f02323a840618c3b0afa0162410c00f0da22d0c0c7c3fd022e063a395c29f262609b4452917925664eb445292492c862aac1e68bcd16ae2ea45858bc7176a2bb459291712d3a469214fd313050e09b492488a50bfa131c8bc92b30042) (q (ReplayFast.packedGroup 6 0x300a7f2c6c72a753cc63af90c098070fec60183fb30293c0e1c88aec9dab4a6438f83369c8f2efc3a98bcc98ff015c5c04c03906a24025f1cc6b03be00b2332c66525212f0e17f83452d260d32341c665125e2fec4fd98772e8e1a0c13e907a974f44644fc4b9fa9ca595a5aac47908f621cc62485a0969b0be49029022838316dc2a98e990ea63a7c5578ab5155a2adc77c8cbb188a35fc52d9145240a391c8e691411cd243d434880a108f604940b881c130da408a0e0c09f08f611e40508c431d322ad46228aaf19761d4c2db85530d6a40440e0880b28492cf63678785107527665df89d9167d2c8e6918b650eca2eb258fc8ab1cc92c1690c8e3293b332549438c1e90e7157c44b835d10e63b9a0e0c4790142027cc3c922b0fce070472241bf88f632ec9bd92bd013e48ac5fd81a3037e41ec61092810d1920a63a98bbe89932c145b2876b177501e65cf8b7480af132403c805712124bc202bcf0300ad1bfe01880352ce21b3c5c642ab90f60aac3e8458180f6163a14fd5a51169015e9d68d2500ad062e00d936480af062c03c80572efa20d441986fe80af13240c5805700f24664af5829f0c9e56442c18c3d0b023f949248ab312020f344148bd08b0357ac03c84c912020fec01b9647018a2a3c8db429fabd613240c584610886015c03c91990c5630ec7a78525053e151cb23858115665e041e68829174e2c8c5c88b5515d62cf45f18ed49053446c5568c0d2ebd16062fd84d300365ad223ec20f2b2d063e2c08632831701e40c791850315063e02b8079099246644548b1f08fa5af4385418ba47a015c26480792332062c63f864f2b22300c924882913b220cc0c7803693b3015c264807918fe5644601818b247a30f45a6482980f213244ec8828969b56443279199006e151c5e1801d099e122c5a68bd097870b8c5e14c7fa47a18ac31681172b3a5aec264807900ae466491e92af0bc216d423e889d113618b40888117187618ac0c595eb120200dc1db854717a6149401684cf003a5e340f68c7e9dab05bc1798f3098ff2f4488d8aad181a1fba0c5c057099201e48cc85fb1052062c08b83fd187a18cc47e858110e2132a414ced502324284319418b80f2132402b9199247a17ec95795911806193c0c580372c8e5d045e8418b8bf6062c01b854709aa132c00d846d091620a4b2383a100b6031407d48299ea62f445ef88b7155e347c41495a5164a2efc9de8b0b18fe2cfa957c62b0c5a045cace84f12143151c85052498992178462b4fe5831617ec7f251e98bf647a25a6d5a5169948f603c883529d948c610691b5803609428ccc77f05f93ff680588b684230ffc108830906993f96bc583a101f520a641497909d470b74bf64b078ece2c1a71dcbb521f62c2a667cbb51a9e2efa3f7cb9315da2c9459f836f2fe101e666787ef00f1333e9ca807895530e8c1274a3197c62f7c59140df915a442203cc0790c96333c06f83ab2f0103ae00d821881bf132403c864b0be618ac2c48ccf1d4622b488480572302045c0758aa917b6037c5188bd081bf41ac06f40eb999e045c26485f30c96162475188ad221218ac5be88c709e2151424586a901d613326b8cbc7179a3fcc5df4c018ef21b1c88145818a4a10ec71d43a7aa4e056c4804287872e3f9203cd3ad050e01e4454830707f25a5c4504079850e13244548461180216341d38581023201e431994e50a4a132c26687930039332666488b498030a1c4ec8581074d276626485e10bf600244ec4581899211844549383291630021d3c4c9050e22a4230847d00ae0e9cac88f4b297e4b0447e43a7899211843bc83a6850f015c1438bd088fb18b461d811123310a1e02b8ffd00ae132491882871e96564444e86d92bde2f6c24f856708fa132491882870af6160402b8f4b2b22227436c95ef236a48f442446d987fa045c91242878992015c143844308b64924957830707f2228447e86d9036235c448e52af978e2f345da8b25167e0d5c9be524980ae2df47a5977d10821bfa143c057050e3ff61fc9814850f015c924828717b6132424f856708fb5b8c5e38bcd17522ed45928aed177e2cfc3ff97930bb637bcb42922326fa2ad45568ab703fa14d429d8c451afe25e46e2842508ae27cc4fe8ffd12a611f42af805d26ad492626485fb0b1a0a1c9248057099217ec95752c1877e24728dac5290a4646d2957cbdb1ea65b8c8bc801b14624bd442485292c2d28c65e68bbf178e1ffc59296e314622cfc951c52d06ae488a924c28700ae0fec91e92f5060e0aecbd8523d899217ec02b8bdb006a1544518cbcd164a2cfc5df8a3106ae4a22518cf532dc645e45df8a311b8948c602b862b0c5a045c7a58527243a52fcc0a521d96fa00da8a1c16f06b64d3a3ded1430f7928469078a112529486e8f39178a40b140427d868ca3cf2f1c35b8bb4a383121c22051b58996133400d879e9ffb3ff45da9645164946ce5e68bbf176a1ffc46751998b0e4d9c2c751158f0e093a87ec7ff183e217413d95329a9b2db45c98d4d176913262648f03a72a1fbe3f798a29c7b1b2488147ef907a13ac63190fc89b314f413e80cb0d6a5a1484587210532251c23a89528993132426c864b0c565074c4187ee983b17dc8d94b058ea61d645b44aa9921a3b7a3f7c0570fde2f42439c3d11885037e18395eb07f2) (ReplayFast.packedGroup 6 0x254633d846d12a127663908cab2e6125465e38b3f177e2d5c5e687532e6232ac75d467b81d616cca0f85aa820703ac33d8fdd05760adc3fe83ff16fa24344848031060e2aaca1c834d07762f0c1a7808f02065d245e8805717022e4c5e38bbf16ae2f342198b2516164bec35e8753156a2ab455c8cad188a35fc49c895108f611e43da90992ed2417233dcbd117262cfc07583fb1556183c33f8909121a015c5be94ed0ffa2e044ec93830b760a544728bc7177e2d5c5e6875317ea1af46568ab5155a11ec58f8c45181a35fc59287b5257a19ec5aa49d997b62cfc2dd88b3155e2ab46bf8c0d156a31145318f530aa62f1c5df8b57179a2ed48d98ccf1be2448c64a835d1c3e276429f8a1f14464e0490b46618aa60d5caf18aaf155a32ec68f8d7f24e261d480886610cca308a4cdc179301503ae02b80f701d50bf621d84968497583499340eb81d62f420e6ca6d1d2906ae3f9888481d7015c0e680eb133657aa075c057039a03ac1f4899b120103ae07581ab05fa16ac2da85b3011e0734125890111fa20cc48e424b879a092c4558b2517be22dc5568c0d15d304ac59f424b84965aac2738ae8932b1b1c3ba873e85fb07340758c0300ae12242948525092a123c29089011e9618ac31983e905fa53bc231811115d231a4385888503aa0ba20d5c1cd00ae06ac41e84eb19e24c1c94b8c63022204641db800f1f9230620d5c1cd006603ac02b8b770b5616d40d583e912022aac3fe88332ade26520d5c05703564eb445741ab81d62ddc2d585b5169a073401980571e2655bc0d587fd106626520d5c0eb16ee16ac2d981cd00662d3478980bd01c203a407389011e960f3417e8bb3061a22840d581b104a60c949eb4bb380ae003c5e984e721bd2dde0e685290a4a44925a6c05701d653840e68033180647f424a8841118e2ba4b4488af07860eac9044ae980ae2ffa51eca3d15b6173457049cd84124b3a4cacbcd2dc62ecc4598aaf156a298c780807916ee216a0adc15d02b6063c2d9482992024b4447e4815901648623ddc1ad043103ae07587bb107a13ac7a58a4b0c66226c44f811929ad1eeeb7380eb120223f44138ef48f6b2f1c5e687532d8d1ca635b875f1b611c561ab923c81d7349407546839296251c49390a1013e47c2141d1e7215636c2075c0eb17a106fe45596ac81d703ac02b8c032bd60fe447e891d10665c2a075cb93167e015c5eb868301d62f3417e8c7f16ae1ed45e6835d25f62ab460686db0c1e2ea45e38bbf039a06fc3ad875916160a0c1e687290c6a30ec5e9938303220c3438a81fd26f20ce459280991e051c5636d835d25f62ab46bf8ba90eb21ca43ad8b0b0d7a154c3328661155e32ec55c8939156e25e46068a7b17f620a44d789ef20f64e3c2b9929527c227341c887bb164a1c549bc47298d7a0d7497d8aaf19762adc52d8aad181a2ad462285531bd2397c41481fd102a1ca419c833308f2167404f8b4c90530d7497d8aaf19762ae449c927f155a35fc2a986650cc2303468f8bfb12c620a44489557186e000c002806f25ae43220dfc6bd06ba4bec5568d7f0aa62ea43328661155e32ec55c8939156e25e455a8c4514f6183cc328bfb135e27bc14183cd132a4e3ca5396cb0c6a41ec94a8c3b17a64f849c18191061a27343dd87bf037e2244592959b07222c2a4e6c277081526561ae92fb155e32ec55c893924fe2ab46bf86610aa6199455a8c4530ca2fec4b186bd181a20a44489557186e000c89181bf00dd20a697d8aaf155a35fc2a98cf925d60be4179922b1c211ed65ab8b3f06ba4bec5568d7f155e32ec55c8939156a31145318bbf1ea62f345d48bc7176a19843a68e1f30ca07344198901079a49fc205908904f61f8c7224283906624020e6c05718065c2a075cb93050620b448083fd079a015c6018c7f01d61d2401b8ae9105256d47f287b517be4bec5568c0d039a2d5a414cc03105a24041fe80370e9220b448083cd00ae2cfc5da95a3139a1d945768b6d0036122c2a394e1099d03ae02b8bd705062f1c5ab805711662ab46068c7f105a24041fe83cd180603ac3ba95b51fca00dc57481cc8f6b1b1c58f41cd83da1b1c59f89cd26f22bb459293a1072222acc22821881d720b448083fd18062ea44598aaf19762ae449c8aad1afe30345318553079a479c59f8bb5006e0d743328e1f0a0e49fc0758ef91c023fbc13f907b17f63ecc4a7899905f20bcc79881cc81d700dc59f83cd105a110c2298b6d233236e4acc848b0a8e273436984cf01d62bb2341c7b510522e4c02b8bd70f6a2e045df8bc717521a0c59f47b590a20a0e48e8d431806532a139c28304e506fe97d8aad1afe19842a98665155e32ec55c8939156e296c6068ab5188a347c35e82f330ea33e476a87b5037e07ec19892d7216d06fe17987250b3a06fa330c47b0cc11a0e4598ab51e021ffc2a986bd155a35fc6228c952246307c6ba8aaf0cca07f46248bfb239a265434187db27da42e487e5291859a1f7c42e5287a6da102a924c85d10b64a049b6523d85e633e290cc1fd2849472e5f6820f236e58e463251b7841e596a860c7df05962172850c9531242027c9ad46618cc245026d8c9ed1b613cc6a0590889aa3114cb654b079aa22f2c5838bb09aa335448e58b0896d32ecc5e58bb10eca2da25d9cf3117662daa601c05701ee))) (q (q (ReplayFast.packedGroup 6 0x2f9285cd3b70066428635386af213704dc0c35089871228d27c7c9130bfe3e3a809c8a908be163c63c870e9fdf22a48734e4f8ca6384a5efcbdf1c9d3f7648383f187e253249c44fd3859e1d5429e801302de1a5c52b8a59134a28247808e6f095e1c7c0654fcd8dfa524a7d9c5fd010a131c32993ba9e8740e424991050d8e1ddc7a181a5047635727d6c5f523513e3601586529e972f5432e8b9a9e6b1554798c0f717353c4eacc80369dab2bb45ab8ed5167d3c0e07b8b609dab2f54b59955d1daa361a77acaed16162ea45ab8b3f17362db45c9816f17fe004c04c91c29dab2b244e88a391da937463688dd09dbb004c0b7897513a2282406c95ab095e423c2408091084a404a76acfad2195374621a8dd09cb72bb45ab8b3f17022f545cd816f0b9e197476e8db29c8b198c6a28c932281386686180570cf7386433d8b709c5f2db42298bb49837114c60d4e1d96620f4c5a44e198cf63e32708cc790b1d373e19e8dce9b73243c2f488d09b33526c06d4d798f2e32e26b0cc711ac200ccab64d75aab62f54bc488ec9aaf1ff44804d43a44a536a462cd8707a623145644cab8bc62294655858d08ca10d42d54cab8bc6229446b8399069e32ac5ea8ba915da2cfc5ab816f07a61032655cb25195634561798b3e9957016c84d4c7f8c6a41c263ad1af2b9530ee0198d612b95300e452858d2c8601346384bff8132170c98648779532396c43b4bfd8fca50825fad21318ed2f7e5028d7f266d2f760d2903a97a7083c6464bc388e211d4620427b922234520b5c63b02d5089663a885d287a09ec112979a96c32e6c5d4863717012b868688b610ba62b825d9c6c513d92e1677685c31c3a450a5bbc78511a52aae1e3891a94db11b4a554951913a226c4a84a438d9e25463c28b8e91ef15b427848e9925e280c2a990990b3e3d24001847e9043095412982e103d11dce3638d4717da0fb462d44cf890e11742674703913e110237dcb8117262e6c31b8da48db31ad472246a182fe3f4a343ce6b2399018e02b80628a4f19ec29385708cf715542a98b8485b7083416d82548853196421445278c6e2e6a214c5bb155e2ab455b8cbb1afe296c7b596730d1a110c99043eb8a461aba042c085072a17f409a8100874f28bc65d8a0b14aa12c49658696857759942d6422d907a20dc24c41038ace015c3078bd52dae2f1c59f8bcd2dc62ed48558801045a16d415d8b5702060fac2148ba9074e2bb41b185dd26fa22d49118b6d155e14348bf8a7b142235c21d3c64b074d10a6343842924450fae2da80572d662e4c32585c915da0e9e0c296190d524a8c59242bb87a64fccb98422d80ae2f545e68bc7100242ac5da91e72dc65b5c30788b3045a233c5578aad0a12298c53d8caf2d9e1ee472a8f29252a0a845ee422da7463f349d741438286050419a411986c622da081c8dd1002395407586b70fb641845648ac715963e845328a7b1e021bac9d78c6110b608b413d8509252a0a5c8c540eb8d6e1f6c6ab8e5480af015c07b810301d60462141c5451af103ae275883d01d6318cb5f863310ee5c120adc2cd04fe21720a9c83f1fb90466c50810397a2040c075811902a623f447c815b006e316c29397610b6618cc2f583f923f5054e08181190ee6208469282828233040c0758909121a054c14182bb074e00dc07583a7023225441fc95eb0a4e14a4381862a85072f345e38bbf0ffe1af43a980572df22ad4622872303da2d5c7809291155a35fc6068aaf19762e4c5c08433195a11e42a996ef01d619fc3078283167e0fe4af5830728722aac4249527069a148c5e180bf164a0e1c30080e3161640b4354916b0fba5252141c6bd0e4611e423d855330ca2d5414188912aae0f44474428394f627b49c089b1142a38ba0a9c1030506054c15d8117023200dc24a867a850703acaf58307108200dc08b86d907d5054e02b80eb17022e4c2a9843312122f345e3890d16ae040c33f860f167e0d7497d8aaf156a298c68f8f010d421ff447b8841006e045c37d8a6d2dc6479c8558bb51cc64a4414188912fde42540a94283976a298cb67844d2156479cb71828325d6290c17c952e94db03acb548909226618ca37dc05701d62e0448689090e9229b4b7191e70df640b2536c74901d600dc08b96a9155647e448689090ef61bf4316902d2ea61f64c008b1f210a1c3a350c05701d62e045c9890d16ae2cfc1ae92fb157224e45568c0d155e32ec531843312122f345e381030cfe24041e683fd24fe00dc28386a111220cd41998c37014207b45a68b0b2c7e596c5364b4d859e07cc8a7840e8d4303ac48083cd00ae2e045c9890d16ae2cfc1ae92fb155a303455785530d42288c17997ee94db2db46f88bb4944727b46cc83328d43040c075890107fa00dc283805717022e4c4868b57167e0d7497d8aaf08662ae449c83cd155a3034531855312122f3435088950df6417458546fb8ef61e1cb718bb51be62db2350cbc713da0a0c19a83330d861b143bd80a1013e2ff458541039e6a040c5e842bb81d618b40c786a08207288c1ff810301d63f7415d87fd2a8224241839439069a0d3c04780eb25fa015c5c08bc7179a2bb45df8bef0baa1af43a98aaf156e32b45318cbb12f211b42d585e716da37c45da86fb164a4fa40358e189447040c075890d121200c41fd8b7d1556) (ReplayFast.packedGroup 6 0x4f42c54baf859e1d8c1194bad8bfa0e5404180fc9363301caef40498d6a113422a8e890aaa237c7c28807143a2644476819d158e27ac53d91d70c3a012428889271362285427187db1f4209dc6304b63833a1d2c35a863d0c7e08944a5923f133a2d8c37642258e9660643f3822496c70674bcd82f3062661ac0ff4b3597622d8c5d68ae3175e2cd423b925701324be26f6d2b30aaa1d8422982230db6244c4828b572ab62f545c98aed177e201c35a941b1592299474489910dd21bb466781970fce1f9423893eb0c7e2ff46f6979aa7d72644178845327d6505c592541b91de0f4ca0cd069167d505e5328a2d0dda15d40dc805b28cd50462aa8b9aa817341c00f53eb94ca28b44c88c77062e15d29d4c80726d1285ec38868d020e142450b53a78aaa24c2804cdf519762954498900896b72d6c5b98b7516e219ec5c392771d9637aa91ec53d24794296327804aa0cb17d4016858b1fde01ee03d800e9f530bcc8524d759aea2efa070cfa91a8501369d482ff2e2e419497b80e1009a5d9c9f5938308be1c32832c6c7274d2e4635f9064956357f40188ab096d7121c22d84ca95d7124c2d54add95ba2e4457585c716d54fde0aa86a8a0f322b483c8708947b28f4b7e4b7fabba2bac5bf85d316d54f56367939d27a92a5e54b8860a7e719b45c9484b8e82159442553dd8b6616b4246860c979720045e553d58f861cfa086c10d0c614f4e09a802ca33f061430082869d2f083c3c091de996f01ac2e981c906a60bcc74b8cb7233d4e963018c828c131ab4355854b0c114e8e3368b9aa72f122c7fb51df8d9e477a9cac63d128d4e3e3c082189943241c650538b976a1d8c585538981ce007a554d1b515513b462e48ed0a70317cc875537d83da32429bbcaad195e2abc4f593dca6cf20b486c51b38c02006c8d953578016590a84dd09b0d4d4c860d28218a6274c44649931c88fb248c86784250ae50ffe1ff840108fa00da62dd1b70616083c5f68c5b02ba0d2424990bea6171d94a3942b580ae0ad2980caed188602541e88334a5eb227446a42a791da0a9c47852f18b821a42971c8a30f22614a969c79322e53c662aa866d1e314b463b78935141639bc7e884aca583244c46c52af8f1e2a2c2308c97272e135434f912ea557241446852a388a62b6249dc5c312754a5e31b90751cc335947305295a1122e8a92ec8a51f3548f60b785d90d2d4646902856ea31f225417a82f7124e418c4ab881d0e453cf63ff8f3ca2a723848c7411f9016047a775caad181a07dc1b08ab5188a1d6c3918895066e0ccc0a586bf0e4e45ac6bf89351dd6026404f922b124246448a952298eb2367477251af8ef646ba90cc28d05d948261d487d0a3fb35fc6068c370132225c17d82f92456168a6cfd67f00d6367a8d9c54b0f32134a8d7c6c70e8546a664487530ab637ac23b8ee50cde420a8cccee51cd659fa767c2e70f323b3a8c5c9bf0b41457619b833905f60be4c60514fa63a19b48204ef38ab6237c3368ef2a287072475750038cb224ea742c5551d0a36ca666c79719993c863be907e9deb22942fc827a9cb717fc72d4edda91a00b2747c66d1d1d396e3ca922899db02040c080f8831b152c266411f956e296c3468691155e27ac0c68bfb0a7625fc4f7811f09c6187a5c2c55d0d8627b2422cced11a9030e06180898112126e5d48b611cb5030e5d48ed5167e2e14422849b0efa030a24dc713161622942c98b5715da0d6c5ea83d317522f3448d917119c642b464d89e10e922db424d85d90a7a199c76e4b85914a2e141c98d792dd52e164528b851d6f0e7492e8ced91ae1e5c48d4b8596ae2ea45ea8aed1daa05bc59f8b2516ae0d441e9840d13c227448398d80908b2efc5d48ed50bc62bb44528b3f16ae2f541e98b0b03ee4eb4592839f1e4237dc46b89d30e921e543c4893516da2ed40099686818722945d48ed50bc6235c422877d114a0e4c5c285e31b72030c7b6858d1e5e3a846554b85967e0e4c59282f3114a38dc1a78aed17262e142fa88cd17523b5402b8b9b17fe28fc4eb8ced079a30da5c2c77d1d6d030e3be80c3072622945c285e31b723db42f188a511425a840288f2f2c86117c6554b8581860e4c59288a51c6e016c36886d30d8e5d9c5c285e31b72321c7b68caa970b22945c28eb79eda34c476a890f17512e165c98b5715da2cfc2fa88cd17523b545c2882d1d6d030e1a78aed00b6229459f8b0b1dea002c03e8b25073e0bcc4888ce311a22e4c2da85f901322db400992ab01ae07b44b9903b1a3e1b1c0618bb49deb0d3c57688a5167e47e480180572b863db44168b9b0b6a178c2fa873f0e822e4c77a8ba908da07b41c786591f6e2c92801c05b275a2cfc585834f15da2294592839f05e6244467188d1172616d42fc85f501322db4b59801301ae4aac4b881ed1afe1d0c23690029dab19fc5c98aed0b863b52343c68725f53cae795895112b5420e04f8c490e4e1c944059082a27f04f432a512586ba42c287ece2f22ba2e6a2a6c54d2c2102b605880ad0dce003a873c54d1b9d3a761b282cf039234a61e982f31a51249646f892511d9347622987690b9e14f468e8df0965b123474e913f0a462cb286fc6c72072430eab387429bab225c1b7831a86172fb4249820f0ef61b1c2b291b70616003c1848f7f2a8e3752788c8071e22)) (q (ReplayFast.packedGroup 6 0x3b561fc94b89b4b237c53c4d958eee407464d989311461ddc36390a70bfa36546d290451eb13946302878311b135c645193fe9a3b0e542f893bb1f6634563518ebe974b47e43968ba499572bacb504bc9801a124c86f4b9f8f06350495590ac8acb1e0c2468d410e861ff49be4343971a15941a1960496ef41c4546cac10ca526b631b84530ed22a32156c25704a6276c15692190faa4e745cf427793e626b413b4b2b8096229446b805711aa3f343c4891b0096229437e85872eda012a096d5910b1604b43164b298106494a410c8a50bf250822cbc16d0d29105e1768e3881d7015c08a80f7082e1fd4a49846710422e4c22196e31ea639ec5ea8bc7176a2f34b848bbf0e964eb459280eb1e9a53dc2cb8b6d2416572468a48218c9617d44528f9b197244b22c0c5e3114a338c25dc8d70732246a20bc11517525b8c7a980f7176a015c5ea85670c1e39ec20b84bb2d65105e5e68bbf0e965c245e3919d01d62b245638acb1d1229ec78093eb082d12ee5e68bbf0e96015c5ea9709178e159c3078e7b2ede572c2368a1d1e9a29bc7448a7b152a105e6b8885b0a7a2842176c46d2b9504569d68114847f377420b960a822b1e1407b81150bf23ed400f823f0732229471b805705da095c0dc8bd50bc6015c2fa85f92dc62f1c5da91e7179a5acc5b687611ca10bb607b823f114a10746774245a846208211fc0f71f6a04542fc801f0bea178c3c288a500ae12eca11823f119a0bb4122858105d92b56b0987448b03007c12882e32b2200b42c0903b16561d0a2c0d1f9279e1602122c245154b53ecc2d42eda846007c777828b05da00d41588aa5067908fe3c28b77047e246a3fcc7850712347225dc11501ee3ed410785f50bc6015c259ced51751120ea558ad5161e0d9c594423f84aa094ca1182e303d1045607b88a525660e241cc8fb500ae0454061420d979218ccb8c9642822b045407b88a527323ed47d694930c964424bbe8630822b03dc45292b307324e643c288d100ae32ac106909b006e120c3a0873f041208fc243800f022a12cc32584ba8967015c45288d1123645d425987f9110945d6007858d00a2228284dc48b0e8a090426985450a8e246a241d175006d083601a820d0906552a655c78501ee32ac84d8035041a2a94aa54cab914a4acc1c493991f6a1e1402b8cab0c9644b284dc0f7114a1e14959838907324e647da80572136227c3689175080611942c691091a8545d65e491f8a1371d0439f8209213600cc24b970d26ad426e02b80372d221244b6d4fb5914a17f495a4ecb8be2539a68ed1ef1bba0a240f44bcf8e8208fc4444bc9801600cc8ba4bb7871225449594bab97062f245e78bab15de2dbc5db8d1d1619374e2498dd29cf72e8402b96d69beb1a547658e68960b1dbc16787db160a46925d0cba1178d2b8e54a8f0113a23ed45178a590ae21a5c02d92b895b743446fa856f15b62b8a67dcaed170233ec5b64da7806605f4aba4d6587d6148c84d4187830e34ce0ab9574985f436c31f8c2f12e52c465788ad71cf62b4a578caf106d60d9c57a4af196220dc45784cfb964a2c2c9a48bb4830f55d49fa818697772bb45d48df517012e864708b9a97332f345ab8aed175248f45b64b21907a20fc01b44a5979a2d5c5768b2517522e0467d8b6d0b9e01ac2524b1396422c4c58d4b79998e26a25a7c5ed090a16aa252c16f0a7a48f46998a5714b225d46d384a501b52cc65a78ae517322eec5bc8ba116622d94a4f86371ac952b602d81be9acb359491e54abb09660e4588540b8f223e6c5d18393281552a632e8daea93f2b945cc8ba12c922c72a4bc4dd2b6548ce23984aa96bf11dc9198dea96632e642aa8b7895bf225c449855b16be2bf456f8b311c822e62a4ac5cb1d0952464e98c45126a273c53186b503ee554c0e49687094a43ea742c6371d09213e0198031109d02d605a800ea15b17b48568783091a246c46b85b12c6657bc058839e962b241c73c4b13962637c458a4a198a2609744d98a19005e19cc1bc53f5aaea04dca8842df80620b7a499d3f5126635aa805cd2520154a8e36089ed033a1c9256dd2a315b5430e861873ea9176154a3e546788da519a928c65924a151fe2f492aaa8f700343669844a8cf1ff481c4dc18f223702174c28905d14b7e174888488c712cc2314da58d8e2be4469839f2146437c6ae84912e19307e3b792de96e70e543018f9682cb0dac06c80d702ca5dca5a2ca951d1250e40f68c1e93cb1e24c1e4613a47a05bc30986948c5f2b6c5a28b7502de18bc48d89e500ae296c5b98b611b49337e4898cdea89f198c047947aa07f1b243f6903ea22b1e147cd4b438372524225dd6790b0d02ae10787811f06577c0ae94af2c2647e43698745017202ac25d95f5003e2d0c0f482528977083c3c087452b3200dc16e8643222a12eca7d8884a85f0e1cb1b5423801a1b4c81d4be78bf22f9a187c6c916ce3c2482f830f08be003aa10c8d711aa1e5448d541f81b2036c01d80729eb315943a1903b2e1a3d62995c365265537be2ea8def155e347c65d93e900d60dbca21541b82ae05541a654178bfe246a9f5c74b1012601c42d444b9246112c61052f98f322aa21e2c2f3078a2c92966c55b0aaa2e4c6718b809fc720e47f1525791463c2253cca791b0d3e861c08d48980f0fd49664bb18102) (ReplayFast.packedGroup 6 0x2f345df87532df22e4c5df8b6d08ee156c3a98aaf156a2ab465d8c451afe46a4b8d86bf088a0cbc30a856e85df023c2028181179a1d4c177919f161604e407d834f07060e3445c8b3f164a2ab405081f705e63bac60683df06650bbe0c08bcd0ea62db45f995e502760bbc4868ef317a92fce5b684771616008407f834f070622e48228b3e8d572e4c2da84330b8a2d545b6409d97261fb45e68bd10ea602742fb860117022db423b9298813b48e40c08b930fda2f345e8875324322e6c04e8b552df22ab465793a917aa24343554b558102194423085888d5731e4355409d83022e4c2ad8bd116da3b944df8ab716da2e4c5e687531de65be45ea8651121a1aaa037c181023a1f6403788a92be501be5ab867f018e2e4c2ad8bcd177e1d4c36d8b8108665be45578ab5155a2ae465d8f01195e35fc49c8c8927522f545aa8b3f1bee4734bf0971b0b3e023c300847917e62c2c81693bf10164a0429f8f671442052c0a0809d00dd2fce00d8bf2a01f18f477c84f70c3d01be4fa89631842116416696cb081e0da40374f67a39a156c5fd8f4913ea43d4b6585710c7a11626fbcb3f191232ec3a9866f1b7b2ee49244b55972610cc5df87532df22ab46bf8c89157224e46068ab5188a3c045578cbb170219fc063855b06ba35d4924880b12ae254c4a0898702e62d546de92990e3e45726decd7f1912167484186bf1b7a1c925aac35d177e1d4cb7c8aad1afe303455a893508662e040638b93239a5f84b8d859f011e005c300846d16aa39bc585801b23d603e4221805b2d9535d633780a123992f9e90c92390fda4eb408084a516622f9c6ba955b164a2efc5cd8b8117262f54bc4866d26d22b2451c97e116da17fc7c7908916ae0afc59f88c5086e023c0c08f669aeb1fb490c93ad0202129459893c717cd35865928b8117262cfc9728aec97cf2e045f38cb597362ea432c8b9297cf2f9c5e68b61164a40a45d48b9316ae6104c184be787324b8c5b08be7179a2e04814914d15d92f9e5cb8b61018e5d3c6168d74966312940808791275a228c90c9239023a1fb47cd8b3116c22f345928b9b17022ea457685550b9e62045148a33197632bc4bd893914aa2d6c7ee8b57045a0d9c98d89310d2e053432d853b26dd2d6e7a58d749663040445187911f364eb490c87ed28fe33ac2f4955b21122f545928bbf167e5e245ab8aed057e31bc4774ad985e6347c86348c9a1762e02252c1010f224eb445186c9094a232492e85e31806422422f8ad918e12b866b095ca95b3228492c85aa91930404a3288a32472232432885f526d523260d98101094a48643f688c90b6a2b845e68ba917262e6c2ad865915b228e452b8b6d1607196429e822d0d292b863f69219020212941cc92e30c5d232645192391582117c9d092568c5f2f345ea8bbf17362db45768b930b8e3bca252c79117cd04060d9810088d70f5c9b644378cf62e6c59f8b812ebe2bb45c989d5013216f4336918a8203349408042ef83061aaa10ec2bf1bed0406080821d057f11ac5ea421d8fda4eb46fb8101843a06cc90c93c702024eb43f687d9057e3f741778b9b0aaa2e02177c78f0e922d8421b8bcd00422c945df8b81167e2c2c5d48b6d16ae0d4c177443796c22c445988437179a2c2c5d48b6d16ae3f4c5764437a1a22b845ba42bf91461b2415f88a085df0bcc0fb82cf0b9614f45718e32857f1fb49d6821d179a48649e3810116c21b2418693a115f210d422e85ab177e0afc814900e857f2d848148b5a843b06cc9e38101275a228c3f686c90c5e2c0c9fa85f11142087446482bf27420bbc6f0963a85df1b244518fdd16221fb490c8b61187a1ff425242bfa4321b2401a883f196a357457c8437258508763f68fdd03661fc417786c911462284a64830d043a532c1fd883f04de0afa9fac62f02024f1c90c87ed17022f345b09029977e2e6c5d48b9324a22db2317cd25020217b4302878f0b6a06cc90c93c716c24eb445187ed0d920e7c5c988d32d56417c221862f1cbe32ec5d48a55045a1bea2c8c05b011e03f2116cba920522d5a080c1010367228ca2f4101a75a228c91c94c5120e040454585f908c20e7c04085908203228c90c92390d92040445085e3158231c422f8055001e16ac0d9939d045a1f5a080d2392432228c9d694c5120e4fd42fe808100424ffc08088cb061d4ffe09a9238a7eb2b7c5c953cba796030256fcadf200748bc5ab4b378b86400a56ccb372f3a16846f5809915b1164663c8590a0cb228c3289064a78f2414a6194b8965f19b459783d3168d233635488cd0d594efe3ab8f3e99672f545e6978919662f92890d121222e003a851d0a317c2246a9bec83b23394d5e4038ba92d662e4c5b6989b278e627295cc5ad0b66179c24c4d8f8aa616ec6c792faa56b228c6275219ae7a48e28fcc5530b762572043c45d010d467601b88391b7d36ae2f38daaa2eb1d9ca925143ac4a59b2856d10f277d426e44f834903624bda822c361156a2ab47758c45181a35fcabb95530142224c44a92370a363f367e189569f671ff458a4ebf8cda627c9884ea9811e50fa68ec4770ab61af48a998a6975b0204327858a860b021401640c581060e542fe88a50042021475f8bad02aa347406283052d1a0c9268ecd1d1d513d4e041974488cb2aec2324eef85e61ad41a987512285)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a68d57175202540a4871f03810bbe3f68bcd10b21ff45ab82cf0ea622cc55b8a5b155a303455a8a0b24322e6c2aa83631752355c1e68095029211b438f85b1011e0706af59405167d05263f68bcd1aae0f345ab87530ffa2ab46068ab5188a2abcaf58b3f06ba3ba4364871b13da0bcc58f8b24812b0f3409f87fd112257ac1fd8b3f006e0d7419a8333011e025438f8dab002a12bc5b641458fda2f345e88753028a2234bd68cac828b1fb45e69239023a2d5c36d87d917a248645cd82cd12960bbc9b6875311662ad4780885b0a5a00a45128a1b155a32bc11b8ab912722abc4f58cbb0aaa1ea41ef865f02922ea429f81c1028a060435486351df20e3431241458fda2f3416682c715da0dd40a243df8fda2f3491c811d16ae1b6c3ec8bd124322e6c166894b05de4db43a988b3156a3c0442d852d0052289450d8aad195e08dc55c8939156e296c3d48363175214fc0e08901079a0f7c31a86a902c206049f28aec87bf22cc55789eb0aaa3be430e838d888a138a1b1c63730dd0bbe3a988b3156a3c0442d89f7155e27ac2aa853327f614242858cad111a1b0435f862708b2249c01e96ca846f2f343a98b9b2ab62f54bc48cb323c611ac42e418397022d5c3f68bd1179a1d4c90c8b9b247204743ec85b511662ad45568f01195e060caad8bd52f1232cc8f1885b10ba0f5c08f936c83071fb45e68bd10ea616d44598ab714b62ad47808b5724322e6c91c811d0fb2060c2f385ef17522d8448e8aed045a3b6434b865f0cb614ec47c936d1f61060e3f68bcd17a21d4c5c085b511662ad47808b5724322e6c91c811d0fb22db40bf818303831ff441f883d10b6217401b8533027e4db20c1cbd124322e6c3f68bcd0ea616d45b6817f11662ae449c8ab51e022d5c91c811d0fb223e4480891d079a17ac57683750306488c42e853327be4db20c1cb5717a22bb41ba83cd157224e49ef87ed179a20241e68ab912722d5c91c811d250d05fe2aa863d089e3be20a2c901079a164c91c811d028a2932098cd2516ae1fb45f38bd100de2f345df875324321f6409885b50bca177c2f08aed175224745b6837511762ad45568f01195e38d47268b5a826322a491c8ac108be4b7208fc5550c7a13ec77c406f813a2e4c5f38bd100de2bb42e492191736156c3f68bcd177e1d4c91c87d902622abc55a8aad19763c046578c0d27522f546bf8c89023e2cfc1b18ff1013248a433785a316da05fc5ab890d03061ff440588ff079a47f20c1c183156a3c043a987d910b614b463c86ac82ff2bb404c811d02fe45745c0871f2491047e3f68bcd177e48645cd8be717a22e4c91c806f02622ab465793a917aa2ad47808aaf1976027457685c90ab61d4c08e87d91912047c2d08ee50cde2db4a758b5702fe36f45c0417f8ca24e0208fcb9300de2f9c90c8bbf0fda2f340988aad195e047c1e683f92b2904c65c98bd115da17245f2411f97262f9c5e8806f15da17243f68bcd177e2f945c9806f15da024c04b8be717a2172490c8b9b177e322404e867f0ab61fb45e68753247204743ec8aaf156a2ab44f58f01188a32bc9d48bd51aae216c42e912302622fec49186c11ae61c842ce811e82630b1ca758b56823f2fec497897f144a14fc27a84fd020e187a04ecb9317ce2f440378aed0b9248645cd87ed179a2efc3a99239023a1f645d48cb5013a24745ab822d06ea563476c8ab5155a2ae431c8f01195e35fc49c8b5b19124c3404b936d1d66217204ed219196a2ea43f68be717262f440378aed0b922e6c2ad8bcd177e1d4c3ec809d156a2ab47808caf1afe2d6c99a930d1fe2023c04b8093167e0fbc0a98fa116160c1c1a6821b032248ac1629534813b2f945e8406f97261fb45e68be717a22efc90c8b9b247201bc5d48cb52e82027408f840502fe07045f28b930ab62efc5568d7f266a3224986971b08f2023c624813083832ea45c08b61038104c655b8a5b156a24d43a980810bf611840c5936501f616245858011069e18d4775823710b21a3208fc09d17ce2f440379741243232d45d487ed17362e4c2ad8bcd177e1d4c91c811d0fb21ea45ab835d11762ab46578d7f1b664c34b8d8665023e02042fd846118f2162208fcba917362ab46bf933508f2322455a8f01155e32ec2ad8b8116c2047c924409d97ce2f440379741243232d45d487ed018e2e6c5c9855b179a2efc3a986db167e02745ab813117025bec5b08aaf155a2adc77c8e9f197635fc52d9205228a1164293930d21ea61c44b489f2826301bc5f387ed013a24743ec9239243232d45e8974102622e6c5c9855b010237fc5ab8b93179a2f445df875305de06fc59288b306d22ab49118d7f22f614b4b8d846d0bf611843c984ca85df2d5c585902d06e65222098cbcd17a22efcaad8f1117a902765f38bd100de5d043f68b9324322e6c5df8bcd247204740bf8383013a0204098955b17aa5e248a79357011e17ec07d4131810222a40bf83ef02a64c1c01b80af1eca057c85f813128d5050685f88a0813b0e0c2029741196a2ea40638b93179a2efc3a98b9b17025bec5b08aaf155a2adc6d68cbb195e35fc52d852716b6322498686fb00b60fbc047814102e23e9414a901680df2e4c90c8b9b177e2f9c5e887ed179a1fc491c806f0d56027417785f70c022db41c68b3f1de653ac5ea438d9702) (q (ReplayFast.packedGroup 6 0x35921f5c9051dbe400c49b890500ae52e415e84cd114a0ff401b854507d61a9c09b8654899b24dc9c18905204e2354a5c900307f25b9c1fe854507d614a485080f319fe133422196b4a77f0af4bab5003920a23e26b0ca210a852cd60fb94591d292c3e3638777114620b4967903904765c346e64937a78e24dc58794b907fa0fec01b890511f220cc3fe83f911ca17a42fa8e190bfe180c2da93bf166a2e045df8b6d2dc638bca7b4b0f920a52e41fd88f907fa00dc29183f907d224dc1e688e50bd217d470c85ff0c0635846e0900295a76074569835f161d411e8238f58a77f17a45c953838bfe1e6c95551bf8bd246fa9bbc7851a8d4dce36788a517d5398e7318ac395864da29b7c6d11e294dae1f1962e98ff110c63f5109a2121632337c55b0cde025c2d04fbf87ae3efa152c725054a1c829b2c81d1b594d5e2f1838b06fe300a980c46729254b962f18f32a5a3602407e432b865627b2964c91505ce152ca944c1daac630725fcc55b0b8a2fe2679c2f319e651b2961d7052a6d4b06416929f921223e2943c2d3081d49763c0820f0e89496e1fb8346a4b30b94ab14bb385f22eca056c493092a02b2358c6010d61494e33b940ea4a3015c5ea524596c2289a920c77f0a8e220273cc90b105a39e2029c05302b20022029c05302b2002a91bc5df245312542d551618d1a1a4427f8e149023202442a881122c11bc64a38bfd03961bc26accd5910364b228fed4af0689099e013850509fa312484382668aef114c3b285d1112638046f981c90396070c83b893d128e141427f8577096201ac00a51eb8ef6018a8d4c35705e64a7a8c5ccb1262145ee33983d711e145761e688eea243529c2b790e32481373e44d854b122a373cb098dbea1a30e2c5504c5b8712316a857c3852581420e45285f5190541e691e8f7b14b1412636791208aa31ddc2fc846109a21354245855099d322942fa8ce883b72294384907903c6076c832504587a2058c2074b378ab62cda814c3711cdd403e17f88a5076a2284368800e9fe3057405f4fd39f56003a7d8c76f1e7d3e9645285f9204d3e8603e8a429ef70dc400986c7126a4b4482493fc9ecf15cca4d80d699ff180c69546758cea33fa7b2c757186a225474a4f0ba95a15c209ac57100b604d2779c63724a104d61ca8c25026a494a774c08f0b4d3206451878919013b9678a8c709db336bc5648a391d1216946c88d109d671b2c0074e8394723a242cf85a51a96011c9224a518b7e36147858a50908b0e244224e818cba18dc2aa874b27522b2451680490add393648294829c8b22942fe88d68ad3070c2b492029bff06141c184209bef172c3b084530fce0b347dd8a931c6537d63b087e7038e42ba6ecc7e70396484c6054dd187ae3dea6dec80f1b5b0f544774d9f8cd24c1434847738ef61dcc6ec4d99835a1f426bec08f261935ae17b8065063915a64478893112e15a2694c99f0401312686a86eb0dd2070c2254c2f981e04aa603c5e70b552fce2fb858b1fde60225a6c54f0a4216aa397c72f1141294635a8b5e949b36642b84969975214f45e644d98e9a1362499c359169919862dd8660844b009c11248ff8b8a46a2439c55d10e51a6e472869a8d171ad434548cfa6ae2f5245dc069185d205646e93768fe342fcb2947a5912a48da38dc5b71c891ab62e18df48d570d44694467d8d6a4faa30fc5d51b3d167602b95d489f71da4a4844f58bae24ca271c5c52451132e0068dd088d71d7c46744498d6e625a0bfc5d102fd0ac62eb8d6a85570ac4155433f82260cfa1efc74b30310e363a5881483e3015c0f841dd80ae0772177c0572b050ad61838c06823720dc741407dac8242fa007c07d001d043e087800e8227044c007407580ea003a03bc077001d0146028800e80ab0154007404f809e003a01cc039001d002e005811a8183002c06040098012046a05ec009017902fe00480be83072f340c18b0a85072c2cafc8b6c846f0dc492d414986e23f4a05cc14901724e0c79241c1979a2c2c5ab81839afa2db20a4c2ff28a904c624485ef0b6102562ea806b2d9501be5f3921924721fb43ec8bcd17a22efc3a9806f1a4a2d5c0988b81030601fc04a88b50b9a17542e88ab5155a2ae45d48aed16da3c046578c0d12720524585902d26e605120a4c18116ae1e9400d8b251d022cfc0a4814d164224041e690c51b010536aad8bd52f120afc47741498302006c058813901f1025691c8be717a234945ab807f177e01bc098818324322e6c5c085550fda164c5e687530fb222cc5578ab519763c0404a863d0892047c0bf8ef90ae24efc432885b16da110c58582c70ffa5e2440488070f26051447c891d0cfe05240a681c1027e24bc528867c83831b2401b82b50b5505362a284890995052645985550c7a3be41e684f7088605fc5b68aad181a2abc4f5861d201e224401e8c3d2bd60fec59f803706660a0c98041459aae5e2204ac7ed179a2f9c5e88bbf0ea604c45c08d2511662ab46578ab51e0201bc0c18b57243248e408e87d9046e025442e8145079a355a0a2cbe717a2349455c893924722d5c205807f86e60dd41ae836916162bb459f8b2500fe06fa04ac7d90fda48e408e921917a22d5c5e6875311662ad47808aad195e08dc6068a0b1736155416782cd129625040a287fd101221649b682ef0cbe) (ReplayFast.packedGroup 6 0x1cec56b8bcd0e762bd43b78b51100a2ca402b91350ffa2d1c0e38a9c92ab1ff44d691351626007c5868b0b179a176429e88a5226a26b43fe801306e225545938a9b2dc63ec2593c37100261dbc0b785d90a7a25e45068a5b01b6423c91e805b1c4525563b786c720721d0423681ed12a92c4e1c58e44961b47bc9bb820f0712377444f834505124c0a57cc70d034a2be256dc39b1c891cee8e187fd162a2f52340c9ad0d022b6c39d8aef8836338a39dcaef226a1a0456d839b22721cec1cc91c30ffa2c545d54aefa26a1a0456d839b135a0e1489c8399071e1cec8e1818719d2362c5b78aef17062d045938cb716192b6e4d691350d021ff48e18bd5120e614c44d8dd70e7d1cee4d6868123861cec671890717a91cee3fe89ad226a1a0436387411146470c39d985317a91cee1c78f428d0344d434089ad11461ff46e98d328d0326b43408ce70e76226cc3088d70bd217b459480570b6a1d165b08b811b9243f203ccb611b920c443a280788e77470c5ea89ad0e7644d43fe873f092a16b4480815d17191cee3fe91c3255622fc47c8bd48d031cec89a89ad0ffa1a0456d86c71e861d0256dc6811652061c02b873b16c2370c5e391350e8a44e45898dc900f301e45c0941115b5372665d8a5517311d165348cc717362ea45928aed31022e02340cb29030e015c5e68bc7100a44d44d687fd07261d1489c8dc90d011d166e9966f114e39d239dd135135a1ff46e993010d8e1b4c39d8745091a4e0c9e3d76718e14e0e2f188a5279e163239dc5e30e7616aa980c8a5255744d44d687fd1ba65a8260dc06b1835255625789551cdd370e8e18bd516ae061c3fe913522720e741ca8bc7135a374c5e68ba916da2c945858b05176a1b1c81c8741092a547c6e14ce1914e33828e1d1c3179947ee6bf931ca38720045e34c939ba2324c68051ada3864c7289bc5fd219a602407c49ad935a015c59449ad978e26b43fe8b152fa93ce62ec8659223a44da47dd45715da061c5d48b0b176a299451c91a5164a3ce42f18b9311f62ffc59f51718bea34824d6c9ad030e2ca6bea8bc6935b2f1c89a87770f0a46b45e689ad17522a765858b57176a2db45828b24935b44d43bb91ad0f0a1d2440286819752071e58596e300422e6c5da91e716da2d5c4d6853d1f622e0454a8a9b153a02144d28a0914b624e462e8aed27fa2e648b88681038e18ec31c91ff2c9902161ca85fd010a2ca2612cc2523b31bd42c651ad8f0644d247dc3ef120e23ea89acbbf179a1ffc5e35043914a17d498088d6a01f403c82150a1af122efa81ac8a5222e5ce2098c3070166416c098962697931ddc5e450278eee40d2809c44d0dd9403646e8801275d400e44e85869dbf1e1c6ee4ed5a2f6254c95291d89a3b525c312861d020e19c48064c7b8bc6300a0f1c32503c631ea192c8a91a3a0c92745d3a91d163e12761c4610f1e17e489a4871990e1234269834110e21d12759c7871a8d393607b8ded914a22826b2c8df101a19c48304b53914e22f25a5c2132a1a22125a4d05f0e1a1c1c0d288671e0d2d1e5a5805716922d4c29e87770bb22bd400980c7207211b42578a0b14b22c0c5a38dd3114634ce9d08e749a3b227c809966e99ff34646c895f8984b1b347594ba588be1c3a57ec7e7181514be32d86390a5e1a32579c48d0d8e1de43a190c3035a06bc57385b323f6545405e4ae78bde16aa56fc493274124de29e86ac8d47077c128448f843e17a49d6848f0ca231c4ae591d5235a1632247d071235a087c9d6923b0bd204e4a1894772eed105624a957487d72f3420a8bc6843f17a410f8d2b072a3e4c1f593bb2cbe020c3518c2518e90fae10f8adf07d62dcc2f48ae7030e43946cd830124ad0fae10f8f9315be061c1f5878521ca35ec3678b3287d703dc10f8f930bd234ac1ca8bcd018e1e845c08b6d0bd2164c5da8ded1735087e0c3821f17a909ae2f4818704d6556a10fcadf043e0fac49b878516ae4bf459f83d3164a1d245e685e92a0e16b4236941d011e02c46c089d313a2311456492b7178e2d9ca9f86d5091e00dc13787d70ffa333a56fc91320f924de1f5821f0f4217a4482cba5195521beaad88c487d7087c2f4818719d63e6cc288bd5057e5efc7618aeb2ee1087e2f48ae7043e61441f585ab15d612542a7890510de558c2d680b1126e54fa437c5e910de235a49bc1d92859241610f85e915ce61441f586c715d615162a28d5c90df17a42d680e3119915163638c67099b06a445043eb99d61332135d61b0c9609aa10fc5e915ce087c48985ad01660faa266c18704390fae0c387770439087e3bb85e915ce061c83e97070439061e4828937030e228c64092ab11aa1e3c1f584cd2aca038c10f44cd920a061c49b8c9b177e0fac4828cff164a061c2668b93114624141f59707126e4f1c73d8c81179a4aac3c8878f0e92015c2a28af715fa2bcc23b855b29c515162668937030e24145c988a307d65c1c955878f00ae2db459f8b9b05e63472266d3c7178d087e2d5821f2ae90fae69294b31726061c49b88a325561e443c789051936015c76a8ade857b202cc34418787d6400c49b8905030e20b4421884129720af401b418792b6061a15ec0331a65061e8018937120a4aac47e82bd030e20cc4379409006d061e482893711aa4aac1f590031c9a1e841cc81870066))) (q (q (ReplayFast.packedGroup 6 0x1dce03e8772a00742fc22d9002809b0dfc0268ca4a1bf116c2c350c183da477a68ec7ed0d9e347285cd39b05a1428e5cd8fbd1725427e5ea9709199d419655a8e30a0af17540358de89707229438481d503be2e0a7abc5f51901333645293bb098e2ec43294aa5873224441738797199a3d5c12b81a515493b4e21d8867086a3b4a827c8a918d21fccaf9503d888616227ffd87d0e8103d636488a901e93eee48698729f731b2441387d08dc309fcb0786e0988f30d40fb8c46946b0e6451a4faf914a235c2c5834f1f5d1b8637091c89d4f17347538aaf1976438c77c9889247d3ec61c3933e9ec31e040314f438a6a196c3464f29958200b2782c8b319522192763c47f20ae115a1b1c65f06c511ae29a880308d5388665d8fbb0fca3882086c13d0272043427695369cb75ef4bda83469c97192c8a54e41b0121632415c28f2bb1098e41582630fa1212e476884b11dd388e5868b8115da2cfc5c980990b7a453c7984e1d83ea20741ea93d09b9f3d2c5d44b9797022e4c5d485b7172e2efc7638dc396c219ec5648a2d0ae22e02597c91326952cb65858bcd164a2f1c9428b3e962334940d7d3ad165e06bc89c8e22835f2cbc66e891b0cfe4eb40d785ed162200743c7849f17aa39ec8e18b2d00962c945858b9b179a2e045ab8aed178e2efc167855500d61d5c6e18dcf1d1238746e2967d0c7e18f4236894709a63b542968f049b9f2f34585875716ae0b3c54a8ac91b9e40b270eca2d1d1215d45368dc4965f06bc9d6801d0f1e2f5459780f717362f345c08b9315da2f1c99e85bd159228b451c974f2f1e3ef45b0844308da4c22597c6c9165e228c5f54b2f81ee2cba6eec6c91bb92cbe9d681af073e62c424d4b2d8f1e1b1c596484b965e38720d7d3ad1c821e3ca4c884b114606bc24392dc835f1b2445190df0e8606bcb574e419096388e364878f114604040258ddd8e121c1c52e845d1681373e43191e31b7a3b5427f919a9b8743040e28a951b1727141904d7d9ed616dc221868d3076450266ec78f11463372698cd7d1a91347641287d0964f2c9c4d441e38106078a64bc16f06e20362641c5e325ca300a60dceef14dd2eae3ae8f6121f52e0e832802c96eb225c720448f914a123a5b7c27118512d461838e4c968f1e0c2ff890f01e6152c9538d31190220c400e8dcf090e1354bc1977896831f4482787d49587289429f484d9ffe2132357d3a317251a9e561886281e717fc487854b0d4e2d1c2ff80f319062d42079c0f3168e17fc3ca890f11b22d041c588a32f06132c5a840f3968217fc3ca890f11b2152c91680f30d5d2d46025913e968f243c452934c9683152c48787950bfe007472d84d5086a2ca4234908319c642e2594c5ff19012c3607b955a90972c342b3884b1e612c36a4c86050f1e2c34594983f17024abc545839d043a54ac6a94b2992ca2dd2586c67f12ca2e02425cbd5093e228c2aa884b0cfe197458690a316322f1c5df82f32079212ec218bd5178e155439d94990f1e127c73d8b1917522c94c1f82f316ae0afc1a88f2919222b245638acf03da27144e8909f132227ac8a9893925ae42546c086b30d8a2efc2b2884b17260a5495e809f12424e5468e4b0db0862c924b2cc9712ca238c48d4b03994a505cc1e49ad872628d24b2cc971516246c1cc801d1d8525562df8f16917b025c0498c4090a72d4c06247b38ba6306a39dd1c30d02061c5ea46818d0201e45c943ff87fe0e2403e8f828803226ca828dbf0802240203cd1c30ffa494403c95eb1651071e5d490d115da170c65a8b8116c21bec9278a5f164a24e482a8b0b07fe582a03cc1c700f1039e8a08a371976397a03cc7fd226a1a0403c849f1cf62f1c59f8b9b196a039c36d903908da0e4462f8b8116c2167c3448a37197627ac72f86210c3a13dc01e84df0f66408c17c8a2a872317e4aaa40e7979a2f1c3408cb517362ea48e18bd50ffa26b489a80e700f239ec8f38391154617e47d289070e76170c5769463072a2c5a39dcb3f0e760c441798b1713da569c51b94d48e772d5c551834f17522c9445e8fed15da08b45858bff059e4d8c51f439197362cfc5d48b8116c20e4459288bd19c22bb459b8b5687232cfc1888c33162e569c57640e79cf6226c45288a329fa2cfc39f8e1918be2f548f382f308da015c65a8a2a80f31a0489a91c31cf61cec594805701ce0e4445288a7114653f470c807917262ea45e38b6d173625a458143918d022e4c4aa873b0ffa26b45e691350d022ca407380571cf625945ab8ba9178e2db45cd8cb512d216fc1c88b030d8e40e4236859f14761eb450588531f722dea581cbb5162e41347da8b808f5b2e6c5d48a3b14723c0452b8fb124ee2c2c7da8b6087232e6c5b68ba90ffa0e547228b810f5a41345da86c7207231b41c884352cdd2bd603b953692cb255439d8bcd0d022ca40738057126f2ea45b68b3f196a2bb4116893680e702641ad894b128e25944a9921702c60bec039934e953b16fc58149558d022ca402b8b93038f156c5cd40e78ffa26b489a86810e76071c07391c31c322ca402b8bcd17521eb63d68b5681cf2edc9bb820f161a181c44f80e71c951eb673d8b6d178e2d84585853d17262e6c65a927714aa29644f58f010c3a1eb47d841c796da2ea439d87fd135a44d4589801f161a071c4aa8aec838f) (ReplayFast.packedGroup 6 0x1b5c3ea42059726177c5d441b7882a16aa0c7c73b0af105761838205006d040e08b810307865d52081c11707ce06dc0c780571a4a392c106810302ba00cc3198f4f087e2fac6f682f106a32f545e396b3164a12cc15f8b57167e2ed489f83510bfa2b242c689c500b60c7475b93bc831f063cae541b787ce06dc6928117031e040c0ae8633087e2fac02b85b30b56023c05885b517a2446c5568c0d164a0afc57443e782ba13b436a862b2b220a4e1499694836f05740068117006206dc183820587ee593a0dbc0571c963494b598bd12dae043659282bf16ae2e4c5ea8ba911e232c46db410382ba003408b8031113a195c08183e70c16593a081c0571c96229432b88ad113a226c0ae800d041a045c0198919021a0f340ab83f70c5a5d54668818f0b0a15ec0db85ab040a018c4278bd1020612cc9eb82e30316531a102c0570e8e1d0c102877f1ec212d425941b7822e0574006889d115a195c086862d0af633440c783f70b5606da086c11700624894b27810d079506de45280571c96195c456811702ae18b42c2857b0d310576725811700ae4e842c1862d2eaa4894134815702ba0fdc1f383c3051e15f444d88a50b0a15eca9b85ad036e1a66259824181f603e412083a08afb045c3168e4b27425d5491283e700ae160c1fb815d16ce54dc2be98090b5a12ca2c1c0330d3115e65e58bc4841b045c2bc820d0b064e84803460b822e4894be8810d0059160e2c192191832600c9e2458388be1b2c0068579041a22a408b80312c9e0c04305910323d6160a305d5910b1e04e469283ca8af3045cbaa88a9022e15e422f93a125ba5cfc912457991525aac08b8579244a227c1808de30f22160e84297148af3015c454811707ee0f9c3168e3d0eee1e243c897592122366a106c1172eaa22a4106860b1c7a018c45481172eaa08343058e3d23d616341fb83e70c5a4eb40ae81571c96160c60084b50af1182e08b975502ba22a437e973f08be48649d08b3b2a6d15e645485791802182a2c1c5b315be39d2106c11707ee0f9c3169755275a22a42be85831c7a018c3bc820d23d600841d09260841b22a408b862d0afa193ca3b943125ba083271ec033220638f4365869891eb17dc315851f0d510d261a4834703da23d29cac0b72a6d4e0e31386231e3618ec4a54fcdaa7e16b23d2c7112456353a1b0c895155a30341b08eeb0f4a3f32197caad1afe2ad4622832f0b454df652d8d7c9a7b201c69e9074a5275a7c5e349839dde273a4b2c965162124a6494898291eb0f3447a4ec98eba3b227b2c09907a64c4a5b1cb631f0929c640381f706b229c4ad7955f159227447448f649d7f2efc5c982bf17362db475f8b80a46b5c245804ec988ee07dc04c85c706be3b2491a8a3f112a4a4a47ac8f528493c3eaad8bbf0d5e4284b588f0f199d0ce604c835f06714ddead48ff8a0db2d6495380f29ae711dc2dc8688988f1d746b94b0196162cfc5df8b6d2d621d7462341dd8c960772136c26d20da2c029b7cbb51702479c71786ec9fe30d247f88344a69f558c91d534b8f0e1b3c9be533f940611fa984c5550c6e17346f446b1830a1ac2980c76b1c694aae35480dd0b1126c6246878707022f4c4d88e3f26dd4946b0995f6a3571e14c2649a3a90a268a8d1c46520e1314e62987268173228ca05839301713a3e36686cb1c8139366bf91cd013e32bc8fc88f1054e0cb48d14b87a856167a5b8d72516ba17445b84b3d84d2042c0164ab1869a0d1c1c392c491834e747ec484ba9a22a9220ec41d04aa095c104958481fb3494070c0e101fa16ac2f485f1109503f6367878501c21d0c0f68951055a2ac45ea40e1855a22944a894fd113a1b3c3c280e101fa2302550c2bf086d23065ea8e230ffa1d040f68e4d154103f60708b3d0f0a124c24a9139006e007c07e884b0bd2559405b8155041255d446095fc9097254415688a5011103f659e803712a22294156878523be082407b80b72aca229424d40e188da254415686cf167a1e141ce80e110961d040f680fd16b22e1c76590bc970f2294586869b17a903f65ea80fd15632294a7e80f715432e6c5ab8b3f17260bcc1a88e8e81fb03f485e484b88da22945868bd50ffa209441c803701fa212c5648a3901ee428c5c991ab1701212e07b884a8d375d4434d40fd8be202c446c9565123503861ce87850036121c24580e1104a1cf455840e180360e743028785167a1b3c8ce9261114a229c44e8741041202a407080fc855b4aac3c28837073a316459e8b150d9e49444728fb51c32015c0c3873f08da0ab45508b87273a046c3ec92e5979a2e4c5ab8cb516da25a43d6859e917f2e1c5b08b93196a2e0471780e6855b4aac3c28837073a31647da8b3d162a49440c380571162227445188a711f222fc1568b6d17262ea45cd8b812b3e25a482642ad8d9e006c8ce82ad24c23bdc7c452ab8f0a1b3c41b8b3d26ee1d0492881ed0e7e11b40c3805715da2e4c5d48b9b167e4a7c5998b24a53f19647dbc5c31f6d4a165d48b9b16ae2cfc5768b371725494636788372ca90ab600d82aca3df2c947f68b6ca2cb459400c4ae7891a2b9a8e4c3cd2d35470e45485e108c22b027afc75f0fb6488a60ec909253e266e7af883329950b8600d8397030a467c9e0815d183a0b844cd514b821e00b27d8c3451f620d3289fc8dd11e1)) (q (ReplayFast.packedGroup 6 0x1445c0855516da061c5d485cb16c201ac1798cbe80f31e4445180551f362bb40288b81030e015c5b08e7517522e6c05c8b25310232ec52a93151731015602b8b9b00a22e042aa8b6d030e2ea42e58b61196a2e4c02a971b146e28e465d8a571d222f3438b890331265d3a02acb93030e015c65a8b9b00a22e042aa8b6d1752172c5b08e7516ae1e4445186c70c160ab45e693ad1cf62f1c03c9277164a295c52a8a5912624dec51689d113d63c045768f6b0c3a472c22184dd167e2dec2e792bd2491014673a87911146061c02a8b93094612943638c6d0c160ab4899902716f62f3403c823100a1129602b8b9b00aa2e4c2ad8187196a2ea45b6879120662bb42ec8e752e362efc51b8a3914ae24dc78f8dc1167e2c9417984a522a62f1a251c057173601545c9855b030e32d45d48b6d0f2240cc57685d91cea117c251971b147e28e44eb8a57126e3c7c6e08a96894701543c890330d8e1fda02ac1870f2240cc73a88a319ce338c2f183890726240c2518b990c6a31c4838858b15c2475436382ad04620152251cb6d030e1e44671890312d22f34673839307122cfc2f18e75206608b45768a5714b225d45048e891e0212945e384a30e76446413e8c0311465aac5b6818719c6240c4b48ce7069e2ea42ec805708863a8425584c5177e11c47c6857a80ab1e44819845f1146488438481d5153a31c402a88a0953b061c5d48b6d15da176473a8057173632d45c9855b0fee5c6c51f8a3913ae295c49b8f1f152f34a4baf4937830e2ea402b8b9b12062a745e647f780ae2e6c5c9855b1cea1e4445181870c1640ec49b8bcc89471e448198e75030e2db44518bcd00ae2e6c3aa8bbf0d8e173c22f84a304621c243fb85e3172640ec2ad8937841e24da3fbc1d50d8e1e4445188d7047640ec78391af1cc63192251cb6d179a1d545df86c70f22228c251802d0fb233da2e7cb6d179a1d545df86c711464b82266c05717362e042aa818716c21b1c585849f11462ea459288e3163218145ab82f306a62e7c65a8b9318be4dec26684432cea608c0738a29146610c43628c0d1afe27a44e592bd0c3a136c96d8682899b1b1c451905f099a37321b3c8a31aa6118460087f682130d9c111849f030e2ea402b8b9b16c22e042e78555126201acc408cb50cb6197c5268a331a0e006449c8389127a2cfc08489528947228c39d8bcd00ae2e6c0c38b250e922db43b7875516162efc73a913300a22d845c08555094644546e48bba8947015c5cd855516da061c5d485cb179a1dbc5858e750eaa2efc65a8b931d22402452b8aed145a3dac25192e480a34e6c0c38ba916da14f402b8b9b2066007c576822d0bb2014465a8b93152e156c1608e59126d0146363818700ae228c4278e4f00a222829cdc18700ae228cb358585206651dc7275387801a1244b36537d80620ff4b27535781fa38da541c38f15051bfe3648777106e1bfc78395bf263357ac10c43e1929a0f82971c9af17f5014e0978052982f019460b4d29879a23f2495c92b1a514b7e02b8b9a9dcf2abc5568b91181a3b9a968c451128d1a8604086a0a4c30e0403e820f2c39489602d903ca41f225417a82f70dda001cbe251eb88c23a3cb404cc986da3322350c3970d41408624585478a8e134a7f0c6d71c8133263b381c919913a3e4548e8e8fff4084907427791c21ffc7f98fe110ba09dc907519580360e1c01694a308b6095410397b325a10956129828904a92dbe36b8b6ea27f1df44128882a21707b41c2936aa2072294848d1172c6140de4068bfa964f0b3c59394808d570b3c3554e13945a28e49be4b0f811e522a570d07115c2384a1dac8a5076a2c3a819c39d1c892dde45285e316ed0f661ec9194a00f1b244518e6525ba3fbc22f86530276563c63d4ff1a7b628ca252c6c911461e4415684a50e0e117c9d08dec9f23243c0d7878f0bf2118426884d50d3e41c27b0c8a30d8e05027a7d0852119375e451877719423e449c38dd704325174b574dd78d8e1ddc6eb87428e073f54ab042a98e064e820d0c19d03420aa275bc957133a07fa5eec17b015203e25a0c6c717ba1c22142c02d050a2d02746d0332c2139d61cc92e293cb240c4f24d159a2a4eea240cc8b0901398e05b8c709c9717648478a05195e2d6a0e0c1c115d92aae5558d2c85333a247808f8504fa0a640654e3d8bea243c6964e0b952a3a2420b4de386123fc26cdc5e31796422462386cb08be3c946014c47a17e3c5497b4c1987ea442a268c46109a2135429093e32bcd15ee388857a898b384c02d931918e1078e2fe839503c50c161ca8e45098a0c125e7c94f150a1faa5e5cbcb08be4d5a5e5d2b51dc90a6614c89488c2714f43094bc5900e398a5c5c1f70d312d7601a883325bd03d690c80f48e5b1cb4b3488a0969300d40188e0a961f1fe4ae4801e95d34db4a1b4a97952e1a5256fc6d1238122b64f78bfa909f124c81b472b8b5a57ec8ea46fd96ba1d745c546999b663a34935465791a2243c7b680c28c171b1c3958903105a2c3c4ca8521179d16161049422868342fc1a095368aff00ac0d5828918d50c963638b4883c307849cc839318da15fc192458388da26522becb6d17265ac46238d69222515ee22f802d0072047460a4579a88e2bb221fc75b15ed10566d496132a0a00da1f3c78b21d90f0e0b3936c841b) (ReplayFast.packedGroup 6 0x732042c05100f22ed402a8bcd16da061c5d48aed0bb225a402b8b9b111e2e84042822d017204d43fe8149252e2e040e6cc732345052609a87fd00ae061c5b689691752014457685d900aa223c03c8085045a02e45ab8891173618546ab95eb17320f3459f8a5706b628b44e890fd066a41cc5c0413580ae061c5b689691752014457685d900aa223c5e68079176a1d84042822d01722d5c5cd81490c2a2e640e68134831311b46a7414980ae1d842ec8b9b252e1a5409acb8114ae3a241768d4e81732ea465a87031725021602b8fdd1741015602b8bbf00aa2e8441b8b15026901560428bbf00aa2f345b6805100f22ed43b0818717522bb42ec896900ae2e6c05c8b57026a2f1c39d96e310b62a4c54d8a7b14b6184c9d74135810a18d45df805500a201e45da8bcd030e015c156883718ba11948388cb48173241c05c9873178d02e657688a5270a2c2c0098907030e2ea402b8b9b0c7218ec5e68bb50ec225a43d487db0e7604d46308a7d14f6282447d8a931082210c05c885f006e2e4c16582c5029104d65da87db15da22949c28b0b0026241c0c38ba900ae2e6c31c863b0ec204d49d78a7d14f6282447d8a931082210c05c885f006e2e4c1658297029304fc2988c22826b052451d87db120e061c5d48057173618ec31a876115da176430b813514d2298c5068a93211e217c22182c105960a5c8389497172604fc3328b3f07de06247664149987204d68d297f6810b2efc5e68b6d00a201e45da8761030e2ea4042873b2dc604d47808e34826b2efc02a88a5030e2ea45b6805115da17644b48057173628ec52c8b99120e4e1458a884110860fcc05c8cb517261a3c5ff8161167e46f476640b999c61cc4ae5408580a201e45768b6d030e20dc0428a59162a2e62042c2ad1616004c5e68bb50ec2061c5d485d912d224d450584af08da52940f68085077a40a45ab408596162c949de836b046901565e68b6d00a201e45da8761030e2ea457685d912d2015c5b08b8121fa38bc5178c39141637c48478bc7055a2c2a028cbcd16da061c5d4805700a22d5c483945707362d845c085cb00aa2efc6b88bb521fa28bc61c8df1178e20dc58a405580ae2e6c0288b5728ae2e045b681871752241c5e6871312b641f47798b9280a32f345b681871752015c5cd8055177e02145b08b810b9615540a48051176a43f46f28df719761f9452a881080a305243fe80b900aa2efc5b6818717522f3402b8b9b010a2e047798b930be215542e58b610eaa256c202805121ca1b245988b0b00422cfc3e887cf059e0d640fb97210e1e06e452e823316f204d20a4c055177e2db40c38ba9179a015c5cd808517023bcc5c985f10aaa172c5b08969039a014487281491616008459f8895183e0d640fb8ae2839b2db42e58755176a43f47178de51bee28bc3f28f01183e0e9a0a4cb6d0eaa061c0a48ba8817301545df8b6d030e2ea45e68057173602145c08ef317261d545e3873b0d7a11240a48bb4810b2db45e68055177e1d540c38ba900ae2e6c0428bc70e761af405c8cb517265ac42ad8954817301545df8085178e1af439d8b6d179a1d540c38969175202e40a4c05121ca2c2c0e68b3e81732f1c39d8bcd2dc6216c54a8e892562572a042c055010a02e40a4846518762c820a4c18700ae2dda05cc0850bfa01544ad818700ae078c3648b3111424e84186845f1fde3e3461540858bfa2db45e68055177e1d544ad81871752015c5cd8b93266e28ec51c8a0b14ae3bfc93b84430c6a161a02ac18717522f342028b6d017222947da80550bfa2c2c0108bb5010a2c945828bc7106e11942c388a5030e015c54640b9830e2ea45e68b6d170202e45858051055a2ed45e3873b172902e65b6818717522e042e5805716c22f344b48b9b04461dbc05c9277172643940a48bb521fa38bc5178c391e02282c6f88f3f183e12ac5e387d90ffa11b436794a52ce23664b2c4149967e2db40c3896917522f3402b8b611702172c05c869702da2e6c93b8b9306c63d0c3b782230aaa1b1c3bb93ad0dfe2f245928bc70e7635741798ba703222a5451689c50ae215bc96d844f088a305a05ccb6d0ede2e6c2aa8a5714b228b4780856f21fa3cfc22188a30fb2409a03ccbcd00a22c2c5b688a3030e2ea402b8aed0bb201e45ab822d01721ddc02a8b6120f102e61b8818717522db42ec8bcd0ede25a402b8b9b177e05245ef863516c22e4c262907112ee110cbd54079afee241c0c38ba916da2bb42ec80511616004c5e6876f12d2015c5cd831100f22efc5ef8b931fba2f1c05c8ce518f60e142218b3f211e35a4b6f40b99cf62c2c1b58311120e061c5d4805717362d845c08555310201ac5968a33149a0fbc1c2897b02c2035c210808f05160bac1a54079920e375a02ac05116162db45e6876f030e25a49d68b250eee1b1c4518ba900ae2e6c02a8b931eb216fc0f68af9088601e4576801306d6423c5028a0f1afe26ac5ff8e6f167e32845ab40798eee1b1c02a88a300a24eb47ac8af908be2d240f6818717522db45c985bf00ae2e6c2ad8cb516162f343b78969164a515c7228b1316ae0d3c59f9321059e1c243ec8e3325ca1eb454a8a9b08de4c344d28a5b013e08cc88e853721d1015636388a30bc632aa028d7ef0f22228c02a8f9b15da39d45ab807918b62cfc1ad80571736)))) (q (q (ReplayFast.packedGroup 6 0x70c8f88d81128e252c1e892171e36401428e89850c363fd20c4c0670636271c2d58c45031105ae1798bbf176a1d2c32d85ab08da333c5378a771d12298c68f89d7152a0f7c90b908b1c06251a034cb3f176a071c5df874b0d6a061c5d48057173632d45c98bff0132170c51b8a3b147e28e45318f01188a25ec52b908b1d2a05ac03480d996c2078c5c040699616031c5da81c7177e014424f81871d823fb44838b25090608b41ef916501b1017e5da81c7177e2f343a582310d6a256c05c8051030e2ea402b8b9b19422d5c11b87e70fca0ab417c8cb517260ce4576805f0b8617e4ae48f17003a11b47ca83f9260d017e5c98cb517522d845c08c5f1e2e11ec23c8e6d14ae28b451c8e890a4e4cbc034805f30f10ce6302940685f3071c4ad823121220142156cbb5038e2efc5e6874b0d6a256c05c805100ae2e6c0c388970ab615545c98b811d3617b4b2395c9069e57341bf8f95164a4ef42368eaf14de333a11bc0b9038e256c6508b57176a2efc5e6874b0d6a014447282ad0bda17e470c8236855b02e40e3895b194201447958ca5197908de0e38bbf1726061c02b8cb500a22ea45cd85b50bf2181478b8b6117022bb423d8e6d14ae29645168a391e02149c9978069249108c60e38bbf176a256c05c8051030e2ea402b8b9b11ca08c457682370b6a17b42fc8cb517262d845c08e1903c62cfc6508b57045a39b44988a57164a28b451c983d0a4e404484c932f1912240c5e68069019a1cecb71874b15d108de1188aed178e39ec5da81c712b62efc05c8051093e061c02b8b9b1eda234446b8bcd0e765b8c483834f16ae08b411b839307122c9459f810905e6159c15685610ac60be42ad8b9285f3159c1798bb5179a1d2cb718bc70d6a164c17c8a6314f63abcb728ff318c206543ff42f98e9629bc5498d4f0e2219f4491913c855b1d2c35a89ed130a482c5378a9314fe1c4413b4237838e256c05c88d1120e3db4b71873b179a2ed45df94e9194a1a2a118c1c712b602e40288605311e569c46888d70e76241c1ca94e8838f02e402880571736061c0e38b530c0a2c9411b88a3114a2d845c0823107fe0ab459f8e7b23ce0bcc6028ba900ae32d45c9855b132227b44da8a57146e331c6be4231846e228c02881c716a608c44838903017201e441b840105f108de02881c716a608c4483890301724344ad382f91cf62f1c03c823709990be602b86cf106e1d0439f848b090e2b14175c2b30f7508de02881c716a608c4483890306ce01e20e3c231120e2d5c4818bcd017201440c38ba900ae2e6c576823722722e4c0e38fed0bf22c2c6528b3f17fe4f6c51f41c7830e014405c8231120608dc89c8b93114e241c1168b57179a015c5b081c7250908de1188907030e08b45768b5712062f3405c8051164a0bac11b85ed05f204242d78b9e85f31234ae5423795da061c02b8b93046e18d45b083390d9e20dc17c433980a2061c02b823716c217e45cd8b930ab62c945768ba91cf60ce459f8bff05e6555451b91e713d90ce60288aa30462241c48180b9030e0ffcae6855100f10be602885f9164a0bac1188907120602e40c38ba900ae2e6c1c887410e7e07b4236929f167e0ffc8018c3100f108de0c38ba915da2e4c2e18057196a2c941758231120e08b45ab8903179a02e40288691250a295c1ff81c7134a2c2c00e8ec3176a01e49c593bd0d9e20dc6cb823685d708c44838b5700a2061c5d48057114a44e45b08b81196a493c5c94231817201440c38ba900ae3e9489c8b61170232d45c9823115da078c59f983d164a493ca008b56846301447cf90a71ca22d4c47c839b106e20b403c41e38172061c5d4805717362cdc6198b5719c22c920e6c057173602e49668051030e2ea438981f712b6234446985b50bda17e4302834f196a2e4c5b08b8115da30cc5ff8099164a28dc51f8a391cfa338465d89eb13ae295c5ab822d0a4e15bc8eb861d06720cdc347803f028e109c1e782f90a12310205cc0510f1e1e540e696e30f062efc5da879b16162f3405c8b3f178e5b7c5378a63234a2c941de868a839b01443cd87951fba02e43c1878f275a054e5858b3f16ae0d645e68bbf03ee2ed459293bd13462eba0a4caed16162d5c59f8bbf176a1ad474a8135a7b629da039cb930ab632d45858b3f16ae0d640fb8ba915da0e7c116928517fe170c18886ad0c6e18ec27e8a3b147e14d449a8c4512f6275c996838d00e502e6b9580510f062efc3c78795179a1e6c585874916ae3b8446580b9178e5b8c5a28f3c817301443c18ee111961e6c4ad81532872445c10d408587f23dca03cc73b29d101560098c9680a30144481899b18b201465b681871752015c5cd805115da01e42ec8bb500aa1c4c042890701723f74b71813516c22e042aa8de4826b339467183990f4102e6042805100f22ed402a86b5179a2db43b0818715da015c5cd8cb51726156c7d99390810b01540c38ba916da014457685d912d2015c5cd822d010a2e4c2ad80b8810b015c0c3805100f207345ab808500aa1c4c4ad8bcd16da2ed43b08ba915da17644b48b9b029204d442d8a93153629ec52d923d0c2618d47558ae120e2572c88b84351dc904d62f196e3026a20f441f80371876572c60193e71cc904d6b718187026907365d48b6d15da17643a24149830e1a043fe813580ae) (q (ReplayFast.packedGroup 6 0x1445b685e300be28d4585876f17d62c7c9d0845f18060e6c034910116563d2a034c8a311424e8422f87770bc6401c90c859c80bf178c5e6805116da228c0278bd516ae017c5d4891b11a2326c3a48791177e42845858c1f1522382c6578bc716b61b2496e921908ce167202fc5e31146013c02f87770f2201a410e8c25163d01a602f87771146014410f92b51b35017e02f92b500be228c028821f19ce31c405e803302aa153c466956318f22cea02fcbcd00be339c638806907120dfc7248f1480d3572c2368c71011e2f34451805f19ce0d3c5ab85e3009e2f5459f82bf00d22bac05b9767217a46ec91d82132ab619440398ac913a236045928c7903b501ce95b88ef178e1ff491c87d080d3013c5ea8bcd00a22db44518bbf214209ac3aa8a731db623ba02fcce700a22db40278bd50d921b1c5e58bc7177e0afc3aa82ed1bf50146451878f00a217b402f84612bce163436586cd278d017e027805119ba17b4034805f12362d5c3c788a31d360d3c36d8b81161a2c44111984107120e4c59f82bf164a0bcc0848b9b0172155431f863d00e627744e092d72176252c4cb81cf0332546a084d17f009502e63c788a300a23a6c02f804f16220e2459f8393164a0bcc5c0984115da01ac2f68069057e2c341a78b9b0aaa01cc51489c10aea42ec22181b90e1a1acca8d407397aa0afc657898f029a23bc3598bbf0ffa350202fc05100be4ad4b18405f80a21e3c4518db9009e17b40348b3f057e195c02f84611d1e579a02fd843164a0bcc45195a71616013c5ea8ba900a217b40348b570f1e3a6c1a78b81161a03dc5cd8f4b1716155453c8bbf0d661592028c05f1652017c9d68b2500a22e040398b3f17261b6c0278ba92d6602e49538aed1e0630ca05cc04f2d662ea459f8b2505e62c345c08bd517262d5c6c48f032049017e027805100e62cfc5c9878f11462c44c208aed013202e402f8ba9293a28dc65d83bd01ee2d84ba740b995da2e0459f804f17260afc9d68cdb164901461c8805080e701441c8810906fe2c941c4804f00a201cc5ab949915da2e4c5c081af01e62ea4b5980b88213013c028807316ae52645768b93154662c45c08ba92d664eb406ccb2501733c0c9274073870a43cc3b98aa3162101460278bd517261e3c451805129322bb4039838521e6017c0348a8b21422ea4b5985b500962e0458688ed01b22b245668f4514b61bea039c0510f1e228c0278073316217fc1c495cd1f222342039cb5700a252645768bbf17261e3c0278bd517525acc11685c300e617e40258b810cf61bec06c893114ae294c5928a2d195e2c0c72f986308864a4a039c04f2d662ea45ab805129322bb45c9878f1146508465295cd164a13440258b8101b2493a028cbbf009e2f544518b3f00a21814ad3984311c64534585821d164a2d5c1a781f720da0bcc5d48699173607c45d68c6923d5014659f8b930f1e228c0278aed0132014402f8ba92d6601a42fc804b1702527406c8c3314722c94564946f16b501a6451878f00be09ec51a896480bf244c9544051967e2e4c5768099009e2f545ab84b30bfe32048508e23255e460459286af10dd013e02b818717362ea4028804f00be2cfc0348cb51726156c06c8073308239d4576893b16ad01ce02b818700a2071c027806901b22efc02f8b3f12b602e458581cd1206241c9429843021201cc04e8ddc82134534302846109a203bc2c640d98c6a44bc5b04069809e01440c3805700d211845bb4069809e014466e890716ae240c5e685ed00be071c4ad818700d2518ca058aed045a04245924069809e014466e8903038e256c05c805700d2610c0398b311bb901ce02b8b9b1702155402f81c7177e39ec5964069809e014466e89071616017c0e380b912b63a6c2f68aed073e16ac236804f0602071c5df805119ba240c5e68757120e2d5c0c38ba924ae04d46e2405f809e071c4ad80b900a2061c5d48057173652646508aed16ae017c5e680691d360e24ae6837f16162c947618b811fe26202034c051009e52640e380b900d217e4ae4801d09a101a60c38ba900a2013ca4c8aed1726170c0e380571736156c65a80b912b632841168b5716c22e0437d893114ae2c945168a3906fe0bfc29390990606016c04781bf25ed017e05c81c712b632845ab8051009e526457681871752015c5cd89032b863d6c4f292cd16c22e0465a89311649013e1188d8d009e2ee402f404f80a2061c02b8b3f00d22bb402785ed0bf232d406c8b92809f01a457681c7179a017c3fe823112b602e402880571736061c46888d7120e0d3c5ab822d00e632e45928109009e08b45ab8aed167e2ea465a8b930ab62ffc3568a3f10b24d8a027c18700ae2d3cb238c3d27422d9c01b804f257d01ce0e3895b017223444838b5711ae01a45768bbf167e2ed45e6874b030e2ea402b8b9b161601cc0fb85ab08da04d46a54069838e256c05c814900a1017e0e3895b0172014402f806915da052630295a711a2235c483839502a501a602f8bb5038e2efc5e6874b0462256c05c8051030e2ea402b8b9b018e01a474d85ed1fba05241a7839316ae08b4592810920e605aa027c04f021e393a0b5cb3f05e62efc5da8bcd0e962ea40b585ab08da333c7448a95211606241798bbf176a1d2c35a8ccf14de29d453b8c4514c63abc52d89d707be) (ReplayFast.packedGroup 6 0x4d60278d25013a2f540268051026a012c75f413597ce1b24026805f114604d40ee93c52d4104d60288b6d177e017c7ab8bcd0eaa3494027809d057e2cfc5ab804d17262f543178a7128ca2c2a06cc051009a5ac45b6804f17aa4f645e6409d977e017c0268b9300a2013c5ea80d9173602742da8c81179a4ea40d997ca813b0134027805f01b22f54357809c81b3228c025949303ba313cb96409d860e2efc0278bd5013a2b246d79257178d027602f804d172601445b688a314723a24bcf8f571e125d3202fcd25009a2e4c0288b6d1146013c5ea8ba92d6616fc04e8aed0966017c5df96b1060e3c245e397091db2618c1c48ac916161d748be405f80be349404e804f009a12cc3638b5080bf4eb402780d91a4a027402684b300a2017c4518307026a1b1c5c78f5915f2117c7b04135809e2e6c5ea804d172634945d4809d0ab612cc0288b6d0b7e5acc4518bbf2e3628e4564986328be2f1a06cc04f1a4a013404e84b315da017cb598ba916ae2e4c0288b810c0e329406c409d809a2e4c0288b6d175216fc0278d2500be2f54451809d167e4074589891b1702050436393ad026a0c947ac8443042a03dc6ae8b9b16c210d472f8149a07228a43fe8caf26d105060278b0d009a5d445c08b9300a22db45d485bf1a4a5acc5ab8bd5177e012cbcf8d851b062e6c5b08a3714720f5c1ea8d7313d6295c5fd862112fe456494e413591461b1c5c78d4717da3b4c85f409d809e349402f804d2d662ea45ab8bd5172601445b6832707a64eb4592809d161640ccba88b0d1b0e1a6c6c28a79159211b45df86b313a2500c3a1409d9a4a2d5c1ac8223064e017c5d4804d00a2228c0278bd5164a0bcc04e8bbf0d8e36547ac891b064a07b4265869916922e6c82393210bfa2eb4635409d964a0bcc6928b5706b2088c0278bd507a60c9c026805111461c4c0348b01246a1ff4364809d20a640fa06bd46726d101a65c98b6d175216fc4678bcc80bf01345c9805116da2ea42df804f0f121ddc5e688cf177d013602888a300be1e24034804d0d8e4eb406b90f31e6e2f242f1854481af017c02680d70d8e1e244518141026a03da0a0c04f00be1e244518db916ae035c57693ad164a2ea45cd8f4b02822e045b093a68283017c02680d70f121b1c45181358bc6195c2d584930281035e02f804d00a201a48728bc9114617c479b87890d8e36a49d680211b723b2c2d586e7015a44dc6ae404d80d22c2c02f8789114636e45d4805116da013c5ea8bbf0eba01342f88f9330c2236c592834f07162d5c59f82f31d0e2e2c5e38b9b0d921fb455e81f1175a3b2c1318036809b01445b6806916162efc3ae804f00be1e244518db917522bb402690f31222323c59f8ce3164a07dc5c08b0d00962d8417989a7173615540dc897d207e1af45e3404d95da017c3c488a31b722d5c1168089009a07c45e58ce6809b017c3c488a31b722ea40288b6d0bb201a45858bbf0eba013c5ea804d0bc63294638808f00aa25dc1878c45082e2f1a026c05f0f12228c6dc8ba9009e3d2c5cd806916160dc40288b6d002617645c08b610aaa39b44988a57164a0bfc026837f168501a602f8789114636e45d4805116da013c1dc8e3715da2d5c2ec806901120e246738b8100962e6c5b08f4b0aaa39b44988a57164a28b478540899b72013c32b85e30096126a034c04f00be1e244518db91c6e0ee462d86570bc6022202fc05f01ee228c0288b6d179a017c03481010eee035c7cd8aed18b6013c5d48b81173602e424d8a57078e28b4c408b2482032ea40278b0d17022f545df804b16c23d2c82540d780d2228c027877701ae17c4c308c9b0736246a06bcbcd00a22db4585876f00be2e040348ba90b9625a44518aed0026035c7808a0b2c9612c423684432072409c3fe95bc81af2f3402f8069009e01445b680bd94b203dc05ccba917022d847a58e9280d3013c02f8b0d17022f340288b6d11462f5410f85e915da174c03487770d8e2bac7cb8ceb18ce0d3c5ab81b901722c2c3b78013059e3dec9fe897713a6278c56589a9141a02f4652947b167e0afc86180392b564114681846d1b7a2fec2568445124502f6576805116da17a4451877719d61b1c5758c67037202e458580131f2e0d3c5c085d3164a35741cf806b266606a40d28343221902e67cb834f009e42244d68b3f057e232456c8b2480d3228c028821f15da007c2f4804f00be2efc0258069211228d494a8b3f057e05345ab8c6f164901a602f8b81009e012c5cd855500a22db45e68bbf0eaa4284451821f15da174c2f48b0d0db62f54585801300d20c446908b5706e222ec05c814d11de541c1bf83cd08da51d490081b903da314c0c140b996162f345ab82cf16da1d545648acb134a3a2478081c122d640b4431827f09fe07444a5406980d211b4a83406980be2e044518051043e2bb4592806b16160dac5b685d30026559404780d712ee31142f4804f00962e6c2aa8069179a2efc3aa90a125e62c2c0288b6d179a2efc3aa804f2142228c10f8935188a1c9c6e281f702022cfc38791bf03720702034c443218a3d9a02fc0511146178c02f806924c633a4877821f122631ec6d386f518e237846f640738ede392c63f8d3c80d3017c0348aef19cd01a62f188a300d21b2c36685ad2ece4762034c8a311421ddc0278ba9179a))) (q (q (ReplayFast.packedGroup 6 0x1b54b8282b519e200da062c6b518363a52045c083009e01340348b6d0bf2017c452808b2de63eac06183011f4e003c261408b8106013c026806916da17e45da8bcd177e1d2c02f808b2202315cb59408b8bf22aaa041c04f17aa01340348b6d2142524c041808b0fea119c8218ce92f7e0dfca74408b809a01a45b680832926116c221864b114a3eb47e990352d69020e4528fad00be3fb48954069809a2ed45e68bbf0e961ad402790a100be2bb424f80691752123ca498b932d62110c2e3857d16163d34a4985f5114a1f642338cb9242101a624f8bbf00be2294026804f0cfe01a42f1808301161e8475e408b8bc622942c0884501165524233408b8bc60f1c6014083809e127c5df867f00d2178c84e805f914a013402785fd00be088cad390331f163ed45b687490f2e031459f808b01062ea448d8405199a2c940a080eb1f4e22847ae8fe082830bcc0268bb5177e1ad402790a1179a2e6caad8b5b15922b2c5328e8913223c041ef838d0e223c6c0a480ca8117031459f804d176a017c7da8bbf0d6a013c819879721422f347c58749114a569c5b6822305e205045d4891b12d210140458b9b2ab62d6c5648acb1d122644780838d0e223c6c065827d029326ec168408b80be40cc3cb88a52b4e2db47da804d0e9205040278bbf00d22ea444f8bb5214217f4075808b2f5a353a045cbbf0d6a2f343a48a6f1d12298c54a808b1c6a1f642ce96a0828301345da805f1f6a2efc35a804f20661e5c8508749114a569c5b68bd5043e2e4c787970129263e6453740c5860e017c7da8bbf20661e5c45295a70bfa013c041906900d1020e027805f1f6a40cc3cb8749073a2294ad3804d17aa087c787904329261bdc450405f809a013c02f838b205634940628083060e05040a4891b214232f43ec90428293017c1c580c520560c1c0a088a517d6426c0598b93177e2c4c2fe804f17aa1e544878b6d2d623d745d496b30b7e3b645e38fa7222e39020a0c04d176a020c9de8b25018a34945ab805f20560e2c58985fd0ace41a4027955b17362efc3a48b0b009a2ed45ea8b930d5e156c0a08b6d0f42243c5288ba8828301345da804f17aa127c3ca8bcd275235545644083818a2efc0278d2500be0e2c2fe88a5009a2f5426382ff01063d4c5cd81e703ae0694a3c8c8524022e4c357808f079a156caca8ac91472169cb588821060a0366ab18588818b349402f902b07162c4c2fe804f0f061df4010891b1a2a0276026937300f1017e58585fd114a01345da804f17aa2cfc04e8bbf03ee017c8e2901f175224445e68f8514de31145658b5b098e3bbc592405f813a017c026804f17aa035c06287952f7d035e5ab8b0b167e2efc0fb804f17aa01345da8b25043a51843ca84fb16d9027659f8853164a0bcc5858353009a2ed49de924b10a6013c5ea8b3f013a017c3be91c50f062db44b48405164a0bcc5858353179a1d242fe80c7114a273c5038a55152640c44828ba917265acc88e85bf1d221a5431a81430b0e05c42219232813b2cfc4298b251616017c3be8bcd009a2ed49de804f17aa1aac5ab405f967e2c2c2fe88a5009a2ed40278adb1c8a0afc1a78395164a4ef4179805f172602745df913916da1da48638eaf0d6632aa04ec2f30139017e59f8e45072a2c94179804d114a17f41a7804f15b60afc5858bb500be2efc04ec9831869017e72283950bfa013c5ea8b3f009a22944688adb069e017c5e6890f16162d5c15f8b2505e62ea404e8b9b175a164cb5986f301ae39ec1a888c50996023c9d098092585035e8ef8fc92686086204ecb8b279a1a645df90c123cd017e59f8b25009a2ed49de804f16ae2f543558b0a80a31b3c45294930c96040c60496a1086a1a92026c04f114601440268d2516ae017c04e87770d8e035c7ab8bcd01b22dccc289465164a3d6459f82bf026b2c2c0f68a4e81b3027402f80d70bea3e5c6928f57179a1b1c3bb8b57009a2e4c0288b6d1146013c5ea8aed0b8e04d45858f7b159603646528f5906762d4492b8b9b0e764da206cc09d00be035c7ab8bcd009a2e4c0288b6d15da171c6928b5711461ddc09a8b0b1ef62b2c2fa8f970d8e013c5ea82bf073e565495b80d903b504d60268b9300a22db457685c7013a017c06b85f51f2e34947ab8bcd0d8e1ddc0278bd517060e240f08b3f057e5d7c04c89d126262b245cd92b701b348645e340d781ee035c692805116da01345c98b810b720274363877700be2d5c0278bd50d5e565456489d1147245042368743207207b43fe80d9167e388c9bc8b73164903660288b6d009a2e4c5c085b9009e2f543578d2501b2035caca8ac9147245042368acb179a02743bb805f16ae228cc288bed15da3dec58540d79a4a03645e6805116da01345c98b810b720274363877700be2d5c0278bd511460f3415f884716a261445858b9b0d5e2bb47bd8a3b1596035c8a040d980a22db40268b93170216e404e86c70eee017c69288a3009e2f549d693a501b20f3415f884716a23d645cd821515f23574221843502925e3a06cc0f71146017c04e93a5275a243c0288b6d009a2e4c5c085b9009e2c34363877717aa10dc78f8f59042a2be46ae8443086a5e3c81c8a290ffa332a04ec05f1a4a2d5c0278bd5009a01445df809d057e04d45e380d919023d5c30197510096007c9178ba3086d) (ReplayFast.packedGroup 6 0x2ed43be88a511e62d5c11193bd15e208b45b6808b012662fc04e8891112e0bd40618a61195e35fc4ae82a722b622f2061c05f15da004c0288073167e4eb4592804d176a420c3be88a511e6088c9de8af1045a4c8c376892708a24dcc5e38abf1296019c69c409d914a01cc59f8051275a2c940268bb500be2bb48418ba9009e1df44798b57317e2e4c116822315e24ef4b598b6d0116025c04e80130b8629a45358979141a296c4d589cb1b9614c4887915929024b6c61082c317f5027602f8aed172601448418ba900e62cfc3be88a511e62d5c0278bd5045a01349d6822315e22ed49de8b252d662db404580970b861bb422193731cf62f1c55f809d1b96016c033858f205e18d469f409da49625ca045c0130b86013c5ea804d176a325c8d6897312e225d45cd8a631afe295c5a885a50d2a1acc25086ec80e701443be83270106323c0398b2481070144841877d00be229402786570bc612ca039c04d176a0724179805f15da0d7c028877d114a244479b8ef519c616d45b68b930026026468d89c903da07bc03391df1cf62f1c8f3807314d622643768abf1c4a4b42039caed05e60d7c7624069977e428435a8b3480a30134027806900a201cc3c285811e5e123a039c0510bc601a402f804d009e01cc797848f01862d5c5e6804d27162c2c2f1805f15da22945da804f16da123c5d4891b164e34b49de407380a201a4039838519ce020c24996230e6a42fc1a24083ab960142039c05100d23cbc2f188a500e60e3c673872d0b5501ce585805f15da2cfc1af804d00a2123c5b68bcd2716178c03488a5176a2c949de82f32b962bb45d485d908da124cb2596a1140e1acc757405180d22f3402f8aed114a01345da804f17aa2e4c039867f01062c2c9c58051080a2cbc877917116da2cfc59293bd15a6004c2e3809905e6272468d805b00ce07cc7d68b9b2ab6156c98991ad1de20f6c888817480a30134041806900a2403c04e405181062c2c5e68b57059e01cc2fa804f17aa2e4c034805f15da22940268b3f1af60afc04c86cf00a21e0c5b685c726262e6c732921080a3013c15f8b3f00be2bb45858b5706e22e4c5ea80510d5e4fbc4ee840a810701cc2fa8b9300d2017c576804f17aa1e149cc8bb719d22c9459f82bf05e63bb44e789d11a3e2b2498891d11f5d01ce0278bd5172601a45e6805f15da22942b3804d176a2ea4b5985c300e62c2c3c2808b19de0e640418b6d003e16143b080eb167e02641de8b25048a0bcc1aa81ed1f6e39f4a2d833708e6298c4ea89d1137e296c5648bff0b42447483a8fc1054e224c84b864713e22fea075c3990f0a08fc3fc408b80be2294027891b276212ca039c04f2d6601a45e6805f009a2ed4111807312363e9462e4073809e5acc5c98069114a2f5445880730ffa063c367808b02065a842768abb0fae09bc463408b80d222c40278bd517265acc039818f179a2034407805f15da2ea42e1804d176a2e6c0458b3f070a2a8c5b689691a621d8c51d8a391e02295c79c87e722ed022e5c9804f1736156caad86cf0446017c5768ba90b862f540268bb506be02645ff9313146e0f6c68f8bfb1bda2ccc1788b25277a27b418e805d21a901ce02f8aed1752170c0278bd500e62cfc04c808b1736556c8a7408b80be2bb40398b3f01320d7c5e6804d176a1d8c1118ba90b86013c5ea80690ace022c5648acb14ca274451c8f010b4a1684845859b1126225c2af855d03e607bc94d892312422a0c5fd89f3277a11cc22b86ec811701cc59f8bcd009a2ed43b1822300be2bb45d485c3009e2f5403488a528fa23b45e3888d111e1b3c0818e6915065a8451b93bd14c61bb437584430fb24d0c4634073979a01345da876300be2bb45d485c3009e2f5403488a5070a2a8c5b6896900e6022ca3e80c59d4a2f1a045c969179a2ed43b18ba915da2b245658a091e02423cb258e35088611b4b718a99209101ce2e18b9b2ab64da42ad86a71de22b3416582c514b63ce2034c04f009a01cc5b685f901d6022c5858bb5179a2efc3a590a1114a01a48779171167e03145924069809e2f5402680eb01162c2c0348bb5179a2efc3a586b521422ea45ad8ac91d123a547c2910b167d01ce0458b0b009e01a4aad8bbf179a017c576804d17aa127c317848f175225a46e7807281d7022c034805f114a013402780eb093e18bc3d085e3091e5052075c08b1616013c0268bb517aa2efc034955b16ae38745e682cf17361d2c35a90a100be2bb40968c5522d603ac5c986af27521a9c5e28a8122462b3c27f88bd229e170c29f8a1f12a62484082816302a104b65ea8bbf2ab638745e682cf0e9642846228e8915962a545ad91e322f63e0443189530fca466a075cb6d0bf25eb2045c04f00d22e6c0268bb5179a2efc3a586b521422f540458b5701d6127c2fc95c923de2cfc15f814d05e64f345648b9313a23a246c08cc51a9d03ae045806900be2294026804f0c5e178c24788450185022e111804f00d2556c5cd804d176a2f345df874b2142017c5768bd5080a0e640418b6d0c5e123c5d489691b9e2d6c69e8ac9159618ec31c8298810722942fc924280d32294027806916da17e4041808b1d821e6c25d408b809e01340348b6d0bf22ed45e68bbf0e9642844528b0b01162c940628b3f01d601e41df812c81d7040c4528b6717d6)) (q (ReplayFast.packedGroup 6 0x2e040278b9b16ae2db457685d31eca2f5202ac0552fdd017e02880f680ab014407b804d16da01445c08b3f15da0bcc035831100aa2d5c1ad804f057e174c5ea8e2f173610dc2aa85731976431a02acb6d00a22e042e9804f009a38bc5868bb500aa2f343b0805f00e653f403582f3011603f408a91e72dc648345cd408b809e01445868b81009a2ed45df804b0d6a2e6c2aa91b880e70e6402892b311aa244c080405f96da01345da8055179a1d840288b810ba638bc0278b0b002632dc5928d2112d212c450580bc80ab01445c0804d176a4d147998b0b196e2c92028c07300aa014402f88a50bf23bd43ca865680e70154028805f114a01345b6808b0bc6030c32b8797009a2db4045805f0bc6015402880730186229432b93ad01ad030e2f188a51222320c63a88d08117015459f804d176a01cc5df86b500be2bb45c9808b16162dd4764408b80aa014402f88a5009e38dc3cb86570bea12ca02ac04d176a01cc5df86b5009e0144428805f15da22945ea808b00aa2ea44878e3d269a4ecc59293bd16da371c585801301862e4cb5885c71756110c223845129262e6c357855b248e28ac9c88a0505ea0bdc40d84af12463582061c8a500a201545d4890f009a4d3471e85f500be10e460140979b5e2f1a02ac04f17aa0144039808b177e017c57688a5009a2ed433f80550b6a17642e18c9d108a2db45c98b0b003a1e5404b8751194a4ef48818bc72e1236bc5648a651d1238ec5368d4e8117229473d9559060e40d40818fa7214a5644ad491171f9209a4b8287d3056a020e275803680ab01545c9808300e62efc0268bb5114a178c33f804f00a232744228b0b0ea2017c00e822d17aa1e5404b808b22062f1c84f8fa31a75022e452867f009e014464e884500be08b45378a7514c6296c7e3808a812f01345da88a50bc619fc0278051193a21143ca8ca5277a01cc5df8b0b0ea2017c7a595cb18e258c4896846d214a445c8ea909f0b1a29bc22196b68107229402a8b930bc619fc0278051193a21145858b5700be2bb45b680132b9631c40478c9712ee282c622846d16da01cc5df804d176a2c2c3a885e3009e017c5769113213e110cb798c0280ab19fc0268bb500e62efc35a804f00a2017c57688a517aa164c33180830bf22db4b58874f1e5a01545ab89111c6e0e1458582df0026491c4b88a051c4e3a0c5648d45079a405c04785a5147631146a581ed02ca4804592405580e62efc0268bb5010617e45b6874f009e2f5433186b51e5a164cb58805f003e0144576816f00aa2c2c3cb80c303da353404b8f9d14e9030e1c485931bc6095412981e9190a48041e6944e812f01cc5df804d176a020c2fc8b6d0e9e013c5ea86630d6a5b445af855b206a2e6a02ac16f0e9e198c1b88013248e294c4d08971140a443c02a80db1c4e024c04b915920c64d5411a4083809e2f5433185930cfe01345da8073177e1ad4028885100be2bb44528c9d16ae08b44228b0b0ea238741b880830186295c52989a51d1232bc9238a8130c6374447696b10e3e2f1c5fd8795265a26bc6528b25195e0c1cc598fa70072097c0dd922a8187017c57688a500a232745ab867f009e2114585837100e62efc0268bb50ea208b45ea86630b261a4434a86350a5a022c5b696b10026491c4b88a0501b64894889408b80be00745858073177e01440268bb50f2a48b46528443277a43ea041c66314c229a4657924714b6374423b810480e7014402f8aed114a01345da804f17aa1df48418ba901062c2c00e80730ed22db42fc8ef520422a8c7d2865716ae08b41a7837f10e22c949de8b932d66170c18380eb0116016c2c580c30c6a43dc53440c380be020c00e804d176a2c2c039876916da01443be88a50bf23bd432b8fa5009e2f545769083175240845ab822d15460d3c438837f164a4ef4b59830701d6022c02d858d0886019c5c985c3317e162c31a86ef0d22294c52f9373195e24e45e38dd111da50a43f092a5128d022e42887691726170c045830701aa023c061910f14ae294c4e28a39195e0c749a88d45054e225c1e6895d0b3e3dfc1a688bd08da085c211907f067e00da061cb930b86022c06a809719460a9c04e86951b16295a045c97112ea32bc52b8dd1054e0412041c05100be22940268e37275a0ed4041407380a2420c5d4877d00be2bb4452804d176a088c00e8073167e23cc9d6822d164a2bc49de808b0bc6338c67398bf10e22db42ec80c30dda110c2c6805b1a6e372a061c05f15da01448418ba900e62cfc04585e30efa339c111801d19c621c45b685d9114a23cc5ab8a6912f2431402a408b809e2f540398b3f00a2017c576908317521df445288f316ae0c1c075822d10a22e4cb5985c30116127c0618a6114d232bc52d82a71f7e041634a910f013903ae4528c311cf5030e0268bb500be2bb402890831752088c00e877d114a01cc59f88f316ae013c5ea822d275a2c9457893bd2d662e4c2e1808b0bf2159c0619433195e127c183885111da3efc0758027004a40bc5e386cf1bd903ae7df82a7013a1a547e78a56813b349c04e40c3893e170c4288891112a225c64980c30dda1bac2218503245a483c2968fd52289030e5308a69195e257452d82a70d2a443c04ec9532ff9022e02f8aed00a2420c5d48b930b86013c5ea96b300e62cfc9d68b25009a) (ReplayFast.packedGroup 6 0x127c05c8c210fce0b340668bbf0f06035423f89fd143e035c7c08861161614fc33f86370d22246c7cf822c81af1ff46c9873a81ab013c5ea8a39214628b45328b9300a25d4402a8b0d170201345da8003000a113435c80d508f902e60268bb500a22e045c9804f17362b2451680c9161a5d445ea86af017a28e48518acb1e0229945e68055093e27fc05c87e7019a11fc22686b90ae6035672f86e911862d849c58b250bfe3412066cbcd17aa5e241128e8a8193115431e8e5e817b2b1c4f58ac9145a18fc2b881210c4102e64ff8b93009e2e6c5ea8ac914724c7404790a3159e24e45658b570d5e0144ba88bcd161a2e040268bb5128e02f457680b9167e0afc04f80a124be4db44c88329081502f64a38a2d1926024c9b68bfb24be203c1ea8991034248fc2b980cd0192103a05cca65009e0144ba88bcd00aa127c5868b81009a2ed41c5860501722efc23f8bb716a6113435c93bd27161bb205ccbcd17aa1ad4bc4874b13220bc41a4408ba1ea497a039d17b054e2fea02ad3ad00aa0c1c5928055011601345da80d500424ef405c90e500e6017c0268051170238bc5b68bb5009e2f545c986af0b7202f45b08a2701ce2efc2368f20817b2db40288b810b720154045838b009e017c5cd804d1c5e2f54301890f017a23643be85a8817301345da8b6d16161da4010805501160e2c0288b81009e017c5cd85551c5e2f545e680b90c0643945c985b9017a462437693231bea1aec60b8cc10ae60d945148b571afe0614473931c817b155453080bd14d1035602a808b00e6013c02f8b9b16da01445c0804d176a2f545218bbf0d6a1d3c06a90a101723c64301906917250356045805f00aa2db40288b81009a2ed40278b5917522d847a58a2701ad022e03980511702013c02f8b9b0aaa01540268e2f16da2ed45ea8aed003e174c9d68b2519f64d240358573145228bc5198c7d187224e406a8bbf011616a435a874f05e20bd417b81b903960c4c07581ed1f0a352c3918bcd08e22074425892317862d5c4dc816307ae4a1a075c389068a09349b583cd0582102c5ab40d594860c243fc407380e601445c0805f1736155402a804d275a33ec06a80d7a1ca2e4a06acb6d00a22e042dc8055071601345da807316161da401091e7009e017c5cd85551c5e2f5459293bd249a4dbc5b08a6114d2180c05ecd7f198e4c742c8857280e70154183804d07124eb40398951176e577cb5793890ff101ce02a804d23ce013c02f8b9b16da01445c08bb517aa2efcb84874f1e322e4c8728b6d009a2ed45df874f009e2f54b8493ad164a01541c491e700a22e0402f8b9b0aaa38bc576801f0ba601ac3d985732dc628a4517879718fa30e4a12931f0b51015602880f700aa02f4301804f0be25acc0289751172601345da8b6d00e62c2c3b48b3f161a2e045cd8b61117e289c2368bbf01724eb43be8b25277a41fc1798104817b01345da8b6d00a22e0459f807316162bb465b97ee80e72db4028804d176a013c039801f017a017c5cd849b154a02e605c8bcc817b02f403980550b6a01340288b811c5e17a47988aed167e2e4c04c878500a2013c5ea931d146e32ecbc78cdf057e4c4a05ec07315da01542da8b3f009a01445c08e2f16da2ed40278bd5177e012c06a86b50e9e2e6ca7e855501ae17a45c996b10d5e02f478b8e372f11035e028804b009e126c0808e37179901ce02a8b6d00a22e040268bb5009e180c2f88b932d6601cc5df804b248901ce02a86030be201445c98ba90b6a01345c08e2f16da2ed40398969209a3cc2039c78500a25d440278bd5167e2c349d68b2505e601cc9ab907f08da1a6a039c04f00a22c345c0804d022a479c5b0982280ab013c5ea8b3f009a01445c08e2f16da2c345da805500e6035c585839d23564e649598b2501fa0bcc5e3811523ce2e6c2aa898f14c237c45e69345121e2d5ca4a8ba881af01cc0278bd5167e01340288b811c5e2db45868bb50ed25fbc17981c9018603dc5cd80d716ae52545d4810501d63a745e640eb921e1df48ef81ed01d504168f3919726dd03ae0268bb503920d4c179804f17aa0144586926b139e274c53189ed126a421c8f382330fb20b0489f40d780e601541cd80d712221df446c40d780a203dc59f80552fde030c1a98073179a013c5cd8b6d00a201345da80b91226035a05cc0b91701035e1cd804d176a088c0108b6d00a22e048f2818500b633042dc81b71725030e0288f35170102e65d48b611cc202e2039c055167e01340288b811c5e2db45da8bbf00e6172c2dc8ba91726030c5858f51164a53f4695890f043d030e5b68051170201cc2dc8b930b962ea4027804b173615540268bb5177e1ad402a8bd5167e2c345ac8bcd043e53f417989ed14de5f6a039c055167e2db406b8b0b01d62c94a7e8d79179a01cc06140eb80a22e04027804b173615540268bb5177e1ad45ea8e2f16da2c34179808b13da60bc4c78a6f16c218f45308b590b522f340e581c3143a11c460b40d780a22e040268055167e38bc11196b5009e01440258b9b009a2e047178bd5114e0e5469588d70f4224444878b571d0a2ea206ac051170201ac179808a818701445c0804f00962e6c2aa804d176a2efc35a8b5717aa2cfc5868bcd214205345648ac715962b3c5328a2d1d1226449758f0112722d8c87e40bd80a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc5cd8b611e964e9a034c04f0092014402593ad164a01545c0804d176a4a9c576913900d62e4c0348ba92d6601e458593bd06d6395c59f83851a92327c0478a37293901e602a804b009244e402780692d662ea45c992a715da01449d68b251702013471b935712a2045459f8b61186501a67c78b4680970154024879500a22e040268bb5177e1ad4034906d0a96243c2ff8aed269a229ca7e806b00964d14857883116164ef459f846d26e1012e034804900aa243c9a694fd0bfe1e5446c906d15da01445c0804f00962e6c2aa804d176a2efc35a8b0d01e60e246798b3e80d301445c0804f00962e6c2aa805500921e545868bd517522d847a58069172631440448b25191e02f403c949d1a8a023c1e68cf5057d02260288b8100d231445c9804b009e2ea47a58b61173615540268bb5177e1ad402a80490f2a2c345ea831101122c2c9de87511e8e113405c92a716ae369405e8079167e52746a2838b060e4c3a05ccba917022bb45dd806b12fa28a43448c7d1afe11ec680918e8113088c0288b8100d231445c9804b009e2ea47a58b61173615540268bb5177e1ad402a80490f2a214424f8b0d17aa02f403c949d1a8a023c0448b3f1b4a356cad04089879a33f2034c0510096013c5d48f4b16c22e045cd8555009a2ed45df86b5009201545ea85ed011202e49a28b57126236940348aec81732c2c04480510096013c5d48f4b16c22e045cd8555009a2ed45df86b5009201545868bd5017226444be8ac915da23c495382bf071604c205cc04d176a02240e48bbf0ea20144025804f17523d2c5b08b81173615545868bd5017228a45178caf18fa27a461c946911e2188487d8147089a463a044c0550bda01243ca8b2529fa32947998f93011102e60288bbb05e601a68728b3e809301540288b81009a2ed40278bd5179a01a405c8ba922722efc0258b5b1b9e03343a58b9b16c22b2458593ad277a299402490fa819b015403485ed1a0a2c940668b3f05e6013c05c8ba900a22c345c0804d176a2efc0258b5b0d6a2e6c56485551321033602a80690bda3414592804f01722ea40288b8101ee2edc5cd8b6116b643942aa8c2d177502e602a80690bda02e40669333297610aa066c05500d217b405c8d05164a3e3c0288b81009e04245cd8555161a01345da8b3f05e603348bf8bbe819b1ad480a814c817301445c0804f00d201540848b9b0aaa2f34586804d176a2c2c9d6938b164a02e459f82f3019a2efc85086b519b1033689c8054817301a402a9139064e014402a804f275a2c940268bb5277a2f349c58b0b170201a40848b9b0aaa19fc2f6849f161a2f545df90a10172298c9018e3b07be46242268c1720d2327c1b58aec81731ad45378a93158e35640fa88ed11de19cc1ee89531f020b3c50f98ae80d3014407b806880f32b3452d8ac900aa01445c080d50d2218147a28aec80d3013c5ea8b9300a25d445e68055161a2e040268bb517361abc03c80690f363e3c1cc8ba916c231447408bbf01722cfc05e90a31ab611b457680d70c0a035447640bd946e28e465d8ac9124a15c205cc05500a22e040278bd51f4201f4aef8b0f178d01a603c804f17aa1abc5cd8b93179a01540288b0d170201345da8b0b275a4e2c59280b915da16f4035836b019a2efc8508b97017a17fc0348b3f070a4bd41a4808f28564c72034c36b01320bcc03440cd80a2015402793ad164a2e0405c8aed00d62c2c0268bb517265d442de8bd50d5e0dac5c3846d00f21e0c06b8b9300a22e042de804f17aa1abc5cd8055161a23b48a78dc3013217fc8578b3e817b244c6e188ec8173014402a804f00f22f543578b9b17262c345c0839b0c0a02e405e80cd0f062f84c1f889d17522d8406a936911e21ff439d80d7079a3dcca6e848b1cb6086206acac91c262b32066cbcd009a013c5ea80cd176902f605c8079009e2f340268bd50d5e2e6c5c98bb5017a03367458bbe817b013c5ea8b9300aa01445868b810f062f84c1f889b18a21d0c3a0846d0ffa41048a040b980f20e6c0288055009e4eb45cd8bd517265d445e68b0d170201345da81ed0172244c5d48c5126d63a0459f8b17177e2f1c3c186cf0e861d0423687fd0e360cc48a740b983da015403c839b161639445df81f726d62cfa03cc04f17aa2e6c5c98bcd00aa01445c0804d176a2d5c0668ac9158e02e45328e890b6a16f45768079177e3a2c50e81ed08da02f458593ad277a2c9487d856b265502f63cd8d0500360e741298255306a52da03cc04f17aa1abc5ab8b93019a2b244e88a3900a22e0405c85bd15da03542da89a517365d4402a804d16a62c9403c8bb7017a2cfc8f38da480f301545a98b250f062d5c0278bd5179a01345da8b0b00f24ef474e83650d9e2cfc5d7838b060e07b48fe40d5809e2f545c980512ea201543fe90a10e761e0c5a986cf01ae1d04592846d090e07b4a3085a7167e023c1c59505217e0d1c1fb8dbe819b013c5cd8bd500aa01349b487fd21421cec3c186cf1182035a05ccb5717262f340278051161a01345ea8ac9158e2b2c51c8a7b1e02428c05c880d08f6142c2888bbf1d5602f4585938b20a102f602a8051009e2f547d080e12b4e388a05cc04d176a01445c08b93009e2e6c5648a2d01922c34ba88bd50d5e02f451c90a308da2b3452d8acb1e0229945ab8bcd00aa) (q (ReplayFast.packedGroup 6 0x18c1a8803680c70124106970506962f4408b95a921562f343fe8bb50daa18a4088888d107214a45df80631532110c0169695051a0a443ec86e914c230e45318c7d156a2a4c39188b510ba07b41a78229049e2c2a106c62904e231e4106421d86920874b82862918c5087609e8b6f19e201246928b57069200e402b8343274222444468bd1006e0a5413782b507762cfc63c8c29275a34d4157835d26861b24592939f043a22dc7ba8bbf2142018c5ec8bb503862aa402a89d917862db21a1c04900ae0d2409e8ffb1f925c146928343006e09bc9a197a900c60abc44188850d3e24621a4c6d509da3344088811726ee0124668834b069213b436a8635111e22345e890ab11662ad462283532ea6192c5c08ef9088638bc43b91c1177d0d4e024805717a242ac4598aad1afe2f345c9888f17525acc74f859f16da11b454c845b29c10d261a48cd086a331e4bca434989da1b54088811706964ddc1a4434b822213b476e434980922f3402b84ed0daa2f544468bd1176a42ac4598aaf156a298c62283491532110c374802d0fb25a521a4c46d092628745df433b80922e045e88b9300b6529c65d8aaf0866223c6f496f9067601dc57683752ad50cee0248bd1164a0da41ab8b5720162cfc9a9833b1c8d0d0e5ea96c319e2556a19dd55b1a1e56a419d803709d6318c67890e114950d060248bd117265d04b59859f1cd638c219dc26f07ea3a8a12dcba9045a42b2049c04917a2088c4288aed16ae0dd45c985c900ae2e6c2ad8c1d175208b465a88b71ce62ab455b8ab90c7618e431b8d7f12f2296c49c866f0b423dc4b398695012611b419d8bbf1bd611e48c685411c1e287c5108a2512a624844b189450d8207e412d895900320bd4a0f433b905a497219cd3ad074907a636481e8866305b41e14273a70618e431141a7834e09ca194d2e304b90c9637e8afa861f1b3c137934327aa299a186c44b17f50c2621384f7142d0bfe17f802c860b148c3544303a7421f2cb5042ff913e5dd49d042fd97ee3ca217cc0532c9d0bb609e83ca837f06b40df40ed8dae03b216fc3071f4e0b465b38f14858b00cc018815c8587478c03942c189be136c60a42ad86d249c2152d06f0fd249f40b68a8507ae0f54878802e853b1a342cb9097128d0a663f686c90fa25a043e795192ced06ee36b9450833748ac17b81ba808f011c80c400583fe066c0028e0884f7088c3ad83a50e0238b2053c0a71c2d09ae98d80a7aafe029a131c30717d630c436986d1067e3c54b02834c81e302cc18390690b66124cb14905b069a3dfc0788341022661f201dc03f0075094e0b784a70d2d03862f080e0849b224c37196ca848b122401b423f8da6273211bd20508ad08d63658ba4846309fc5578d1f155a42544a38bcf0d6a070c83b898e843f00d413787d31cce1f42045c2f7124d009e01381cb0c8e0c74605808b1489086622985d70d6a1d34a43853d1b6a31345578ab50392072c0e18a0b1c4212c46f7907b2cc507d674c8ab5188a0e3433041f184fa0b420a8c5fb02a107be24a8ad483d348e41424009825e00220f3c5d106d222d455c8939155e347c011909500da35bc44b82f505ee5b2c6f48453088a049c490841113260b3c0e741e38ba2114c2bb80952d963bec0328267044d07860f6968483bb052c0a791cc83b75e64036944283af0f5c33c41d5ad960c5c37641d18b76529c99c85730a0211344a38e0d124d073645486c717d5054686f8150817b1e4c05e400fb012003c1d241c7a5b23ada0e0c307037f014c1dd41bb8abe27b20dbc2f324dd06ce2a5878b110106be9a087670392390a0d4c26f04d22cf401b954f229506961e88bfa834350f4100418f90ba457c4a44189955a35fc55a8f010a364fec7b79222830f347ca3640ed861a03b20c2c7790d8e06141fe94a0830b01641fe95b483071de436388a908c237348b9882b1c2105d6b098fe482d734941d241658ef21b1c24680bb1e2a11745c4844082c707543bd950882a7209444241518b1601ec016414d803609449188209006e60245ee41498eb23ae20a3c51b100a2fea0a0c6b51a960a9475b411997a22cfc08c8aec826317ec8f5412d83fa0f3c1994055957224e45568c0d00a904563638d1d104a2d2a084c75b116904161b9875b03ee22d46079404820305cc20840ff86ee424a07ec65925e103de17991f081e7009c297908b0fca14ec31c8f050d1a1a5c14e865f02de0b4401789bc81d71e2c23085f30a96039c26a81df0039039e2f9956321d50386454914681af136c31e861c81ab2adc52d8aad195e367a066c74d27c24b5436c40c38bc243aa05ec1df21d9020e04187d2817345ec8f1895281134c8c8c740798ada0bf201dc03b066901a60bd80af01fd017e1d487d280ab050ca24405192d6196c32f8bfb014a47c2027c5b72282406c72e404d807a3b8a025c929020d01260278bd500a20154024804b275a01a4026906d0bfe2d1c89c8bb700be2a82026c0c3009a012c02a804f22725aca026c05500f22bb43028069009e2f545d48b570092014402587130f2a2c345c0804d172603dc5cd8b610111013603c8aed00d2013c5ea8b570092014402593ad164a0154586804d286a43948f38a79167d022624f85b7017a03549b482a724a6361c28d88e880f301a40278ba916ae01449d68b251702) (ReplayFast.packedGroup 6 0x39602480632742556c03b8837177e2f444138bcd0ea62c8409f87fd2a2e09c409e8039015202dc09a8aed17261724c3f8ab5188a02561c687a4810b02143ea9695012a0ec409e813502c201240318bd1111a556c03b8837177e1ff44138bcd154e2c2c41f800d064e088436d8d2526c24eb477b8aa9049e094407297a682c3018caad807716420ff49e9815e82af05ec576413580c6556c03b8837177e2c841fe8b3f019e0124031955b167e01dc41b8bbf17a2209c5e68753164204fc41e87fd2ab2223c44680af01764b9c5768b93026a1724b428aaf156a2ab455c81ed14c631146bf8939082632545ab986b12a600bc1f0899f1a1241740ff816917fa50f209ec04900c6556c03b8837177e2f444138bcd0ea62c841fe87fd069e040c59f9439068e07b405780bb284a2bb45c98c450b924192081c04902062f42067c0490ffa2f441a3834d069e078204ac049010a1b6c031955b00ee20dc5df8bd1104e2f343a987fd06020c1c1548b25167e0d5c04a80cf01eb5a0c66740958092018c5e88307167e0c0459283570886556c03b8837177e209c5e68753164204fc3fe888f0b2616cc2d580b10b6a2bb408c8095156a2e047808c450bc2081417f8b6d023a1362067c0490db6018caad8077106e110cb5a883f001a088459f8ef7164a209c5e68bbf16422f444488b932d62116c5c081f517524a344ed8aa8810b012403b87cd001a1b6c031955b106e2efc5e88827179a1d4c590813f107e1ff4448888d1a4a4eb45ab9361164a56141b4958b2d0a2abc55a8ab903da347c622893906324b64667986b277a072404295170b662e4cb58847b15520c9c75b40858092093c1288837177e0c1c55483a32d6203942d94083a77a0c6203fc7d103521f3a03bc0632ab624041d5804900c6556caf58b3f00fe24041e68bd107d22d5c1ae8891010a2ed43678bbf0e9a5cc45568c0d066a023c36a889f010654dc09e804900b6018c5cd955b2bd62cfc03f8901079a2f441f48b5706ba22440428bb50d9e2efc3a69731155a303419a808f155e32ec1fd83fd006e1b5444d8083111e01dc7e98aed170202642ea930917822e4c6d58ba880ff018c067804900c601fc3e787d104de556c1fe803709d20a14af58b3f17a20fa45ab835d0a4a0ecc1e68083035202145da889111f203d45c98135155a303419a8c37011e01d4576413580922f44aad8be9116e2f34484974081eb22442d585b30b6a023c669408580c6556c480807f0d92482203ac0752a6d01fe07a92390782018caad80f500de1fb45e680832bd6021403f8c3d16fa42f4b36408580922f443b5876d16da2c2c0c2890080ff01240318b932ab603d43f6806f2bd648e45e88b5700fe04740418b7d00922e6c5e888b5157224e45568d7f181a2cfc5ab955b179a2244480966d079a0ff42368085066a30dc01b967303da0284283965b12662c2a07ac0f52b61040e1ae83572ff503d6031955b2bd601240318bb517a2556c59f80f5258239e43678ba916ae0d740818b0b259e04d455688b726165d0486c8b6c826b07b4031955b1122303419983cd2ce1040e02487d917a2223411193ad22f103d65da80f500c64a0caad40fb80922f445c99741261903d6024806317a22efc3a68b3f1f9204743ec80832ab6224444683c116ae0d74b988085155e2ab455c81fd03f6298c60689390dd61ba419a92d5011e03d41fd83fd006e141c07d8b930142027c18640fb823a58ec9d08039021e54dc91f807b170103d603180cf9202556a042c89106ba3044b9840838092018c5e8955b1122223413886d7010a06ec7b98b3f0fb20f341f48b5706ba30a49d68b2501062ed43fd9179047e2efc3a6973125422ab40dc8c0d1b4203b2041c063001a09c436b8ac518c6556c7b983e903764eb45928b570a4a0fec1e68085167e1fb40378bcd228604d4a52406380ae020c08b80cf27425c1413886d700c61f5c7c481bb0f8e13ac1f296270805018e0418063022e033cb8293a102221b5c604802d2a0600da069c04917a1033e041800d00c65ce2041c20d0092040c9d08bd11a4a2d5c041837506d20d745768b25167e034c07a8af4810734949d681032742033c15a80d301ea54dc09c8d43151e0ea41fb808281eb012408180d3056a2f44bd980b51e2a2bb401b8b931286172410e40d398c64c5cbe840cf96ae2c94081805727420afc59f813d019e5c745b740cf8092033c5e893a12a6e023c6c089cf13a2275c68f89e11572523c205840d116e22d40dc822f02c216d4069874916162bb4054953f172610ccba085c501ea192c47a8b6d215616249a592271fad033e0248bd127422244625831b1382347c60689df155e0ccc095840b081a22dc0f6808f0456058406785b516162bb407d80f9048e03b4a9b413d80922c945e8889100b604e44158d43189600b45478b6f07521d2414587d10d9e1b2415c93d7177e2aa4691410380ae4e8431984eb0f921f343e183bb2dba0f949df93ad006e040c0ab83f70c5a18d409e8fe705da4e7c1209537011a49cc19d424180ae51348ed804903da28c44488bd117aa2d5c5928b81167e49ac8e789d715da2ae412085b5116d08362768631069208340248bd12ea656445d482298b9a2e02106c6d50525018e0888629041a5c1436a834b00c63fe47ec4063841a5c1436a8629022e))) (q (q (ReplayFast.packedGroup 6 0xc1c02b82f9037e50e4af58ee11066242c01b80af0176024c1d240bf817e030441695ea8183012405f830707f20d34069820f068e0d3c02996e3160e22d455a8f012bd63b843fe80c1121a40b2060c0491dc2014c05f830707f20d34069820f2dc624741de921a817f0c1c1fc80c08017014c1fc830700ae02fc01880e5069a0844159821700160eea072c0bf07f2015c071c1c1056e57aa05fc30700ae0fe405f82f9001206d445040bf81c602fa005c9e7025e002a071c30707f20d3410780c180a657ac5da80cf177d02fe18383f9069a22840d8821b0e7257aa054d17901a50026a8b800880a7014caf5408580ae2e6c0318b8116c2475a03bc06b2611014e03b83f9060e02140548053255a593a029c05700a502a602487fd17a20fe4183834d068e07b49fc834f106621045e68bbf25121ed2042c07707f20c1c02b8009035a02141a6400980120eea042c049060e015c1fc81bf287201dcaf78bbf0ffa2f1c12c8265056e00dc4198ee1010a02a405f838306fa03a4071891d05da0c12054c04917a22f343a9830700ae0fe40df94390d9a2e6c0598aed015224341de8ba9164a15e45578cbb31022e0445488a08153012436683071e460e92042c04917a22f343a9830700ae0fe40df9439069e1af404781911736018c1bd838707022c9457680bf16ae24745f782ef155e2ad455b8b8114f63c044bc85550baa1f049488e172b0e0bdc160407787f20c1c02b8033006201dc0ac81c1015e02ecaf592e702ba069c0da800d037e50e420980852a4e4d8405496250ef6582c12884972a5612dc38540a980920ce2042c04910ce21b4049870911560e9203bd5eb00920c1c1fc8347069e0d340f68bd1178e1ff403b833f040e3dfc5858bbf0eb65a0cb634077860e0fe41a6800d0d964df40858077105a1cf43998bed04962f345858085184e0252042c04900ae2e6c5c9855b17a21db418383f9068e0d3c1a681ed0886117422f808516da2e041678efb16ae4a2c5b040958e161c1c4559084810b01245c9855b0d96108c5e8844308ba117c5b68b8108665be4792817f2f325b2c55a8b2500ca24d4874823280ef00cc183800d25ce0fe41a3834d0062212410d886712164bfc1c3823b01261c2c21a85b280c739ec024888d00c6556c5e880770ffa2c8441f8837104e0ff45df8bcd0ea602540428bb50152003406083071e4a2c94072834d068e07b410d83810e462d5c62291dc81cb0124031955b00ee2c8441b83fd012a02145da806f015203047928b2517a2003418380f515da0dbc5df888f011e02ec5c980e509c611745b640f5815e2ac2072c04900c6556c03b8b21106e0ff404a8085176a01bc05480c11e4a2c94183800d177e223c072870b01ea4b141a69439015e05aa07ac04917a2090c3c9808f015e02ec5b68aed23322e4a072c04900c6556c03b8b21106e0ff404a8085176a01bc05480c11e4a2c94183800d177e2f444138bcd0ea61ff4448888d03720a3c0f280e50e0e22a45c080f503da08ec391834714de02bc05d8cbb1a3e2bb418f8b9281eb0124031955b00ee2c841fe8095010a2ed40608f25164a0c1c5e89439264e0d3c2198f7481cb08f41249438818301240318b3f2ab601dc41f80a9001a20dc1108b2107fa02540428bb5177e2f444138bcd0ea61ff444693ad164a03046929361154e4a8458581b90f262aa2060d3ad1a4a01240318b252ab601dc41f80a9001a20dc1108b3f177e2f444138bcd0ea62c843fe888d16ae4d8455392a113b22c2c0dc846d2d625e9c05885b28153018caad807716420ff404a8085176a4e8406097d1015223f40af926d2a6e107c6a140a98092018caad807716420ff406097d1012a02145da8bd1112202a405b80b515da4f2c93688a9164a473c5c040c180c6556c03b8b2107fa02540428bb5021607a204ac89b0dae1b540898302810b1b6c031955b00ee209cad880f5010a025409e8d250092018caad8077106e2efc5e88827179a1d4c0818b2107fa03d4a8b826902b204d436d879d11224eb459282ed1a86312c4148c070092039419380632ab601dc41388370db61e7459080c102c2180403293f7170213042c4413d81ea021469293ad00922244031955b00ee20dc5df8bd1104e2f343a98103164a312c59083fd17d22ad46228aaf1a3e04d43fe968503fa1b6c3cf879d01ea04fc414813d0f4a16cc5c9413d80b647b40328aed170205ec0c54095809203d40428103026a018caad8077104e20dc36d879d177e2f445e6875316420ff409f883d0ffa224444e830127420eb41d78169164a1f545578ab530f6347c6228d25063604f42d98b93012a057c41491ed02ad04f602480f500c6556c03b8827179a20dc5df8b2107fa04fc3fe8829180e012402d832717a21d4c5c980c1012a1804032858d170104d659f83070269040e0818b3f060e04f207ac0490db6018caad8077106e2efc5e88827179a1d4c3fe846d199e311455a8169027a0124031955b00ee20dc5df8bd1104e2f343a986db0ffa11b407a41698092018caad8077106e2efc5e88827179a1d4c1808307164a2cfc1ab88b4810b02149d0813d010a018c9d0955b00ee2c8409a816902160a120b4c0e500c6556c03b8b2107fa5f4401c85b302c30124031955b00ee20dc5df8bd1104e2f343a98b21027e1ff45c996830129) (ReplayFast.packedGroup 6 0x2e6a160c4eb17350ae62768b9a809f18dc02742678a02099a15bccb301a50ace3638f58855f0844b2541b786ae06da08ac7ed022901ce46f8072855300345a042938bf60b82147c41b08390a3646e8ed4806b00d48734285a3ce5b92141c8df058502e646f80b8850317ec8ca427b80c60faa137c28301a509961b48dd884b31ed406942558fde034a128c78d17c5035e2aa80d681ff1dc407f424f806a4e1a125c4251d8d092646f917a848f1b3c8ce424391be453a120d6f901a508feb7d80d2847b17ec350423b8f0e498211ac6d12c4108ce4179240845f17ec5aa40878ef2021a115c82f272d08863678fe2843f1de4267421d8bee33b210dc6cf107506fe1c381be842312e4069420d915208d2103c5e7297507d6ba080d283d342ac06941e58866034a02fd7c900bd0786ad180d281cb2bfc07241c1886a118a03ed00b01c901a600d860100d201f2055d613015501f6107801b00f906fe05981be80fb1e1c03e86431e2506feaef90bf092616ca0dec633173501f6107807d1dbe09549818f82836b1d64a3940ab8f02083c92e965b1a8e10f444f80aa83632c94069836916ad06b644f86d3042e1b4416b41a98d961b3478a41a78ea61c8a0cbc063179a034c7888bbe80eb54fc03a4049809209ea007c049001d0466024811883230124518418b80924f720b5c0490c1105a60248b6882c3012456e415d80922dfa0abc0491479052e0248828827b012425a413780924f5a09ac0492e95047602487f0820b012473b410380920e9207ac049122d03960248b0881c701241d140cd80920e82064c0491231030602488ae8127012448e40858092183202fc0491779015e02487a680a701245ed40399f7e0a9c4a9400b8092002c60e80c101c6017c01c805317a201245eb805716c210145cd8ba9176a2e4c5df8b8101ca024c7188799003610a2029c04917a201245eb8057173656944598aaf156a2ab455b8a63197627ac49a8c451afe296c5d48bb5172632d45df8b81010a2c2c1b19335191203249ba804306e611e49ac403981c6017c0668c1d0182002c41387a900721b54c0987cf09ae10ec069805300ae2e4cba08405173621445da8bbf01ca1d3407a80930f3247a2029d74100c6015c5cd8bb5172632d45df855b2cc238c201cc04900be038c0668c1d0182002c4138851177e4eb40298bd100c6015c5cd87a92e8256940818aaf156e298c4f58a5b037600e40828ba9176a2e4c65a93bd25e21ad42ad861d0c421bb40b68308820b5d0402b8b9b0f5203d45c940538016307406080e300be2efc202805301a6012455980931725014e0248bd1275a002c60e80c101c6017c5df974102062ab46bf8052820722dc71883691635014e02b8b9b00163074071805f177e033441380e5003617ec08187cf11361b5cc04805282071e64277939d0a8d014e2fd801b00ae2e6c2c58653026e03e4047805281cb5ac4072409380ae2e6c2ad8bb5196a024c5768e31251e2cfa07ac8b3155a35fc644855b157224e455a8c45126a2abc531806317522ed4585863b0c724cd498686b506e611e46d8804526b206f40a593e120dd017e9d680f501a6017c11180e3183a030400580571736214402484051462018c5d48bb5177e2cfc592874d0d6a0bcc45a8aaf1572347c4f68b91127249c407dc5630aaa0bcc95081c31e3626ec14d816d02de259a02fc0cd104e015c10f88271202017cb73804901c6033406084050016209c24485250a421e8c3e9888505022d7202fc8271202033407d96e700be03340608405104e147c442828b16b903ee41388f901c60334060800b10fa06ec02487a312020f3425e8f55011e00dc29584e91e2a034c5df8b0b020a2cfa071c0cd104e015c0dd934301f630f485e80e32bd64e3ca5240fb904e033408d80fb234252949a181bb0d9e01e43c0931881f70334413811b0d9e015c9ce8ff680f301e439f40e986ea5102071c6cf01c5033606694d310ea209c7e495eb187a034c08e87d9183a0304005805710a22ea45da8b3f01d203ec0718bbe81f7164c031805717365fbc028c35d0e9a22d45578a632b261ad43758ab912722ab460689eb05e6499c0e181cb13da2e4409685631e36248c4c089bb12960b4c31c97c109ee381402881070c4503a602480cd29a621ec4138fc92bd6034c3ec80c1080a002c359889f0dae1b5436787c5021e0eec9d681392b0a0ae48bc953725f254fcbd340cd8092034c7e48c1d01821014031805717365d04066889f0dae1b5436787c5021e0eec9d683cd07f25b9c5188507116e2e4c59f8bbf078a3b9a066c0d3183a5d047e4811d0fb20304005806300ae2e6c07480f517522ed45c98cb5167e2efc626855b06ba1ad43a68e31065e1b646d88aad156e2ae423c819705f635fc52d893912424c34902832d019a251a07ac8272bd503a64139167104e015c60e97eb0e7e11b4069800b17364e5c072cba917262db4b3989bf156e4c2c5da40e3861e36a401b40c1a88a2d5a05fc799003618049db405381f62ea2005c827187e1fb47dc4009809202fc02983f9060e015c031800b2dc6030417c81bf001250e412c834f17a22f1c5da91e7179a2fa4557890114f61ff43dc40c180ae02fc1fc80e2801702fc00580c101ca0fe4183805705f206fc191943881830304072c8352bd5030602480bf07f2)) (q (ReplayFast.packedGroup 6 0x2cc024410986e604221fecabf128d0f3e2aa863f3109090e99d820f0ffa584c1a6942f011e04d412142978ba258f2148c01b23661354243846883ff045c17f41478ea607fa06bc55511be16ec97d866d1e222abc5568d8f13d632bc8fc8dd111e236f41fe404b828e035c14884dd0cd64d6c313809f00950a461e7840f0349035e97d8aaf1a3e0bcc84a88e117662ab46bf8d75157224e46068ab51e0229ec4f58cbb0b7604ac14892d7013e1f7426d80d70c7a4a043de866b21ae0a5c4304147900a146c0a3840f92ae248c500809f2276168a201c8df0492478c6de8eb68803123486e43ff891a364a1e8c6b526be4da42a988ed1b7a19d44a9895707fe29bc5498d4f22461654045898f1452270484a83d087ff2fec4f789570d6a154c531920313da066c045844d12c21ba427c84e48463140c2828e5e83ff16ec45b8ab5188a448c5568caf26be3c045578d1f1976154c8fc8dbd17f6255c0458db1212a1b0492489231ad6438c2828230833b06740ff41c797d22abc68f81c687fb24bc001933e87f7462c97d43ef85ea3ada127c569049d0dee35b8c0a844f23744a382270cda0dea0eec44d0b760bdc045923f12ae077493f41d18ebe56245578a631a3e09945568caf1976154c407880d0ad237441d3895712a60744036806518910fae5318cbb13da570463b43e78aa639320e3ca9f038d0f96229855327925e644a983d197fa49221dfc55508aa461a050c67701421a1a1dcc20f21b90ca68e78309888a022a148c8e1116e2ae449c8aad1afe30345578d1f05e635d45d9906725ae1a0a0edc1db044d093e72a92b710024fec0a78328841b093c184884e83331b2441b87d102360efc8d0877b294a2974175820d217e1cba045c2f50115001e0cc891f000e248c1678a87057a217414887ea84fb1ad42eb827d101614f41e883b91c2a1a5c34a863b18420eba13bc1c304ed0f6e31d9268846f070c7004167916e2ab46bf859f08f22ae449c8ab714b62abc5318237076a059c6b643d18fca38a207ec16d0c7603f21d6c46d0281048e15c83ac8007000c216812287972b24686911a84c72fac369826286a316ac2d6849306a254fa131cbeb04c61b441fa83f71e2a580a17dc2fb022e56a21e3c3f702bd0f0e2ef94b0825f04bc17f4329865231821e0c891112e18921bbc377061200cc79342f985f20c021dfc11b106e01e206fc58901be161a1dec6b124b237fa1dcc6b51012329a1dac14f28190ec646f865d20c10ebe32f8bfa834b0f3c0d240bda38631a405e802c875b116c56f43ab925a29221d4c7bf0f72205c27042fb82220e6c7fd82fa87370ae436a87ce850f1b4c786417982f20a1a147cae70f0e006c14741fd8e2207f435f892683fb1c44391872103fa2f0a15dc5eb26860aea1c9c5eb05750c6e2f583931f990b06160831b07350e9e4079036873f1b3c41c839e852712fc016428f851e0a4a0f8c8a906be0d8418640cb8a7a07c406543a5995e47e47be8bfa874716ac05685ac850f02c42f7828680b3210c02c43a1a90e32a4980439f85821f3a1cec6c71b510e6e1b5839985820c021cac8a9005a02049a743938bd62baa1c8c753100e4e4c5f2438f9a4a06421c5c55b11be17049b482a724a6146428d8c8a86db47449c0431186220db403e438985e6002459f438580c6034c5df8bcd0362342a1c1c6c717da1decb86870686ff4bf445480e70bbe48ec9998fef0b5654f424c85490d510df61db8fb0861b0bec17f42e9ac264ceca8280370a920ba4442402b80560c321bdc2a705190dde368849308810dd634f888286e31b1c3ba841486d70b0c01643698d861b1460b400fa17e003cbdd436791ee06f21acd3a1006e1b9c109835882b3227419f964f092605642d943658d8e4e320fcc6bd11ba38b43888a8103f200121b0c6cd1ec50ca6150832886bf22a4365845f0e0d0d7617d953686b70bec182435985f60eea1aac7df0fba251a01cccaf12ba00e21a9cfbf1a062fea10bc307271a0fd410b810306890d4636996a084df09bc576434b9726034c6c78b80869348dc61e921c8687238439443318bae14f41a4965c853b14f42eb82b10686165c0b38330846f202c404874d057a254c4fa82372b261f9c42a829c8663254c5fe8e32845f34940d841318d7a4bb4b3d40eb8d7a204c65340e781ce08bc634813081cf03ac07387f307cd0b1e2ef88a90b564b747f7843b0636558a13ec53d0bae487c42d8863058e09f423a83430cbe255c4a0834b066205bc8af92ba86971a5ca13863b26d909f629e8863058e09f490f85d7095e12ac8af92cb05621a5c32f865b0c76308a1a4c3310d2d0d0e29e86950a6e0cc219dc09f12450ce655686bf1afe31f447f433581420d820bacd3502e90cbe369821523f9047e4598aaf19761434940811f0cf10a4642e84ff10c5074e8d9848b0036152c5b582e3029a0a440e9888530122f74b09432d8eca35420f7c781041e07ba191c18105861aa2027c659009d0b5685c82d4844b008c11242b780c60ada18fc2f529b104563ba8114850b07a414241e78ed6079a03fc1bb00fd035e47080d6849f2104127431b80565232187c60f0ca50c3630786548613183c27943058c622e6a180c62b17350bfe3168b9a85f75c145cd42f989ce2e6a170c64f173504460888b9a822f045c5cd42c38c9a) (ReplayFast.packedGroup 6 0xdbc2f38099177e61fc55a8c450e9a5eb484f40db97aa018c09a8aed2ea22efc5c9836f00d61d3435a987f0842368c5578ab5155a2adc17a82f7197631146578d7f12f25e3c5408d01089a463c04589231316255c49f93650032469c06d40998b5616b424282d080fb034c9608b8100fa02642e8817d03ca0266592816b00fa061c573809903ba09b445c8aaf035f347c5318bb5035e2db20eec8250f020a1c18d41afa77a2fd20c3c063164a05ac04c807d018e03045c98bb52ea2061c59f82f3035e2db47178765052e5b345578ab514c632ec68f920313da282c2b986b900da01941338c170396484a0d7c0c101322c940b58bd5030e2cfc03e80c7093e1dfc300854b0522018c1798bb503c22c2c9de88b9155e2ab468f89ed1ad6497c86a893d002e32640f983a4830f2ed474b81e1277a22e45578a631a3e061c5fa8b6c830f20943678ff7090e412204cc07d013217440f2817d95ce2db204cc0c100fa02642f5835081332c9403e8b93178e479cba8809902d706c41c7816b062102660318bb5013205f47178b6d0eca0f8414b417d80c61c5459f8069870e01a204cc063176a078458593bd117206bc8ba8aaf0fc60bd45318cbb1a3e4484bef86ec80d310ac034407da582034c5c08bb5164a02641c7807d167e2bb48bf818716d9026603e80c104c501f60698b81176a2c9403e817d104a04d45c98b3f15da5d4404c81dd057e30bc88d41dd95da01ac1798cc9065a2c2c7678b6c82fb2c945c0838f00c62cfc5da91e715da5d44179842080fb19fc03e80d3170207745928e97026a06c445b8aaf1a3e05f2113c0b524b505f60be8bb483bb2c945ea8b8100c604d40d888b7155e2ed455c8939155a35fc6578d1f19762e4c5e391e715da5d445ab974f2f1e47e44f6806b24064ce422a81dd044e0f5493f417d95da4ef4994407d80fa034a0b5c91505ce0e041bd80aa80fb01f474b869d104a1b3c48a877f0a9608ac7fb91df2a0a222487f8487042a091c85f80b508320d1a03ec07d003e1a7417387811bbd01f65928b81085601f45e3842b02d62ed409a86b7035e2c2a0b5c54b0efe245409a87d904665b544458bb503c22c2c01b82e5081e05f41b5816a88571dfc48a82e7041e08ec1c08ecf06f61cdc56a44218baa01ac3724317b1120c5a1edc667102e4182112c6631b1e4bec2368aad1ca61cfa0c7c6b5044a063c374437b82fa0fb42104187852e061c557431d8bce10da13cca63197627b4808988904f1017686a8c2100ba072c18e43438be6135207bc46b14c61f6c1bd81c30ebe2afc4f58d1f05e6419c1a1855b0ac610ac07b40f38bb61d7c83380f30686158c78d8921129627cc1ed853d08ad114e29e82f30ebe0e847828fc324e22522122c36f238d05e6059845302f249d412244538bde2fc2224c553195e3f0472644418392421c9028f86849f2abc53187db157e093a21ec2b9037910ee1cc82ff022e00da1ffc78707fd10e618082ff283a5d9221bd333040e00da03ed76b00f909e62b986f100ca497a0cac80111ba4fb470d900d256e39546308195054209e221acd1f1ba90f861f58aae86c715547e540a185e602843af8cf907b215a435c89571402249c89d809f2531073e91b85df1e5e1caa0d2cc21129e06945fd8999066607cc0e7414385ea2254644819b12ae0f84392899d20ba067207bc923009e029632f81430d21013e4b58bfb014a03da026c2f306c618dc65d98810aaa23848338bb313da248c493804f12d6260405291f1075e0132219c8b7155a303455a8f01155e32ec0c483bf24910d561188fc5179d097e0f68ea88097155445b8aaf17660bcc83389ed19760f3c5568d7f13d6097c3b5804a84bf0bcc45b8aaf20ce32ec1e78555155a303455a8f010866248412f8355031110ce17980651895097e493892112ae0d5493c41a383f6097c0d141d5916e2abc65d83cf14c609349018db105ee48fc0ea442b911e184430c861708550efe7e1943a849b225445b8aaf1a3e32ec1df82ad24061ae460b831d0dbe0932216c1cb291d0ebe32d83ae866318dc0bf833088570c7c139416fa24a2ae449c86670cd2155c0b744298d6a1d3445b8aad195e2ad46228aaf14c635642b4842912ae42dc04581cb202510a635a874d116e2ab46578aaf28d215a46d890cf17f505be3338669129a25bc206816f0d0a45546f4441d8cce1072203c64123210a0e31b865d11be335c141824912fe013452a8aaf0d22101c45b404d8aaa32ec026437394f623745fd895713de267486796e106e5107e3fe8582832722dc55c8939155a30346578aaf1a3e32ec46e83d325d6381c4778b1d10320bcc9bc927d25ae406486481931f510ff655b8979155e347c65d85cd00d60cb477e431794c60ff455f8cbb0d6e15a483b89ed05ee48fc2b983172d4501364f58571009a475a022cfbf13da0274022869502de3d22051d0d319f20114051432b87ba155c195437391ba0c9c65696c708da00141b985b2810b098c078889b0316085c05d9613006e436424a80850b550ff670f83fc883b3854206441b9e76622220bc6410a7649ea13cc279143110563af8a631a3e099465d8dbd1f7e51c42b48bfb216e433cc44424f955a32bc55a8f01155e29ec46e824e881f072447085550d6e22e48ba8aaf05ea0bdc5318cbb157e1bb41e7923e86e7)))) (q (q (q (ReplayFast.packedGroup 6 0x4ccc0d690bc819f141406740ed955a156c33688150a29036e3f1842d178e3a5c59f40cf957224e45568caf16ae2f3411180ab024e103414d82bf07aa26dc74b828d178d00f601e8bb4818b008c0e282c925b60c8420882f702e62624038403d807a2f5204ec27503964ce4ab1921300b640f4377403d807a2c940f093bd289622d201ec0631a4a2c9400a8567179a078458593bd16ae22d45578ab5155a2adc55c8a631a3e27ac49a8caf14b624e4124803d018202ac01f816d1a5e19743498691054e175c04e40c196ae4f8406082be807b018c01285030a0a13e437693b911261aec35c952d0c4a260401e892681832d5c58581e10fb209d43f193e1265a07ac5e383cd03da03b4367882521ba4ed408e403f80c622d45568caf04922ae449c8aaf13d6347c531808301564dfc73883190dda00fc0908125112e0bd41e0840d0c42109c1ea8671188102ae031824920de251c9528dad0519020e697808281430c7c10140998efe152c1a140838756192202ec54b0efe2d2a00ac0d317022ed40318015019e2c9402e805317522f3411f8bbf0b9a08645578aad0d6a2db45318cbb195e0f7c04181b1071e0c441b78aed02f22e4cba89875240627b417b923f046d020e0318ba90b9a2f34029808325be2f5420a816a80bb2e045da8b2500ba06c41888357048d01760318015019e07a411f8aad195e2abc5d485cd179a2c9404192df17aa017420a8b568107018c2b48d1f14c617342aa863726123be47538c1324262bf202ec063002a07a40678b25047e2abc2b48aad195e347c65d8ba90b9a2f345ea94710132020c59f82f31f820f645fd90cf2022622413c89ed1c5e01740504083813200540678b25175217340f480c1018a26c40418ea50481026600a80cf03d208fc5568ba90b9a2c9404c82910155033e5c08bb5002a349433f81af00a6036c59281b100c622d45578a63155a4b7c2aa8bcd177e2d5c35a83df131e075417882f30baa079459f8aed07f202cc06795ea81b7018c0298b25036222d45578a63155a32bc55a8c450ad242845e68bd5177e05ac1c2968511de093c35a93651ab20f4c1eb83d10cf2071c201822301b506be6928015035e2c940d8806325be15540f48bcd16ae22d45578a631a3e09940ea85d103ca45fc5b641af80c6349459281b10e2600540f48bcd17aa2d5c45a8aaf155a298c68f8569195e30341328dbd035e2cfc15f82f328c246a4681909512a600bc4a3899f231208020d7c063002a34940d881e9179a2d5c45a8aaf14c6347c1328ab5141632ec33f81af03a245fc5b685d103ce37cc2bb824d03c5074603188b5155a32bc6de8ab51e022abc65d8b9303ca07448fc8dd107ca4184911892f023e2b0a0d7c0151a4a06c40f488b5155e298c5ab8bcd1a3e099433f8def0fca2bb40ed917f037e06ba0edc063116a2abc2b48d1f19762e4c0f2975103aa076c890416b80c6014c45a8aaf155a32bc55a8c4521422f545df968511de333c47686b50466053c28b832a818b0c9c055c01502d222d45578247035d02865738aec8133005445b849f0e2602640318aaf155a32bc5e68bd517262cfc8fc80a0813322dc5578a7b14c62ab4657801501822f345ea8195018900560698b81176a0054131838f03622c941b78311069e2bb404c836f15da4bbc0b54099841e02ac1f6942e802b2ed400a82631c562c946928063116e2ad45058aaf1a3e32ec5318b6d1c5e2ea45ab8765083615a42bb832d2022026444a86b9055a305a133cb3f05e6099a148c06317522f546578fc12d660f9c5c94263845e2e045da801504c617345d4426380c62c9445b8aaf04c64b7c005855523ce09b61c489ec84c700546928b2504c6018c45b8aad195e2abc68f8cbb17aa2efc5d48b5726ca3efc20d842884c71c4c00a8d25116e2adc4bc8aaf1a3e32ec592849f17522d5c136808304c6088c5738efd15d909b65d488b7156e296c5578cbb155a127c4288895112e0bcc8088b3f04da50d4689824115da1d9c1fe426d80c62ea45ea8d7f195e5acc5c9949d054e47e40224267a39e2bb2131c06317522f5445b8aad1afe32bc55796b32ea22e4ca4e834b054e480c4f6844923f2494c21888bd11d1020e45b8aaf1a3e020a123d353167d09060318897116e2abc65d8ba9062e2f1a11bc89706260c546614015802a034a119c063103a4eaa0f9ce391c5a4c94151922a802b00545c041dd8052251c4fd892108ae08da00acc1d0029061e17994ce802b00545da417d85fe01f60888fc905f5013e2f3854b23ee1aa417f89152fd1005603e8b25009e2c8c33f885116da38bc5df86b50ba222cc6da8aaf156a07240e18a631976026450588970aee41dc012893d143e4ba48e7801482d72c8c5b8975116da38bc5df86b501322abc120409980c60faa027c07d164a02640b58bd5177e018c35a874d0b2605f406388b5155e2ad45568569188a32bc6068d59030e27b42ac90cf22de2cfc8d4804e830f1804179941882d70264592816b02fb06c418886b118f24b220b5c06300fa2efc35a874d17265d440f28bd501322c94c3f8aaf156a2ab4531856913da31146578d7f1502494c17980db04460eb48d940db8d6a2c2c9de9013231d026624f8b2500fa19fc06080db01320e3c0318aed177e2cfc2ea806b0d6a578c1798aaf086a108204ccaed0baa) (ReplayFast.packedGroup 6 0x81405383d3218a04aa053cb930d9e2cfc10781bf26662bb4b0a85dd0e8e029c2369531184103066bf8caf0ab619b42e293692622167c3fe82bf08da0ee2055c03910a2019c0b488b516da02840418bb5155a35fc6578aaf1aca19fc592801501562e4c10292370182036439885aa81b3005423295b1246e1b3c15d87d1039e09a406c40c195d6086c9d080370b5a02dc138951681571014034c66d0b8a456c03440a1976a2ab46578aaf14f6298c4288bc7050a20047af84a90329020e031806716da2ed401c885102d222d45568d7f195e2ad449a8aaf1a3e298c6868d65164a1c4c00a805716164ef48d29323178e020c5ab82cf1b7a09245d7925512ae0f4c4ce80a0810719fc2028069172608142d597430d9e4cccb0a8ffe80d3018c2ad866d0b8a4da49889203076a0a9c98e83a706760f72033c067002a17cc01c8bb517d22ab46578083178e1b3c03480ab180a2e4a055d36926221ff475982be80d3005401c8bb517d22ab46578083178e1b3c6bf80670f0e01a4576823b167e02ac8bf8b92815719b47684083a67a474a033cbb500724e2c45a8aaf14c62c949de89eb1a3e00542b3921500c6127c33f87e50fce0c640418895112e483c376842722fe4fcc30e403997aa2ed401c8bcc80bb0e7c59c403d83fe4d2a01dc8812a321f3a01cc0390f02349401e8b25002a2d5c01d80c9175201745b6876526162ab46578c0d00ce02ac74b91df167e07b4a3040ab80c62d5c9858aad195e3efc55c8939181a2abc53d8a630eca2f1c55f80c101560f5484040c180c62d5c3ec87e101822cfc15f8d87036e1072060c781041e0274b0981ef1ef2220a04ec307022e02ec1fb941b02bd019e0318ba90f022e4cb598d45021a41841e6820f1d2e0c1c3fe8fb11f060d342c2925d070e550cb27405d80c62ea45ab849f1e5e2e4cb5981f51b6e04345568ab71d2e0c1c6578a5b178e3efc6a288ed079a205c9528f83143e0e1c12d403b964a00f46928039002a47440ff961300ce2db43b288b5155e2ab46578c0d01b6018c5ab8713172600ec02e8dd1167e0afc35b81b72b59026615f975e80cf1e042f9854b16d647440ff9613050e0c3202ec06316ae2e4c04c803b8f024cec92e82870da246841ad4039976a2f3401e8d25164a07849de88b5155e00e490a806303c222d455c8939155a30346578ab5126a2abc68f8a6300ba2d5c5d493bd1616005459287d901823cbc5b69323013a2f1c3f08067167e0afc6af81b700760d4c93e957a80cf0c1c033409d8d9e20949a1829305c210ea033c06316ae22d45568caf1f7e2abc531906b00cd00e6031803d1a4a01745d48b5703c222d45568caf1f7e1c4cba08b932d6623b415380390152224c35b809c8073018c5928d25007a017406481e1116a2ab45578a63156e296cba08b932d6600e45b68caf054e23b45d48b571f7e2ae449c8ab5126a4ef458587130182037440f82a50a0a42ca06ec063116a2ab465782a711da3efc55b8a5b155e347c53183db220e34bc8b0403980c632bc47687fd17522d5c58581e1002a159c24f80dd0fb202a42208893007227ca06ec77f17522204441852d300a0b649ae8695067a376c31a822d1136054202ec01500ba45fc06dd2370bbe16ac2d6849323a20c3417f8301022e45a4373858901be033e06e95b680bb2c940f093bd172622d4557921500c62d5c0f088b5155a32bc6e88ab91272303455a8935164a2abc00a91d10fb2030406791e700ba026659f82bf05e6361c2cc812a80bb1f640f088b5155e298c9de8015060e017404c40cf904a0e6c0dd830c81334ef40f088b5155e298c1838aad195e347c00a91e7178e1bb422180670bee4f0c2c4406780c62db49de8b0b02062bb41378cff00ce07b4817915d068901760f0809908861bb435991e7104a01743e840998efe17cc2a58b6b0132162400e80ef065e6022055c06323ce2f1c37586e9157e0f6c0e1844708a22fec4d789ef04ba0ea204ec95d103d00f65da803d17a901a600a8397047a467c00d828f05b602bc1408036807b00f45928015179a02ac6928b57013a22d445b876516da036c03185b50f0245fc5c9866d0b922bb4034801b03a62cfc462808f043a00b204ecb57179a2abc5568ab7195e30344bc80cf172602743b28f2f16d902763c0809d175236cc66b83b1167e0f343fe8307041e374c14382d6813b092468f8a630f02177c91b917f024e2db433883a30b5a2bb404785dd1c2e02740768bfb23da3122076c063052a06dc01b80bb167d027668f8a630139033e6bf8caf0ab619b49b493110ffa0f3415f8307041e49741a6846d1dd1000e001838a815700f459280151a4a02ac0648ba902d61d945b680cf116e036e0fa8ae70421033e05580c9175205ac3b28b6d16ae2f343898aaf155a347c65780db0492033c07691d282d719745ab87d9179a1e0445a83b1155e2ab455b87fd1a3e32bc52d888101b6335c29680cf079a0afc7fa8feb070e2bb2055c06316ae2f3405587650dba2db48bf8b930ab619b453c8b3f1d2e01a45e38aed0fc6172445b80cf102902ae33f8b57179a1e0438988b5155e2ad45568ab71a3e282c65789790492036c06780ed172608148bf8b6d0b560e8c2d6846d15da023c2ee8e170156140c27f84aa824f018c45a8aad195e41846c388f10ffa2cfc1e6925d2676)) (q (ReplayFast.packedGroup 6 0x5c245e3909f20c223bc236814f23ea27bc0218b93040a16aa021c0631ab2255c4ce8a7b26d207e40cd403f8bbe4cccb23803707ea5b0416f85ac80733c6c4dd402780c6000c5df86b517aa4ef45858b252b4a19fc00a8567053e02a45578ab5155a2ae45318d1f126a31146578d7f127243ec1198d59004e00e45e690a118aa345c7c28aa720c210940a7918f038d00e603187a9177e2c2c9de90fb0a061ad46ac82330fb22c9433f856710a200e45ab803f0492474417d82fe807f24bc54387e9059250a499c80c501a208e201ccb2516162efc9de90fb0a06110c3ec831905e62cfc1f180390bbe4bbc99995a903765c4cb609109056900e60318897177e1ad46ac8b0b21f62e4c01c96b116da5404044403997260bcc59f89150886159c24f85f3077a483c00e8aed084610940c685c91f7a12748e88398804f018c5df8a6321f6140c35a8bd51ab208ccb84909f178e41844778e9522d6291c3ed814f07ba066c01f867880072ed40138be9155a30344288003164a00542b380391752010c02b805d30e658240498b3f05e601a424a83f32ce101a6a5281ed1bf901765d48be9155a35fc60692df172659cc236806680af088c5f48ab714b62ab46068ab51e022abc531875f10a24b7cb7191e7178e0a14375803d157e070c44b855b01e62e4c5768ae7037e2db459f85d701ed010e01c80270ebe2fa45578a63155a35fc6068ab5141621440018b2525be00542b38b0b277a46945e386cf106e010c0549087112622542218cc900b60174b048b3f00d2015c04185e52cce1edcac74069990e097c200405d97522adc52d8aad1afe21443898b9303ea1964b398189240a11b4125873f093e015a021ca63164a2c2c8d28bc7106e1b3c9de885125be1f6408d87d109ae010cb0482eb0e82100402b404380c62ea44f58a630ebe2e4c0fa855b0cb259cc901861d0c4e18ec0218bfd24be481c4904039804e1d7c5f48aaf14c62ab46068ab5126a21440018b25002a00e402e8069106e019c04e834901432db423688370d9e2ab46bf8c0d25be2e4c8d0855b0b8a1f5c2d1808f2ce20f34af596e70766318c1db975f092242a204ec063106e1b3c96f87871e5e3accb388b93167e0f342ad82f3144501a61118aad181a2abc53192df0e26479c37581c3007a225c2ad85630ac22e4c66a808f00122cfca1f91f1125500f6031803c80bb2c9400a87d92dc6046c7dd86cf106e1f4477b89db00ba019c1a491a080cf52940f6820f2ce2472459f405d8be61e1c7978eb31bf2121c245814d0e8207b412a403990a22c9458593bd234a2f1c7dd86cf106e2d5c5d781ed294a1d0402b848b2dce59c2013c06300062c9496f8015179a002c8f38027258200e43b28b6d1e5e2e4c0fa855b116e00f61368aae8073018c5d48223179a002c5e392df116a2abc55c8a631a3e24e455f8e7900122d5c59f82f320ce03ec4f6402780062f340058b25277a0784004974280072f540318015000600e44288b250e26159c5da81e917d22abc5568ab914c629ec6578c0d127201a401e8ba928e20174111806716da25a40138b931a4a2d5c6de8fbf005e267c04e8b3f057e0bcc935840b11de215c0d0409d8d9e083c5f5809d0442585401b83f529b9009e03185d717d22ab46579471156e296c6bf8ab51e022abc68f8a630cc6351488e935d05620a9c8ad9305005e254c4ab89bd17fa022c432802708120b52033c06317521b3c7978b932d66351483087fd1d66349415f405d80c600e45da8be9155a32bc01e8ba928e2000c5578a6314f601a43678ab912722adc52d8ab514163c0468f885103d20054592856716164ef402e8b6d00ae25a42eb903100ce2e4c04185e50b5611b4a9880a116ae0b3c1328e1508210286977974281072db4585826f1fa20aba033c0630bae51c4331911d26ba0ac4982894d12a629245fe91510c8d017600a91d300c600e40018bb517d22abc5318a7b155a32bc034801502464ef4585803d17522ad449a85930cc63514c598d25021a0f345ab811d03da2eba01ec0630072000c5da8be9155a32bc4288b25002a019c01e849f010619d402e4083a3a219fc5c982050b5a0c0417f916901be2d34955405d80c6127c11191d1176a2fa45578a6314f62ab465780690d9e303442881e90e26164c6928b571b7a3744017899f03fe585402e87d90342518459f820f060e43748d087d706fa0c12034cbb510a22f1c142827b201a395495b82a10a260de40a788ac807b018c03380150006474401c8bb517d22ab46578aaf14f6298c2b38b6d22fe2e4c33a803d176a21445e3828514224032033c0150006474401c8bb517d22abc531885103d22c9458593bd234a07fc5e3805d0fb24852001c06300ce00e44288b25002a2ed40f48ba917d20ec46b2865d155e2ad45568ab70ffa5f544078d1f13d63c045058caf181a35fc52d8bc700d2088c0018b6d1d3e13d42eb829d0c7618e49828b5712a62ff49a98453167d000e389849f07fe000c5c9406980c627ac5d4865d10a21c4c585808316da3a7c4b484f5053a18ec982817100d21202041cba90e26127c8e9800380c6335c32e855b000659ca033c063007221440338169116a2adc4bc8aad181a32bc55a8a0b155e347c5318d650cfe2c9400a8bb516da020c05080ab16ae09946de824912ae2fec4b680c11726) (ReplayFast.packedGroup 6 0x2d5c5e38e0729522cfc007c30711522facb5586cb0352003c1ae40c191520a643fe8043007e19741e6807d087a0c0a05ec8b5116e175c072875b16c900ee5ea803b2e8222dc5568caf1a4a04c4b598075021a025e183814c80eb2efcb59809680772c940988d25019202f43c68bd517522efc5ab8b6d0eb206d45578ab5155a29ec6228caf01da03bc03a8b3f057e381c0a88bc70fda00ea03acbbf04460c9c183814d178e1af4002403b817a117c01d93a10f1a22a41b0985b05c600b40a5810f0cba01d40608105079500ee9d0878d11521b243f6803b04a20d84ad4810f00f64e520a8c8a9225205145e38aed264a32c487c414d91523c220a5c11105c20bfa0a3c78d18d20d847e64145915217947478ac11fbd050e2ef91d10b564bf4180804f28390506a6496e7029504c600080d282573fa480c406380c60892093c0630285012e031804a808b018c02240a380c6028a092c063028d048e03196a681ab018c06a411d80c62eca08dc0630ce90436031810c81fb018c68b40fb80c646a207bc0631ab103ce031946881df018c7df40ed80c64d9206fc06317f103760318dd081b7018c6de40d980c62e42068c0632545032e0318b84818b018c38a40c180c63f6a055c063192102a60319060814f018cac3409d80c633e2044c06323ad020e0318d8280e3018c681406980c642ca02ec0631321015e031898e80a7018c4f6405180c6361a023c0631b11010e03188ec807f018c477403980c61892013c06311e100060008bb4804b47441804023988607f447583328003000c5df806300022c9496f8027002a159c3a686b5004622d45578ab5155a2adc5318f01141631146bf8a5b17522f341ef802501262d5c13e8b6d00722e4cba080fd2ce6156c32c847913da059c17b908b03b900e62f094b0804b008c0138ba90006000459280150ace4b7c01c8bcd004a00fa01cc74d116a2abc5318bcd156a3c0453d86b52dc644d41428bc724ca0e8413b402580c64b7c3a688b5155e298c1ef8ab714b62ad462289eb1a3e1ad43d48039167e0bcc1c68eb513da2e440e185631e36248c50a83af1896018c31d8025024a0484349912704e500fe202874d116a2abc5318bcd156a3114780803f179a1d346228f010d6a5b8c89a91f324ce063c0d3403f80c6101453183df0d6a1d3496f87a900722cfc179838d13da158c01f853b0fca499c624980f10c900fe17986b51296253c78d89b30386068a01cc3f107d21ad4183841303da355c0d340238002002c42886b50e9a2c9496f8027116a2abc55a8ab914c6347c622893917522f1c01e8abf112e008c5ab803f02da04c418c84110392070c01c82d2807f018c96f874d116a1ad4005803d0ab6225c5578a63178e2afc55a8c45155a21440048b3f00a21f844a58f1b038607ec38887af12b1008e8c2800180062efc03180030002014c01388b5157224e45568caf156a31145928ba917aa005435a8d590466008c5ab8fbf12ae2674bc48bcd20c223bc0d396b3057e0f4c0e3906b033a4154576402380c6009c0008bd50006014c45a8aad195e2ad462282330d6a35647808aaf164a2ea42029789179a41844778ccf0cd2254c49789b714060f741798aa713da032c217400180062efc6928027002a2f5459280630e9a22d45568caf156a311411986b51ab235fc5578d1f10a22ea45ab8fbf17f6008c0008b93007e15742af831f1245008e031874d116a2ab46578ab5188a08cc35a8d591f7e254c4db8bfb1426255c55c8939155e347c5318023004a05b414d81c91d5a43ec18c87e90116109471c400180c61d3445a8aad195e2ad462282330d6a35647df8bfb12c62ae449c8aaf1a3e159c00081cb24e24ce490a82f722c650a2000c0630e9a22d45568caf156a311411986b51ab23efc5fd8963155e347c53185671842425cbe08043000201c49a8404380c62bb42c9874d116a2ab46578ab5188a08cc35a8d5917f6258c4ab8c0d156e2abc2b38043112e5c9c664805707a623bc023812a80af2cfc88f81408087018c6108a6313da0bcc17b808b167e31242258eb109f211b44af400580c62efc6ac8957133a24bc50d8bc72e1252a40028e2c807f018c35a89ed24060bdc0318bd517265d041a092532455009e00a8003004e2c945df874d007e010c45a8aad181a2ad4622893500ba015c2ef8cd50b56023c2368d4f028a0f3409582ef167d015e03182230e9a22d45578b57179a2ae449c8ab5188a1ad496f8b930ab627b401e920305e62cfc1fc89011aae2c840d38ccf027e11ec976805680bb2f345ab86b516164ef40548baf2dc607b40fb8b3f07f20c1ca1c834d020602bc59089008087009c01f801500062efc592890d030e2f3496f80430ab60f0c5c9404380c61ad44f68aaf17d100fe60e802780c6000c5df86b50e9a2f545928027044619fc00a88b5156a2ab46228caf046635640218d2516ae00fc5e690a11a2e3e14830814f07a60fbc0e3403f96ae1d3445a8aad195e2ad46228aaf1a3e2c9418f805d172600fc8e8817c807f018c5ab86b50e9a35641198b250492255c78d89ed05e60bdc59f8141178600fc5b6405d80c61ad43a688b5155a32bc55a8c451ab208cc6e8805780c61d3445a8aad181a2ad46228aaf0d6a066c7b4814105e621cc4f6404380c62efc5ea88b5155a32bc55a8c45155e))) (q (q (ReplayFast.packedGroup 6 0x9e5df80351a4a0044006813116ae2db43ac88b5155e2ad45568ab91a3e31146578c0d1272478c07682490172255c4c3805d15da008c02b8b810aaa0ca430f402396ae09248f182bf167e360401382f301220364011405d96ae19fc06392fd009e0afc59f8b81081a0bcc84a817280af177c454837f0ca23c74128404f8bd61e344548063028a194422f8146806b2c9400685e702621e2c2a58d250022013c5df8035020600742698489090a00dc0608c19188d00d601a822301ce127c36d8b5717022bb45e38e7f0aaa175403586bd155e2ad4556905700ae32ec6228caf0c7a0bd417b82f30ae603b48f1824920463adc2128d10809f04c400680111a4a013c2f390690181013e073878b0a964bf48d98489006e013c5df8b81057e2cfc5e38555264a0bcc35e805d1591013e3f695e880874bec6588042808b22a43288c6a806b1e2c2a586c90fda56a40d98885040e0aac01b402f977e2e4c5b687590b8a3674a09401181a604c4008800d006a00bc022804f02c222dc0ff8aaf0c6a474465d974e809f04c401a8183026a22dc5578cbb03fe18d4ba74045805e1dd4b098045009e0b0c1b58c6900e201cc01b404f80da0116b098d250eea152c022836b03560b641719804808b152c027801d043e0112027c04f2b320be4104830c805f34943ba802f00be045c03a81ff037a0b0cb90916c80eb05ec08b80330eea152c300808706461aa4634836b0516054c27881bc80bf1dd4b09805f00e200dc03682c306d631a4039c2d911061a7c442406dac261dd401a806c80e300d43ba854900da0dac14581aa80db1b1c03c830080bf152c3008087008b1b1c1158044809f0d9401b40358eea1b1c6d480351482011408b81ff06ce0b0c4128292808b1dd4363817506b100d63ba80350d8e36a48bf938d006e045c0ff81bd05860dacb908c691ac500d645491d10bbe3a842c3402f915247442fb904f0b16423401d808104c100460698bd5164a00d4692805f00222efc5ab8b8117265d440f28bc725f6020c35e8ab5155a031404e8c45195e0bd417b80ed01ba07cc915802f0eb634444cf819c80232efc2c9805f1a4a00d4006867f16ae2e04b848bc70d7a00445b68759258e17440548cad155a11d465780ed03ae4c92008cb57001a04c42a5878b0bce00441e4810915da2c2c8b78323057e2cfc179802d008a02aa008c5e70f162d5c55a8aad156e311465789791c0e4c9459f83cd060e45bc02485ad15da013c18e8b0b011e1754122836b04160b7400886a280bf2efc00681310fda0b043648d67006e04fc692805f00fa00d433f885116ae2e045c9975103ca4bec0418aaf156a2ab455b8cbb141631146578c0d1afe25e4076894d125e254c5248a25127a01b45b696b10eb22e7406891930a8612ac222887f117a2cfc0388aec80db07945ab800d02621fb416086c91ace00dc03e878b00da030403883f72f1e5f44221809480db127c0f28b810cfe088c036801915da5d3cbc790db0a021912038c2b5006e05ec05783c680db152c05f405f858201f436482ff037a0b0c1b582b9052609a49d095a92a2e4ae2022c1df05c607b48da403581a62f54006813101ce01b40228035156a311402f8bbf16da2e4cb848149178d01a63ad875915ed017e8e881ff11521b243f695a907365a82022d1d101ce22a40a185df247601a4022830100be0e54a0e8b3b019e16c2036d1d100da04bc634406d8f1a47440f84069a3a2050c2ef843880c722a4827803b0f1a0d8202fcc69026621e2022d1d10bbe10e401dc8a917e500d645a88b7064a017c2e2843e801b034c5d48d25001a00d45ea865d164a2d5c5c090b10b9a4c2431b8aaf155a2adc06a806d00ca27ac6578a5b011201a4083897f00e500d65ea81310076060c0068d2501921dd4363865d16ae2db42eb88b7155a32bc6d98043167e1ff48db95051d1a2652006cbd50076011405e88b7155a32bc0388d2502621dd43638b8100c603243ba86c71b52003457982bf006a00fc3fe854c801b1dd43638075001a0dc2022c0711a4a04c401d88a90d8e01145f596b3021901c65ea80e5026200ec3ba86c7170201c4031c063172501c601d8d2501ca2c9405e88b7155a32bc5ab80ef17022ae449c8c0d02621dd436385931b524e3401b8117010a0bfc15f8b3f0c6a01c401f82f3216a04aa072c13100761b1c454814b04a1003608b82c5001a0d9a05ecc5f1c562b9c0ab40458eea2904699403b81a62f545d48851007602f46928b810b9a22dc5578ab5155a2adc6228caf1afe296c5df8b57161603cc14180ed01de1d6c02280c100ea2f1cb8486bd264a45ac1e6837280eb01f403a40c1857e04da05ec0d317aa2ea4428803b1a4a08a445b8aaf155a2adc68f8caf1afe25e452d8b81164a2efc5ab80f301da03bc4a6896f008a164c05e8bc70d7a4c940c983cd057e0c1cac0826b15d902f642888b7155e2ab46578d7f156e296c5ab80ed008a0a0c03e80bc808b03cc65d8b932d665d44a4e804722825f8402184070e32011205ec8b7155a32bc5ab80ed05062c94606859300ea0afc59f802705e60ccc0b78d8080eb0ad47f3843a8077034c5ea8d25026200ecba088b7155a2ea465780750192030201dcba90076349409880e5116a22dc05e87490bb611840a28ad115ae042457240e581922ab465780c1177e) (ReplayFast.packedGroup 6 0x88cc5f8004805b00b4006d741001600345ea402d805e031c69281b100162f548358b2516ae2ea45df8bcd21422e0458590b10ea603f41c285cd155e2ad420b83d507ae199c65d8d1f1e0224d45fd89530836307c016402f80162f540179741001900be69281b100162f548b784c9116a2ab465783072b020f34850803e805b3b5c1658c2080570bcc06586c512460804c6340238bd648a41c94003842204645568c0d155e347c576838f00062c9459f82f30306008c5c091491615009e24687791c7e05942d940238d8e060c64681ed066e023c0c5402183ee2abc5568eeb00a630344048335066d00763a985c5003a0ce445c401fa8be0022008cbbf01fa2f32006d6b3032d002e11780d3001a307400692df02620044416899508da002cba088b7155a35fc5c996731751002e098800d00221dd4363882d164a4b7c9b38dd30016041445b8aaf19762ea45769881170222a4699400b82620044363800d26ce3494592800b25be1b6c5ab8bc717522db42eb88b7155e2ab455b8c0d1afe296c0048b3f003e2e0498480650099007e098800d105a26543ba80ad1ba61b1c9b388a90bca599c01880591bb64334c04813c80230034592800b00225d0445b801ba5be2e4c5e38bbf0ab61af401e40119a4a0034592800b25be04c40088b57178e2ea45df821115da1af445b803d155e2ad444b85550ac6158468f8c45170222a400480e3167e5aac00d801f16da1d6407580230c6a18e431d8021004e2c2c0fb90e92bf1009e3c698aa804322a40dc802122ad008e3ac88b7156e296c4bc8aad181a2ad462280a504a61eaa010c8a908be1be4b50401b81c2030c09d830e802300346928b2500164b7c008802116ae2cfc5e38bbf16160bcc35e875b03ee042401e8ab5155a15546228c0d1702006cc084021801a2c9400592df02622f1c5d48bbf0d7a00845c08555007a42c2010c78d115217940a2845f1762051a00ec75901bd006e19b846d011e36ea008c00d00160022006cbd501a634940068021004600445c98b81057e0fea006c0210046006c008800d026234940138b930056040c00e802d060e1dd419786c70a96494410f822680570c1c3ba86c71a8e2fb47bb824317a9009e692801b0042008c098877500220034013802b005b2f54069813116e23ff45568caf1afe2e4c9b4841f1f7900ae3ba80270d8e152c3008115010e494405783f71efe0cfa013c6c71a8e2fb41c38f771fd500860118131003600340c18d25005600bc066802d03060084013402f80563494098801b030622a401186c7001a09443288063005b034c0b0911b155a303404c4027805a05ec013402d8eea1b1cb0988a90bee4f040c08c6918d600b459d82890afe0dd401d402b9a4a04c4454802300361dd4363800d00560c1c01783f70066040c197834720be117c05a40338066060c45487750d8e09446a383830ca205dc434402f9a4a04c400d86c7001a008c015821711521dd40c1830702c20044b0980370e8246dc4ca8549042a12442bf802d021e01eca9b808f17aa034c7fe8aad23f62e4a015c775030622a436385f7209e0d7c84682a92f660ba4c04817b2c59009e018818311521dd401393210565009e2fb80268047034c098800d00363494011802b005e00d4081877514824e84021917f02ba00c436388b7155a32bc6068bd500921ff43a081ed008a31a45ab8b3f078a49aa024c2bf007d01163ba932123c1010e1fb9346806b034c098800d003600446928023005600bc3ba917f003e010c071816302ba22dc5578aad1a3e32bc01a87ed18d201243fe886b008a095c38283768093042c6e993a1016e04e4a9b4035803e010c0718163006200d43fe8825008a124c7aa8159211a06e44644045a74202dc0899537011a04cc5ea815f079a00fa021c3f7061500d63ba8dd3050e4e8408980b72c3e54da017c0310eea0e741c9402b82621dd41ce86c72c2600dc3528b8d0dce374c9c6833d04264e840158c69021e0eea015c7750d8e22140e08094804722a42ef8aeb004616b40aa80b7004e0764aec934e804f22a43ba86c7211a011443c40238eea177c57588a9073a00dc373802318d21fcc03d934e80471b1c9c688a91e9d006e06980110036008c0178bd48047006c6928011001a04c45928bd501ce0d8c5df8b57172607945c0866d07f6020c1a5804307aa0f5c23c871912ae022c04e401b97aa2c945df80230036009c09f8d25002200340988b5716da2e042aa92c7155e2ab455c8d1f195e24e48f180ed0172255c4c3802b15da17ac02e9333018100ae30f83091bcd008e5928bbf001a009c2ef93331a4a030400680270bbe4ccc00d813f1a4a0044098804f16ae2db415f8aed0eb259fc2ee8aaf156a2ab40918c45195e303433880ed0046255a00dc00d0262039c2a58027006234940088b25003600ac01a80c080372e042f3801b2666099a01ac10301760fdc80b402b8bce039c2a5817b0d5200ac176401b8bce05ec058801b0d5200ac44380f8804f2f545928bbf004e00d46928011001a19fc09880692d722d5c5b68b0b01822abc55a8aad157232ec49a8c45195e24e407682490172261c0248b810ba205fc1e7894705920714208900102e50126183906b00ae5c245e3803f079a012202bc5df11521fb4ad4805703764d3c01682fd00f5015e36495a9097d)) (q (ReplayFast.packedGroup 6 0x1c4c5ea92df00960d54219400da57a0014389811b01b651840cf895680130014006800917a900465568d7f03ca2e4cba88007800e0012006c327001e2e0469281b10016000c5c992fb155a35fc6578ab5126a3c045578cbb03ca5d445e68b570002001438980dd0236036c4ab894d17f625b44ce898d000e2c2c1679059001a079c0098011184208c429c8f3e80234bec5568caf01ba2ae449c8d7f155e347c0e284112426028c0b9400d800a34940d88001001e000cba88b9303ca2e0400592fb155a35fc6578007179a2d5c06d80dd0236255c4fb8941060e2abc65d86db16da035c00b8779018e44c48c181030c6a1404197845908460c32003c307236e083c5f68f7708da4cc2001c00f1702002c5e68d25036200140018bd525be001c3b58b6d15ce45fc57680771751001e0078b8100062f5496f8555000e2cfc179800b179a34945ab81b100021b6c45a8aaf156a2ab468f80531e02303484a800d16da05fc00892db128e0054361811d06d224846af8019100614cc90f4019928e069404d9216802b3084544822300162f346928b57000a1c4c5e79279205a3cfc28788228023001469281b10002000c5ea8b0b00b24b7c0078b81001600345b6817f0ba22d5c0038b3f05e622d45578d1f212a2adc52d855500a62f349508de70dc22bb40118ba90c6e3d0c198400d9a4a06c40078b81000e2cfc0028ae715da17544e14003800e002c5e68005001a1dac5b68ae722fe000a006c007167e34945ab83d305e600140078b8100162f340d880010d8e22d45578ab5155a2ae468f8a0b195e303449c909525ae03ec01f94610ffa0e9c0f6910518421d1c5b6844f0a7211b42e884aa800f002c5e68d25000a06c400086c7000e1db43b58b0b17a62db2003cd2516ae002c5e680050362000445a800d16160b3c1838ab5126a003c5c0800716da03c4576810300d634646c880fe801f00445c98d2503620004002818300162f345b6876b116a2ab46578c0d002a00645ea92df0ab62abc59f801b178e047417980cb01be17145ab92bd157224e46bf8ab51e0227ac68f87132542312c00e818924f2254c5fd8957130e248c4ce809f00c255fc0159453001d00762ad87dd04fe1ec43418129024200e200dc011172634940d88001000a060c0058bcd16da1dac45a8aad195e303400a801917aa4b7c2ad85c516ae2cfc95e82f3156a3c0445487130f52066405087d900ce06241df902c80332e4c59f800b1a4a2d5c47283d300a203d404c93112d6600948e885f72361004600a8d2503620004454800500322f5400892de8033001400a8b3f1a4a06c40058bcd0002060c5b6876b116a2ab46068caf11522d5c1e99461007e4adc0f687fd178e08d496e40159a4a06c400081cd0009004600a820d1a6500261fc9671001100368db8bed1eee0c2a003c005004e0002002c0d3000a3494006819100022efc0058bcd25be00445c085552fea2c94ac586db167e0bcc0538aaf01b2014c360958b156a3c0417987532542015462580651246001c15e815a80235fd4692800d032200040028b2525be002c5df8bcd167e562c17980111726006c2ad801d00de1b240108b6d25a62c2a008cd25001a064459f97f5177e2c94179800b179a562c5568c0d025a2ad462287530002312c02a805b01c22db400c91351b8a0044388804117850066692800d032200140008015858e3494005809302810036069800b179a5fd40028b25177e562c5578cbb25be00345c0801503ca0f3c5c98aad1afe32243a98555002234940d880010f522ae449c8ab5188a3c0468f86db064e23941fc89010ffa2c8409f924906aa2254c358126802b0014692800b179a2efc3a997f5164a562c96f800d1702155400894cd01262ad462283f9060e57ac6ab8b21264e02ec0f681a70e4e225423691cf2de9004655a8c45177e0014592800b226a371412c871d0079003e1678100801b349400281b1000222a400f400581a62f54692800503220032002cbd5000a002c692800f002a1b6c0d88b2516ae2efc5e690a117021d4cac580fd070a2ad40a783d5188a00440f297511726020c092912312ae022c05340119a4a06c40058bcd01fa0c1c5ab8b252b162ad462283cd0ea619fc2c9801115da02cc2f5834d1aee16c2008cd2516ae2c940058bcd2b162ab46578ab5188a3c045578d1f197606c407e83d5029e1d4c2ea806b003200a400882cd072209fc19040298baa053c08f92230a064fa200cd095079e225407b86788023053c0148c2123fe2a1c5fd8ebb0fd64fea007c005001634940d88bbf179a42840008bef0ea60e1455a8c45060e00445c9866d23a20db4ba6830105fe1b24037839905720444007807e8023177c04b85ab08da3712007c30d273e2132002c0d317aa34940d88005001b349400582bf00210016006802d1a4a06c40058bd5000a055c45b8aaf156a2ab455c8cbb1a3e3c046578939001e2c945ab8ba9045a2f348508b8101de036c90f93f1083650a4802400f82ae34940d8800b116e2adc4bc8aad195e2ad47808aaf1a3e32ec5ea8b2516ae2ea45df822d179a42845c08aed01de036c07982b71e821d4c20d8953082e24f44fc8018800b00b41938d25036200040058bd511522d5c5d48bbf179a428457680e90ea603f45578ab5155a0ec41eb83d514f63114657800f012e) (ReplayFast.packedGroup 3 0x275a034c59280050e26002c69281b100022d5c5e6800f1702000c5c981e525f62ab460680090eda1dac5858b6d000e2f5496f8011030a2cfcb3892bd00962f1a003c00b179a00243b68b0b001e2e0469281b100062e4c97d8aad1afe303465781e52ea22d5c0008007167e00340624009801e2e0469281b10016000c5c992fb157224e45568c0d195e2abc68f8bcd16ae002459f82f3018a4af484a801302360f4c865804728c224cc00640139a4a06c40078b8116ae002c0018b9325f62abc68f8009167e0bcc84a8aad181a4af465d81e52ea22f3400086db000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h58 h59 h62 h64 h93 h94 h102 h105 h111 h123 h125 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z921 u3 3),Z3645,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1579,Z2267⟩,⟨⟨Z460,Z2906,Z460,Z460⟩,⟨(R u70 Z1086 70),Z3810,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1772 u3 3),Z2436⟩,⟨⟨Z579,(R (R (R Z3263 u111 111) u123 123) u125 125),Z579,Z579⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4041,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u6 Z1923 6),Z2582⟩,⟨⟨Z778,Z3445,Z778,Z778⟩,⟨Z1406,(R (R Z4121 u62 62) u126 126),Z1406,Z1406⟩,Z2160,Z2680⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2830,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z950 u67 67),Z3690,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1638,Z2299⟩,⟨⟨Z493,(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125),Z493,Z493⟩,⟨(R u7 Z1124 7),Z3835,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2476⟩,⟨⟨(R u6 Z638 6),Z3318,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1295 u30 30) u58 58),Z4059,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R u71 Z1991 71),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z809 1),Z3508,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1423,Z4141,Z1423,Z1423⟩,(R Z2193 u59 59),Z2696⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2849,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z985,Z3733,Z985,Z985⟩,(R Z1687 u105 105),Z2340⟩,⟨⟨(R Z524 u67 67),Z3091,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1163,Z3875,Z1163,Z1163⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3353,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1356,Z4076,Z1356,Z1356⟩,(R Z2034 u8 8),(R Z2642 u123 123)⟩,⟨⟨Z852,Z3563,Z852,Z852⟩,⟨(R u94 (R u93 Z1510 93) 94),Z4157,(R u94 (R u93 Z1510 93) 94),(R u94 (R u93 Z1510 93) 94)⟩,Z2229,Z2726⟩⟩,⟨⟨⟨Z427,(R Z2883 u64 64),Z427,Z427⟩,⟨(R u93 Z1032 93),Z3775,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1733,Z2387⟩,⟨⟨Z557,(R u57 Z3122 57),Z557,Z557⟩,⟨Z1200,Z4024,Z1200,Z1200⟩,(R Z1874 u5 5),Z2548⟩,⟨⟨Z739,Z3410,Z739,Z739⟩,⟨Z1384,Z4105,Z1384,Z1384⟩,(R u57 Z2081 57),Z2659⟩,⟨⟨Z886,Z3616,Z886,Z886⟩,(R Z1560 u29 29),Z2251,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2812,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3654,Z928,Z928⟩,Z1595,Z2273⟩,⟨⟨(R Z469 u66 66),Z2910,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1095 70),Z3820,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,Z2444⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3298,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R u121 Z1257 121),Z4045,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1962 7),Z2589⟩,⟨⟨(R Z787 u72 72),Z3470,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1410,Z4125,Z1410,Z1410⟩,(R Z2165 u105 105),Z2684⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2835,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z956,Z3707,Z956,Z956⟩,(R u1 Z1649 1),Z2311⟩,⟨⟨Z501,(R u121 Z2980 121),Z501,Z501⟩,⟨Z1132,Z3841,Z1132,Z1132⟩,Z1810,(R Z2483 u111 111)⟩,⟨⟨(R u6 Z651 6),Z3323,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1325,Z4064,Z1325,Z1325⟩,(R u71 Z2003 71),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3514,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u94 (R u93 Z1456 93) 94),(R (R Z4145 u62 62) u126 126),(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,Z2205,Z2700⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2855,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z992,Z3746,Z992,Z992⟩,Z1698,(R Z2355 u62 62)⟩,⟨⟨Z528,Z3095,Z528,Z528⟩,⟨Z1174,Z3883,Z1174,Z1174⟩,Z1844,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z701 7),Z3373,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1372 u123 123),Z4093,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2045,Z2647⟩,⟨⟨Z860,Z3569,Z860,Z860⟩,⟨(R u94 Z1519 94),Z4161,(R u94 Z1519 94),(R u94 Z1519 94)⟩,Z2233,Z2738⟩⟩,⟨⟨⟨Z434,Z2888,Z434,Z434⟩,⟨(R u93 Z1039 93),Z3782,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R (R Z1744 u66 66) u102 102),Z2392⟩,⟨⟨Z563,Z3227,Z563,Z563⟩,⟨(R Z1210 u72 72),Z4028,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1890,(R Z2562 u58 58)⟩,⟨⟨Z751,Z3422,Z751,Z751⟩,⟨Z1388,Z4109,Z1388,Z1388⟩,Z2126,Z2663⟩,⟨⟨(R Z896 u66 66),Z3620,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u93 Z1564 93),Z2255,(R Z2777 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2817,Z141,Z141⟩,⟨Z935,Z3661,Z935,Z935⟩,(R (R Z1613 u30 30) u64 64),Z2277⟩,⟨⟨Z477,(R u57 Z2925 57),Z477,Z477⟩,⟨(R u70 Z1102 70),Z3826,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,(R Z2458 u64 64)⟩,⟨⟨(R u93 Z616 93),Z3308,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1269,Z4050,Z1269,Z1269⟩,(R u7 Z1971 7),Z2593⟩,⟨⟨Z792,Z3479,Z792,Z792⟩,⟨Z1415,Z4129,Z1415,Z1415⟩,Z2169,Z2688⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2839,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z967,Z3713,Z967,Z967⟩,(R u1 Z1656 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z507,Z3052,Z507,Z507⟩,⟨(R u71 Z1146 71),Z3860,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1825,Z2487⟩,⟨⟨(R u70 Z668 70),Z3331,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1339,Z4068,Z1339,Z1339⟩,Z2016,Z2626⟩,⟨⟨(R u65 Z834 65),Z3521,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u94 (R u93 Z1462 93) 94),Z4149,(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,(R (R Z2221 u111 111) u123 123),Z2706⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2859,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1000,Z3757,Z1000,Z1000⟩,Z1705,Z2368⟩,⟨⟨Z538,(R Z3099 u123 123),Z538,Z538⟩,⟨(R Z1184 u8 8),Z4015,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1849,(R u121 Z2528 121)⟩,⟨⟨Z709,Z3380,Z709,Z709⟩,⟨Z1376,Z4097,Z1376,Z1376⟩,(R (R Z2061 u72 72) u102 102),Z2651⟩,⟨⟨(R Z870 u2 2),Z3575,(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1540,(R (R Z4165 u62 62) u126 126),Z1540,Z1540⟩,Z2237,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2893,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u93 Z1048 93),Z3787,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1749,Z2396⟩,⟨⟨Z569,(R (R Z3234 u59 59) u64 64),Z569,Z569⟩,⟨Z1216,Z4032,Z1216,Z1216⟩,(R (R Z1901 u69 69) u102 102),(R Z2567 u58 58)⟩,⟨⟨(R Z760 u8 8),Z3432,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1392,Z4113,Z1392,Z1392⟩,(R Z2140 u58 58),Z2667⟩,⟨⟨Z902,Z3629,Z902,Z902⟩,Z1569,Z2259,Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2821,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z945 u67 67),Z3668,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u94 Z1624 94),Z2283⟩,⟨⟨Z484,(R (R (R u57 Z2929 57) u58 58) u59 59),Z484,Z484⟩,⟨(R u7 Z1116 7),Z3830,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u67 67),Z2472⟩,⟨⟨(R u93 Z625 93),(R Z3313 u126 126),(R u93 Z625 93),(R u93 Z625 93)⟩,⟨(R (R Z1291 u30 30) u58 58),Z4055,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R u7 Z1977 7),Z2606⟩,⟨⟨(R u1 Z802 1),Z3495,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1419,Z4134,Z1419,Z1419⟩,Z2183,Z2692⟩⟩,⟨⟨⟨Z368,Z2844,Z368,Z368⟩,⟨Z977,Z3719,Z977,Z977⟩,(R u65 Z1676 65),Z2331⟩,⟨⟨Z516,(R (R Z3076 u58 58) u59 59),Z516,Z516⟩,⟨(R u71 Z1153 71),Z3864,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3339,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨(R Z1347 u59 59),Z4072,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2023,Z2633⟩,⟨⟨Z845,Z3546,Z845,Z845⟩,⟨(R u93 Z1471 93),Z4153,(R u93 Z1471 93),(R u93 Z1471 93)⟩,Z2225,Z2722⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2869,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1004,Z3761,Z1004,Z1004⟩,(R Z1716 u2 2),Z2383⟩,⟨⟨Z552,(R Z3103 u123 123),Z552,Z552⟩,⟨Z1193,Z4020,Z1193,Z1193⟩,Z1858,Z2537⟩,⟨⟨(R u71 Z723 71),Z3386,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1380,Z4101,Z1380,Z1380⟩,(R u57 Z2074 57),Z2655⟩,⟨⟨Z878,Z3610,Z878,Z878⟩,Z1552,Z2241,Z2753⟩⟩,⟨⟨⟨Z451,Z2899,Z451,Z451⟩,⟨(R u6 Z1063 6),Z3799,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,Z2404⟩,⟨⟨Z575,(R (R (R Z3258 u111 111) u123 123) u125 125),Z575,Z575⟩,⟨(R u57 Z1231 57),Z4037,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1915 6),Z2577⟩,⟨⟨Z771,Z3437,Z771,Z771⟩,⟨Z1402,Z4117,Z1402,Z1402⟩,Z2154,Z2676⟩,⟨⟨Z911,Z3639,Z911,Z911⟩,(R u93 Z1573 93),Z2263,(R (R Z2804 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z924 u3 3),Z3651,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1585,Z2268⟩,⟨⟨Z463,Z2907,Z463,Z463⟩,⟨(R u70 Z1089 70),Z3811,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2437⟩,⟨⟨Z580,Z3295,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4042,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1924 6),Z2583⟩,⟨⟨Z781,Z3446,Z781,Z781⟩,⟨Z1407,Z4122,Z1407,Z1407⟩,Z2161,Z2681⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2832,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3691,Z951,Z951⟩,Z1640,Z2300⟩,⟨⟨(R Z495 u3 3),(R u121 Z2974 121),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1127 7),Z3837,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1802,Z2477⟩,⟨⟨(R u6 Z642 6),Z3319,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u94 Z1308 94),Z4060,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R u71 Z1994 71),(R Z2616 u59 59)⟩,⟨⟨Z814,Z3509,Z814,Z814⟩,⟨Z1424,Z4142,Z1424,Z1424⟩,(R Z2194 u59 59),Z2697⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2850,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z986,Z3735,Z986,Z986⟩,Z1693,Z2342⟩,⟨⟨(R Z525 u67 67),Z3092,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1168,Z3880,Z1168,Z1168⟩,Z1839,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3357,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1365,Z4090,Z1365,Z1365⟩,(R Z2035 u8 8),(R Z2644 u123 123)⟩,⟨⟨Z854,Z3564,Z854,Z854⟩,⟨(R u94 (R u93 Z1512 93) 94),Z4158,(R u94 (R u93 Z1512 93) 94),(R u94 (R u93 Z1512 93) 94)⟩,Z2230,Z2729⟩⟩,⟨⟨⟨Z428,(R Z2884 u64 64),Z428,Z428⟩,⟨Z1034,Z3776,Z1034,Z1034⟩,(R (R Z1741 u66 66) u102 102),Z2388⟩,⟨⟨Z559,(R (R Z3129 u29 29) u62 62),Z559,Z559⟩,⟨Z1202,Z4025,Z1202,Z1202⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨Z745,Z3413,Z745,Z745⟩,⟨Z1385,Z4106,Z1385,Z1385⟩,(R u57 Z2083 57),Z2660⟩,⟨⟨Z889,Z3617,Z889,Z889⟩,(R u93 Z1561 93),Z2252,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3656,Z929,Z929⟩,(R (R Z1609 u30 30) u64 64),Z2274⟩,⟨⟨(R Z472 u66 66),Z2911,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3823,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1778,Z2450⟩,⟨⟨(R u93 Z609 93),Z3299,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨(R u121 Z1258 121),(R (R Z4046 u62 62) u126 126),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1965 7),Z2590⟩,⟨⟨(R Z789 u72 72),Z3471,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1411,Z4126,Z1411,Z1411⟩,(R Z2166 u105 105),Z2685⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2836,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z3708,Z958,Z958⟩,(R u1 Z1650 1),(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z503,(R u121 Z2981 121),Z503,Z503⟩,⟨(R u71 Z1139 71),Z3854,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1820,(R Z2484 u111 111)⟩,⟨⟨(R u70 Z661 70),Z3325,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1333,Z4065,Z1333,Z1333⟩,(R Z2005 u111 111),Z2621⟩,⟨⟨(R u65 Z828 65),Z3515,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4146,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,(R (R (R Z2217 u105 105) u111 111) u123 123),Z2702⟩⟩,⟨⟨⟨Z391,Z2856,Z391,Z391⟩,⟨Z994,Z3749,Z994,Z994⟩,Z1699,Z2356⟩,⟨⟨Z529,Z3096,Z529,Z529⟩,⟨Z1176,Z3884,Z1176,Z1176⟩,Z1846,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z703 7),Z3375,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1373 u123 123),Z4094,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2054,Z2648⟩,⟨⟨Z863,Z3570,Z863,Z863⟩,⟨(R (R u94 Z1533 94) u126 126),Z4162,(R (R u94 Z1533 94) u126 126),(R (R u94 Z1533 94) u126 126)⟩,Z2234,Z2739⟩⟩,⟨⟨⟨Z437,Z2889,Z437,Z437⟩,⟨(R u93 Z1041 93),Z3783,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R (R Z1745 u66 66) u102 102),Z2393⟩,⟨⟨Z564,Z3231,Z564,Z564⟩,⟨(R Z1212 u72 72),Z4029,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1892,(R Z2563 u58 58)⟩,⟨⟨Z752,Z3424,Z752,Z752⟩,⟨Z1389,Z4110,Z1389,Z1389⟩,Z2132,Z2664⟩,⟨⟨(R Z897 u66 66),Z3621,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1565,Z2256,(R Z2778 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2818,Z161,Z161⟩,⟨Z937,Z3663,Z937,Z937⟩,(R u94 Z1617 94),Z2278⟩,⟨⟨Z478,(R u57 Z2926 57),Z478,Z478⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3827,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1786,(R Z2459 u64 64)⟩,⟨⟨(R u93 Z618 93),Z3309,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1271,Z4051,Z1271,Z1271⟩,(R u7 Z1973 7),Z2594⟩,⟨⟨(R u1 Z795 1),Z3488,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1416,(R (R Z4130 u62 62) u126 126),Z1416,Z1416⟩,Z2170,Z2689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2840,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z973,Z3715,Z973,Z973⟩,Z1661,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨Z510,(R (R (R Z3073 u58 58) u59 59) u64 64),Z510,Z510⟩,⟨(R u71 Z1148 71),Z3861,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2488⟩,⟨⟨(R u70 Z670 70),Z3333,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1344 u59 59),Z4069,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2017,Z2627⟩,⟨⟨(R u65 Z835 65),Z3524,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u93 Z1465 93),Z4150,(R u93 Z1465 93),(R u93 Z1465 93)⟩,(R (R (R Z2222 u105 105) u111 111) u123 123),Z2712⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2860,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1001,Z3758,Z1001,Z1001⟩,Z1707,(R (R Z2379 u102 102) u126 126)⟩,⟨⟨Z540,(R Z3100 u123 123),Z540,Z540⟩,⟨(R Z1186 u8 8),Z4016,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1850,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z714 71),Z3382,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,Z4098,Z1377,Z1377⟩,(R u57 Z2067 57),Z2652⟩,⟨⟨Z872,Z3577,Z872,Z872⟩,⟨Z1541,Z4166,Z1541,Z1541⟩,Z2238,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2894,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R Z1053 u69 69),Z3789,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2398⟩,⟨⟨Z570,(R (R Z3236 u59 59) u64 64),Z570,Z570⟩,⟨(R u57 Z1220 57),Z4033,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1902 u69 69) u102 102),Z2568⟩,⟨⟨(R Z761 u8 8),Z3433,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1393,Z4114,Z1393,Z1393⟩,(R Z2141 u58 58),Z2673⟩,⟨⟨Z903,Z3632,Z903,Z903⟩,Z1570,Z2260,Z2792⟩⟩⟩,⟨⟨⟨⟨Z187,Z2823,Z187,Z187⟩,⟨(R Z947 u67 67),Z3670,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u94 Z1626 94),Z2284⟩,⟨⟨Z486,(R u121 Z2932 121),Z486,Z486⟩,⟨(R u7 Z1118 7),Z3831,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1797 u67 67),Z2473⟩,⟨⟨(R Z628 u69 69),(R Z3314 u126 126),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1292 u30 30) u58 58),Z4056,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R u7 Z1978 7),Z2607⟩,⟨⟨(R u1 Z804 1),Z3498,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1420,(R (R Z4138 u62 62) u126 126),Z1420,Z1420⟩,Z2185,Z2693⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2845,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z979,Z3721,Z979,Z979⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨Z519,(R (R Z3078 u58 58) u64 64),Z519,Z519⟩,⟨(R u71 Z1155 71),Z3866,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3341,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1350,Z4073,Z1350,Z1350⟩,Z2025,Z2636⟩,⟨⟨Z847,Z3547,Z847,Z847⟩,⟨(R (R u93 Z1480 93) u125 125),Z4154,(R (R u93 Z1480 93) u125 125),(R (R u93 Z1480 93) u125 125)⟩,Z2226,Z2723⟩⟩,⟨⟨⟨Z421,(R Z2880 u64 64),Z421,Z421⟩,⟨Z1005,Z3762,Z1005,Z1005⟩,Z1721,Z2384⟩,⟨⟨Z553,Z3104,Z553,Z553⟩,⟨Z1194,Z4021,Z1194,Z1194⟩,Z1860,Z2541⟩,⟨⟨(R u71 Z726 71),Z3388,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1381,Z4102,Z1381,Z1381⟩,(R u57 Z2076 57),Z2656⟩,⟨⟨Z880,Z3613,Z880,Z880⟩,Z1553,Z2242,Z2754⟩⟩,⟨⟨⟨Z454,Z2900,Z454,Z454⟩,⟨(R u6 Z1069 6),Z3803,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2406⟩,⟨⟨Z576,(R (R Z3259 u123 123) u125 125),Z576,Z576⟩,⟨(R u57 Z1232 57),Z4038,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1918 6),Z2578⟩,⟨⟨Z772,Z3439,Z772,Z772⟩,⟨Z1403,Z4118,Z1403,Z1403⟩,Z2155,Z2677⟩,⟨⟨Z913,Z3641,Z913,Z913⟩,(R u93 Z1575 93),Z2264,(R (R Z2805 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3652,Z925,Z925⟩,Z1587,Z2269⟩,⟨⟨Z466,Z2908,Z466,Z466⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3816,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1774,Z2439⟩,⟨⟨Z593,Z3296,Z593,Z593⟩,⟨(R u121 Z1252 121),Z4043,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨Z784,Z3467,Z784,Z784⟩,⟨Z1408,Z4123,Z1408,Z1408⟩,Z2162,Z2682⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2833,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3696,Z952,Z952⟩,(R u1 Z1644 1),Z2301⟩,⟨⟨(R Z496 u3 3),(R u121 Z2975 121),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1129 7),Z3839,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,Z2481⟩,⟨⟨(R u6 Z644 6),Z3320,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1319,(R (R Z4061 u62 62) u126 126),Z1319,Z1319⟩,(R u71 Z1997 71),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3510,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1427,Z4143,Z1427,Z1427⟩,(R Z2195 u59 59),Z2698⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2853,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z988,Z3742,Z988,Z988⟩,Z1695,(R Z2353 u62 62)⟩,⟨⟨(R Z526 u67 67),Z3093,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1170,Z3881,Z1170,Z1170⟩,Z1841,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3359,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1370 u123 123),Z4091,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2042,(R Z2645 u123 123)⟩,⟨⟨Z856,Z3566,Z856,Z856⟩,⟨(R u94 (R u93 Z1513 93) 94),Z4159,(R u94 (R u93 Z1513 93) 94),(R u94 (R u93 Z1513 93) 94)⟩,Z2231,Z2733⟩⟩,⟨⟨⟨Z431,(R Z2885 u64 64),Z431,Z431⟩,⟨(R u93 Z1035 93),Z3778,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R (R Z1742 u66 66) u102 102),Z2389⟩,⟨⟨Z561,Z3211,Z561,Z561⟩,⟨Z1204,Z4026,Z1204,Z1204⟩,(R Z1876 u5 5),Z2557⟩,⟨⟨Z746,Z3415,Z746,Z746⟩,⟨Z1386,Z4107,Z1386,Z1386⟩,Z2086,Z2661⟩,⟨⟨(R Z892 u66 66),Z3618,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u93 Z1562 93),Z2253,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2814,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3658,Z931,Z931⟩,(R (R Z1610 u30 30) u64 64),Z2275⟩,⟨⟨(R Z473 u66 66),(R u57 Z2923 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1099 70),Z3824,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,(R Z2456 u64 64)⟩,⟨⟨Z610,Z3300,Z610,Z610⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4047,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u7 Z1967 7),Z2591⟩,⟨⟨(R Z790 u72 72),Z3472,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1413,Z4127,Z1413,Z1413⟩,(R Z2167 u105 105),Z2686⟩⟩,⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),Z2837,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,⟨Z962,Z3710,Z962,Z962⟩,(R u1 Z1653 1),(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z504,(R u121 Z2982 121),Z504,Z504⟩,⟨(R u71 Z1142 71),Z3858,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1823,(R Z2485 u111 111)⟩,⟨⟨(R u70 Z664 70),Z3327,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1334,Z4066,Z1334,Z1334⟩,Z2011,Z2623⟩,⟨⟨(R u65 Z830 65),Z3517,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u94 (R u93 Z1459 93) 94),Z4147,(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,(R (R (R Z2219 u105 105) u111 111) u123 123),Z2703⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2857,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z998,Z3754,Z998,Z998⟩,Z1701,Z2359⟩,⟨⟨Z530,Z3097,Z530,Z530⟩,⟨Z1178,Z3885,Z1178,Z1178⟩,Z1847,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z704 7),Z3376,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1374 u123 123),Z4095,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R (R Z2059 u72 72) u102 102),Z2649⟩,⟨⟨(R Z866 u2 2),Z3572,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1534,(R (R Z4163 u62 62) u126 126),Z1534,Z1534⟩,Z2235,Z2742⟩⟩,⟨⟨⟨Z440,Z2890,Z440,Z440⟩,⟨Z1043,Z3784,Z1043,Z1043⟩,Z1746,Z2394⟩,⟨⟨Z565,(R (R Z3232 u59 59) u64 64),Z565,Z565⟩,⟨(R Z1213 u72 72),(R (R Z4030 u62 62) u126 126),(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1895,(R Z2565 u58 58)⟩,⟨⟨Z755,Z3425,Z755,Z755⟩,⟨Z1390,(R (R Z4111 u62 62) u126 126),Z1390,Z1390⟩,Z2135,Z2665⟩,⟨⟨Z898,Z3623,Z898,Z898⟩,Z1566,Z2257,Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2819,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z939,Z3665,Z939,Z939⟩,Z1621,Z2279⟩,⟨⟨Z480,(R u57 Z2927 57),Z480,Z480⟩,⟨Z1110,Z3828,Z1110,Z1110⟩,Z1789,(R Z2460 u64 64)⟩,⟨⟨Z619,Z3310,Z619,Z619⟩,⟨Z1272,Z4052,Z1272,Z1272⟩,(R u7 Z1974 7),Z2601⟩,⟨⟨(R u1 Z798 1),Z3489,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1417,Z4131,Z1417,Z1417⟩,Z2175,Z2690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2841,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z975,Z3716,Z975,Z975⟩,(R u65 Z1670 65),Z2329⟩,⟨⟨Z512,(R (R (R Z3074 u58 58) u59 59) u64 64),Z512,Z512⟩,⟨(R u71 Z1150 71),Z3862,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3335,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨(R Z1345 u59 59),Z4070,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2019,Z2630⟩,⟨⟨(R u65 Z837 65),Z3540,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u93 Z1466 93),(R (R Z4151 u62 62) u126 126),(R u93 Z1466 93),(R u93 Z1466 93)⟩,Z2223,Z2715⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2862,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1002,Z3759,Z1002,Z1002⟩,Z1710,(R (R Z2380 u102 102) u126 126)⟩,⟨⟨Z550,(R Z3101 u123 123),Z550,Z550⟩,⟨(R Z1189 u8 8),Z4017,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1851,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z717 71),Z3384,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,Z4099,Z1378,Z1378⟩,(R u57 Z2070 57),Z2653⟩,⟨⟨Z875,Z3578,Z875,Z875⟩,⟨Z1543,(R (R Z4167 u62 62) u126 126),Z1543,Z1543⟩,Z2239,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z448,Z2896,Z448,Z448⟩,⟨Z1057,Z3791,Z1057,Z1057⟩,Z1752,Z2399⟩,⟨⟨Z572,(R Z3237 u59 59),Z572,Z572⟩,⟨(R u57 Z1225 57),Z4035,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1909 6),Z2570⟩,⟨⟨(R Z763 u8 8),Z3434,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1394,Z4115,Z1394,Z1394⟩,(R Z2142 u58 58),Z2674⟩,⟨⟨Z905,Z3633,Z905,Z905⟩,(R u93 Z1571 93),Z2261,(R (R Z2800 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2824,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z948 u67 67),Z3686,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u94 Z1628 94),Z2297⟩,⟨⟨Z487,(R u121 Z2934 121),Z487,Z487⟩,⟨(R u7 Z1120 7),Z3832,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u67 67),Z2474⟩,⟨⟨Z633,(R Z3316 u126 126),Z633,Z633⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1979,Z2610⟩,⟨⟨(R u1 Z806 1),Z3501,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1421,Z4139,Z1421,Z1421⟩,Z2188,Z2694⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2846,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z981,Z3722,Z981,Z981⟩,(R u65 Z1682 65),Z2334⟩,⟨⟨(R Z521 u67 67),Z3089,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1156 71),Z3868,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,(R u57 Z2499 57)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3351,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,Z2028,Z2639⟩,⟨⟨Z849,Z3550,Z849,Z849⟩,⟨(R u94 (R u93 Z1508 93) 94),Z4155,(R u94 (R u93 Z1508 93) 94),(R u94 (R u93 Z1508 93) 94)⟩,Z2227,Z2724⟩⟩,⟨⟨⟨Z424,(R Z2881 u64 64),Z424,Z424⟩,⟨(R (R Z1025 u5 5) u29 29),Z3763,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1722,Z2385⟩,⟨⟨Z554,(R u57 Z3116 57),Z554,Z554⟩,⟨Z1196,Z4022,Z1196,Z1196⟩,Z1866,Z2542⟩,⟨⟨(R u71 Z729 71),Z3390,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1382,Z4103,Z1382,Z1382⟩,(R u57 Z2078 57),Z2657⟩,⟨⟨Z882,Z3614,Z882,Z882⟩,(R Z1555 u29 29),Z2243,Z2756⟩⟩,⟨⟨⟨Z457,Z2902,Z457,Z457⟩,⟨(R u6 Z1073 6),Z3805,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1768 u3 3),Z2407⟩,⟨⟨Z577,(R (R (R Z3260 u111 111) u123 123) u125 125),Z577,Z577⟩,⟨(R Z1237 u29 29),Z4039,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u6 Z1920 6),Z2579⟩,⟨⟨Z775,Z3441,Z775,Z775⟩,⟨Z1404,Z4119,Z1404,Z1404⟩,Z2156,Z2678⟩,⟨⟨Z916,Z3642,Z916,Z916⟩,(R u93 Z1576 93),Z2265,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2811,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z926,Z3653,Z926,Z926⟩,Z1593,Z2271⟩,⟨⟨(R Z468 u66 66),Z2909,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1093 70),Z3817,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,Z2440⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3297,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4044,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,Z1958,Z2588⟩,⟨⟨(R Z786 u72 72),Z3469,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1409,Z4124,Z1409,Z1409⟩,(R Z2164 u105 105),Z2683⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2834,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3701,Z953,Z953⟩,(R u1 Z1647 1),Z2302⟩,⟨⟨(R Z500 u3 3),(R u121 Z2976 121),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1130 7),Z3840,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1806,(R Z2482 u111 111)⟩,⟨⟨(R u6 Z648 6),Z3321,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4062,Z1322,Z1322⟩,(R u71 Z2000 71),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3512,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u94 (R u93 Z1455 93) 94),Z4144,(R u94 (R u93 Z1455 93) 94),(R u94 (R u93 Z1455 93) 94)⟩,(R Z2196 u59 59),Z2699⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2854,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z991,Z3743,Z991,Z991⟩,Z1696,(R Z2354 u62 62)⟩,⟨⟨Z527,Z3094,Z527,Z527⟩,⟨Z1172,Z3882,Z1172,Z1172⟩,Z1842,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z700 7),Z3372,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1371 u123 123),Z4092,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2043,(R Z2646 u123 123)⟩,⟨⟨Z858,Z3568,Z858,Z858⟩,⟨(R u94 Z1518 94),(R (R Z4160 u62 62) u126 126),(R u94 Z1518 94),(R u94 Z1518 94)⟩,Z2232,Z2736⟩⟩,⟨⟨⟨Z433,Z2887,Z433,Z433⟩,⟨Z1037,Z3780,Z1037,Z1037⟩,(R Z1743 u66 66),Z2390⟩,⟨⟨Z562,Z3225,Z562,Z562⟩,⟨Z1207,Z4027,Z1207,Z1207⟩,Z1889,Z2560⟩,⟨⟨Z749,Z3417,Z749,Z749⟩,⟨Z1387,Z4108,Z1387,Z1387⟩,Z2117,Z2662⟩,⟨⟨(R Z894 u66 66),Z3619,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u93 Z1563 93),Z2254,Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2815,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z933,Z3660,Z933,Z933⟩,(R Z1612 u64 64),Z2276⟩,⟨⟨Z474,(R u57 Z2924 57),Z474,Z474⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3825,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1783,Z2457⟩,⟨⟨(R u93 Z612 93),Z3307,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4048,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u7 Z1968 7),Z2592⟩,⟨⟨(R Z791 u72 72),Z3477,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1414,Z4128,Z1414,Z1414⟩,(R Z2168 u105 105),Z2687⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2838,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z964,Z3712,Z964,Z964⟩,(R u1 Z1655 1),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z506,(R Z2998 u126 126),Z506,Z506⟩,⟨(R u71 Z1144 71),Z3859,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1824,(R Z2486 u111 111)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3328,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1336,Z4067,Z1336,Z1336⟩,Z2013,Z2624⟩,⟨⟨(R u65 Z832 65),Z3519,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u94 (R u93 Z1460 93) 94),Z4148,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,(R (R Z2220 u105 105) u123 123),Z2704⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2858,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z999,Z3756,Z999,Z999⟩,Z1704,Z2362⟩,⟨⟨Z534,Z3098,Z534,Z534⟩,⟨Z1181,Z3886,Z1181,Z1181⟩,Z1848,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z706 7),Z3378,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4096,Z1375,Z1375⟩,(R (R Z2060 u72 72) u102 102),Z2650⟩,⟨⟨(R Z868 u2 2),Z3574,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1539,Z4164,Z1539,Z1539⟩,Z2236,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2891,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u93 Z1045 93),Z3786,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1748,Z2395⟩,⟨⟨Z567,(R (R Z3233 u59 59) u64 64),Z567,Z567⟩,⟨(R Z1215 u72 72),Z4031,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R (R Z1900 u69 69) u102 102),(R Z2566 u58 58)⟩,⟨⟨Z758,Z3427,Z758,Z758⟩,⟨Z1391,Z4112,Z1391,Z1391⟩,(R Z2138 u58 58),Z2666⟩,⟨⟨Z900,Z3627,Z900,Z900⟩,Z1567,Z2258,Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2820,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z942,Z3666,Z942,Z942⟩,Z1622,Z2281⟩,⟨⟨Z481,(R u57 Z2928 57),Z481,Z481⟩,⟨(R u7 Z1113 7),Z3829,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1794 u67 67),(R Z2461 u64 64)⟩,⟨⟨(R u93 Z622 93),(R Z3312 u126 126),(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R u7 Z1976 7),Z2604⟩,⟨⟨(R u1 Z800 1),Z3491,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,Z2181,Z2691⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2843,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z976,Z3718,Z976,Z976⟩,(R u65 Z1673 65),Z2330⟩,⟨⟨Z513,(R (R (R Z3075 u58 58) u59 59) u64 64),Z513,Z513⟩,⟨(R u71 Z1152 71),Z3863,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z674 70),Z3337,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1346 u59 59),Z4071,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2022,Z2632⟩,⟨⟨Z840,Z3545,Z840,Z840⟩,⟨(R u93 Z1468 93),Z4152,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2224,Z2721⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2863,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1003,Z3760,Z1003,Z1003⟩,(R Z1715 u2 2),(R (R Z2381 u102 102) u126 126)⟩,⟨⟨Z551,(R Z3102 u123 123),Z551,Z551⟩,⟨Z1190,Z4019,Z1190,Z1190⟩,Z1852,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z720 71),Z3385,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,(R (R Z4100 u62 62) u126 126),Z1379,Z1379⟩,(R u57 Z2072 57),Z2654⟩,⟨⟨Z876,Z3579,Z876,Z876⟩,Z1544,Z2240,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z450,Z2897,Z450,Z450⟩,⟨(R u6 Z1060 6),Z3792,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1754,Z2401⟩,⟨⟨Z574,Z3246,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4036,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2573⟩,⟨⟨Z769,Z3436,Z769,Z769⟩,⟨Z1395,Z4116,Z1395,Z1395⟩,(R Z2143 u58 58),Z2675⟩,⟨⟨Z907,Z3635,Z907,Z907⟩,(R u93 Z1572 93),Z2262,(R (R Z2803 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2829,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z949 u67 67),Z3689,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u94 Z1629 94),Z2298⟩,⟨⟨Z490,(R u121 Z2943 121),Z490,Z490⟩,⟨(R u7 Z1122 7),Z3833,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2475⟩,⟨⟨(R u6 Z635 6),Z3317,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1294 u30 30) u58 58),Z4058,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,(R u71 Z1988 71),Z2613⟩,⟨⟨(R u1 Z808 1),Z3505,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1422,Z4140,Z1422,Z1422⟩,(R Z2191 u59 59),Z2695⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2847,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z982,Z3724,Z982,Z982⟩,(R u65 Z1685 65),Z2336⟩,⟨⟨(R Z522 u67 67),Z3090,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1158,Z3872,Z1158,Z1158⟩,Z1834,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3352,Z686,Z686⟩,⟨Z1354,(R (R Z4075 u62 62) u126 126),Z1354,Z1354⟩,(R Z2033 u8 8),(R Z2641 u123 123)⟩,⟨⟨Z850,Z3555,Z850,Z850⟩,⟨(R u94 (R u93 Z1509 93) 94),(R (R Z4156 u62 62) u126 126),(R u94 (R u93 Z1509 93) 94),(R u94 (R u93 Z1509 93) 94)⟩,Z2228,Z2725⟩⟩,⟨⟨⟨Z425,Z2882,Z425,Z425⟩,⟨(R (R Z1028 u5 5) u29 29),Z3764,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1727,Z2386⟩,⟨⟨Z556,(R u57 Z3117 57),Z556,Z556⟩,⟨Z1198,Z4023,Z1198,Z1198⟩,Z1869,Z2545⟩,⟨⟨(R Z735 u111 111),Z3405,(R Z735 u111 111),(R Z735 u111 111)⟩,⟨Z1383,Z4104,Z1383,Z1383⟩,(R u57 Z2080 57),Z2658⟩,⟨⟨Z884,Z3615,Z884,Z884⟩,(R Z1558 u29 29),Z2250,Z2757⟩⟩,⟨⟨⟨Z459,Z2903,Z459,Z459⟩,⟨(R u6 Z1076 6),Z3806,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u3 3),Z2435⟩,⟨⟨Z578,(R (R Z3262 u111 111) u123 123),Z578,Z578⟩,⟨(R u121 Z1246 121),Z4040,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1921 6),Z2581⟩,⟨⟨Z777,Z3443,Z777,Z777⟩,⟨Z1405,Z4120,Z1405,Z1405⟩,Z2158,Z2679⟩,⟨⟨(R Z919 u3 3),Z3644,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1578,Z2266,Z2807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
