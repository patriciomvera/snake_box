import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114718439) (lf 286739) (lf 286739)) (node (lf 97318121824421) (lf 3490145) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 14698504347)) (node (node (lf 117110136348821) (lf 139104060407996) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 123710025195679)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 1008911880453079196) (lf 3178813) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472891) (lf 138554169589866) (lf 139101174472891) (lf 139101174472891)) (lf 186923151433796) (lf 136904835670185))) (node (node (node (lf 368669) (lf 16040960177) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 3178857) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 1253401) (lf 140203706269886) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 105564391079976) (lf 26941189365801) (lf 26941189365801)) (lf 12101532530700077023240) (lf 9371954918370892693662)) (node (node (lf 14832345237) (lf 3424537) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 119860189937736) (lf 136901614182553) (lf 136901614182553)) (lf 1695823) (lf 57731273482311)) (node (node (lf 93469629776035) (lf 3342661) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 188022327394326) (lf 130307900137643))) (node (node (node (lf 1204243) (lf 1071986469257216176) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 3391859) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512800755778) (lf 139103322218709)) (node (node (lf 119307817394325) (lf 141304224555201) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 119311039013001) (lf 123710025113761)) (node (node (lf 12819112095) (lf 3227943) (lf 12819112095) (lf 12819112095)) (node (lf 11584825526706189451290) (lf 139652204838996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14966972619) (lf 130857387475110)) (node (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 136903762043033) (lf 15906726117))) (node (node (node (lf 46731190509587) (lf 140754200363192) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 3391869) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 1835104) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 53330676293657) (lf 3309873) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504365) (lf 125359358771296) (lf 33539064504365) (lf 33539064504365)) (lf 14027432137) (lf 128108608659625)) (node (node (lf 127005338443943) (lf 3490135) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 1794139) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 17114718383) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 3309923) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545760) (lf 53332555817037)) (node (node (lf 1237015) (lf 210015244632158) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 4093878293) (lf 3178773) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 116561118134336) (lf 66524279021593) (lf 66524279021593)) (lf 7315628109) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3309887) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 139654889193596) (lf 139100906021037) (lf 139100906021037)) (lf 1531274456545656852) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 16040730801) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 3457387) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1663171) (lf 105181121531399715726917660)) (node (node (lf 31338296188951) (lf 141304359002305) (lf 31338296188951) (lf 31338296188951)) (node (lf 1369129474381430828) (lf 119858042454056) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 128106595147973) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3195163) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120665752) (lf 128656283091016) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7449747535) (lf 13208364209916567371814)) (node (node (lf 55528894275619) (lf 3342663) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244527) (lf 122610110881991) (lf 129758144315562))) (node (node (node (lf 1812127763) (lf 811059) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3539315) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 7969714099905612644488) (lf 17248821441) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11289668610479358230546) (lf 125356405981236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8560262138234951729288) (lf 123709890896033)) (node (node (lf 14966579355) (lf 3457321) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (lf 16040845519) (lf 57731273498665)) (node (node (lf 125906229502117) (lf 3260753) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 136903762026697) (lf 139104127639781))) (node (node (node (lf 46732801155093) (lf 2072701) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 3506557) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 2031736) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 6913024035)) (node (node (lf 88521357631641) (lf 3375413) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (lf 1761493) (lf 136904835915977)) (node (node (lf 126455515512999) (lf 3440987) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421873) (lf 1558297154291458122) (lf 61030076833839)))) (node (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 3457381) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 1252047977422446610) (lf 1720444884026638398) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442498) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3293461) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 125357211287616) (lf 106115288703129) (lf 106115288703129)) (lf 15906480331) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3522881) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 14295802005) (lf 61030076801099))) (node (node (node (lf 385055) (lf 17248919761) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 3309933) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 10330428900450345598996) (lf 17249067233) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702697) (lf 128654135607336) (lf 11879702697) (lf 11879702697)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 2080595991) (lf 3178785) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 117661971955796) (lf 33539064487963) (lf 33539064487963)) (lf 6375989319) (lf 131407277777063)) (node (node (lf 55528894341157) (lf 3457353) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 119311441764553) (lf 59930565189709))) (node (node (node (lf 10403094675) (lf 206716307046456) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 3424633) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 9298167940976811344028)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 8191210140627843104918) (lf 3244331) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637210) (lf 139652339056726) (lf 104466222637210) (lf 104466222637210)) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 1026919682631073957) (lf 3424597) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 123709622395033) (lf 139104127639725))) (node (node (node (lf 10182981059645553156114) (lf 208915598639164) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8707709976289488486564) (lf 3408255) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512367419458) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366241058964) (lf 109963645616186) (lf 103366241058964) (lf 103366241058964)) (lf 1053955576194228418) (lf 1876069)) (node (node (lf 123705863954585) (lf 3506485) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311917) (lf 136354743648356) (lf 68723839311917) (lf 68723839311917)) (lf 1794263) (lf 15638241481)) (node (node (lf 22542605918217) (lf 3277149) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 122610379350219) (lf 69826438291503)))) (node (node (node (node (lf 110512261243017) (lf 9372022478413690945710) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 3408231) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 53332555767885)) (node (node (lf 118208171532435) (lf 140754603065566) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 138551351017536) (lf 136901614280857) (lf 136901614280857)) (lf 14832738501) (lf 127558718357668)) (node (node (lf 87650737709102135901454371) (lf 3490115) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 990910679573102740) (lf 13355938164705535279146))) (node (node (node (lf 1433759) (lf 17248886961) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 3309935) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 88520954929301) (lf 141304224751841) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953460909) (lf 1474612) (lf 12953460909) (lf 12953460909)) (lf 128107132035269) (lf 123710025179345)) (node (node (lf 6375596055) (lf 3424547) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 126458065109076) (lf 32439015923739) (lf 32439015923739)) (lf 14027448519) (lf 130857454854310)) (node (node (lf 99517145063587) (lf 3195211) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719620923834398) (lf 136904298930391) (lf 68726792429645))) (node (node (node (lf 1269907) (lf 141303956185305) (lf 1269907) (lf 1269907)) (node (lf 7315365933) (lf 3539321) (lf 7315365933) (lf 7315365933)) (lf 1026932878649893058) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 3293443) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 1638472) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 3522861) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 128657491050586) (lf 1548349) (lf 1548349)) (lf 14027448525) (lf 13282196222757367775272)) (node (node (lf 1324083581899038754) (lf 3359063) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356228129) (lf 8265118743802991411352) (lf 16980484301))) (node (node (node (lf 117110136283283) (lf 139104127525053) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 3539327) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 105784551419033653416149022)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 123157785346106) (lf 35737953542169) (lf 35737953542169)) (lf 5167996997) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 3359035) (lf 123708011454621) (lf 123708011454621)) (node (lf 95507501207548606221221916) (lf 136354877866086) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1794195) (lf 128108474212521)) (node (node (lf 89464347826477860678582308) (lf 3342687) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 121510733373595) (lf 16040943847))))) (node (node (node (node (node (lf 548883) (lf 16040911055) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 3514795) (lf 101716168335525) (lf 101716168335525)) (lf 106115288670369) (lf 999920078253801626)) (node (node (lf 954848893111279762) (lf 1153060608667254972) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 2214830101) (lf 3260687) (lf 2214830101) (lf 2214830101)) (node (lf 35737953443865) (lf 138550948364346) (lf 35737953443865) (lf 35737953443865)) (lf 7315529805) (lf 13134568226422340206660)) (node (node (lf 1008911880453079192) (lf 3277117) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399665325) (lf 139653681234026) (lf 103916399665325) (lf 103916399665325)) (lf 186923151433748) (lf 9150634525732254580904))) (node (node (node (lf 630813) (lf 17248936169) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 3359083) (lf 58827831877675) (lf 58827831877675)) (lf 1614019) (lf 68725718556749)) (node (node (lf 18143619768341) (lf 141304359002361) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 109962437656616) (lf 35737416622121) (lf 35737416622121)) (lf 12101532530700077006856) (lf 9371950412022486253726)) (node (node (lf 14832607389) (lf 3490073) (lf 14832607389) (lf 14832607389)) (node (lf 864792845361676440) (lf 123158724870216) (lf 864792845361676440) (lf 864792845361676440)) (lf 5436465227) (lf 61029942616135)) (node (node (lf 1351717) (lf 3162439) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 1540282755446259734) (lf 130857723322570))) (node (node (node (lf 1543675923) (lf 1153052362329948336) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 3424627) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940565911115702338) (lf 123709890928797)) (node (node (lf 101715631349897) (lf 17249018081) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3309863) (lf 14966595743) (lf 14966595743)) (node (lf 11584834533905444192282) (lf 119861129461846) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040714443) (lf 1908841)) (node (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 123709622493385) (lf 16980484331))) (node (node (node (lf 46732801122323) (lf 140754200232120) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 3416479) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 1867876) (lf 103916265447589) (lf 103916265447589)) (lf 129206375243971) (lf 6778806307)) (node (node (lf 10625612834976808796184) (lf 3162419) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504349) (lf 126458870415456) (lf 33539064504349) (lf 33539064504349)) (lf 15101206733) (lf 16712016103)) (node (node (lf 127005338427555) (lf 3539287) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 52233044189259) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 140203773485287) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 3375461) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 68725987057755)) (node (node (lf 47830433718291) (lf 210015244632126) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 963883583378350274) (lf 140202833862815)) (node (node (lf 6241361941) (lf 3195157) (lf 6241361941) (lf 6241361941)) (node (lf 11511056563710483300376) (lf 117660629778496) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 14027432139) (lf 13134568226422339960868)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 14564368581) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 17248919785) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 3539307) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 105181121531399715324264476)) (node (node (lf 31337759301641) (lf 17249067257) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783085) (lf 123156577386536) (lf 106114751783085) (lf 106114751783085)) (lf 110514274869385) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3244315) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (lf 5302214727) (lf 13208337187768711561254)) (node (node (lf 29140078370853) (lf 3375433) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 122609976533143) (lf 130857655943338))) (node (node (node (lf 3422740499) (lf 24831082546) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 3252619) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 7969822190145161576596) (lf 9482770506747171569856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 141302345474209)) (node (node (lf 12819095703) (lf 3522857) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (lf 8781650092566125297862) (lf 66527500755017)) (node (node (lf 810742502202319010) (lf 3342673) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287689390) (lf 119311307448473) (lf 130307900350669))) (node (node (node (lf 46732801187861) (lf 68726792364093) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 3539325) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3178761) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 2064508) (lf 103366442524836) (lf 103366442524836)) (lf 129207314800843) (lf 7181459523)) (node (node (lf 106113677910173) (lf 3391797) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 139653010145376) (lf 35738221977645) (lf 35738221977645)) (lf 1794261) (lf 136904835915945)) (node (node (lf 126455515504802) (lf 3490139) (lf 126455515504802) (lf 126455515504802)) (lf 106115691421857) (lf 1558297154291458074) (lf 69826438324303)))) (node (node (node (node (lf 40134926082057) (lf 140203773485231) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 3506533) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 1720444884026638398) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3326229) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 126456722931776) (lf 136902151184565) (lf 136902151184565)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3547567) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 121510599237829) (lf 61030076801067))) (node (node (node (lf 647199) (lf 17248919729) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 3342701) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 123709890977949)) (node (node (lf 10330428896601853558792) (lf 17249067201) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953460911) (lf 136350717116456) (lf 12953460911) (lf 12953460911)) (lf 128107668906183) (lf 1585320401457250336)) (node (node (lf 4228112411) (lf 3211553) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 119860995244116) (lf 34638576115755) (lf 34638576115755)) (lf 7449731143) (lf 128108608413863)) (node (node (lf 10773132750418941878306) (lf 3490121) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705583) (lf 136903762043093) (lf 59930565189677))) (node (node (node (lf 1220755) (lf 25233924152) (lf 1220755) (lf 1220755)) (node (lf 7315267629) (lf 3449251) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 1318945) (lf 3260715) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 123159932829786) (lf 855787295844155546) (lf 855787295844155546)) (lf 1513254010252525640) (lf 66527500738601)) (node (node (lf 1368103) (lf 3473749) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 136904298930329) (lf 16980484325))) (node (node (node (lf 86321931657363) (lf 1711436585126035516) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 3441023) (lf 1433647) (lf 1433647)) (lf 12027736546106405347394) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398212802) (lf 59930430972003)) (node (node (lf 123708011454623) (lf 3522869) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311901) (lf 138553766936676) (lf 68723839311901) (lf 68723839311901)) (lf 1761475) (lf 15638241449)) (node (node (lf 57727649128487) (lf 3342685) (lf 57727649128487) (lf 57727649128487)) (lf 106115691323553) (lf 122610379350171) (lf 13503516619794991923246)))) (node (node (node (node (lf 11275534473) (lf 16040960233) (lf 11275534473) (lf 11275534473)) (node (lf 8560118005452542083208) (lf 3424615) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 68725987057749)) (node (node (lf 86871620378770) (lf 140754603065534) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 57729796874309) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3277079) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 139650862661696) (lf 106115288604825) (lf 106115288604825)) (lf 15906480325) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3178821) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 1761367) (lf 13355929156955920744490))) (node (node (node (lf 1695903) (lf 15638077617) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 3342703) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 119307280507029) (lf 141304224751809) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953460905) (lf 102266661453876) (lf 12953460905) (lf 12953460905)) (lf 128107668906181) (lf 141302345490649)) (node (node (lf 6375858207) (lf 3227941) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051498) (lf 128657088397396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 125905424130211) (lf 3244363) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 123709622509721) (lf 68726792429613))) (node (node (node (lf 1220629) (lf 141303956054201) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 3187075) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026937276696404162) (lf 53332690034767)) (node (node (lf 10404224882845128286226) (lf 3326211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 1736788) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3178801) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 136354072559706) (lf 35738222026805) (lf 35738222026805)) (lf 14027448521) (lf 15638257893)) (node (node (lf 1324114368627269666) (lf 3408215) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356162593) (lf 9150593986187843240088) (lf 16980484269))) (node (node (node (lf 99516339658901) (lf 140754468831452) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 92369177608216) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 123710025195735)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 125356808634426) (lf 66524816023605) (lf 66524816023605)) (lf 6241755211) (lf 55531981545509)) (node (node (lf 123708011454617) (lf 3391803) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 138553901154406) (lf 106115557187765) (lf 106115557187765)) (lf 981902380739608722) (lf 16712016073)) (node (node (lf 89464347826474012186542088) (lf 3375457) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171361) (lf 14967070923) (lf 17114718443))))) (node (node (node (node (node (lf 548899) (lf 16040911023) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 3228003) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 1810525)) (node (node (lf 954862087250813074) (lf 2089087) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 140202833862871)) (node (node (lf 4093911069) (lf 3293455) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023593) (lf 139650460008506) (lf 66524816023593) (lf 66524816023593)) (lf 6241755205) (lf 13134568226422340206628)) (node (node (lf 1008911880453062808) (lf 3162431) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399665309) (lf 138555109113976) (lf 103916399665309) (lf 103916399665309)) (lf 186922681532436) (lf 1925227))) (node (node (node (lf 630829) (lf 16040927441) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 3391851) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 68725718556701)) (node (node (lf 31337759301653) (lf 17249067261) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3522841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120764072) (lf 125357748158536) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 29139809902627) (lf 3211591) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 1540282755446259734) (lf 130857723322538))) (node (node (node (lf 1812111379) (lf 1153052362061512880) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 3473779) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 119309428072601) (lf 17249018049) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 10671579287) (lf 3375401) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 123159664394326) (lf 105016045559979) (lf 105016045559979)) (lf 14966972615) (lf 66527500755045)) (node (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 136904298930389) (lf 15906726093))) (node (node (node (lf 29139004497941) (lf 136904768684216) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 3441021) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 1884262) (lf 103916265447573) (lf 103916265447573)) (lf 129207314784459) (lf 7181492323)) (node (node (lf 10625756950164884652056) (lf 3195187) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860085) (lf 128657893703776) (lf 68723570860085) (lf 68723570860085)) (lf 15101206729) (lf 15638257865)) (node (node (lf 95668787273890) (lf 3359067) (lf 95668787273890) (lf 95668787273890)) (lf 11806208974138999439392) (lf 52233044189211) (lf 69826438324327)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 3391845) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933327044768) (lf 53332555816989)) (node (node (lf 47830836387863) (lf 210015244501054) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278210) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3227925) (lf 6241624093) (lf 6241624093)) (node (lf 11511308769138242289688) (lf 119859653066816) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 13758980293) (lf 130307766132933)) (node (node (lf 3422855203) (lf 3408193) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 14564368533) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 15906709713) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 3178861) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 18143619751945) (lf 141304358969569) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702701) (lf 125355600674856) (lf 11879702701) (lf 11879702701)) (lf 119311039013063) (lf 1585320401457348688)) (node (node (lf 4228128799) (lf 3277083) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399019) (lf 138551887888456) (lf 34638710399019) (lf 34638710399019)) (lf 6375989323) (lf 13208364209916567142438)) (node (node (lf 55528357437477) (lf 3408201) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 999917878962077846) (lf 1941613))) (node (node (node (lf 3422773267) (lf 2039929) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 3375481) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 9298167940976811344076)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579221) (lf 128654940913716) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443753096) (lf 123709622460577)) (node (node (lf 14966579351) (lf 3162411) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 1712209) (lf 66527500754985)) (node (node (lf 1026915284316102818) (lf 3375445) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019871287689374) (lf 136903762026649) (lf 130307900350637))) (node (node (node (lf 10182836931263069331474) (lf 208915598770268) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218149) (lf 3359103) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3211529) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524820) (lf 2080894) (lf 103366442524820) (lf 103366442524820)) (lf 129207314768067) (lf 7181459491)) (node (node (lf 123705863954589) (lf 3424565) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977629) (lf 126459138850916) (lf 35738221977629) (lf 35738221977629)) (lf 1745091) (lf 128108608430249)) (node (node (lf 1384489) (lf 3178845) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 1558296054712582170) (lf 69826438324271)))) (node (node (node (node (lf 145138219417609) (lf 140203773452495) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 3539301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 118207768879251) (lf 141304358756543) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3162391) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 128655746220096) (lf 101716973658265) (lf 101716973658265)) (lf 14832771277) (lf 129757943210180)) (node (node (lf 3422904355) (lf 3391811) (lf 3422904355) (lf 3422904355)) (lf 139101174472861) (lf 119311307415701) (lf 13355938164705535475786))) (node (node (node (lf 647215) (lf 15906513073) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 3162479) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 10330428900450345598984) (lf 141304358772929) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 1585320401323032608)) (node (node (lf 6375596059) (lf 3277089) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 123159530176596) (lf 34638576115739) (lf 34638576115739)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 10773348923201055662114) (lf 3539273) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705567) (lf 119311441764505) (lf 68726792478797))) (node (node (node (lf 10403111059) (lf 206716307046456) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 3473785) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 50031738724379) (lf 3227907) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 1523770) (lf 33538930286613) (lf 33538930286613)) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 35736342749213) (lf 3309867) (lf 35736342749213) (lf 35736342749213)) (node (lf 103366643761306) (lf 125358956118106) (lf 103366643761306) (lf 103366643761306)) (lf 1513262256791076940) (lf 57731139051561)) (node (node (lf 56627600613411) (lf 3490133) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260921) (lf 136903761928345) (lf 15906676941))) (node (node (node (lf 99516071190675) (lf 1711436585126035516) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 3473791) (lf 3288719403) (lf 3288719403)) (lf 12027736550504854511682) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 57731139264549)) (node (node (lf 106113677893785) (lf 3178809) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (lf 1761427) (lf 136904835899593)) (node (node (lf 57727649128485) (lf 3277151) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744817) (lf 14832853195) (lf 13503584176538449985582)))) (node (node (node (node (lf 13423018121) (lf 17248936173) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034123400) (lf 3457383) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11880144576919061954627) (lf 53332555767837)) (node (node (lf 117657945956498) (lf 140754602934462) (lf 117657945956498) (lf 117657945956498)) (node (lf 8781505959783715651750) (lf 1376296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023300) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3326231) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (lf 15906611405) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 188022797295686) (lf 13355938164155175485482))) (node (node (node (lf 1695919) (lf 1153052362330144976) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 3482023) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 119307817394327) (lf 17249050849) (lf 119307817394327) (lf 119307817394327)) (node (lf 864788446912544936) (lf 105565196386356) (lf 864788446912544936) (lf 864788446912544936)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3309861) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051482) (lf 136353669906516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040730831) (lf 127558852591782)) (node (node (lf 99517413499043) (lf 3260747) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 136903762043081) (lf 13429720636300764741676))) (node (node (node (lf 29138736029715) (lf 136904835801273) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 3219847) (lf 11879686315) (lf 11879686315)) (lf 1026937276964839618) (lf 69825498701915)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 1753174) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416455883) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3211569) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026797) (lf 138553095848026) (lf 35738222026797) (lf 35738222026797)) (lf 15101206735) (lf 136904835916005)) (node (node (lf 96218610196643) (lf 3424599) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010401) (lf 9150562459341049888920) (lf 139104127590605))) (node (node (node (lf 117108525703317) (lf 140754468831420) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 123710025195727)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 126456320278586) (lf 31339638497305) (lf 31339638497305)) (lf 7315497035) (lf 59930430971973)) (node (node (lf 864779649745649816) (lf 3440955) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187757) (lf 139653412798566) (lf 106115557187757) (lf 106115557187757)) (lf 1744981) (lf 16712016041)) (node (node (lf 89464347826477860678582280) (lf 3408225) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557105825) (lf 14967070875) (lf 16040943823))))) (node (node (node (node (node (lf 141841429446674) (lf 17114718415) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222823) (lf 3260771) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 53332555817045)) (node (node (lf 954862087519248530) (lf 69826438225983) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 6241394717) (lf 3326223) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (lf 7315497029) (lf 13134550210374361710628)) (node (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 139654620758136) (lf 139100906021045) (lf 139100906021045)) (lf 1531274456545656852) (lf 61030211084387))) (node (node (node (lf 147339658756124) (lf 16040927409) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831861283) (lf 3441003) (lf 58827831861283) (lf 58827831861283)) (lf 1630403) (lf 105180088500219139439820828)) (node (node (lf 18143619768329) (lf 141304359002337) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369121227842879528) (lf 117659019165736) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 1302559) (lf 3162395) (lf 1302559) (lf 1302559)) (node (lf 1116994424494424216) (lf 126457259802696) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6376005711) (lf 13208364209916567371846)) (node (node (lf 55528088969251) (lf 3227975) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 14564384967) (lf 1071986469458493610))) (node (node (node (lf 3422724115) (lf 1153051262549885104) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 3506547) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 141303956119745) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 123157382692916) (lf 3959840787) (lf 3959840787)) (lf 8560226109437932765320) (lf 123709890961569)) (node (node (lf 12819095707) (lf 3408169) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 125358687682646) (lf 105016045559963) (lf 105016045559963)) (lf 16040714439) (lf 57731273498697)) (node (node (lf 125906229469349) (lf 3244369) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 123709622493337) (lf 15906726061))) (node (node (node (lf 46731190542357) (lf 1153058409375531192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 3473789) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 1917034) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 10625756967207516225564) (lf 3227955) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 136354475212896) (lf 68723570860077) (lf 68723570860077)) (lf 1008921229322191048) (lf 15638257833)) (node (node (lf 126455112851618) (lf 3391835) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421881) (lf 52232909840411) (lf 61030076833871)))) (node (node (node (node (lf 13020446866) (lf 131407411994799) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160357) (lf 3424613) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 51133398294605)) (node (node (lf 1252017190694215698) (lf 1720444884026638398) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 1035945575462789314) (lf 140202699612375)) (node (node (lf 85837127663781805736280084) (lf 3277077) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703145) (lf 123158187999296) (lf 106115288703145) (lf 106115288703145)) (lf 14832738507) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3440961) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 14832803989) (lf 59930565173291))) (node (node (node (lf 13691617436) (lf 15906709681) (lf 13691617436) (lf 13691617436)) (node (lf 129204361732267) (lf 3195245) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 31338296188949) (lf 141304358969537) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783081) (lf 126455112319016) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 1585320401457348640)) (node (node (lf 6375612447) (lf 3490077) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 139651399532616) (lf 34638710399003) (lf 34638710399003)) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 55528894308389) (lf 3424585) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 123709622509781) (lf 68726792478821))) (node (node (node (lf 10134659219) (lf 25233924200) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 3408249) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 136351522422836) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 141302345441441)) (node (node (lf 14966841503) (lf 3195179) (lf 14966841503) (lf 14966841503)) (node (lf 104466222637226) (lf 138552827412566) (lf 104466222637226) (lf 104466222637226)) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 1026919682631049378) (lf 3391829) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287591070) (lf 136904298930377) (lf 139104127639757))) (node (node (node (lf 10182981046451145187346) (lf 208915598770236) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167217803412) (lf 105565599039546) (lf 101167217803412) (lf 101167217803412)) (lf 981897982156300482) (lf 106993846205060452603936802)) (node (node (lf 106113677910169) (lf 3473717) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311925) (lf 128658162139236) (lf 68723839311925) (lf 68723839311925)) (lf 1745043) (lf 16712016101)) (node (node (lf 26940786663461) (lf 3195229) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 1558297154224209946) (lf 69826438291535)))) (node (node (node (node (lf 145140366901257) (lf 140203773452463) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123428) (lf 3359079) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 118208171548823) (lf 140203773386943) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 57729796874311) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 136352327729216) (lf 136901614280873) (lf 136901614280873)) (lf 15906513101) (lf 129757943210148)) (node (node (lf 6644129827) (lf 3457347) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 121510330671253) (lf 13355938164705535475754))) (node (node (node (lf 148439304618014) (lf 17248886993) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082649251) (lf 3285391) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 10330428900450345582600) (lf 17249050873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879686313) (lf 139649252048936) (lf 11879686313) (lf 11879686313)) (lf 119311039013061) (lf 141302345490653)) (node (node (lf 4228112407) (lf 3293473) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 125358553464916) (lf 34638576050203) (lf 34638576050203)) (lf 14027448523) (lf 130857454854342)) (node (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (lf 11732417495893935505438) (lf 123709622509769) (lf 68726792478765))) (node (node (node (lf 1237139) (lf 206716307046456) (lf 1237139) (lf 1237139)) (node (lf 7315234853) (lf 3506553) (lf 7315234853) (lf 7315234853)) (lf 954875284611965122) (lf 1826911)) (node (node (lf 50031738740763) (lf 3260675) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 1572928) (lf 33538661720085) (lf 33538661720085)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3326251) (lf 35736342749209) (lf 35736342749209)) (node (lf 104466155389082) (lf 126458467762266) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001) (lf 66527500509225)) (node (node (lf 56628003282983) (lf 3539285) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 9150593986187843240136) (lf 15906676909))) (node (node (node (lf 99516339626131) (lf 141304224653501) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 3506559) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 69825364418591)) (node (node (lf 981886983818403986) (lf 3260685) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542185) (lf 119859250413626) (lf 35737953542185) (lf 35737953542185)) (lf 5436448843) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 3227961) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570810909) (lf 128658296356966) (lf 68723570810909) (lf 68723570810909)) (lf 1794243) (lf 136904835899561)) (node (node (lf 89462576903014139050622984) (lf 3318163) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744801) (lf 14832853147) (lf 13503584176538181550126)))) (node (node (node (node (lf 13423149193) (lf 16040960209) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034107016) (lf 3506535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 117658348609682) (lf 1153061708313116862) (lf 117658348609682) (lf 117658348609682)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 12101532526851584983048) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3408153) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184537) (lf 117661166649416) (lf 136902151184537) (lf 136902151184537)) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 11476983971) (lf 3227973) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 188022797295638) (lf 131407546245323))) (node (node (node (lf 13825851550) (lf 1153052362330144944) (lf 13825851550) (lf 13825851550)) (node (lf 837765199746654370) (lf 3359091) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 123709890928845)) (node (node (lf 119309428007063) (lf 17249050817) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 128107668971721) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455803985946) (lf 138552693194836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 125905692565667) (lf 3293515) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 119311441666201) (lf 13429788191944845393964))) (node (node (node (lf 46730922074131) (lf 140754200363224) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 3375485) (lf 11611234469) (lf 11611234469)) (lf 1026937276964864197) (lf 53332690034719)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 1785946) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509478091) (lf 7181475939)) (node (node (lf 53330676293661) (lf 3260721) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 139652607492186) (lf 68723839311931) (lf 68723839311931)) (lf 123709085556937) (lf 128108608659657)) (node (node (lf 127004935774371) (lf 3473751) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568176) (lf 9150593986187843141784) (lf 139104127590573))) (node (node (node (lf 117110136316053) (lf 140754468700348) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 1245208) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 140202833862875)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 128655343566906) (lf 66524279119913) (lf 66524279119913)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 1008894837821505688) (lf 3522875) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187741) (lf 136355146301546) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293) (lf 15638012073)) (node (node (lf 89464347826477860678565896) (lf 3440993) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728433) (lf 122610245001371) (lf 16040943791))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20140f187389b5b36b46d8c6450fba21ea6d6ccbf1b5936be0bc86470da936b643d887d0c8e32226d5cc0509dd357e2448d5e9b53147401786470fc1369e28c84569b4b00342438da38e6e368639e880503c9367e6ce8b230b722c7a6cec5bd0b9e2d126cdc51908b9366640288449b2f2cbc3aa8b749b27363c3ee87df1b2536566c787db0fb2364e5ea802f1b230e5443f4d8f90f621f41c98bd49b1b0bf46c5c013016d36265a885b31681361e6c28b270eaa2aba6c2c7470e922a8a5eac63d17a9360e2a1853710893606403855b108935fe18d817b019d35f62e886d89af70e441764d7988fe1cda4b5c2b307a1251e4a3896a9833201460c4d778eca1ce266ec11d0a3a33726bac2bb080d35ce17d88529ae32fe44274d6f908e35b6147883c9ad7293c4274d698372359e0ee821a9acb29cc6b1ccd7109d358651e89b09abf200c39b4d5d8f5a1c526adc7671081356632c86ae9aaf114c2cc4d5598ee293a6a9c9d511cb21444728a569aa309ac0174d4f8632218a6a6c31910c123a647489d90b39352e4368d4998ce297a6a3c7fb181d3516532886c9a8723a45368cfe928f298c4a34d4186de318269fc66319fe34f6625859c93bb294c4ee4d3b97ca167269cca6f13b134de6198a0a9a6b00dc1db8903146e261a699c1c70ee61c5a698c7db072e21f2693c399072e349a697c46b0e4d34b60e387730f821c5a695c91514b624c2673c52719cd34a61878c9c9a4f1f640174d2586f60baa691c30f057610124fcc9f9120f00dc46e89069a430d9419e4d1f942e29bc4d549cf939e298c4fe4d1d8fde222268dc3871101346607883569a2f1f540174d15872221fa4a5c8e71295344e6338a0a9a2334144384d0f990630ba686c4530e29342e3ec88469a131f544234d078fb23372682cba312d9340e5d189d09a031b743954cff8cc6223267ec547108933ee34b8cf9902a226267bc4810e6d33d663389fa99e7338c48f4c919136324444e4cf1852e00fa677c8e113fd2f6e5ed8a6c99db1d8c42f4ceb99c62632674c6670d66339e294888899cb0c4c4314ce394c625aa670c74b10a9337e4d68a0d94c6283266ec7db005d336e52b89239406248a66cc77b10bd1cbe3f2872e99af2384528492794b6249a66aca5114a6263a669c78118e9334644685351115333e01b80dd11fe24a652e8928999b16742998888999723a4536888c99930aec2064cc7900e15744214cc588aa00ba4a4c35f10e1238e47189489987212c660c96914de28fa65fc7df005d32f63b58cbb863a218265cc801113532de324887a996b21c4659ca4f1963298c53048df91be29844384caf8b72231c42f4cad98ce25a2655c5b310c912be2dc88ad0d0a1b642d685730a72217c257848c99530c4c4304ca78b7a217a652c3bf175d328e46f8a18994319744464c9f870e21f264ec2bb081d326e1ad833a9933239c4b94c978576087264ac5b91871324e1c5888099231a64647c809007d32364b588df1917293c4294c89872600ba643c8e513a9321645d886299071614640ca11147a274a63fc58518fb0b7463dc9d518f3280c4b84c7794c6273a63ac31710c931ce5f5896e98e322f4637c7d310f931b61878c6b838e085a634ca4d18cf29bc5364c658e4e318e6198a4c98c3182c4384c5f88d21c9a62ec9b1147a295262dca6d11d2316652688529283292c4a04c57867625e6474897898ab22a443d4c538ee2114c2664c518eba217a4d9c8e51365313e3e4887c989b11bc2ce85350e4d312e4ee8a5314e531261898c47918a2182622c901134f292c4d34c438dca212a620c66b08de167261fc8e9187b293442a4c3b90aa2fde5fb896a9873230c42f4c3791520e4443e4953946e254a61ac2bf06ca0b62619ca6f142d30c628c802e985f10ec3834c2d8dba1c12615c8ad0ba6218a614c2f1184f0e3c1c6802e980b143c6024c25936e296c4cd4c238e321c5c28d87d7005d308638c87170a36115a60fc5471821307611e87aa9837077c3b5873c9833200c01f4c178ff21eaa60ac6df0f5e1e52609c6df0f5e2eb43ca8a5f144729bc5114c11853600fa607c8ab1131303636f879c98171444131802e98131f6443d4c07846e0d5a602c51110f5300e116835298030f1c1e2803e97ff229444e4bfd914a2fee403889897f328345fbca63149d2fd651e8a1c97532ea40034bf380b6160a5f8c3c70d3222825f7c18502a12fb6452889a97d7238c5084be9887616025f3ca8d0baa2c8a5f2cbdb13b12f8e3e187a297c31a54349803e97bf23440034bdd91be273c2c14bdb91d227325dbc00703622eda5ecc57917af15dc0074bd58c7600ba5e9c38b0f9d2f461c58389005d2f3e3d287ab04de14440174bcd914a21f25e5c7c311012f263fd87a4978f068c0d04bc5914a21ea5e1c8ff1783009c5dfc8d311e523364668006977b13b43d44bbb80d62ee60038bb7804e233452d88f0976b296c4664bb1976223f25d9c9b71763296c4e147cf8fa21f3c0174baf86f60d425d6c36f10dd2eae21d8b22975300dc4688a5d11fd2e9e47f8036974b21b45d1c8e114c92e8651f8a6f14992e7e21087a2973b15cc2bac575001d2e6e0ef873c9733114c5cbc1c70e312e3e5c78b8c972b0bec56b4b8f971e071c5c9cad717230c1454e4b8f85ea0bac5c6cad705f62ae25c5c113005d) (ReplayFast.packedGroup 6 0x193a741c97302463b8c404880705960e6c7418699007d3b2e21d8ebe9d0722ac4038809113a367e1e1803e92e722ac7718807101228742cd8bc50fa6206c430885f05ea17042dc857112e5287615f8eca92e721344348a1d0ff620041ac89731b3e2db45478b6f00d21b944258cc199820b6a6cfc80106b210ec6cf8b5716c62a4430380691d061602769c81f1da53b8e455889911361a1434b86991d9e3b8c42f85bd07920a34772c83f108a1f642b34ee39156226c44c86970d323b3c34287430ec61dbc3bd877d1daa0d641e4828d10861eb43e185691dbe3b8615f8ad49dbf2b8c76dcca31db23b6c76ec2f715ad3b6e6398b391c722c9a76ccca315462a9476bc43b10961c0c5f58a449dab20b4769c5670a2a21ea767c3c1007d3b2e56a8ec5807e3004761c6991139367e4528bc51036218417a885f0f5a20043fd8ca306b225cc3a3843b0e06284451e896f05b601a453f4973978a1f641ac8809100e1fec6cf8a851a0e01a408a82db1d9625cc59089930c0e275c2c14a1d9d86287456d8bc51d8a206c42f85b315b931ce0d78c731c913b162b48b4c943b20043fd8ec51946202440387e3143a2cec59c803f178a049c3d687d91a0e03e41c5811515e60afc7658ed316653b2e5f08ec78c0610a42784a1d90021fec651856b1439328e36e86df16ed28763f188010ff6201c5e28ec710123b542cc856d0ade2b9476b85c50b9209bc3d68d070716090c50e8af71d960afc23587471096328c3934a1d943a3b4423587471d3e19647678af8943b291451e8a11143a3b6439481d3001e2f1c6164ed98e8e2b6276bc7ad16fe2d6c01f8d07024e03e41c58b01057e3b4e4258a45148228f45318a2913b61e543cb8c4109a2088c7694ed58fc61fec4038bc510361eb476188090856341c07c838b0b16217c5bf8b5b160200fc15f81271096291451e8a1114521c243ca87970362134c2688ed3844a255a47eca5b11f93b465788ecf857e212a639cc7305b13b3621084f09d972d6c2e48b209d931c9c69b87029d8f047c6834ec59d861fec4008b7116da2dbc59b86e5178a206c683885f071616cc2e485c515f62d1c5928b61057e11ac7628e2d909638b42ce4ec58cb215ac5aa4ec3914a22ac5c24a3594b628d2722c037011e240c51b891a93b327645378e449d830afc16c4ebf8b0232043834ebd9146226275dc8ab10bd3ae63d7886c9d6f340c2c049d194a6274275ac80b1131283e5298a0e9243294c4904eab9d5629d2759c8af10c53ac64628cec9d5f231467249af94a626ba756c1050d5d3aae5fa87269d531f8c3d24ea782c21ad2752c8a51d47200444c4ea188d63a7e2ce87271d3b2fd44ef4c3f8e4e285e61f8a169d3731a44444a6d94da223274ccd6511113a5e71d88889d2b077c39c4e9399662142748c359196926c652a8013147a26c424f4e8f8fc6222a746c4610b393a2e4278e899aaa1602743c7711a193a160e387610e313a0e4ea8c7998f20b6a740c42b0b0139fe1d6888a9cfb0024006857a9cf71dc44234e798dbe1c12480c901006d39de23585a098cb31944274e759966213a739c75b0e2929b661f8a6c9ce31f4c5e64e6f8fc6210a736c3a7080939ae67a86ae94a305843578a5110ad28065018a009cc339843574e698f5a1c5a733c36510e139963a5884e9cc737344364e619a7227ea5dac007176a24c272fc7e30f5a210a72ec07f01a1396e6a488709cb321b472bcd49111139563578e5390e2394665889fc9c9f1b943934e4d81a617aa1ebc3d70d5d392e192807f065139260d78c2c9c8f17046a74e45949a213a721c7ad0e05311662280369c8312043b485bd099538fe2de88649c7b05843574ca39946290271dca731437294c50d4e39835e0b646398c2e9c6f29dc64385809c6b01a4719cdcf10a938c618388529c5f11844744e2d93b6298c5204e2b88d638a621d8be58b3a2f942c04cef860e058442986af14a333bc5284e2786b221c269dcd3b0b0538960d782e09c470c2470f4e219a72293270fc75710a9239647289e09c3b1f8c4204e1b8c0a1ab270cc7e31131385e3a88d71185d385618b88609c2705643594e11949e2152707cd710e0938365fc87049c171d145d0c84b17422152704c63110fd381e64682e093230f84473c8e7132138163f287269c07198c4444ba39746283a700c745109d37fe3a1884e9bfb1f943944dfb8ea6213a6fcc4390e0537de2178463093d37d645e887a9be722f44414df18f5e21ba6f7c6df0f6210f43814bdf8ec622dc43048d194ba2342469c8d3086a2f7a5e1c15f12af2f0c01b48dd92ae135c46e89c09bdb1e743cb84fd09ad37ae3d78bac9bd3019416d4de780d216126f2c2fb057e0d6c16c48f191e2009a6f1c6570dad378618088529bbf0dbc17d8ddd9b9a21c25d2cba514a1376e03485829bb31d446ebc43b0e05375614082289ba70b0c46648cf99061c0a466c8cf11993746235859c9b9f295c64385829b9b2994470c8e114a2214a6e5c36f10e1372603482da9b8f10ec6e2c7031b8732042c04dc1806e1fcc48289f7147136fe11182270bd617a406a80d91b7b13542688bb89b7731cc38249b794b626da1cfc4210a1a11721cec39f00520e7265bc8bf1b7232243ec8cb69b7321fc43e8db78c96341a684c5631a1132261ca8c889b6b145c28987149b67)) (q (ReplayFast.packedGroup 6 0x296c4a6491594b624524b3ca5312cd0666529819893cb298c769492f94c624ba4f0ca6313cd25ee531897a92cb29bc4b2499394de279212dc99304b525fe4c9897e924b264c492490594062412087ca03021d266650189ea932f280c4f0441d947a1072425ca4910952656523884a92cf290c4254965947e212a4b1ca4510951bbe50386ee92b32814377493994121bba20ec997083924be4ca841c920b266420e42c992ca0b22481c963059123ee4b382c884b7256412d419992720662087c92f021d00de482803691ef240c01b402791f6009a47ac8f5004d236e47b8026800f236c00348d991b2001a46bc8d7000d235646a80069f5f1b7c76b4e398eaa38e2764c6dd1d9132463a38c909f5b214c5b34e35860238d27d5c8bf1b293b9636e8ee48e5f1b943974f4186423d027d4c75f07993e9e3bb8cba9e6b0c8479a4e498e9239226d7c8c11b5d38fe3ba8e3e9e7b097c79e4fa591763d0a7d1c3131a493c761878f1c9d9b14347664fa18eee21927cfc1b9038609027cec16105f20f827cdc1230caa3e6601683a49f1b22fc7c64f978032033a7cac01d043a087c7c9c19b03d53e46244874098871b5c368817b0bb929065318a4118853e3e3e1887c9f1b0e047c5ccdd081d3e260ba840e9f0f152429d88449f0b20fc29e88469f0713ac2a54cf599ea1aca514ca3d14513e0624085b709853dfe7ba88529efb00640684f7b98b6380a7adc2d912db294c4b64a2594c6289247fc111081123ce7af87eb006e23fc52e88f31eb61edc3da80269ef3114438e4f778f961e8c28687149eeb29845274f7382920d427b8c5630dad3dbe02e80b099bb21f466e887e9edb1f143e3802e9ed708d41a74f69821621c247ec8fd006d3d9e26f87a29ecb098c1204e4f88d6393a7b1c54d0d653d8625084a30822110a7afc6211ebb0ddc4384f5b90de21b41bb83750c3e009a7acc66911193d5e032837705b53c86790871c9eab042c16d4f53833a0d3a47cc02713ee23e27a8c66d0b393d3e3058b329e9b1b344234517907e145c4224f4b828610327a4ccb113b53d1e0bc840a9e8b1b7459b48d191a2001a5dfc027177e25724cfca4b133d26764e28a5d13393d0e1c0887c9e831e042ea88669e7f014408980869e7b06740e74f3b8032031a79cc19f069d3cde3f184610e6d3cd600c85d5019d3cce305886c9e63068c0e9821694c3298c530886e9e5f17544324f2d84be0d3a795c7e511113ca62a98bb1976200da793c65d1d313c9611e834e9e471e044324f2183460b6278fc4490e293c760e38d249e3704f4088817e9e3305cc78bc0ef02a13c563bb88609e2723242b288449e23114438a4f0f86ae0d3c08a8bce9a2f1f5c68b49a394b6268a786c88b1e170eb456b4f098c0a18dc357865915890f3623f873c87970f3401c83ca9e0f1d2c235884f1c42168a756ca6513fe188475688709e0b19dc4464f0390923aac4454f01891614e42a388409dff0a541204efd8c9619240174ef78c8a191c0174ef58cc21acc292859c9ddb00ac016839a9dcb1d144288c630e553b5617782eb023e020a6e3caff06be2c52660c5170acd324636e8dc692e71df470a44af998222ac64888ab1d06330477689730ae212bc404828d11321a147728efb1daa210c3e187431572341c1cc887f1b72181477a8ada9da729044254cdf892a1ab2257ccc11dda22ac741803f0d320f0c0a0814b113212bc7698573091a16b42e08cdf1dee3bee3b78ae29def22ac4b98efb10c20c8c77b87d315c53bee3be8861062e2b2477ccb9d0fa63bce0dd871699bf22ac4b98cdf0efa3b6e43083171571337e660803f0d323bb40a588ab1d0615cc24685ad0b8215a40a084af0786300456d88ab1d063bb42b88cc1007e1a6444c8d4719be3b6c6c381e919463b4c77c881b179a048c327802d173a090c77981a09df3361c455886106463bd477bcbcd108e0e5c15e4ef5994621e43ec864f02420bc4779c1a31de33afc771c43b15b1337e4558cde9db722ac3028cdf978a21fc40d88611a4e0c8a508ccdf093d25ce66088ab19223bb47718a11198222ac7418c011db625cc2d985c110fe2f3430287d316da2dbc57d8b37151e1b9415f8eef80d227542c14eed998222ac4008ea519da1d8c44d86990b523bae678873e9dc7330445587c30ff62f3444d8c011dc5284666088ab142216cc7688eda942333044558e8314221eb45e68ed112e527564ea884b1406291a508ccc111562844768cec518f320241e2889a942322ac7418edb12e628442e0887f0efa181443082f5063a31e2660c69717f931e67708ca315b63b44660843b0e8e160457e8a9116262754034835b18f13b466518ee11b8a10ec660caf1160e2a141ad806919823b4276cc2b110122112508cedb0b6622ac7418973179a1f4c3e187ad10fe181450888011d4a1d8c2d48736943b0a5c0f24a119b0e3b6476f889d17fa287401f8d870786284276cc8091db2226a76fc6990d2e00fa76dc8ab1d0625cc5e687d30f861eb443f860519da217c3a1877d1036226444d86970d3236e401f8ed987823b8476f8a1199463b6476d81af0e0a284451e89d31dce0d6c774cb0917d22c1a773caf317d22bc276fcafb16220d6c15f8ede9d0716f466c49738ae225cc09188ab1dc6201c40488011d0600b401f8699113a05040a584af0ad2) (ReplayFast.packedGroup 6 0x2a72485cfe7202640447e7888d14e629c453b89d113ba335c500902b206640f481f859d0b3e40bc552890b167940be4f086070b0617a42c086af0206010c20b84f9087640ba81fcb4d12162a9a81ecb7112162ab2817d02f205a2a6c81dc2bf13c940ce5548b5b1217242c429502b95562d9c4858faca0273f9c57c8af3160a2bec55d8af715ea181c446903314e631dc4f089dd1dce16042c185eb0bd2124c21a806b00c640da808cfe720222d0459b8aa516662cc45608b3f111a06bc65682bf14e629c45848a0f13ba259c4f086dd0dc21b8c36f8b3b205218144ddc5eb0bd2036446a89bb20561672808cfe720222d1c5a88aa716862b0c5a2888d035e181c8098a70a04f0c7c431501195be40445b08ac916ea181c15f888d14e629c453b89d113ba259c4f08a010b02160c2ce84190bd21ab427c849500c6409a808d01115a62a6c563888d0c0e29cc5388a7713a227744f08a010b02160c2ce859f0bd21abc21d843d086a040c021902ea02340444468b6b1a562ada808c2bf14e629c44e889dd12ce27842ce90110c0e17a42959014a0232da455581af2021406e44e8fe720362be45798b0515f62aec57b8af50c0e40cc63b89e11dce16042c185eb0bd2124c21a806b00c640dc4cb8d3914ee27ec44688890d5e04b4297828720733fd406d50378b3a167c816813113ca036c160903591aa24aa819caf315f22bdc30389db13fa29c42ce859f0d5a1abc44688890a4a04ac143890711ee272c49690310bd627a44e88ee70b02124c21e8552a06304ac02480fb01b5406e80d8ab8a05f2834295902d13ca0b1446a9017137623d43a484d90f6627da816c6dd0dc6405a80dd01b15b540ae295901709b21d5421c84fd0e1540a643d887f072a1f3a80dd01b15c5409e29590258882266c4d188cd0dd211ca811c3b3075a3fda810c3b31c89406e56f901b1539407e4f28a70a0373f9c56e8d2b15c1404615f8a0d18ee338c4f286dd0dc21b8c5b1901b05ea21843a18769164610ec808501b857e0b74760806b00c60d641b088d510fe23d4302900a9a570afc303901b13b627f42ce859f0d5a1abc292812b203e0bdc17e8d2b0bd627a44e8901512cd34ae09580d501b2058c695808ea03f14940d7901f0dc21b8c80a89cd13ae264c64c85eb0bd23b0406a80d909ee3ff280ac6e30dc21b742c085830876018c80a501f835e0afc4b38995109627a46438c990bd617a42c18a3d1d82035427b806906c240760b188db1269406e30382bf18ee338c4f089e50b02160c51e85eb0bd21b7437086e30dbe10ec21e806b00d2018c06b90170b3a34e44fd86ad0d5e148c80cc16309b226f449a50178a56405623980071351404e15f8c7713ca403c2c086dd05ea10ec5a48b1f0ed22182808c70b0b021eb4302887aa01f0afc63b8ce313ca0b7476086e10dc601ac0318361119a23c4806c619201710f42c0500989b2401e46a89baa00b1b744f250038cb22bd27f6ca4f1fd9400659a8b330cb22cc27ffca8d1fee2a2a7e7cfe7170e2dd45b58ab7160a3f3c5a08b5f15a606bc427860705fe0afc5278e8b18ee338c4f089e5087a10d42c182d90bd61b8c02280fd1ffb0d845dc4ffb919a035c7fcc93102c53fde30386ad0d5e339c47b893502c603ec08185eb0b0627444f44cad875a28f4656888c9feb24a45d34ff3872a341a485c2ff15822b1c5648ac50ea6181c4278f27149e293452b8c7713c234e46338a010bd6223406b83b315822b1c5628ac30c0e16742c186af0bd6167c2998103008a028c5d3890b00d93fc63578ce90c32255a7f7cfef060a0bec54d4fef95420bfc55e4fed90a63fae54e82ff157128f61ad8a3c9fcf3f9c7f48b530cda2d127f4c65d0cc62d0a7f3cb6b16a219645af4fe596ce182c5ad4fe38a7615142654fe186be0f7a7efc23d1e1d3f7625b84bb10813f6e6598df09fb302041c782ec9faf2a741848a7e9fab2b9c3d78ae29fa70c2400981fe9fa32dac3058b5e9f9f2dd43a98ab69f9b345c0178fcb88aa1c6a7e4c295053206827e3c1e30e813f1611e8f6d0f493f0e7b687a29f8300f42a087ab141208fa7dfc7650e6d29463a98a509f7b15142484dfd8dca37f27ddcad51f733c2c4464fb59f6a3ede5c187af16e93ed65c18fb116e93ece65187af0e053ec636f87028d3f00e4350469b8d3e00ec34d4ed3904620ac3d14dad889e1312639c447098929be0a6809e94c72a741818a7e94bb2d843058b5494b72b8c5238ab89407280c436886f06ca2b1c3058ac494a709743d24a4b80fe032a524c71b140b06745024a47835e30d2522c2ef05da09ac0e64a03940621b2521c5c9147f1da44324a3d857e0bdc51bc1af05b128be3ba886494131e8c13187aa940f058418183e4940b097c0e54a0395f2182c57b49f7835a30b24f7c74918e5262e4608dac804f262c01340079316001a48ec98b1239244e4c58912806f27dc01b48d993ee23624dfc9f7137d24de4fb8936922327dc48846ef946e1bba47bca3711ed236e51b88da91af28dc46b49c9946e27224deca371379257e51b895e92b3292c4ac48fb949623ea46aca4b11a925de52589769277292c49d491994962462486ca4b121923be52588ee8593297416449eb94ba28ba4f3ca5d13dd26e652e89b8929f29744a7490b94ba242a481ca5b1205261652d8984929b))) (q (q (ReplayFast.packedGroup 6 0x123c82b846b0e9e16744ef89971ac229dc24e88890a9a1f8c41e5057a0ae2c1c58a84530eea1f2438a5057a0ae1724229877510ce132418f801aa0af27245945037857e15f471689e512ca26544ed89fd14e225a44cc859f111a40dc7f6c1a31fd9414658989c916ed40f63ae87369fdb1f4c6a1c76f0e2d242e65b8b1291b315f419a86f11fce23645ae8b6915a22e145a78ab517120afc17f8853149e293467189e113ca319c48548d991b22b4c5638acf158632dc55e8fef1a8525663a18f270fca1d6c56548d98de23f9c15f8959170e2adc5a882ff10a6293c5268ce313ca34e42ce859f083240f41ad8de505b6068c0d2804311b241347f68b8312721f24235871b08a62cba826c7d30e2d40f665b8b1a9fdb1b943ad8b7c92b32b7454e8fe71fda25645398cd7209a40f48278b5aa09b413c5b3504b8fa61c5281eca7319ae413c53c88e7207a25ec67182bf0afa41041d682f706b63e7416d833d06763b041ef80d501b2062c0d582a300de24244a688cd0dd608aa820ccb7162d256681e89e119c61bc45748adf111a0eb41d983b5111215f44858b0f13922d9437586ed0f221fac2f7890101b22352485c2ff111a0eb41d983b51112214c5268a571a7228042ce859f08321c9429990371202069448589589fdb0afc8208ab313ca3fb2820c2bf13ca40f652789bba09e2ba219ac33515c5242e46a879120790cd634d832b121615f47f389bb066a2d745b48ad1170a2d3c55a8b89209e06bc6569050866b3f9c19a8b4d16a22a9c56182ff0ea6413c0d78cad057e293c5268b0b141a338c63389c905b222344448b4b06c60d841da83b30dbe1fac784c705174e1ec45e043359fce41045698a9b158e2b3c56287531e12213c7938a4f149a27844f28d3918ce0b14163859d0b3e2234299813707660cd448085ef082e2352820cfe7057e412c820904d16be2aa45ad81af195a0bfc3a9904f161a293c52689c9141a338c6338b590e0a0b6444688890fd61ec43d9836320ab0ed4829c3b312ad413615f8965149a41345c3904f156d413654e857d035e0afc4f28a71111a0eb44ca8999132e25944b489fb209a38b2827c2ff10a541068258fe70dbe41048278aa916b227246568b0ca0832e1c55b9041147a2fdc6b9504f8dbe413c5598ab113923fbc5508d4390a60eb46a18a4ca09f15f40d78cad209e2c5c17f885320a3293c5268a5719c6278469c8c67140216742cf90371119413e36f905105fe214c634904ea0a327245bf504f995a06bc36f857d139222345bf82ff10a6293c5268a5719c6278469c8a010b3a413681b859ea0970afc7f38b6b15562d9c65682ff161e214c4e48a4f16ca412636f89e493773f9c4dd8adca08f028c35749bb93762b7a818c06f11ae243a80dc76310c126ee57089bb15713c2637086e30dbe2b344e48abd075a33fc5388a7713c2280477386051e123bf42f486ad0bd6057c12284f71ffb03645dc49bb857e26ec55b8ab51ffa2794538888d075a32dc5504ffd857e15f437086e30dbe2ac44e48aa1075a0d6c67f8a7314e229e44b6897b11ce0cf47ce80d501b229ec46685cd1212218c03782f505b526ee15f81af20623ff480d8b8919fe29cc4dd8966a0370afc82381af0dbe406c32589bb111a41045c18efd147a1f3c4b4887d132609842f484cf0f5126ee36f86e30dc21b745398a71141e27744f089ba9ffb0afc7fe904793ca29c4822c88d15d93ff6304860d0c0a06bc37086e320362e2467f8cad14e62c64821896d13ba2a5c2cf82fd01163ff4760501b8dbe406c37186e1035e0afc67f8a7314e225b44ee897b0b3e21fc1ac82df1d820cf402182fd01ae234448b808ea08717348135031835e0afc2be903112ca26544f28e2d13f625a44cb899914e228f42cf903715d940fe48688f4a06f04dc1d988890a6623dc47e890f126a40dc2f586af01aa40fa81bc2bf0c1a1824478836105be3b0402182fd00dd40c657586df206e338c51e903120832e0c4e48b1aa06340c4785503f865e058c17e8ec0a07b01242f7503794e21b7c576832b1f7640c64e48ae6a05f1da442f501b97063b9e3e1887a939340a432586490f9e2456644887c9217406c1d3890b122a2be45798a9f15f62aec57b8af51606181c32c89c916020bfc3a988531d16293c526843b086a31dc69c858300d6018c4f085eb206e17a24e4cebd205e272477089e493933af48178af715f22bd432c8af30c0e276c4fe859d0b3e1ab43578ee10a4a2bcc57b8af90c0e25944ca89cd13323b9c2c085eb092610f4818892d1392154a817c6dd0dbe2bf44058afe922b40bc48a503396c22d1c32c8b54a05f2b74570902b8cb22b7a812c2ff057e181c4298a4f149a295c63b89e51a7228042ce90119f9e1ab2804caa916b606bc17f8853201e293a695c969147924566958b3716e62d845648b4716aa181c15f891518ee27844f285830b0217a420d806309f240442ce8d3913f61ab42919008a027110400389a0a023181c2c084f90b06018c20d852b2011245615f860713b627f42ce859f0d5a1abc095901112ca27342c1858100d2018c208849509fe11044cd8915011d404630386ad0a4a10647e789cd132617ac2f480d909ee402680886e90dca4022808cea516d93f3e20c85250b061604031849509fe4092695cadb15ba2b7c5708ab91a56) (ReplayFast.packedGroup 6 0x31dc4c9896513fa17ac2f486ad01aa036420d84f71771256615f81af1b7e2a642e0885f10c60c7c58d8a3d12d2259436e90a685430afc8498335153a0a8417f89590cba19a43338b3316ba3fdc5aa8853149e293452b8c7719c6319c5008c7d174e240447e893113ca41ac8398ddb0b02160c20a806b00c62f0446a84ff031e1ad46f28162a0e7187430c8bc0a0d70bfc804c2bf20f1256654e82ff15b6214c5268a5718ce280444489591fee2d545ae87e320e62d643f2908516ad3fde426900892b322341d683b3076a41947fb42a195d60a8485289589fff17048114c7d8766222c3f187ed20e62d624accadf15d222243f1888d075a0ecc1da82bf06562b6c3038c7d20ca25642e08a8f1ffe41cc4ff89fd1526259c4f087910bd1419630382bf05fa01a46ed89cd13ae264c64c85eb065e0b6a63ec1af18fa17042de8dbf1ffe2a144ff843b13a216026dfc2fd12a131f643182f512a2419453f495180d231f46ed42a194ee280453889e114e6274415f832b12a22cf45ad86070cba259c6ed85eb0bd2035406c80d7099e001c5b8825b16fe41cc3e4887d10f61ea40918261052a193c11f8519033a1c6a12dc41b14e2278453c8dbf0dda1344269878d11a223344788ba706c206ac150825a800f106c65686df0dc6234400389331382058c35884f720d3148c26c495194e6254432e8b3320d22d543b7892113a2217c2e085bd15162c840348d8d0d4e376a834ca7312da274415f8a3d20d525464a88b3321722d5485e906916b142f6539896d13a20afc81185c115160bf403482dd034640c42c28b5708561d7438c50bb8c32423285cca7313a20afc656906b961a407c36f8b59205218146ed8a8b209317048134ffb8eaa30ba4a8ca7313a241247fd895120d6181c6ed89590b822a4c8348a8e92b3256443150b7863e29fa835cb37167641a63b7906a92a329e44738a7113c225ec539896d057e0eb41ad82f7067a3b0419d83df01aa03640d281ab054608ac4aa895111f218242f48967083623527fdd06914e6274453882bf214629dc50089e115b6181c4b385eb1bb61abc37680d501b23fea834ca7911ce29c44f0897b057e0eb41ad8f9d067641a42e08a870c0e36fa834cefb10bd412653989d1195a412483482f505fa218c2e085bd150e2a1485ac60717d141a60d78a71057e2794539896d1d820d841b182bf05ba29dc50089d114e21b8c37090b50b8216f4834900f16762a1c58e902900ba181446a86ad0aa223d285ac6dd14e2403c6768b38a09329c415f9048a10b1d6c84250b380d229ea536c3ad060a29b2843d08710a142c643e887f0c961f3a857c7bf004e28ca856c22b12a6243a855c5b310bd42a63bd8b24a14f1d8c5be50958e2e425458750a58cba2b7a850d0a1149d428e37589e4a1430afc520509f83ae07545d4509d96fa426e3a686e5174142664f28a4ea12f153442150958346379274dce9b10a1424e2b48334a1231824846508f909e2ba2846c5510d59422e0a9840aa113068c38b508783ea0f7a842ccf70e6e122483e907ea1071c6438a908184da072a83fc7d3107941f66da8566a0f73224441507986c2418e0d582d8a04b07fc0fe818903b5408e3b7885ea0233bf443d495994fe0c7c56b48d9936e23c219ac33511b22bac3788fe720c625645c38b6b156e2d445a08b5f204a2b4a4acd0631fce25645988b4d154e2d0c5618b450c0e0bfc4298a4f149a295c63b89e118ce28042c185eb111a01a406b902292b32ae47f3906312b22b7c57082bf0de241ec5398a7713a2277466b89671402167483c885305fe4044552507b91121f8c56d86070fa620f438a854d08561ab483bc9cf0b0141d64748a4ca0db280435649598e8641b45638acf158a25647938acd0fc641ca836c743057e41d48368b67109e293c52689e51a72319c2ce88890e4a1d6c5b150758e862d6c4278a4f149a279469c8c670b3a2224392875b16ad41b615f87430de241ec446888920ee0ed41d983ad0fc61c7c818907320da41d45bf507b94e629dc4e889dd19ae259c500859d109e41e659e90118c0e404283bc2bf0e86223444483b507660eb43f190730eb62de48369075909e181c52b8e3514023fda839c7c90f4621ec838c87d180a419a831d06315d941be6df833aa0c72b743b79063157141b659c90311675418e56f8ae1057e41ac7f3906320622b9a835c7c910f621f438a851920cf048c32750639fce418c572902f0baa419c4ed8c7714fe242c56d506795ca1674230903d0e7a0a6483381e4a0d32a0c4858b08a0cf066c82650638656418c4cb8a7710be21842ec9065863e3eea831c59d08c22b9481e873d053241860f2800d03363082485c0690c0e160a46cc33511b2242c575505f91ce29e2485c90b15d941762a7895692172ae44858ae0a0b70c7c433490b9fce2b744858adea0b329cc5388a7912da25ec473905785b60cf47ce83e101f60114094905181ba01bc486892a9217242c54e50318dca1f944f28a711111242e15f857d12160eb417b835b19fe29cc5388a7912da27744b3897b11ce3b0416d859d0b3e0cf47ce81a50086106406a903092174144485875d10be21842e687d30e2a11542c9888319120c8a81bc5470915242e81b86e5121541463e9876f0e2a4144676859310f541463b787d30e2a114c226842b20a2)) (q (ReplayFast.packedGroup 6 0x326452c8fac9b2b3654575510980920242355c9711246321c4b78d6100d2004c21d8be91b1a1aac25150ef88561c62874d03d090e308286cc19f047d40861da9020a183235c6f2505990a6293c671900921ae295c5008a4d18ce069446b90d9076a0ecc4438ff09b2b41646ca82a09b1f43bc3e78d8e9b2b36545764ceb86b633aa7fac5d521d136566ca8ff521822acc7d58feea1833fd46ca90c0a1f710ec2c24ff59f563fd27f8d0fb02c63fc20fbc2bf10a6293c67182dd00d2018c80490d714ae28045268c6714aa238c4bd888b111a19a433391091fee23f45d388eb1262256c478892920e6058c06e86b5068615440c88017055207da884c27b05020a140fb834303f203743ab892b11de005a883c27b050a07e2882c28112ad24e64f28585082a24e27fbc853149e31dc7fb48d790a62934633888d0cce19a44458a4f19c6435c4bd8c77034a0afc46b897b18ee06ac0d281af057e186483988f9174e27943f687f1050224e420a833b05ae1612881c5e12205235e88088d70b0243de20a89e491af235c46a892d12020374875c281068543664298a4f19c6435c5268c6718ee222444586690cce0ecc7fbc8fd12022e9c47890730862440446a4ff59b2a178486c89531fea19a4333866321d62c5c4298a4f1e1a221c7fb90f72207214c5278ce321ae25ec15f887d10f60d64302833d067642f4880c0631b9d10c62188580a1d717846ca90d91fea19a433383ad12a6222c87590ff9932296487ec85315d143ae15f83ad06b6178486b82db00c62ba44298a4f12f60cf485e833a9feb17844a982bf111a0ed41d983ad162e214c5278a5719c6280486b90091fe243ec0b1806921d63fd416d50fb926224cc47e907321e7339c356495394e6335c4a98853162d254e539896d2012435c15f8a7911ce29c44bd83ad06b643741ef833d06763b0416d82a30316254a86cc2bf0bc22acc55083ad06b64364429888b111a293c334866719c625ec86b82db067a0cec03190bc9b2b2a746ca82f7212f3eac56b4d959f56365484b866321bf15c456e5097953a437c84b90f314e63ee287cc43b0e1543ce4b68ec11feb0d647fa50978fc60cac43e887b06b2181431e8ec1073625c41338a01212e1ab286fcfab21be06bc7dc866321e643de3e990eca1e70cac43e887b0c7a0e6c331887d04ce06bc3f190ed0ede20fa876c571168d43ae43e887b06b2181487150e58ede2c42871c06905b625c46438ddaa1bf3eac86f83b521d9437e2f08a7911ce29c44bd8a7321be2b5a6cad0eb0cc63654871888b074e3c3487282bf1b1e43cc4b48d8f21de1f3c2b8896521eb1b7c5a550f3857e3b0416e835900d221fc85b840704d22f52878c43b0b1143a63ba885ea1c729cc4b690e89feb438c43f4d95953a06bc6ca90e51e19365687586630cce19a46ca8ff4a1df18f46c84ff594e625b486b85e11fea15c458550eb953a2224539896d201243ac1da88891b2a43b653c88e721ba2b5a875ca9d111229cc4b690eb1e1643b4874cec106b243a2876c1af21c943ae2f08a9d111229cc538897b14f2239c86f896d21ae0afc874835905b60cf4031806901ba24b4493893102c629dc50088db0c321aba874c87f21c621f2873c5d5205d43966c98ae2a1c718f468350df92da435c15f83ad06b60f7c76082db067a0cec15182a5034a254e03180dd125624b44a9822b21be2352870c76f10c1437e375896699d701a47ce8ceb05b5436e11987a4a1b329e44738a7112f629cc4b6835b075a178476090dd21b6436286ec35b02b60f8286dc361057e06c41248aad0676364c1d68aa0a1b329cc4b690d714f2239c538897b057e0eb41ad8ff507be0cf416d803512bf011406e892d12be0a9a86bc2bf06c6435603582da9feb29e44738a7112f629cc4b682bf075a0d6c19e833b05b60f7c02280dd04ea3fd2869c1430815434616d80fd0679433e3cb84fd0f39420638c871503364202866c7c1218d432e3e6871aa193004c25150c78eb61c5a862ca4f14b2338c4bd88e72171430e36f87b10f2d3c2636f87ed1e1142e615f83ad06b642e2860c2ff05ee3eac58b4c3b835e1d4c61d8ec0a17f06bc385505985424164575505794f2239c538897b14e625b415f83ad06b6415a82cd0590ad62d0282cc56b154a41643318571166142f61408ccea1730b6c19e83df1f3a0f8402280fb054601bc4868900a0b30afc2f090b9166e364c58483ad06b60bdc82c888ca0a3011482850b9995a3eac58450a78f9e21f2150c2a11571424e3b7904a9b9f373c42950858ce619c485190798dda234483c8ba6a0a7214c5278a4d18ee278463385810bd617a4446888901ae13e42979052a0f30ecc811c7ed1115403e17f82bf035e1d4c4288a4f18ee338c4f2906b05ba1b84371806b00c623344788dbf8c1e402a4acc7f90e6d0a861508ae0866b10ac2c242a1857e424c19a82a1156e2e245a08b5f0c0e25645c382ff10a6293c52b8c7719c627844f28a011bb6160c2c0906b00d6018c20a8dbf0cbe3fdc5ba900f1bca3b041ac8c4f17061bb446b88cd126a23c40b184ff0d69403e21581a30fa61c6a7fbc1af201d36fe20a85e90d5a13e429188f1136e233437684d892b32d043038ab7057e25645ba8fff15320bf44a881a3204616f43b78573184131f630382bf12a2376c0d281ab139a) (ReplayFast.packedGroup 6 0x236426c516f89ee1ab28b6d11b16662cf48b5c60b22cd45a6098804901b9459e6e68e66a2cb04dc09680b4a2c71b743a48706a2c304cc88f4cf3808a0d044f2827f1edd333e15f836519e62d9c62b8a6514be25b44bc8c6705b60cf4445888d19a203f40228e69026a333a62bc2bf06ca399c437850918ae457c080810b067a0b6c4b6897c99e70afc1b2915d19e6297c4bc8c67067a04d44464cf3857e0d94733886f0a12315c470915f12fa040419e4947857e0d94733886f0a12251c8af810702163d5c67980b6a2bf189c46d89f0928f06ac8048253128e07fa8aecdcd06ca30ec15f8e6710de23844be86ef0216323416d46ef8a120afc1b2862713da27cc4f88927004e402412687b712d232641a08a5901ba214400080030e9a1bbc4b25105857e293c5268ce312f6319c760833b1116095c88251098cc62ba48848862a2b34564868c2bf06ca43428adc5e1057e0d948ad8a6514be25b44bc8c6705b60cf444680450cd20374495890d22aa01ba8adc5e122b30afc1b28e6710de187c62b9153111a29cc5388a77124225b44bd8a0105b60cf45e088db008a447c4e2890f006604c4094806f0d6602d40098552a1a33d7c5328a5f12da25e486851579ebe34147ab51558cce19a415f836522a6299452f896d12f2319c16d833d0676222c02e90bca2a7199c33482bf06ca399c437861f18ae2f0447c8ba71462454c4458a7314e225b44bd911f0679454e15f83650fda0a0419d87bd12fa25b45234c57857e315a81fd03f00dd454659e82ff229f214c8a6c2bf06ca293c5268cb119c625ec6338e671ebe0cf4446861f0cd2447a8a5ca6914021aba846c61f2119246e1d683b3076a0afc1b2914b10a6293c5268a571962338c4bd8c671246399c7af886f1d820b6c30f825700ba246c46d88f111f22224496894d146223cc06e87bd068206a4115514b86ca214c5278a4d14ae32c46718c671402399c7af886f1d82187c12b901ca2931dec56c51478086167a80ecbc1203a2e9a8a2c2b9108d450e3f28b7887730ee487f51418a9e1aca884c5b30b9a2a2280ec66721e6339c30f901d0d653dbe3c7822a92370ecc1da82bf0cce198c35388f7174e24b448d8bc1049a0d0406e91091edd43fe2b58adaa1fb43fc5328cd721f944fe229871ca1ff43fc66b88530ad62cf287fc5e121fe44f6539897d1cce187c7af83b3076a0afc1b28ec12012447c0d28bc111f20d045d389550cce08ac4798888a2773b048049139834a2ee289bc0490b3d44c66618a46a23f0afc80482db11b6011449680dc882b323483543b98bc20afc1508365223e2dac55b861b1cce299452f8a6913a227744bc8a0122620bfc17b82fd170e2c6c54c904916a216042c1912512ce105403583b9067a0cec0cb88d51256037433281290d5d0ee61dc813b1deb04b435743b98b0601ac2c08415224a0afc1dc827f06820374495892712322354498808f0dc6058c2d08fcf0d690ee61dc8989126e00dc0b18ef4a263186c7338a6519ae25b44e882bf06ca214c76090d720120b6c5238b87034606940318b750b02259c21584150e3223343ba88f1086e2cba88fc2a1223e44c45704e69857e0d943f8828116c60cec3b1897d12fe25b45358ec1148e21bc0d18e6916c144d615f8a6514be25b44b38979067a0cec0cb8793045600840d580dd00c60b7a896c2bf06ca23dc47e892d225a399c43786230c4a23c462bd009049a315c4b4512d857e299452f896d12f244b419e513395560afc1b28b6705fe3eb45278a4d196225ec633886f0676222c3d6878b04421f8c3d28b64a263186c7338a5f18ce2234333866911160d9415f897906760a0419e8a6513a2178489288f7125a0374897c06b0b0544b615f90d705b6018c06e512580c6160a88fc2a1223e4494570512b97ea258a894c4671a79333633a8ccca24f14cc2ce4d3d8cea34f468e5125953a3c2c88d82fd0c36399c1b28a7f14be319c5348a0121e629944ee896d13a20afc89381af05be018c89286632042167a893d1250cc61ab42ce8fcf12c944968248adca23f2a741d983b50bc2447c5b3912385fe214c890c2ff057e0d945278a4d1962338c4bd8e6710de41ac76090d705b614240d2806311e223d446a8965124e253437580dd04560d0288fd11b05fe2ba288ec6af11121ab40a985290812103447e826712620e8c07c8162a237186c7338a691402297c6338a6512da27441d983b5057e0d9476090d720120b6c0d28063086243ce33390f2886323f42188ba685430a8455c51198dbe2b3288bc067016d386e43d854d1c35445643f887d0fbe2f52889c8fd174e41cc6e78581087a10d4478806111a144463b28cf6a21f23f45d390731b9e019c02f843191e210c4468510d93722e9a7f6cd9512ca1c1c16288d29b2b1b8c37088d09323198c2cf42a1854236545b489910ad62cd24c8cb6b15563eac587835b05ee26448438a3d1d823fb45b0510b8fca2d92843c2f706b60eb415f896912e2338c4bc8c67190e263419e833b111622341f083df026a0a0429a80fb054a23f449888f102ca01a42c185050b0926465558b6b1f562c3c17b835b075a2d9c8858de5132229cc53c8cd711ce421a4c8caab16d63eac5878b67075a0bdc1ad8c3b16c2222c44687d31321440e3b8883e932314d41ad8853220629640978990a217)))) (q (q (q (ReplayFast.packedGroup 6 0x280453889e114e625b44e882bf21ae254c0fb8b5b0c0e31f44f285e90bd6133c06c80d704b6001c5bf8b710f921ea45028e810e35254e2f28911054242b459e8ab3170a178445f8952a15b29cc66b918114e6335c42988bf1fdd24462f282a10afa42b432e8911156646145c250ad8bca0a848c1891115662e145ad917b23162de482c8b850afa29e44738a7112f629cc50d896d057e402445f8b17075a0d6c86e90b9067a0cec1ef8ec105b600d406a80d9034a07d40f7806f1bfa42b28c5cab314e625b415088bf162e0d6c17b8cad1d822dc40d1904d8eb641328bdca7911ce0a848bd9189875a0d6c7ce49118bca29cc66b89112303413c55a49118bca29cc66b91831bc215f41509181155229e44738a7112f629cc4b682bf117e2a847f783ad06b6379419e833b07be0b6c12780d501b209d4153806f122225828c0d1810bc9460e2f28a7319ae460c55a904f1709460e2f0857d0bca0a848c18ab3230b45ec82bc2f720ad460e5398cd7230235cc8c6518194e645e666b904e8bcb1794570514d8bd613ec2f745e58bca2baa887c013093d43ae0b190c591ee24d285ec7570026453249cc08b11a2279420c859c8bcb179449c888ca01f133c3d145e58bca2ba249cc93905413fc6683888092730eb446b45e5927217927aac2bf1ea924e61508aeb153a0bfc82786670cd215f486288d7917e2b5a2f2c2a111ae2da45b385e51fe222322f2cb3515560afc150893916a619c4339900f16c245fc20a904f217a293c30785e512f62f048b98ba721d6222a860c75f19ed42f655582ff057e413c8808a4f18ee338c4f089e50b0242142158b650f921c6c0d18a051d821ea43d284cf0fc617b4197888a92732aac17f8b350bc245fc8278a4f19c625ec7f8888b19a241941ad8938a0cb0afc16d833d0676018c09a90bc9fe30eb449cc8bf161d235e1508ff103ee22341d69199111a0eb48c59181111a41948c98b5b0c3a186449c41f78cba2aa45ae8b3316b6235c0fb83ad117e2c327f8c2a1218245e444683ad233222341d68ff1221e46028bec7c91101443e44683ad0c3a18648be893980d20bf444683b3076a222415f8de1082a293c63b8ce305ba06bc0d2910f11f234743f589389fe322341d68ff123013d561b18f549fe322341d6861d22fa22341d683b3076a10547f85179953a199c334918305fa45e459f91851679461e2848bc0a2f30bf42f088d7170a464445f9178a307199c33491870bc22ba4333841520e645cc0fb50c1854243045748a9d15b6465c8c450c1953a199c33490c105fa460c2f08ae911af199c334910f0766235a860c6670cd2461c2f08ae9233607de17f904f149e338c86081f6a3373c2c45f8aeaa333463455a5197911a0eb48c09193911a0eb41d983b5232645f28cac1a505b9464e6f0910f14ae28048795183967e2cf48c18de09bd30afc1b18de8a32345ec8c7c2bf19d5235e03482fd057e37845278ce311ae0b72887c06905fa0afc6f08415149e31dc67182dd034a443a8c6c8bf1541462e44683ad231646068c08b3ea31722341d6917d231322341d683b3076a10548bf8ff1a09e295c5008ff0a30f2cfc59e82ff230b214c8c1d0c5230322fc584505985ee45ea0fbc2ff20b207da8bfc2ff10a62fdc86b441585fe10528becb8522f722fc58b5179910e3c328bbc36710de093419d5173876a0ecc5d351538a9e119c250514d99ce14cc250513d8f7627da89dc3ad19194476184885285430a8455c5109911a0ecc1da887110da1ab487983670a06255a80cc50b0acd32361af83b982c20f82150caed153a0ee41508c8d15c245d456f4c8d95c2323417e82f705fe0bd41dc82a12032442456f860b1cce29a45008a5f18ce0ecc1da83a710d20cac88e8f0aa0330ecc1da83a7065621a47a78e6714ca297c534899318ce280456f865d1112406488e8b08a03319744e883b5057e259c2f485eb0a5e1e4420d80d50b021abc35684ff20313d3e30d8f4e991b2a746468ae094072d4c15f83650656280c73387ad0a12185c47a85691fce22345398a7112ce25ec19e871701b21d7446a86e716c53ffe5a98b672276299452f8cd718ce2144445888d0e861d343ab87e31ffe3f9a89dc365057e399c4298a4f149a25ec633833d0bca22327ffcb2319ee2d8a679cb5306ca0cac5b38c3b16c23ffc6798c9914d6296450188510f5a1d0c3ab8d0d164533ce1b28b6718762d845a98fff1d82068c6798a6519ae21443a187571646114c38c4cf386ca3b040d281a3057e0b6c8048b6718762d845a9832b1406399c3d685090c2e23e44aa8a31227a33cc89d90a30f7944f652788510e861c5a679c97b19e53ffe59a86111cce299466b8fac991b0ee41508c8d21a245d48a6885316b63ffc4b48c9918ce29ac8a9888c9fff45d486891730afa291c5aa8fff151645544468a71196245627ffd175227a297c6338cff1ffe2d0a89ed1750afa4562646cc8d193229ac7338ff98c162b7a646c3ad07660ed415f836520120b6c56f860b0cba399c52f8a691326319c5008c8d1cce29a45008a5f18ce43cc35788fd02063fe2646d1570cba43cc3568ba7178213dc2f448e196b6373464688e1227945ce15f836522e645d4599861b1cce297c4bc8c670676222c4468cd1050219a489651758c1619747338d49111945ce88d8adaa2e3) (ReplayFast.packedGroup 6 0x15ac5a38a8f1b5624e44444fed875a414c7f6514d8fa621ea842c6711111414e320864519122c22820caeb15d245341d6841522fe0bfc15f904f149e293463388bd074e46b430286c70c62191c8809041161a414c85389e5210a2c52820c8bd2081453645e83ad229a36e4584514d917a0e9c8d690a18d8e410620582b91ded36ae59b8b550b5e19b45a343619cd24104574836115d60afc17f8359234e30ec1d68dab117a2c445478393191205ec77b8daf8ac61b6a6d5c8bd057e0bfc1ac83ad06561f4c7f686450c62048c644839b04c209ac8638b130e9a21445278daf162a432c3d487a50a8610846d54fed8fa637d21b0c2ff06c230ec5758c7115c536be67189e505b21b940d190c716250d861b08aea86c723247f68d1686c30ecc1d683611b5e0d8a7f6c179235536be17f82bf035e1d4c4288a4f14aa29345068ce311c60b740318fed13ca24fc4ae86e30dba46ba1b1c8bd065e0d841b183ad2142195c6388b11231e3eac6d78d0716aa220c338860520aa13442f6917913d1428617f904f117a0cbc1d683a7149e278443f86050c6217ac5aa87d323722c32820c3ad21422e148208b3ca1430eb473482ff229a195c8d98b3f161236bc68390a11876262c59b50a1967e0bfc1ac836306c20cb48508b370ea621445278a25117a0eb458488871f5640a45998b3b0ce2430c82a50a1917a0eb458482ff074e45ac59d88831dee0ae420586c9108e1d0c3ad885121422ce28d9c2ff075a46cc61d91b4a3670d648d9514d85fe0eb41d38e69229a30ec8db8b3f16122cdc3e99161237322f44418ef70572102c3648843108e1f8c3a18e9aa36f0bfc61d83ad1cd246d657588bd0c8221ec65b87d3162146ce8ba8aeaa3630ae44214c538aca314a49cc59f0b3a24e42999172a29b45e48a65175917a45d28d5c40b106a1b6a8a6c9e9065e0d841b191ab2362453482a51b194e622244f4832f0a5e17ba8d7c1db055207e28d5c359075a46ac59f8b091f562cca8d5d1ab0ad62d748d6c8bd10fd46ae320862d16b946a6124833aa34f01a46f08bf705b509260c58249045506d60c781b4a34b04048af51a3a2be19c482a51a192fa29cc19d878b1115467e5278cb11cce0d94437850919c60bfc7aa897b18760ed41d990550ce24484377519d87660ed417f8415209e45fc890861120a5466e30a861720a9466652f89930bd1465e4bf8a6a94770bfc3ab8851149e29346588d3918ce399c2ce88890216185423584671475464e0bd86d4a3230be46e450fb85ea218a4fcc06921f519e64fc8678a31f40a45b7518d884a14fc245518b8c8e21fa8c0c9dd1ba131fe21d8c7ea05340a43239180a30b1a1c341803e997f1f7465f5183886e12728c0d029214e45ee1c98ef6a2eb190443f516d804e272a8b5cc4f22c30e544c549f591ee2e9c4fa8679178210dc3078580a2bb339c29884a0a2b70bfc17b8b16a2b3064411551578ec621928aac62122a30da4438514f93fe3ab484688f083fb09ec14281fca26b095c43751338552094c896c36710dd28ee1d983b5120e415451d83670fe6446e3db886ea20b0c0c0b083e2a1fb1ba40ea8728a1a3108428684589cd339a455c43b9875a0ee2843c75f1a19416637588d49cd3001c5764c57864a0342501c15f02161aba150c8cd0503118c2ce4007857e0a840038281155622dc5b48365118a2c3c1d682f714062cd462b888d19a2222c7349059210e299452f8a6b12da25e447390d7067a0f8409a90c5a18a0592843c2f706ca21bc3d69087147a30d45b081a31a85315e17b8365057e29cc5388a7912da32c44bd88e721ae399c19e83e10c22188c094911e940742e42be82f7075a22346568a7314e22d844b68cb1186a402462b81a3034a1784501505986ca0afc17e905712d232644bc8a6b067a399c09a861122593dbe0cb8f6e9dbb25b416d4c7d8baa28ba488c8f912aa0d9415f8edc85032a744888365000e0afc1508c7d20b245d456d861b1cce297c4bc8c67067a2234668888b026a0afc52f897906760a0401b88f712aa24b489a50ad8e2e1c6c3ba84569a0b34147335059918a3c2a82bc2fd1b91414668282da9dbb30d48b0905898fb24441b282bf0afa31f482b865d0cd23c2c8568edd21a245645328a5f12da25e416d9051067942e62b4856b1fcd42b615f82fd22ae19748aa50578afa3c2c8ba888d20ae2b5a755c7ef08d23aac68e50959cce39443565059868206941154fff85f2463a7d6c0cd019e04640c04cf38b82219223ac01308e9333e3b48cf6947f175451f4475a1921284216847498fb001c46282a092a7264c4fd491b875a2232488caeb000e22dc1504007800e2ba2470c7c10e2917964689172800f001c2f28aab05fe24442f088e1166a3eb489983b507664482488ccf31ffd23862be82ff0bc2333c1da915c8bcb3fac62d80070bca23848b58aa891c3178448d888d19a219a442990d106ca293c6588e6710de187c88245e5800e24442f288e122ea4542488c61b22cd23868b6911b21f9179600385e50cba2444470914e922315f487e90d10afa43f48ad45e58afa223487e916b11c1001e15085e514e625b466b800716d22aac5b382ff10a21d0c3a98b610fa622fc84a40078bca0a848568ab3170a4164003425b8e3607de50287a8800f244415085e5215a2cf45c28ab314ee)) (q (ReplayFast.packedGroup 6 0xe744648ae90de20ecc1da904f06c631c4377d04f149e338c17f8cb11cce3d5415f836505b621bc4bd8415076a1a9448889470b76171c5988b1d0dde467c51d49479222413c5278cb11cce0d94437850919c60bfc7aa82bf05b625ec20a83b50d4a2a1c54285af23461bbc51d8a88922317442e18a8686c70d948278a4f196221bc3d682bf149a319c20a82ff0d4a469c62985650ee220f43f1919f11110cde150836518762b8c57482a1034a0cdc48882ff065621a44a3839c866f0bfc4b88e690542069419b801f15b60d8c5328cd714dd0d8e17f832b10d20e741b18c9914b229be70f8ad886c7399c1b2886f0a121eb430282ff11920afc3528c3520120b6c7aa81a300b6431c2b585690ade1c5c3a18851149a319c1b18fed02f61b5453780c8866f39a41958869073a0d9415f833714ca25b461a82db0346016c56d877108a6166438e86431a2d25c6734832b054221a40d2839d11920d941d683b3076a0afc35280a105fa006c7fd91a700d2415c4b48971193234e44918a6b1cce31bc30286110c4a2cac5ad8d8d02a6059c36a89310cae19ec47e8b4d08cf119c2ce4ffb9ff62ba2810c6711a393fee734832b054221a40d2839d0d4a314c050801b05fa3734637c3651cd2399c43786050f5a31ba638ca4f1962399c3089120987724e457441a5834a30ec574491195b20bfc1b283b3076a0afc70f8a4f082a45fc6588ce312f6399c43786110c46279488f89110f1e0d0261dc2ff05420ecc1da91230c22459a4a3cdcd066f39a4464856506ca399c43786050f5a1b6c0bd801b18dd069615083651cd20cdc0d28361128e171c59e82ff2041251e54a8a8f12730bfc61d436186ca0eb41d982bf0d4a0bf481085c30b5e31c4523900905b62dc45928b47209e004c3ab8a4f233e32c451d8946834b0eb435281a5162e2c242e385c318a62a0a0d2c6f106ca0ed41d382bf0d4a23240d28adb1ff62ba42e385c30b5e413c20a8a851512293c8cf8cb119c625ec733886f05b63d5451d86ee834b0afc35282fd20a62cf48278415233e293c526836119c634e463385b7186a222459881a51271414e35285c318a62ba2820c7f90e71314e17e836507660ed48278415149e29545268cb119c635846338e6710de37a461a87ad0a12068c863836300261d5c629888922ba0d948278a4f1962399c4378509082a4152629d0bd12ad0d8e59390552346347219bcf0b1cd223241508365074e0cdc1b18ae31ff630ec57443639cd20a841b283ad0766028417e801b20420d8c6298c7185fa0d9415f896f12d23264471897914d62964733886f0a1231c45958b71002606bc6f887550f7607ec0ff913312b625744a68bc1020245641a04c7186ca30ec70f8b2498a70d9417e9021057e1a94523900905b62dc459287571c3e004c2b58c71233e15a451d8b4686c70d8c629860514ca399a810cb3d18762cda629c2fd12da335c523885316e10d8e2b288c906ca1b4436d865702f20d8c4b48c9918ce29ac444886f0fc61eb441e88430eca0ae40178dad0ad215b47de436385fa296a19bce6911920a841d3833715b6314c56c8ffb15d2387c5278cb119c6399c30283629ff70bd417f840902f62a521b1c2bf06ca0e9c1b188c9186a0b6c0d1856b0ad21c5c7f6817b081620ec36d4fed952a2a2c544866d1475314e3b885651192314c00d836302f6211c36d8f57857226ee321863f005d0cde19b8c9914b226ea637c8c90aca1dc426586db108e20f42a381730bcb0acc01f43379cd2028400d82fd05420d941d382bf0d4a3d5c61a900905b6068c0d2805d066e0d842b58363218e0d8417e83650ad21c5c3a185e514be2934733886f10a214245958b79169a44a482a45e585fa0afc69c8c6712ca31bc0098fed0bca31c27f6cb4d16922144373919f11a234748b945e58cda167423184670bc931c617e8b5b1d26251a637cb21164e2c7c3738c410bc90d8e68b864306c50d8617e8b3d163a1d5c0098853149e2954526919f1962358463388891cce251c85e919a866f23241da83a70aca1dc462987170f5a1f0468b836310de2cec31981790c0a299452f8b330db2259c4c98c670cae1bac2f488890a5e41e2150ce6905422bac1d682bf06c20d6463783370ba6173c6388a83160e01a482b8971190e1614215843b21262c42638c3950726230c77b8d0710f531be56d8cb71e150d861d682bf06c20cdc2e985cf18e22a0c58382fd00d231bc5888c7f835e31fa637c8c318dd31c61d385cf118631c4850888298e3230c8148c710f5a2b645718ae71f5f1d547d743379e16230c67682bf15ca3eac8148adf15ce1b943f2903112ca259c338896913d2289c8b990fb2012435c5e0860f09a2433c19b85ec86c345d456d42a19cd20d848208aeb06b20eb415f82a1162e0e5465b8b3d13162dc40d788bd20522dfc36f8965141625a482b8a950ba23fec5954dab88aa39ca150c8bd06b20eb415f82ff209e105461d8a4f149a338c69c82d905b606946d5917f00d2018c7f68b11151e0e4c64485d10b7605ec77b84f50ac62c945a386d711e2195c1504fed85fe0afc1ac904f149e338c16d8dab00c601a416c81a3149a34e41d687d3218e45845898a830ba216ec5838b0b08d634f481085a09b570d6417f82bf209e293c67182d9034a29346338d3918763fb459b85af0b8e) (ReplayFast.packedGroup 6 0xbbc175811f25c14b9e17592e587060e1401752e385de0bac38b8719023e146c970c26f005d4b7e33188890b3a14cc23952dd84760d3c14d87a4a5b7053c01f52d981de00fa96bc3170632006a96ac37f01d204927c0c313216e376c55c473f8a3a048c01740998aca1d9424085b71f02026496a85730ad211741cf851b0e7e4b5c01f86870da604fc2d652d790061a0c2a5473f900a1cfc1458840a5ab02643b285651f0215cc2b48d9a81331d9424085b70aca15cc26590c11abe1cf4402803f0d0e16b404b80990036077c00752d393c217a42f5888d0a5e04cc02280fd050e23dc4808ba7125a23546ca80db058a2792968c65d109e293c5268a571e4e3a2c4f08c67140210f421d85eb111a43cc3568133050e3ca2967d2cb0c8e3bdc68392cd871221f281cc5ef0bd204cc0809038a59721fc43d838b1a0d4b263e7839910fd4b1e507896d18e21c1a962c5650b861b42961c7672583078439c4df98f7237e295fd01b15c926161b28375076e261447852bda11a1ab4357854f020a255a95dc3c311394ae645492b7902e4ad61e0889aa56722bc65e4a2b917e0aec423497f8dbe1ecc111879b067e25fc51552b191163344096827b174d4abe3b381e4a55b159446486daa55732c46e552a98a0e4a9e0138a330f794a9637c8c70939f01ac95189cf0b0526f626c89bd12594a8e0af861d0d5d448e2669123099102160298084a54310ec467529f85de014c76a529d8822167222cc51b08b14a6e3368888a533143427751b7860e46da94bc6e512cd4a561cb8efca527097c11f52918722047443f528f8232102a946c11d02fd4a2e08b80f4a5130bb4178831703994a1e33186aca50b229c43d4a6f887a10d4537528382fa1b5a93fc6dd24f249dc93e927ea50315943b284c6a4ef30b44fb9276a4ff427c5d381f904a62f0293ec1d7220e1ca293dc08d0b3e04bc0585029918240a293cc1ad24ef069c5dc52758b0a06bc939843505ba0b8442482c323961c1446a825911e949ce0d482c105b949c63bd925ea4df173c8174d559aaa1612936c069190549ae3be8866a4d31df461c4d059a0a30d2933c80f23894996405889a94db19b4536526380264324911849ea4c3207c36b4c838eaa10ec6418c7ea4bf173c42f525d88d6496e32c859ca4b30234337859ea4af1d24235843b221d490e0099242a4ab0d6c15f89eea4a719cc446406586ee019417052518cea3472927c173081949363088e8a98ff06bc63f8849185d492e3f2888aa49310bc3708706a48f19b42cf52458aba20f2921c465093d490630d8ddaa47f17144568862a47b0ec44ab523b8cda223291cc6590b3d48de30d8580a46b204434988a0825b04b4097888ca4672284411889ca46301a4909522f99622632916c2c313c948ae09d8d34a4531814436522585064892913c19303120b62912c27707bd488e2928554a4431ad42938552a43f10b45dc521d8f5a3dfa90dc38705e1486630286d0a42f18444385215916e33b2909c6110b05418e4618cec86d70dac831521186d60b64127c24f07bd483e30d8e66a41b186c6e5520b8ece1ce2904c5310e4d481e14d83cea40b08ec1e28356a2730dbc1ef41ab835644e286ac36d21a933564298cd507c1119e33a8466a407256c1535201911a334433c51ff86de01a430d82db12da29946e551fd8cc245028fdc77d06451aae03486aaa3f323143bd8866a3ef414443751f58fd623f28f9c8bf10f947c63dc90bf23df141443651ed808a036a8f5ce210b4147a63b9871c8dff265442589e5190e3264527858505ba1bfc42a51e78cba22348f2c5eb074e034c1a851e388fe131a6bac8bf1ae9478629791df8826135a8eece2706a1476e3328ef4a3b3236c4c18378a3af1a2c44e51d580d224428e9c37b069d43761d590dca3a30ed47ac51cf914e2262280c4ff0a0216028e6d1cb07c2041c0818582a39704340848582a39319fc44e51c786ca3dfa8e2c23b0f4946fe65891bf10d9470e2bf82dca3831fe488851bf98ee279437b8580a37b05ec20651bb8ea638360d78e0d10a146e63448bfca36f05841f0898f19ae38c28dac5b919cb231c67251b38dc21b8c46646ab835e1aac16e51af8b8246ae190886290b31b5c42c86d2a3470344066813f0301467e0b08ddb139e1aba8cec06b233710f421a8bb8a31f3864396517f92ca297a8bcc1530d5d45d60a383c88d7b06140be86bd028222728b5c0c7028606028b3c6631f7545863dd837110e939e60d88e788f971f343e5802ea2bb01fc1765159805600a43f051338b423a7674e872a9a3f347c25051298ef61332891c4270a721242890c46d08de2ea288fc397073200ba618c87d10f60e5c1cc8c309aa321f443d87170246354287dca6510dd42862b284caa127107c24850798aca1b6a829c7e3107d413e08b8354a0130d44130835684fb09f40c882289ff70d441aa82931ec93fb60e387169b1b0dbc17b81af18f7283c4b6870518e3212416c4c6f828605f2629c4f9087d30ee3718bb78582259a537c1a9176d28ee1ba87bb10dd25c637182c113c9251e5e0836092230d9430882db18f6160a377c3111a491056457904886c7051404d43618a6204ec5d3433780ba0b0c16d42a18ea621420d2c2a11cd2069419b836315d20d943528939209e10548cf919d06c21bba1b1c32b10d2))) (q (q (ReplayFast.packedGroup 6 0x2294a3bd4751b720e2477e5475914a4b2a725c2eb1c960bc2967c8bd259d51ce2b48adca8e311ac716546f911633446e0531d84b24c72127c255049d51b607a802f028e0e24118834ea8d70bd41778feaa8d31ff43ff803ea8cf519c556874d16d9519e3a28753155d51965b987531569518e5b3860716b5518612c91d8a5170d541a781472515517e84c8852a8bb1d140d88c2d04b20b621e6c7650799516e23f873aa8b31b743a287028c731f0c3d346358c7218d401753138dbe4c4aa2bc26b039d515617c8336a8a7447c43e945184da0bc2a27c695007d513632b889ca89723445e082c106d551263d79304a88f071c7f687190a364b82a22cc5b2475510e09183a0a88344ec9179324a87f01ec18882eca87b213c52b8a01149a319c5278cb10cc6186c7018f5f0d5e38d4879888d025a0a1c875543b8d5a280c8b654398c363ae2a1bc7cf0f4950d61c58389068e00bc5ea84e50c05498640e92609ee7053c7b9543388d2153c25054318016002422e802d039d50be3d487a3052a08faa16c09d02a150ae149823ea85318ec31e911f214d4b26964887aa84f22ec6c754258fa63c446a8542384da00ba935c31d118a49aaa10c53f084a13baa0fc00d09d20902a0ec81711414b463a2860725a1506e36a88310da5506636e8dd8a82f096495354158eb61ce2a09c61110d950463a8843b0939503e3af8738a81b03a41aa540b8fca2b329d8c77f2761502646492eca80f05ec36c51ed8bda17a409a91eca80b1a245fd54038efe211aa00c6df17414ffe1e18ecea7fb0ae4207507b907e20f415c85631dee41ea9fdc7ad0a9a20f29fcc61b0cc638ac5398a7114ee27444ee8cb1140216042c1859d10da21c4943843d021211bc3dd916c9ca3211441f854d0f5a3944356535fa6be084e109801aa7ef14dc80c53f58126003a9f9c173007d4fc67348abaa7df20fc9f6c25d05794fae36081791eda210a9f4c04d01b54f9e73f8d4926494f960ef821aa79f10ec9e753e393ca29c44494e579cae3ae29f0c54519e14f7e135834ea7bb065411545a58cee223409b85a4a7b74c949eccd4912354f5e6338993111a22242f482870a5e37029eac4ed09154f4e3bd85650b9e47e4368831f063a006c89484cb083e366a9e8c43b08d64f3e3a38ec8a79b196435653cba2fe21b29e4cafb035e2a7a52dca5b15394f1e17b8a9ca78b052c1e453c3805219529e0cb39277f2b2c5b1924115214ef67a78b350c222d4a4d7c9af09394eee34b881111314ee6409889aa76f12449dac4c90996144c22e53b38032087a9d8c01904394ebe14c803ea60f2b5c8168a7e930b0dbc4c241a585960692982c7472609469e3a393068d570bf4355516787a6459a874c301234d001e165800694a30c145284fb38eba43a273cc7851f6519463d98e788c9b19340158650930b0ddc4c241a583da0692982c6dd260931fe3aa8c7e8d571d543554911857e2442003c885000d49563a58ea0a3ab0afc8ea51bb85fe46ea874d0c121d147fe17b9254a05b0be48ff436b85ee0daa6d5c7d51b5527de3a489f6a02f105c80b441b883640b27e0c5491f813f4e3ab8fd29c0b1b94702513d8e9244f2961c80525854eb6405874098a7104c6294f6f849a3dba86cc29121b14a4e0ce929286c701541b14d799af200fa9d5c61b275332d442b53a783961c6a9d2c38110fd4e8e24581e50e792f0e0ad8bc2a74321c43578259025a4af29cfc65d0c161ab29cecc770b014e6e16c82e1058601ba9ccc7b70f6a255a9cbcd4d0bb14e560cd873ca72710a427753918c36398a9c7c76f18914e361b291f6a717199c68e538980fe4e1e18a82eea70b0d944375383861e0baa9c0c19b03c94dfe3ae8864a6fb231482d53078dba4c1a9bdc19d03994de62c4805b05e54dde11e87a4a6eb01fc1784d8d86de363487d53738012021a9b8c3150b9601fc7be42a787c20f9413c82a6a6df1fec459936d877e226a68ac8a91a294dae004819b1da935de4008d76a6d31fc4445828326a94d9e72d888aa6cb186c4364e519ca221b29b1c5cd22ad4d86331861b0b3a3d24436535fa252424c265535d887a3a2a9adc25304b20f929acc5090a061ad29abc251054d45063339140a6ab1b7439453538f5e1b7c6f8870526a30d640d182eaa69f182c75c534d860a0a829a5c21f043a066c0e75349820e0f829a3c66d1ba14d164469343826e167a9a0c7e3074e222a99fc373267b1894438533b8c4610dc2c05339899e1eb43d153378eba218299ad1bf08814cce23588e913554cc603482e0a65f023433b859ea24f14d48934ccd9a72319c666532d83820bc2995ca7311114ca65398a7113a232c497c8580a64f340c909532586be21ba991c08305e14c860d18c2ca63f31a4445531d84a60f7a98dc8a710fd4c664278bf90e0d4c5e3e18df4a62b03c41aa53138f5e1c12988c90d00d93da66718cb106ee3da4170530f8c362e92986c5e90f122222749ce9310d945b68b68552a6172fd453a8e02a61338ec44553078c364c1621d870326072fac533886ca60328344ed52ff80b6373a97eca4f1ae546561609194a5f710ac38a52f98856357443652f7819e0344027809ea5eb154c35952f38996424c26652f1806e250c0ec52ef86be2b52976c2bb107d36ee3aa81af1b7628f2975c387069d4ba611e87a8a5c3) (ReplayFast.packedGroup 6 0x37d40d183a71a271d0c6518d13263254eaab6c8c91085344e6898b86aad7328c32b87432a761c1c5058beb18ce29544468ab716364d345c3553baa762dd244ac00901e6180c01f828d053622544215569801a116c22b87110a1a5596ab29567829e051c3015565807e33c414981a0aac7044c079555d8052090a399c56b0e65348615f8d208e670034aae873309ba55863b884569aab3554427553196761b9459c47338e6600f401d953107a1557e6448880aa6355743888733007a00ec00680090d26556c079802b0052115c25484b90ebe1de42a58811048654c2aaec733007a00ec006800908ba0e7c01580f32ab60f42a92d525166d556e34986028e6715ac3995559941e286caaa9552aaaf00f401d83ceaaab328caa7555396de2d1c5b68b252aa311ac702554f8e0e39e4566954d835e2ac2aa5cfeb10a155261f883ef1085551e188915c9a272dfc5b88b79170a492c6898e78aa77328caa695332632450e8a18b7eaa672dbc3f28b6caa3322c43684733801a1ccc3bd876f08b51cce01e803b001a10ac3a195190ee21c443b9875b08ae00ac28692e90e6654cc32b868d0cfa54ec7d583ce90af3fbc42b553b807a00241d381e903420d14a9d952d287a551c5c28b2d169e49545c05547911a29cc4e88cd7109e2cf491b8b66aa5b2e1c5c48b412a5a2daaa99d519001a1dc422b850d0eb61dcc388803d2a66180aa9ec84f16f11cce3b88693100e15c43995519807a0034215874308ba0e7c22d802b005a144c97487650efe5524a8c867d0a9217f4a9e81d1033a346c1aa837b2a7d54f632b803d00120e9caa388812a7654f2aa3c3452a61550eaa18ad2aa3300341cf95490e8610ac22d87650efe4ba465183a70c0654641a587e32a96068caa3954d911629cc5078cd70e0e213c5b8554b807a54c2a1ed43d16f5552634988072a31551e5c39545a6322dd2aa0cb79155e55045b65543970e2adc5ba9541835e4c62a9ecca315d654f44468a73141e335c4278b7f1cf22dc2a9fc2bd1196210aa1ecb6316f22ce45658b4907aa50f2a9ecb87156e2dd47db91bb15a554ee01e803b05e2020c37783ceaa730c5c175553797122d3c3318b68aa4f549c5a3553596c6198c5a45533869654c60f481a09947328c5b786e516d954be5b59237168154b630d8e8aaa572d343318b66aa53359444655278cc62d82a92c61b16c1548e36f9318aa43180c1a388808e671c4400684570a1a144c301854b0696123c39981a0aa3f293c847551d975a21b4584951b8c362c3aa8cc56b08ba116c28984a90a95545e1c5802eaa2b12dca89c51308ad5446074811f06a9543e017950d89ca3f0aa85c7a50f8a3db4a06d2e52819051614b83ce80ab051402a809eaa132dec3088b56a80f11ac24e89b31329462e4649406942f1d1450b935499c3071c18782f2931723048c5898a82b30c04670413982b21abc09c80b4aa0f075ca82c7e90e5136be4648daeaa070aec3b3821ca73b10ec9ce5501908620f4144825d0ee60af2a58c02f184e52c29f2c1b927c935f62b28d7ca9ff1dcca2354fd858e2592a7dc80b114153760ef94dca9f31cdc3a0876103c953de3b094f583763082a79c1c305e553c63b087389ffb03547fe54ef914a4a52a76c43b1d6d53ae3428ea4a9d30d949c291970679539e49380da98ab315443f8395197d53964048beca9c706a4466545b8eda516a8e7c689239d53861578214a8b72054a2d520b9002482a488c06915de244458c54df86de0f82a6ec7610e79536e2438740a9b30a3442151ad90f6349c8d651178a92053c608424f849e0a940ff415d82ba445aa6bc845107a09a415e54d5927623d2a69c8011166227aa68c4ed285d533e244803ea99b046c0be4091808602424c6c35f191a525c4c65223893e488c25154cb8036132aa64c8111141531e76a808300520732a62ccb11e65336e184801310ae336c05954c38a72122aa60c1c105dd52fe6598948a97b007c06754bb88fa16b2367c01f019a031c36785d6a9730ac442054b78a3a22eca5b840b023a00bc131834ea96f1474134802f022e0d428fac7ed23e9460e2809182a96b1d9c51554b38786226a92ac7e50dca49528f5d1eb109d52c603d82ec87af0e1c68d82ed00f6341a1eac6630c3652c443883d510a6293452b8c6714020f5c67f43d58cc60f541ee8e6b19fd52c630d866314ca297c5348cd718ce28044298cff07b21abaa57c6110bd9461e3038dcea2730dbc4c78a6514e644e41f08bad1b96094c9588107230d52b63d58a0994124362a55c579001d52a64628e829ed70e247b5531b8c824c6aa53ca7f294b0c1c56b4c6f8db631bc36852959b72349c94a54a38b921dec75d529590fa4a5443d54a18c0e10ec83b93cca93f0c4c91f434386860cfc16282c706d20d9c5dc549d83761c62a4dc7e51d2e37f2a4cc6431ed9525e6588c60a92b21fc693887a998728f436e8cc2a06f1ce481b873ca927070438d5491900e00fa8ebc8b3291a2024403803f0786475a11cc239007d523e3209284a91b226444d814f0d123b3aa45c1bd072e0bc2a44c7410e721d7c2455487902e226a7e5d487072e0e647e5548785e252042c78cbf1101521641b86d4a907195c2a288890e821f945a4548181020bc2a3fc37f06fa00baa3ec93502c951ee3af8d789f9700bc65f8fcaa8f3)) (q (ReplayFast.packedGroup 6 0x2be430d8af2ac472bf41d68b12aa5754ac5c355a98ad656a2b0fc6c10815578ea8087a4ab87587c73f95e315f156a69d587730eb61dc4b278711069610ac3a195a308ae56a43d187a91da6144c3f188270ffa08e4b3285712b86599c2b883592a5a2bac574964d109e293c65888712c5a5912ae1d52d2b8639a4b309622accf102c0a1813d0c0559963408603027a1b5ab31c2390341598657c866315e9597e6aa8adaacbb2c2458c9237161d593e5e2964e84570d0419e827f0455596e5609237158d596634a834b2465593e2b5964eacaf0dbc57756558ff6227ab29d44b174d23fe08a88feaca32b646e88ae4ac9f0d2cb27867f246512e6079802b0222115c25d84b90da5593e9d5834b0ae248cc21587430ee21d6c32b8aeb15d259364278a4d1a725924745964b8c362b82b24cb391662374458e528f823e4a3a073c0e7001d591e0348d54ac8b2d1430d8b30ac87101c205831b1e355596ab28abaac8353540d9563f9aaa042c7455099a132213ab1ec329148958ee30d8b62ac731e8c14a87a8ac6f0c0453f5635836e0682b09c1c305d5580e9c28ac6a7574eacb0996032c6715ac773839f1da5587688f95caac274eac1a5842b0e8615ac2b885791b36117422d839f005a1d943bf87a30f523b4ca1787fb104e1ff40ce82392c3a1a04b09561d8fc65874a9695c32c6610340b78ed4ac670bd43f18ae92c633a6cb17cadd2c5b198c57055c3aaea0bc4175805b05ea570c5808d5515e5570eae18f0cac5705cc956561d9cd22c0457d8a9f27922aec57e82ff2c3958a6027800eac4f08e43d2562584661ea2b0bc0e301da585ab11ce6916022c14b10cfef1d35587e58d8b0b1c062c3ab0ec85117f2458ab0bd617005d586e3fc87a2ac2f436c00755f380f2003aab4cb4f16f6374459655459dc22ae29d5c42b0e864eac2b585710af2366c22e845b073e00ac01684f50eca1dfc651951f1f5621ec45e95f30c06195caa28fbb14e6335c847554596ea2c145c38b6b16fa2adc5a08b512ad255147458a4f149a279430e8d39058e585c93c55f381e600e4007824303d257cc0d0561996962d94b038cfeac2f11b42ce55c3ab8629cab0acb95157155ee5ba8b83171255ec5d18eb8aa3f2baca8f9610ac2712ec25c86d0ac232b8c5738fd51f61583e57d8aff27921b7c383560d95f60eb4588560b96060eb458c56098fca39fab03caff075a2c529d5c34b08561d0c2b585710af248cc6cd845d08b61a5433f8bc5005612ec25e87650efe2f84404889b116655d40c08aeb27560bd497b95c701060bb2b02c1af15a1580e31b8d9aac030acc42155878c5a366a9d5d3ab2b0e57fe5b88b372a4a3a2a9d5cb7f1b8e2cec9d58b64ab0f1ebc73c8beb14aa561c4278b00abfb57144388eb91b8d57ee33e854aabf30a4c1468270abef2c446e58ac8abeb08d43d455f383462ba46519576abe32d2c3318b64a1eb43d45a355efa49654d2af6d5a706a93e0e34988111f0557aeae78d9aabd3052c01f55e797aa0e2488a55e58ee6572aaf1ce0315e9225e2f888970f45578631695ceabbf2c047338aceabbb252458455db996a213a6c9c8bb1b255766319802e869715dc1a555d39676574c5a055d7967e3a2c5c255d59d162cfaae9d24b16715746090812305e156d601d95b499c3309c67055b7853622621a5c56b2b6e0d2cae7c7711b4d57367458af29aa7354c2c055cb9cd22b52ae4c36506be2af2ae3cfef14c62c5aae2cafb12922c42ae1ccd72b83214457455bf984e0bb2a6cc29b29b156f646291b0ab77032419155b98e82328aadbc56b2b6d46de4278a4f196221c45b48b19236e2a5aadbd5ad069556d601e83d0a09322ec82455b3857255f2ad8cb371d162dc2ad7ca1317d6321c52a884f0b022cf2ad6c5771b3556ae97282f0ab53568cad48456aa3f2834a8f55a9805a50baad3c0f1001d569671d924a93632e1c5978ab715a62df45a88a9908d626c40ac559d96522ac45bb8b4b2b3a2a4a8d0d24b15fa0afc1b291a1270953a615f94e8ab4714342108456ab4346c401755618a1a1084ab0559f9ffe2a5aacec46b221d566e5c38b7f16562d345bc924b08d6566671d8e04ab2f0afc1ad833cab2b0afc17d86e528bd564e7348b04ab232c549258b12ab1f108400753c9a7922aeaa05d40b159556362358ec8ab171b7c57f5589883e122aac3ca5514ce213c9928b16ab0b2e043f28b7aab070c5417655818972144c2b3557f97f239e25cacb9515d155f645f884286970d2c5ec556380a2558aabdcfb5171155e625c851308bd55de98c8ae2aaeb00ac01683a0895312a420f845aaae72c441b78ac8aae30dbc7bf556b94e6335caa5434b8ad60d2a44ac5a909151cce2b3884286971ccc006889506961c44ab5803f01de053c3018ecd09ca5582ab5c2972a4308dc0d04bc7878e00fa1a5c8950e660034215839f08b612a41a587650ef6053c01f83c5077608dc6788bc69a27529c4284bc78efe0e9c9748bc72ad50d2e97483a72a42180c077834b007e33c414d83c503423f1c0d1877b1a2555be553934d161555a655b934d1635225639995690ee22252ab2cb0115e643a4540553b85360a4c3d248958e6655a425c84a909760034215845d073e559c0159565005a002401f80f30536180c3d188950ae23f1c350953b0f02074467283caaa77) (q (ReplayFast.packedGroup 6 0x17f407786030cae2b8c56d8ae515ba4c64381963f1aaa16742cf8257008611b45dc45fd8ad615c48ad8579010e06042fe515b9946550c5598b71159e2de45bf952b035e456c3f292c7265517f665185712a86213c5268c670bfa2b1c561940b1c0517f62b58571109e29545fa8a4f18ee293465195412a9a152c2fe8357033e520c04480c915c62b6cabb8de7035e29eaaa6cca32a42074c57195771bfa55327e4c56b06920e7c2bc80ed2cbe0d2c07683490d7615ac22e802d180e116c3bf81d1097600ac254839f2af210ac3a194ab2b5e59747e455af994657fcad795152aaa282c5098965190e59bcb2d82cf2d115456b028ab49f9359c41d288c92cfa3f2235dc56b06921d9422d43498eb615e400780ed180e1c441a484bb0ad65454ad185710bae4b3c247965d08ae00b4015834b25d21aecb4896939192310ab48c7430ae215ac2eb965d074a3ce4a9095fb0fc62ba44278a5517ea2b94b46cae715ba54b67278ad886931d6c38885790ee20d24a96800f01da15acad1965d08ae144c016802b0ae2123c603834b2ce20e944648c430cfa3f22b38d65d06a23ce42fe95210da2208cafd5659944a1e5aa96c579001e15c42b58c0706921dc4ad180ed08561d0c97487732cb254b4a1e96712a56213c5278a4d18ee319cb3787e5187e380c59893ab1d150d2607692cf0af2003c2b8856b01da22041c08c070ee2115c01595a30e2210ac3a192e9178a1dcc1a486572d195a3e3f28ea0a907195c6338d390b3e2d2ca418b50ad1b2ba442b8a4d2d0f34e44d8d65115b90d2600f85710ad615e4043860301de0d240c0809f019215c42bc96871361567611e83569e5b4b9479695aa980f15ac603533396522ddc999959cad1706e49c3567b86f6551aaf5c7e31d35301eaf58c06aa3f2e145c48b7b169e2e04596884f0dca59ea35dc67d0d763f22603cc0708b61deca8f558f8c362ceaa8fcc0701da0d2cac787432a3d5a2673c8ba31be15a0e5c28ab516f62c643f29682aa3f15e40078d1b25d210aca8f4fc9807e54847e4828b108556beaff8707263256bc59e8b850c362d9aaffd5ff16e55a169b48956acbb03bc3408602980f1dbc38890c7180d5486a90803e980f1c44076834b2b1e15e468d842b0e861dc422b802b09ea4c8cb2c8c072d0a15c4165832b0bc254b4b38952b2a6a213c5ec8a4f14aa29340c38c77144a2fd4633965d2cde37f4702924b0fca1b940e9853102760ebc4b281a1174e08844dc82c90f3a000c26b56858af2597e974800e980f03b41a5958f0af21c443b8845700565964289802d08565a14b2f867d0d02301c007565f8af21d0c301968900b6597c574568985e20d24576968795d22b9cb4381d30342003ab43c84f14aa2fd46fe8ae4ad0b543c76996390ffa599401f5683860a3a6a991c37b0dde4c8ab2cd65901da0d2c5ec92330d26301e2fe8c07007d546633f9518ad031feca87558f8a1a0e7c9728711069e0d44ad580f1171608c4ac7469f807a1a7a076c56b01d9593e5b68aaf162628f456555e197461c0a076c0ed2bc258ee3bd845aabc31dbc07655cfa3922ce29d5d645169d4726b1d8b7a9d9b0bc417583190105165e45691c881db4eac07685970c6e573a2cbd3ab0eb63b34076851927561c443a187710ee6369c2cb95e115d14f669ec8948abc318b4af08c292b95578630295e11cd2213c5818a4f2c3b32c4ad455e18c0a0bc4177835905ea2144aeaca4f196221c45755581891a16b2a5fd4bf109d49567458b08987f2c8c5a28b6316ca2aac61f8ac69d9b2ba41a580ed27563b3492a84530ae218d42cb85190c0a1c443a18773109e57545278a5519622fd4ac087e30ff657847138b7b169e2cb47278b80abc30ae4459840b080e30a4aef816f064d560645991b1113e14ecac055df90125242aeacaeb109e293c6588e2705e256a643895c91576372c5775563ab92595c55d52558a321814388842b0e86195492a8b85167a16044e88a652ba2577a92ac6052b9a213caea8a4f18ee32c473395d12cb53b3607695e1275503b69d5875b15d2593c76693ab01da558c3b887431f562bb42b8884f149a319c69c96192c124954ad48af115fa2bd4af7c6631ba149565858b1324aa2c1aad4c3ad2bde246aab1cdf501d93b369d5964f01da1dcc43d8881117a3b4c286961c81db15ac0764e9998ce2b9457387e5097358bc44440ed8ae203b2121c7e51d3103b69d587712b46593c3ad877301da56a4388842b0e862bb457484b92ce2213c32b8a4f0c0631dcab1966f28d6090a25ccae90e86593c9d587710ee62bb422b851301da0d2c25c88c91886195c33e803f056655b43f18e9b05ea46f47eb44b9ab461d0c76686030af212e2b04cb6315f2582458752558cc6495261fc6e505fe11ac61f567f90761032b3ec67d0da159ee3f28c631a5d59e657883ad160d59de08383e481e7180c2bc80f2ace359c4a9e884f16fe59d65958b4d2ce71f943728ea0ace3293c5268c7718ce2224b3787e516f62ce491b8b62acdf2e045b29237167558c644696070fca588a766c657109e31a47dd40edab52593c9d587110e861dc43ad87730ad603b2121cae50fca58c2076c03b1d9a00e42158457005a090c0f481a1001e03b430186570d0254b4574884f2cdb2934b35cc672cd32224b33cae52c9b1f94573562d9606) (ReplayFast.packedGroup 6 0x139c50292cf1f561d0c24181bf03362f5443d8881106e208c41c838b005e147c26e92d9074e15c442b8a4d1997319c6659535249657c296cc357053a4b62241c77300c203b438d84e71f563fbc5028743039609ac98a84830cae301a273cd1b03922f52241c0ed00c21c6c9678fab0ee61d0c0e5826b222a20dc411800f10ae29545fa8fef0906139c42b8a4d18ce0e9cb33888a89cf072c1328a052d5603bcaa0448389ce152c23084832d7e2ddca9a9576ada7335c6ff4d4b9a96222ab68c6052bb55b3e110834ead97576425fc6d7097e1b529e0d3c116f555ae1d3956b111501860308aecad572814b5581caa9630c44a58406195d203b4b548061238a4e843b980ed0e86213cb65871aad9b1f8c86d56cb940a1e943f1931f074e12a6254803ea38b1ffc8e255d98c5e5762b19c5bb231557fe1de803ea7bf4f7c0e553a189d61ff43d1406195da018432b87710ee61d0c2b896cd274257faa9ec3bb2c094e862b582a58596195c19593a10cfa1a04b658b7b155e2c9c5bb8b39169254f401f8a4f14aa293452b8273199a31dc65888e318ce34e4491933b111222342cf83a7026e47d448482a501425b3c31289570f6e21bc1ac8371162623241889632ad9f160c4388109008601b2152cb490b3e04dc47b898712022504548830900260edc812815d054a255ab66c57100c21dc43a186570ad65b22b65c84f149a319c69c88890fca456e8ad8b28ad9357fc4278a4f149a31dc6588c671a725b24444888d26562dec5938b3915962d2414387eb0b3e4cec09b96cb0c4a255c88dc37522355b2e2c1887100d60dd44ab56c998ce34e444487e526554e864278a4f149a295c66b8cb118ce2804444888d27420a1c3f587e516f62c9c59c8b631d5a47249b290bb10e21abc3db895702b65182a4dc37510e13bd677a8b79167a2acc5958b8516fe2b3c5b3861b0fca526c44481d514e629c453b89d1143632c450091252b5a4d947af90bb08ca5b1e3db8bb89deb213c5278a4d14ae32c46338a0111122234143940b27421f945bd8b3916c623cc8e48ef4a7432234444828717022ca459d8b650c364e849b246bb8fca1aec70156738fe223f2030c56b0ee21dcc076874300c215c4b548c3ea87b07045ec4c3f95da50f461f9672ad471f9474f4c3f909e293469c8c3f16962d94331932a987f213c5268c6714aa2fd45278c770fca38146fe8c3f2d46222429893ab154e2cc458f8ac30cd24494b62c465213d5b0e9258ae6a78700b49e156c194aa2fd4b5fce0515cd59ce5958b7f169a54acb3956a98af25aa2b5eceff2a015a8e7018c3ead3f4eacb5154839fde215c5268cd718ce5a7a991c35106aa0a4c120406180c215e43b887730e865af42b896930ac6157476380e9005e520c0e49322ad7b15e43b887730ae24e6407696a8ad675acc57356a98e365a362bb81c1001d4e663a18aed2d1a2de459e8b2b170a2dfc58b8acf2b362d341d883af2d7a11ac5328d3d267e4e645d6568d8e865a32b52cccd12ad5a3642b8a4d18ce3fbc66b969f14aa2fd46038ae5110e5a32b4fd5911116502cb4f924b22722deab4fd13917015a0e13583a480c318bc319802f0ee21dcc3a180610ae2520c0e485792645520e464969f074e0eec1de959b15da3fac4288a4d18ce222c3f191b113eb157401f40618c5e18cc01782450c0a1a943b887730e86520c59f8b7b17022ad45c28b89165a2c6437287e52d060c144288a4f14aa2934a8f8c7717ea319c2cd8e052a0e43f4925846508d20d841d888d113ea01846e754838e8603b43b987710c5e18cc0178571290654b60e4871aa9071814b5296bd14ca5a9c4388aed2d52520ca968ae4ad7b335cb5e885716f211ac59556bd9436335c42b95ad170d5aae1358352ab5b2de47028b7e81db15acb5595ad01d95aee404889ead732c5c1b78acead6f098443e56b59e162bb2b59c84f0fca4c7aa5fd5d72b9a52fc92a56b18bee4022b57d2e51d995ab6364840aad5715ac07685190ee215dc22b56a994322fd46588a5510ae2b3c6e58b16ad4f2b346e58b14ad4b2d347f796a3969a2b0c58588512556293ab50cb7f1d162ceaafdc55d2bf55a7e46482b928fe102c203817b064d5a7636e8d2ead37213c5278cb12bfa2baab4cc6e50e555a5e1af8b04ad2b09843d44c038712300a076c57701d959964619664ad23020c522565b9946596ab3ec67d0d0200fab3acae12ce3186c56d558fab1e2d92b2fc37b062658cab2dca0f14361c0caa9563bac763ec4566563b9f6242fc5585633869e0a24203563196522ac45668b3b24da2a4ab02c2b3081558065399668abc31b7caf08df0a90b521436955ff96fe59d45bc55af8c364f62abfd631111155e656081af15494cae9958b28aaef3a6caa6c7e515c9550e427957f13b1550601f81e70539520ea0587e516f60dbc58949d996522764995cb7722b737445a54fc990d61622603d6671d351aee53986e5143634ba2fec8ab18f112f655787e5156112ee40488b32c0112a6077835688b7548c7d887af2a290e7e2a285490e810d2e0f1803e869308c40d040ed8ad603b4b1d876f01db15e42b8856b01da301c1a5842b0e860d2422e845b2af20e7c254802b005a13d425d84bd0d763f2443d888106b20e045e296330efe4b3c4118ca303a2003c0c3915b109e293c5268a0d1a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ce0d782ff10a2293c5068707086a46ec2838a5517ea238c93e8a5911ce29346338ce318861fbca2e83b11be5517617f88fd145a1efc010945d058649fa6f9d31d0f7e28b451888fd11f204b41b683e0988706bc17f8851149e2834383843505fe214452a8bf50e4e1ca45268c67149e3a6c4458531027648b484f441180c2062465187830e8610445578acb16da46ec3d687b30f6215ac59c8fab15962abc17f8851149e338c5b681af2c9e2bf45898851149a319c5278ce3141a310c3f58df3111a0ec4784806b06da0b826f9c7eb10a229644738a4d18ce293c63b8a0d110e37cc8e68f089be704b433483e116c60d643188df298872c4c4288a4d18ce293c6718c771d36222c09d83af18864b3ca9a5621827a55ae088817c9887195c2f0859b1886199c5b18631117a43562b285b70da1310e33c895722260b0486a441183123eac03087430ad6215c52a8bf51bfa2934633924b05061f94b108e050a62293c5128ce3141a3fbc65185e115c6104454d8abd15820d8487e83ad1bde253c4dc89e505930b2400184d70f2a1e743d9827c88230a0c09d85310ca2104455288fd006e37bc478894300d649cc0ec44118ca20a0c29881a5237606bc2084a1784fa1e720c4c0610e8606241e98c4316f62dcc5c08ab52b0a2b4417f88511d36285c52a8a4d03ae2fd4633956b1c09310e030874318862b9ab59c027253a268421f462d8c5a4b12b54cdf12d3f0b3c4f2556ba49614c409d81a51a69520e2f0859b2a961f8ca41554b919215942db867b23625764368548390a229346338a5517ea293c63b8e9b0e4e43f444585310276444c33c4c43aa96310c5278a0d29062abc5658b6d2a9f06bc9895483aa96293c5128cb119461f94ab58ae31be21ebc1ac88ddad9e1e5a208c3610e0e1ec44a789b9082209f426b8c0c831301843a185e1031120e65658b131bd62db20c4c857149a319c52a8bf5149e28946588a0d2906328c57188391e162b9c5728aeb2a9e4da498988870f5e37f47028eb91be210442828255031230543cb853111ba08a2af8c479001d57962b1802eab830c141838a7aab372bf43f28afe97ef2fdc6f2406180c22bb28bed59b03922f548be559b84d61f240e0911f09ca50ba9cccf0d15a937d601d86811d8d0a965148a7480c30a9438687d300c237d49cc871b039207045ea942f22fa139488f539995d20a943e980611f561d0c56a8ae51e165aca6fac2a51bea1f4c03095e49beb1f4c3188df49deb01ec1794ccb8dce1c9a524ca4f1962335c1b293850f5a2922152caed0e1a0a9466587c12d510a961528ae89d53241c4e58ef4949325f4539833b1116088475442a5854a332c3e087730e1a1d0c524531f88d629545fa931f1a5e1cb41d983b50dd24bc28d0c365057e0cea867c2ff061229f2524d54b149a319c56a8a4911162a740d28ab894931f8c52487a49deb127c25084ff0aa9332e57682a50ee21dcc3a18cca865b0d9c1b4832d219e4152665cae9109e293c52a8a4d17ea319c56a8a9d15ca2b9c7028dfd24962b642348465076a427c1638a408e1b1c340764c43aa96293c5268cd71962319c56a8ab915ce46840d28a9c987f08f400747a18c061e841aa470f944a1e52152c0610e1e1eb43a187c10ee61dc43ea8d17105620bc41680e9273251fc61f8c432b562ebc7b98081074e0eec01f868d15da0a94acd4c438ad6195c3a18ef50cf65b245764c3fa8fe03a461f95ab25ce57445d7811905ea0e9c36b857115da566c6658c3c987f15acae08571188630faae0c605023a103c17a95c1149e5756658886d15d54e663a193992baa56ac973807b0651575632b87ad15d23fbc4288839149e2e2458d8ad319622eb277ac6570e863bd4576539981d220b441587ad0e8615ac9cc92e52b5657441a88119074e1b5c2b8959b2a3e213c73a8a4d10da319c66595d30c362daa9ccc56b0ae24e62ae3d5112ab73744ae755118ab22cb2a48cfef2be22ae29e0cf491b951b3eae3884f149e31dc9e08a4d1a72293c65886cf2baa16749d546cf8c6a5a7c438846b0ab32c7430d8b22890703b438d943d01da1c6c24187710ee601843a18a052d7a072c0048559292222c4459968301d254441ab83c715d615ac1928571013e1b3c574884f149e31dc56d8ab915c2490453f549183962814a4883c5077e0d1c60082bd2ab6201c29b8842a923066c1ab80e901de5a0cb5f803f0d265242b5fc80905660a722acc0ed0ab20d5441b80e9005e180428f56bd837e2f62b33cc01069d57c64288a4f196255de6e58ad68bef1a4c5fd448380c203b43a1871b090617dc0e481c12aee0d643028ae92baa213a31acb2d08d62d3a2fbc8b311621dcc50295f10c6a3e6c2fb8354abe322c42b593c2abcf201c4215491900e227a241c0ed0e361dcc030848303920704abb92e506f61454b5e95e7078a0f1c15e94911085579e1ab85f301de577c44f55778bee4c8a241c77300c2281424195770c6a15640918f9b005e0efc28a8357097617cc0779491113d15661aa834f01d20f141df8c01005e0af44038559108555de3b98a0504d606fc9e193152a8315b400752d9940a0d3a241c773140a5764132826b069e0f141e38cc7007d0186076806109061c6c2738c070ee6208c50287a4980f579c43d48399fde301a241caed15d21dcc07680610e36) (ReplayFast.packedGroup 6 0x347444683b1174e23f44e196de8d4f0f4c465934d060a3a6c35387e3005a1f1427285612a7e210c14487a691df1b74012806103121e0c3a185652dfa23bc17a830506125b2c33d86810cfa281c6b288c90aca222444687e3074e5c140bc85e50819281e4278b0b007e293c5268ccd04e6319c69c859f13ca223409b8a06ad9737fc5268c670aca5bf444487e32d962b5a503c9010096246404748ef831201843c185652dfa00942498743140e19ec340867d11de5bdc56d57059eda5682721cc271c862ebab81c7ff05660eec9f5840aadef214452a8bf52df21b745268d3918ce3a6c68e888d0fc60e9cb6d8b0b007e232415993eb08162d3cb778c27158523be56d88510d4f0f4c36e8a4f141a29346338785111a23bc89e86a6940f01843a181890f061594b7e8025140e5bdc58495eb2d955bde3a1885114aa2fd4b7c86dd149a34e463385652dfa3a6c68e888d0fc65b2c58c96f72db62c2ab7bca4d18ce22341d38d1d0e861594b7e84930b365bbc7dd8abd2d7f4b9484bc3511c870d3c07496f2940f2b6c1e987430dba21445278a0d0aca5bf43c28e43227a1a9c5034e438e8621442b296fd11df0f4c52a8bf52df21b745278a4d18ce1e1468e888d03de1a9eb7b8df315a107be65891ef2dad009603081890f065afc0f7802515c9094e7d58b12804b2a743a18253004a2142129c305212d00960128ada8163295c5008a4f141a05849ac86b509fe5162012c74314aa2fd4b7c86dd149e283452b892311c631dcb7387c30926390c010802513ee06b4129916303fe10d447797010cce19a493f88fd11d6005c02f85830d4e279402580b091df293c50689f70dba29545fa8a5911ce238c63b88690f0a37cc98e88ef2dff5bfc5634e43adce390ab80cfab161d5bfe1d383ad15f2346c7b58bd483df07bc5725107a20e222c13c828303f15bf63e280ed28b907be0f78a9cadf71eecb6ac37110dd07be3a1884f03de5afc03087830e865b54182830915b62bac52a8bf52df2293c506913d149e47bc52b8a01149a319c658849315c2199c334861b11fa407443889c3020a5b8e2a986b4adab2bac5278a0d227a47bc3a18a5517ea5be452b8a011962124cb6a8b350cce19a45d388fd1782270c310855310e2041435a56d5949e283489e8e438e86124c5708a5517ea5be436e8a4f18ee198c33386692daa5b8c4804c438cce19a45d38bc10c420dcc43841ef8e86213c03087832d7e1b740c48a4f141a390c62182cb03de2baab7cc1d70fe24d52b7bc3a72c164b941a78f2506a208d40e68b8b05e1281e52c88e7149e283450356f5967e10f4aeb954b8a121c0a0f7c56528ba2b6c52791ef149a319c3a18a5517ea4da4506913d196231dc35286570bc25bb44458cd10fc6520cb75812d2d9607bc1828ad683df195cb658a4f14aa2fd452c88e703de552c58556cb8aca2324b6587c723615b2e01781792d955bce11a802eaa97195caa58ad683df283489e87430dba32c463b8493267e0f8c1f08bc111e20d7c4d296c913ca240c023800308e21cac0f7870510d6160ab78cbbd001d51763e284e5269318bc28f522994b2239c5278cb106e64d2443851ef996228343dc91ef28b1310e3a186dd14aa2fd45278a0d11c6338c32b878524522b4459f951505fe310c6f991bb24fa1c1c3f187ef1632141c21a954b28ba19dc5a752298e862b6c5268c670bc21a945278a0d227a5bb444587e319a21b749a98a5517ea4da46588c770cae124ca4196ef1586552c7f79228addf1b745278a0d26a644f452a8bf5196206bc99e8707178223d421a89a52d9248b446a5229949a319c52a8bf526d2293c66b86dd24522b5c89c8ab8addb1b745278a0d26a629346338a5517ea4da46588c77110e04ec39385312dd7520c33c56e9828e00fab73c631262d5b96272851ea67b0ddc99e56e3934e5b22aa5c8c90aca16dcaa586d10f8e5762b70c0271782272c5d38553025a1aca721c7430856390c07656df9782154c310815f0d615b7612f937aadb7167ca2f81370096167401b912113120b141db56d9a6ca186c756910928c221c2914c67b24515b5e99f923c831306245734a07a63a27da477c3050cd2199c44383af21fa5b5448089f7035a094c12c88ef03fe281c00b54838cee2e9cb678bc0a45323242b28a0d227a32c4a4185b70f5a48a436856d58cd2444ab67c625239621c2b64c00503aa11c43955353887a1ee4381418983122b924c1c8db130623c4444888d0fd647d482a83b106f146b631888bd23590b2629691de8313062403087432d7e0b2454e50c3911229c45128cb114e6283c72b93131cf237c460a850504aa043429588d923bd30365278a55149a28346588bf518ce4c4c73c8eb91be238149b4924b04aa141408689468593090c6b582cb194617844278a55149a2fd463382c91bf90cce5068cb126a50b26702924b0a6228940ea81d70fca0d84199894f1cfe0b244f24333827614c451281d7006e26241db833313c90b2616480250452430a199c2c70666427c20b8c0c859326e44a782c8ad7f018457156bd919210460bd8d7c831301846518743031221a42088b6f16ee2b3455891bb035e0bfc3d68851149e283467187070ad6141c59d84351be62c5445f8dd3048a41ac5ea8aff232b0e044414dd385fe1efc5168a3111f201ac8ca8dd305b9)) (q (ReplayFast.packedGroup 6 0x5bb4524563590e221b412c9634ae4f5344076945d005e15e407c86a5149a319c52a8bf5149e1d0cb9585712e4e0afcb99c9652e631b745725727996231dc5068acb157e2b04b938ac2ae5729346338a5517ea293c65885e115e62aec57e800f147647bc9b4972511e25bb40938cd111f949560db9707002e5cac2bc87430efe0b2cb978a4f29a207b449e866324aa15c49d55255949e32c43a1877f29a221c41ac800f03720bac1879254ae4b4e84b92493d941a2d8c5918b35001e1b748f7843b030e376461787bb036624f4b1f88f8ae5f293c6588af115e62be4b168afd234e5cbc438420f8242574410782eca9a30034a68572f8f72293c63b8af115e62be457e843b03121624b96c10928c15cae2bc86572bb215dc076945d005e1dfc2b8800f2e56208c41286d10dae05dc2ee572ba74206e43bf962702da52149c3c5dd00f64e1a92ac94924aa5c7421d8b08ae4f10ec36e91ef26d219d498c945904ae520ab92c03f0ffe589ab66c8c91a5106deb838061002e1d0c0db8b732d9a213c5278a4d1962319c2b5806115f62dcca9297271cce2b22b66cafb048a1e143a1856b166e213c5278a4d1962319cb668ac91cce4e1499e8623254d5b362b58afb0aee5c94b668b10836f15ac0db563590e221b43dc97110cce19a4b1a8e6706d25a14565571195f2399c563563595765c4457e41b7ac6a2bac3a18017109e293c658857729560adc0db83592cea21c2b93c577002e0adc2bc97272c5a003c86d81b70fc60e3478657279c4e5c9ab94cad12dd70afc4b256cd8af239fcb66800eac6b5bacb8380172c6a15e432b8577056e5ca4464800f21b64e8441287ff27e61b5ab94c39d2e4f003c0dbc1b7046609c2b1ac7432e4a58d4427572583860adc014802d061e2324613972105e615e40415635949a319c52a8bf50aee1d0c2bc800f0466436cb1a87e303a6222c9aa9622add75c1c00b877f0e861814b75970d1cea1d0c4278a4f18ee0adc30295a9119221c41ac97212a8a401459c8acb1bb62a42364c1730d9251a4ab65721863605ec20756eb8e8639d42f08743002e1dfcb8382450d4a5c340e182b71c4e09c411793a1007e049cb9097232dd6213ab91cafd12922c4ab90c8c902e634a2b75d6eb2bbb577457956eb94aa2fd45268c6726d2293c63b886d0f725bacb768cd0ae3b2bc44a48b06ae0f195c03080170efe1d0cb8387ad1eda15ac074884f149e2834658971d2e3f5c6c5b9571d8f5a21b4437860506b21e82b8dcb7b165a506459f571981d257643d0971782361b5ab8ac4e525d15c4e2b89526ae233d7cb4257078e86213c5268c670aee5c1c3d287a90fc6180444583a706ad5036a06802eae1f17d4afa570d965a2cfcb85c43b1d1551762b1945cae0b0e0c15b9704ae1315dc2bc8c3f0f495c1e11e94aaae0b08d40e1827087730c0c1dc5701a54657b63568bc10a4a56b64e29516977b08d486d8bbd2bd938ee5bc8b7f0fca430c4448e3b2b595bfe9748f2509ca51fab7bca6522725b5e1d796d6addf25b489c4e13804e2f044e58e12adc31fbc23787269c272e9c2a98e12adbf154c3564017802e2ba2affc3bb2bfd545e5d3855302b61ac2a86c7b926a62e8c9b253dda27a2e8cb7d5113941a25ec89e88f9178225545d38135067e4f7419e5097957646ec54f4df3a8fe425a353c4ed001d06265278a55149a32c48f78bf518ce5bec9b48c42802f15ac00b4025846a1e9200bcae5004a01840c487830d4e005c5714bcb97a22f2a649ce6915f5005e3e180ed2226124c3a196e7002e2a944278a4f149a295c5068c6714022aac36e88891a3a1fc452886050c3218741ed96e11cd2091454f8c93005d005eb7387c301da1d0c00b436d8dba46ec182934d149e283467182d906d6458c1b68507215d005e56d91130926005c4278a4d18ce22243f8884f149e295c5068ce3140237ca00bc305269a3a6c5278a55149a295c3f88c7711c6319c5008016a2271f0c27285610c76147a6f9cd1d0dba1f0cb808a510c0a186430e83db2dc227dc0d6825922c615fcaaf8fef05c22af2528c6af0d5a04b447e89c30aa610f42818702802f223468e86dd0f8621a43c28493076237ccb7f801714a23dae27285610a3d29461ed8ab891df425c7b5951687b7447c440401791fa23ac182860517aa1abc528824507b6005c88981a703fd1a9e0308ae3153a23bc01280610f06124c3a186a7167e2cd44278a4f14aa293452b8cd7141a47bc5fa8c6714023ab489e96f91a3a5b82721cd1d20aa2232503d15520a91a9e3a1884f004a06245268c6711121f8ca86802500c2281c17f86a711de06243c1874315d62934633888d074e347452a8bf52df21b745278a57140234e46588cd7092647bcb6c8b0f158e5b7c721859f0b3a2be44f2813700960b1489056db86d24152503c743004a3a6c3f18189140e5436015950c940f1d0c03087830926009447786a7140e1b744288a4d1a723a6c3f887ef18ce2234b6d818915d65b7e5268c67111a0e9c5278a0d14ae28046588cd723de44f4b7796d9158e390cb65caf92a7f41548a8c62522a1281e36e8851149a34e45278e9b0fe21fbc633888d2db6295c5008cb119ae2c6458791ef2dde5b62353c8ef004a01840c4878309261d0c9a68a4f14aa293452b8cb117ea319c50096f90d4e2cfc59a96fb23de) (ReplayFast.packedGroup 6 0x25ec8f78c671cce06dc446917320aa253c085810105be06a41154a498dba3aac21d8e17109e293c5268a0d18ee32c48f78c671bb222343dd8a492a7e2aea528caf1163a2afc4278a4f149a32c48f78c67036e4cf4721493d964e2db459c8b7b1596213c5278a55149a31dc6588d6118ce28ec99e8889111a0a1c99d88f1146a1fcc2998529282107be3bf874303de0926592884f149a34e46e890ec83df1e143bf87430dba07bc5968b3f04922b4421d8e1703625c34284963483df1b743bf874314a2213c5278a55149a295c66b8a0d17ea319c50093691a3a24f456d8c67111a34748f78cb118ee283436e843b1c2e376412b81ef14925b64563493d927a2c72528c77f0e8630344278a4f14aa29345fa8c6726d23474444888d15b21f8c56d83a7141a31dc36e843b1c2e376412b87ad03de292455e82bb28fe2324ab6834f0816157411d93f294932594503c2d30b090e363c2818900c2005c3bf874314920e345bd8b73165a2cfc1248b030dba3aac70b884f04ae293452b8c67140222341d3960b22e6281c4f58b6921761efa1c6ca490312018400b877f0e8629441c68b2716722bf44278a4f149a295c6588c67140206dc444888d074e0a1cb1183b5140e47245b192bd10e12946165877f0e862c9459b8afb109e293c5268a5719ae32c46338a01111a246c1d3960d140e2d8485d96d8940f30346b8438d94920b2c0c487430dba2944755838d109e293c52a8a4d14ae335c65891ef17ea319c5009369111a3f2459a8af3036e281a7e4c88d23de32c450686dd1bb21eec0f796d92d950e365288a490312005c3a18c0d071a00bc07c8d650dba3aac444888d0fe20e9c6b88fc915e6246c5844fc98dba213c5278a0d23de37643dd90551f910e366b282450dba3aac444888d0fe20e9c1c68fc912362c244278a4f196247bca9f4fc995e62bbc42781ef149d0e3615b838c94a31b7452482cb0312005c3bf874315e229446068d651236223458383a71ae30aec18788c9184e101a606c5632df9294658e884f2a222c8c5278a4d14ae335c9ec950d1962319c50096d8871b0c3c1c688c9080d292600b836103121d0c4278a4d18ce222444687e3074e5afc015950e942f0dec9c1493daa22294459148ed8ca22e8c51d46758c3e1ee4436418983122ba21b0c7c72e090cb6333866922aa281c478967311150b5e5278a55149a28945fa8c671bfa381492582830a620d84232813b120226e44a08ded032207620c4c56b031106de3dd912c831306dc0308ca3002e1dfc3a185e103122db4a998b2516de2dcc59b884f149e29545268cb1144a2fd46338dfd1c0a393c92582830a62119409d83610cf2253c4dc861b26ca21c43db87b5065a135c50b42499ae25c6a0c4c061036e005c3bf87430bc206244278a4f14aa293433a8ca303da293c52a893d141a31dc6588d6105ae328c5278a0d127a4d4c5268c6714aa2fd465882cb04925cbc60686670cd24554a1c936516ee1eecb4242498596293c6588a0d127a328c0f686a511da4c4c6f88eb904aa0922476c6a5149e283449e8ca31652385c6ec81a304ae23b20c4c1b700c2328c00b877f03da1d0c6ff8a4f14aa29340c48675941a2fd46338b7b17022cb459f971b1bfa3814925843b1bde1ecc33a4189949e29545068c771962358449e818905af0b5c874861b16522b346ec8a3b08bd06265278a0d127a4d4c6588c7706560b2c5248c0d2872186c9b28b77165221c40c4843b2e5a3f22606cb63181a2d92524ca4f141a2924874c7af1bb230345934a49949e28349a986a5149a319c52a8bf5196231dc2f08b7716524da470b8dd904ae5bb466894830ae22d2a476c2cb194607b452788ed049224f659c8c0d167509265278a0d049237645938c0d165109263128a4f141a4d4c5268c6714aa2fd44bd87af10d62ddc5948aff11e223d4b769369185e253449d824903660b1419d48ed996231dc75c8e272bfa2ca459d830f08764de233ac2832c7e251a22fc7af0f722ca459d843b0c4a379c5e088ed138a005491142d7941a31dc6588eb910e22ca459d8acd185e10ec16b8588836f195c00b877f00c21d0c0db87ad105620b43e38f6d08be15ac5b98b370cea213c9878b6088bf06dc3e28f6d0f8e20b441587ad2e0e018400b877f0e8615ac07c865708be19d44278a4f141a32c449e971b10da4e14b16493d909e293c5068a4d18ce29545fa8cb124aa5cbc437886d06ce544449e8b6328322cd249ec6670cd2186c30f9685167119d6aec86d10dae05dc2b885dc836f15acb838061127a2bec5b980170efe2c945b681b701da195c0f68743166e213c5278cb1270e2b2415f83651cce43a43029525151e51740178177290a16ec5a386751492221c98f5387927a5c1c0db94d10cae005c030971301da5174aec802f29561dfc0dc972502da52142b89386927b06dc07680170efe1d0c2b5893d24ab2cfc5968b7b0dba385c4278a4f141a5c6c12b8c7708761e1492a8b69201a58d6b1f90aea4ab2cfc5968b7b0dba385c12b878528ba5c34017850901f242ba49ec743109e5c1c0db94d1002e1dfc0f68743149e29545268cb117ea319c92a97272c6a58b42bc8a4d18ce29545fa8a4f1962003cb928127127a199c8aa861b0c3e2ce4560936911fa5cae51d88f0927b293c65885e116c62cd449e82bf1476))) (q (q (ReplayFast.packedGroup 6 0x293c63b8f6b00b60bc41ac91b69ed7160c2c29511087654945b9487580f65a2c5ec420faa3e2d3a0b4c0170ff61e945de950f005253449bd8169041e00241948ed4841f545c00741698f06124ca878029002e1fec3d2937b177a5344015820f285224ec3a1807b17b25c9434a81692c2e04941ac857128d648cc1d38adb15d659d45758851149e32c4a8f8a5911ce295c5008a4d1a7229545fa88e318ee2834a5f97232b8a21d438086dd0f763daaa8fd3ab1616252457a551780ee58f2353c6a7002d46de8db964b15d5543e00b96810d4f1fec86d86a70f453daeb9195c529062b5c626935312924734876927d153d2ef600b87fb177a00ac014940d0f4608f4353c5790d4d2ef600b968106c2083c07680170ff61e0c7b5802f25ca2ef2107c017041e24ee452893aa78717dc5e3420fa852005c9e1820f0f0550d6b8e8b2c841f50d4091820ea9fb17dc01f54e1812a003a9e1c77f28524f0c00b5483961e252457c53c3a7861feca1a812102461e949bd82f0a8bb01d40075435a7865a02a14c0170ff619fca0cc8b11131504611a93872de14fae36e8c2d14de1c0a9c3c23526294e0e58982fb15954de62e8831500f605dc7be493ba8524b220d9ccb110de4cfc4f2837111ea063449d81b293e70774a704629804e27cc314531f847a068298bc11902360bb2987ca811506252454b52e19c42374280cc84320321e9a92ac8bf1106103c0ba8d06a47b05e4b66522391e246b6a7e88cca25b1f14b8a50d3a1a621fa876c8f1178223f44e2815b2dc5434e4158880a1870b0c46a50bb917a3822839cd1b10564b2a4d1c6dd11e22f0493f89a3119a2714a8b86652d9135963f387270a625c0200bc01715d92f2e144884294a318c443d882d2e2e341a4c1c14f21a523be14983508f7f0df4a3f95d91ee10b3e26e82cf0a3d152e15987ff27d50b5e13692e0859f206c2a542538fb60e4c4414249a8fe0eec20542438012020a0f7c30f0386085200bc01715d106264a6827c80c32c9c7958b28802f01845718ae503de1d0c0308017194607b40c482430bc2213c3f28a4d18ce0b5c795424383de2b9a0c4c1ef04921d0c03080170efe062459482431946260c57891ad14a22afa124cae503121d0c03080170efe07bc12482530ad6090c65188691676385c4278a4f14ae28345008dd904ae4b3c5b290bb0f7e4e74518861d11f1094e3a18243165109260c4874300c2005c3bf81ef059e328c2b5877f03da1d0c2f088ef259e213c1298a4f141a21a45b28b3b1c2e376412b82490c3a186485748ef91de260e2b88a4891df22f496542cf994618145ea86310c6e09144278ae3149a319c0f685e1149e0b3c1248f2b16524e7459d42cf964e4e7459c4249949e283452a8bf5149a319c124970b1676094e3f282d684932ca45918b1d249638146fe86630cce19a46f78283120e23f447889a908e210d4b1f41ef95d2260c0c4801700c21d0c12481ef04a62bec4278a4d18ce41ca129c7c301da094c5e5802b005a5b94412950e84a72f542f895f483df1dfc3a182cf03de23bc57e8d6504a523be3a188ee83df15ac3bf912d0e860b3c3e180ed247a43b44278a4d18ce1f0c0f78af31236557c58441ef8f860f6c4278a4d18ce22243f181ef09d61e8a0f7c84f149a319c44487f10fc6347444686dd149e430c2b38127174e488c0f79679057655f291ec77f0e860b3c98b512d8e860b3c477c84f149a319c3e180ed111a0e9c47790ed89ca147c41b887a859f1f0c5ea86370be2213c5268a5718ce2804afa888d1f5643b4b1142499306062400b877f00c21d0c167824916d941ce48d9072859f15ac3bf8743059e48f44278a4d18ce44b457e82539236094a91ec7430efe15ac91e512d8f8621ec4408823286a44b291ec84f149a34e46338a4f0dba0b3c3e18889111a1f8c1d3912d0ae21e8c7d588812c9227942729679223e374421d8e17158645ce1698d54a187159c4278a4d18ce223444487f10fc6347452b8a010dba293c50690c322e6488c0f78ad8a44738ec4f250c395e200fc6ec8e170562095cabe90c2a25b15dc2bc8fdf001d0b3e572884f14ae28045268c67059e43b63188bd5048a1814444888d1a3a1fc47d596792186246cb858b08a1872be45798aef21764a8c91e498395d201840c4898315c541ce7d58b109d2f0d6c17d83de930715c44c196e72a69260e36e96e70e86213c52787c3130621ec44089e510463b4c3d284e504c20f6c017838b1c76198c57a82bf158538ee57c82bf158d292658f86631645260e3e18bd50bea3b4cb5b87a8859f2f543e1970e83df213c5278a0d0dba385c6ec825720e65c2a0c4c0610e8617840c481ef059e2dc471d8b84859f17843a18061002e1dfc0c481ef0ae2547c16795331d2e554a167cca321862c9c5bb87af109e383c5278a4d141a32c46338df914923ae46f8810d13060b3c4b250c3a1863f2423596c1109d43a608382a69f933f245a550c396523f263f2888921865662524c7bb1c1e0954437493d9576246c55e41ef8ad607bc574438d88761b745068cb1185e4d4c51d933d035223c447a89b709b6279416188d508ca24ba0f7c7850312018400b877f0e860e3449e81ef15c61e1449e86dd14922c0c5688a51857e4262524c6dd0f0a29447558a4915e62b0442782bf06ca293c5268cb119c6) (ReplayFast.packedGroup 6 0x2d9459d8ab11ed606bc8dd886928ea458c8068bd5086a09146e9445f8ad6005c2b880c102d2328c3a185e10f0607b441c86a508be550c6f58ae2aa8718c4a3a4deb909e293c6589543165a2c1c6f58abeaa87213c5278cb12bae2834aa18b3f2c6b5c7cb7a843b0f6658fc31455439bf239e46f8931308760434a8fc25522bd117e6518b6f16ee2b3459d8b291696213c70b843b08d6293c52a81b12d4258fc5068c771ac237648c1845f0c5120e600b80c110724e76a3a8bd50fb60e245e648398e8615ac4278a4d1a7229545fa8a4f141a15c40b48ca315ce4e74a8893ab2a3e29545fa8a4f196215ac6ff80170e86550c41c8e192d3927de3d989f6a3c33ae473c8df10f5e4c4c2828359021a09541a788f1044226dc3cb91e10f355736b1a8b24aa2f213c5278cb1141a545caa1c84f149e5494ae64f6b97022b3458a960f255527664278a4d1a72293c65889d9273a54449d596351ed6550c3d7843b2a3a2b026ffc1690ad637fc5738ae3002e293c4528aeb1962005c4589617acea3ae2a8bc7af26265474abc9439158d2ef642b8a4f1962545c5de551faa3e2da2b07d58f1701575e75c8b3f165a10ecaeb539dab9a4e74afbcb81159a4aac58a55cd96e62c449558ac8a73b32c475c8b3f273a2cb2accca4f2a2f32c475c8aea977b57dc5b940c1802e545c0608bbd0cfe557e31886bc977b005ca8b80c102d2557c249877f2b32195c34787430ad6328cae696171fde592c7f7884f14ae28045268d3914aa2fd45278ce318ee28346518afb15fa2bfc5778af915ea2bcc5de8a9f1576583c9518def189a1ecca8392750afe43b2ae6c56b194618145ea82451a623fbcae6964b95720afca2f55cd9fde213c52b8a01149a34e452a8bf511c6293c63b8a0d19462bec57e8aff15de2be457a95cd15e62a7c55d92a3087a10d48928c4d2a0e268aaccd55f0efe005ca8b80c102d2328c35e8bd51a623fbca9f555f802e545c060816919461e0cacc86930d2a323c39996172abd58d65b68dd1168d5876b758abeac2f2f1469390d2abeb2bf457a8dd115e11cce5ea87db0e65566600b9517018205a465186bd17aa34c4aafd6152a7f5514a2f551996722cc4b4e8b1caa1f00ec01e88070792227a35ec89910362f12060d51702d2005c3a1950f018212fc302969a897f159433f84bf2a3217442fb86bd0056044476340c195d61d0c2b580172a2e543c2b8884f149e32c43c1867f02d2328cafe86052a7e557c3018577113217dc27888252aea546436b85dd0182560aaafc0172a2e543c33f85f7113248cc40496e8aa7f293caa289e4aa1f05a4a87551f96f62cfc6268b731bde2cb4b8f956908d634bc21d87b30cca1cac142963f12ad545e0b48017114a22c4a87c56b1bfe538e5278cb104222baa2fdc57f0e0d0846afe962d2a4a563c3d79325161250e45874169802e1fec108882b0bf605a2a68c67f0c6650ae0bc86d68bf717ec00b509790de2baa353c31b081905a600b8211105605a47b680e9240a1fec5f0889882d3084441580170ff624ec2b582110f861eb40b48743109e293c65886a72c5a20dc5754bbd95f62bf436e9096906f572443746a78e861a9c3bf8bbc8d4f213c5278a0d2c3a5c7a108c56b002e1fec353877f042222cc15d8843198e20dc7c1d0db0d26159a663c02b005a5a0241bc7fb116619fc66393ff113d1cce5ea863b056e1cca108c0170ff620dc353877f1f06436c3498695007e0ac442190190ace08bc10850db8ff622627c1c0170ff620dc49dc67f113120de49d86a70efe05a400b8743114a22c44278a4f149a335c6588ce31a7252fc41b92330cae1a543479725041e0a042bb800f00823dacad4962d2a4a572443787bb2c962b045848b3505f630d4a71914e9ed737445bd48378e8605a4353877f002e22c44278a4f19c631dc49d88a5073a20dc07687fb1f065b942bb8bd92e4a436cb0b81412d020494b0a954500b63dac59f8ac115e6572416d4f838ff63e0a9e1c3c527851a9e00b86a70ff622cc2fd54298d5a5c42353c0170d4e50a45ea8bc4a85305a43a18857149e32c449d80170ff650ac44c867f285150ae3a1801702d224ec4588bbca8532bac9bdd6752b512ef6575967517793e0e2fa87a2977b215c5278cb12b522baa49dc6a7002e5a040748bd92e4a0f1cace45ff9802226a108c02b2d0105a62b5801702d220ac10887fb0bf72ef444d84c58bee3b3a108c743002e24eca1487fb02d220ac8db884f149a34e45278cb1141a1f143e38f6d105a1eb4262877f0bae17ec9bd971f10de0d64108800d0372123c7c1889b11321a546789662842353448db820f11362264a1586570d2a167c0448211030604942ff87aa84230c5410880cca9a301dc5eb54bf965a5444b8e537b8f8e20ac3fd889b113217dc34a85f10f5608e4a15421184220bca2fdc0e92d7e48149e144c58e86005c49d94290ff605a441591b7109e293c65887c50f8e3db441687ad0f062f64006845d15d621bc1ac85fb0036176c2628fbd113117ee03d82f126f61eac2fd8898a8d71abca4151b78d1e22620b4c0170ff605a44598bbd2e4a2f625dec3c30d2a227a43ad4b31d9e226a0b4d429002e24ec3a18bbd2a1e05a43bf884f14b2239c43a8bd9001206e4b9286951daa48cc17a83a7236e2cfc59a8b0915e6323454351b7909e)) (q (ReplayFast.packedGroup 6 0x255a196d155036e0cb4884552d9df6005aa8bd6190fca570aa68c6631c5552461ad8e38a89710ecaaa51e1a3c2005c3b7877b0e8615c42b58add15ca328c576964d15b22bac6978a19141a584456d843b15c54f2e5a887e516954b36a058ad2a4eb2ca43f28b2ea44754cc5ba520596761f945a051e18ad647828d8ca1b2361478600b88ab113215c43b787e30ef61d0c56e8ae523972b6c5758ae315b23f5421d958ca36334bc56c514784ca09ac20550ed8fba18ec43d507397fa00fa3e8c563184d17d65ea85f50fa258927c1c61b27953dae5578ab10dca5bac54d4ecf8a8613c273ccb6502c22a4a70cc58315e537fe56d8ab91bb629fa6c7c8a91b1d37c6282954a9bd72b2436e8aca9acb22d495d4c578282052c0674c07861e56fa386c2b508091b3e4508483807a00ec1e4417f967e376c56840c190120f0444f401795d203043b98771003e005c3a1817f0e1a301c32b86930d2a1a3c33f856b0bae359424187d51a2e03a401f83c506a20d64972947f0236047c62b86ce9acb12fc01f470d8fa61c32603c0c102fe005c6038deb1aca120c40d8c01113d37ae00b80c102fe301c2fb8d659056120a603c7fb177b1f04b84470d914a301a0bfc0c10ee2005c38686930d2a19fc0bf87d3114a2f145e68bd50c76099c6f549f7991e210a0bfc0170e1a19fc06087710d1e1a5434986570e862ef42b5884f149a34e4ab4884f149a34e45278cb113ee3594767803f15ba571c159887110da0d643d6840b080e12ec1888567005605fa6b2c84f149a34e452b8a01149e32c46b295112ab64eaa663c7fb0f82331c7c187a52c4e578c8d884bb047d37ae2b395df1085374e206840905720e8a6b2c86d285200fc3d6854d09752ef600b870d0cfe03043b8868f0cae1d0c4598aeb0ad627de4278a4f149a32c469c94bf041e374442bcb3923925c8a386c0c10e1a005c42b87d3178a2f345ea826b0e35215e00b923315d6005c060885713ee475c6b2870d177a57643eb952c9acb13143b98743292218145dec899104a202436b8141079127de2b5801710ae0304262870d10721d0c2b88771109e293c65894bf041e59d44278a5517ea293c65888712e46371c70c8e4e93b30f041e18bfb007d13161e184c490731fec3e0883890af2bac00b80c10e1a20ac45888b3104615ac3b8883913b209ccb3a8743109e293c65894bf149a34e452a8bf518ee520cb91887110da09646e387b50dca215a4ecc56b0e86005c060870d105622c445988230ee220e44278a4f196252fc2b8820f2cea1d0c4278a5517ea293c6588c772e4621c443682591b8e1ed44ec8e4e90af15c41078d2f1ba21f9c332885715b527663f487e707922b6c0938857a396255a41cd53b0f4a4a4c38d463997aa1f6c96644bfa38a3db4074920488bf28346588a2523c1116e14986390be23b9a0b4c8a521b503ce30d94ed10e103065748ae3002e030422d867f1f5603cc1df923281e7005c060845b0ad615c40b4874315ce117c4278565116619fc5278cb1144a48cc57583c329a219fc75c860501e6133c70c8c1488bf19fc4598743109e293c65895d70c0a5a4c412889888b703047d580c1002e116c1df8743109e293c5128cb1141a05a465185e115ce4784575445b81823eac2b58743109e293c5268169194620e46588c77141a2cec5c08b652c1e59bc57f935310da10d48aa91bf0f760b14911436d874e227a0d9c2ff148d0306571845b002e030422f8dff06da215c0b4874303661e0c25f86052b32213a0d9c45b08be1a940608dff06da215c2b582cb065605a465187430bc207b43bf884f149e32c4aeb8a0d03662cfcb1a8b2c836732c45068df10f5e4c4c73c850504aa04348ec81b322bd215e6988bd520e5117e22d856b002e37fc1b680c108be2b8c41cc743109e293c5758cb12c2d1cce5988b4528722d3a22fd4751a622f5222dc16915cd0db600b8571018205a465187430ad6117c32b867f109e293c52a8a4d14ae31dc6718bf51a72280439984930efe0db422d883916da2ab45888b61168e2b24a83859f189a16742368857166e4a8cad891250d5e1ab409584ff2ca520e6651867f0cae0db422d86950d2620e442bc60528e920e64278a571402293469c8a5517ea293c506883910ae2b2c59c8b1316c600fc3288def04e6268eb80859c90af3fbc4278a571402293469c8a5517ea238c5278c77141a215c6f7859f0b063a2c6269147086a2b8435786ad020604ac2a9927f138a2a6c3288bc090af2c2459a8ac12af22a9435786ad0ca2458c0af84ff2d6520e65a48b31168a2c2c5538def2546541c4fb8d6521d90db67f7884f14ae28045268d3914aa2fd44718a4f19c631dc5068ca316de2ddc5668b1516ca2cec5588b4b1ed606bc951886906da458c93e8c4d201a0b0c21a9275289615fcad647338e86005c6ff856b08be19fc34a86930cae15c406081690f062764647873328e9117e00b8dff018205a43a1845f0efe215c52789a3107212fc3028bbd2bed20e6060845f0efe268c249856b002e15c40b48ca30e8620e422dd51708b62dca4d1d39d002d116e42b8a571402293469c8a5517ea238c5278ce318ee28347f7951708b62dec58c8b3f16d22b445a78ab52dea10d4328950724ea3134031857f00d6268a41cc74310ae293c6718c77141a328c5b78b77159a) (ReplayFast.packedGroup 6 0xeb48c4905f19fd31f618c8c7ca7f7341475b81a321dd3ade75b95a8a7a70c8463e535f865a3aec2ea8ad5073b22ac44e80c3065a21846078809079205040a38adb073a472e455832d181e20246a3897303d215e42bb800f0382308caae81a0873b0e74ae483230af215dc042800f0376308c38b8719024a1eb4215860522573adc43940c381862baa82dc6dd225538e621d96889b0b231c2e9905a988f11842a684c28187311c19688c32ce60bd456d80c327a60c4c18e831f195e2b8caa284691b0a2aec54f8a8124da2bc26c2c6dd2cf22c7c5618e39154d11a65658aaf152249b459340c3988e230c19680c30b72217a061cad515ca2b8c62396731b0a2b7436e8adb11860cb423483192a8a279450c93fb118615946be86d1018644a4265841f2b0d11a6461832d1d7611a446185650db21b4408e95d902fa00ec01c935f108e21143e388189b0b311cb398adb065a2b7446185cf0ba6472c234caed2cf2551418b8ad9153a361423451cb9186351c60787e32cf2551418b8d85239549b617e926cad03444c553470180d20d9415f8965139a297c4b48de7270a1c0416f4f4d8576087410f819b28ae073c207826d1e9959fe15d821d043e066c0f58299052e2114366840cacf31b744f28a1927f74fec56c5407875a501a895d12b27f559ce623832d2cdf230c43051a5a2ee469419e5663915e2182b25cb270baa2a42623cc47115622742fb93ff15d6311c455889d065a218417a83a71a8e592c18c8ae1042229ac4738ad5191b2b5c6468a7eac97311c6a38ca30422577eaa2917eab632cdc60a8b3a988f15c462393c915c22bacb3895dea80f0be40348edd9dba44e29e4d5cf2b613cfe48d903b14e1311eb258c4705ea0c7418f8ae11e7e2bac30d93c8a7f71b744b18beb08761d1cb4e94070e061f8c9fd4c47865a311ab25c32d189158d6028811301055896190886497e72fcc1765617a2421672aefd5df15a954b6a968b8916362a6456995e3857e40b2a96ca49057e578cb0b4a4995862b44add8abc81e72924079952cac3b340c920559f97122c64b05959eac2f54dc58c919f152d57deaa295e3a2fe56a2aefcaed2b8e2baca968add15ae4fe48b355d78dba10ec4ea55c7967e2d045988b092b77198c9ec55b195fa2dec5be953527b22c4aa68caed15b22b74a688ae2aabf147428a88469c730d9471c53c9aa8a3cfc7348abb279225445404f3f9cd22bca528cf3f018d1af63a78aac865b15ac00b832d14a2228caaf80170efa56c4196801714a23af4451889d05361dec2578fab003e1af431e83c9278a05042bc80872b8e2174add55c790c6031c2ec50bb822a046c76386030a6e1b5a528c0170ede005c19690bb1172294285dc571217556fe7348afca177005c3be80170ef656c419690bb1f562bf45be8b6d155e2b2ca9a8cad16253ffe5888afb15922dd459b8b61151e0eb47ff49d593aa160285dc32d002e22dcadf8a5194a242eaadfc017065a22dcad887432b7e324aae1caa3157e47fc58355bf8dba564cadf8e690c0a2bd45788af91dce11ac331959b1d3d56feac98e6915ea2bcc57894d115f156c600b832d243322dc6988bd52929349e693887ea3c30bf453f51cda25634ba8d8c29703d5469e5818b3f17122da454b8b1915a2582c7ff417f82fe2a5a871cb4121c62a6275fd1b115b93ace1898eb29a3f347c39349b588762cba435c26504ce0bc21c6d1a715b10cb6572801723c2351c5768aeb0ad6005c77d80170ef6478419685710ede1df43a186dd071a26d44358af5153e2bcc5788aef15764f24235843b27ba0bdc1b78ebf1a7a4b1c31196f690d71b743be877b10d62a8c583961d1a562afa435c77d239a572436e88c30f0a1d0c21d958d2a8a21ac4b394070ba629942a692192b5156365538b0b15860bdc15f8e38a39b2a945608b09147a0bdc1d696ee936b2b5400b877d23c20cb43bd8571071a1d0c56c8add11862b6c2fd8a9d08d311ac78586dd14fe495c4d689ab136a2b5c5068c7718ce30cc69c88e714c64f746fc91cd0b4a11a22fdc5d31a9d0e3636e80170ef615c460687850efa007c3a185e10bf62bd454f8af315e211ac69e955515760e344d689db24ae16845408089216e05ec2e980ceaaab0c4c6138d0e8bf71b7400b877b0ae230343c2877d0e865554ac68aa3163a587455f8a0b14be25a415f8365035e399c2fd82deab1b5514acc8add10d71b743be874308d62b6c21d8d3d2b1a259443589cd1bce2a6aaccc8c30ef61df400f831f02f6174c06786d925ee052cb3f511385fa38e2435c43b0dba1d0c92b89ad1356283463b8c331a7237e438185812d3a5be46e8862510d6221c889558d94fa29ec15f81af12ca282c61755558626309caaa8ad8aab705ec2e980cf25ee052c20455558dba2b6c687c43b05da0bac02d81a31a1d552e0cd800eaa5b2c44a9393d894932c1c2ac8a4927b103cea96835f075a550c0798b30aa8711ac69f552d96122c2c30d94d0865b005c3bd952d0ae20cb457a8af315e22be4b1694d0865b1dec56c8ae1065a55543be8ae10e86552c4ed9542865b1b7457087431432287c5fa8a0d1962280453a8df92cea0cb2aaaca6513ba57bc56e554394e2550caf793aaaa8745540db886d0f72474454e84698dba5be4aa1846912ad552e63b8adb2cea2fa2aa1c7270fde)))) (q (q (q (ReplayFast.packedGroup 6 0x45fe80f891a97cf2f9c349869515b622ac3fd889b26f645fc15f89652d82297c4b48b0f007e2d84a8e8a3d051a1eb455595c98efa20fa9bdc2cb2b920afc4b296c112d25a6a8bfcff5198d2f9e165937b0cae45fc3b78ebb15b62b7416595c9057e2594b608e2d12d22c3c235919117cd45fe15f886922fe0842b76c403108d5ba615a81c527655b9e0618ae89a171584685461d80d618742c152778e9249da479c7ed11e503de00480f6adcb1a94003487990f23e92a12c771284950fe1c7943ead3b1d1cb4e55998f862f128dbc80b236e499467d88990d3256626d8c8bd1a623bdca4a498b9182262c6d88c88adc7202c45688990cfe1a2444d814f2b3333c43a0803f05261eaca9d8511284149fe3a4927ea0cb14d48324f098fd63c227a6c8c91e99331e85d8cc6a8db00a4b8c40f7a8da03da0d2c885034934f62378d3ca96f56646c247bf91921efa66dc75719b521e643c94b6a8a700b4a2952438e8a4da24e7c61d139d1b0e3a792428a971b0c2a5565f8776597ab6cc7492df13cb60168f2ca9ef0034a7b55078dca541a9e6c607279941ee464907aa71b0afc9c651678656459a6b2c68b1ac907be15a81eeab671f6cad956cb8e8a2152b64c59b28e54a461fb929084a722fc12940c191660302164c4f9059122562a28894a83f00f4a0f51df89f2477a94cc42125311cfe137873ead830afc30d917f1ccd4ece18d93b2ac2f1f2438b46a982b61aa4b0b56b78cca4e860ad86aea45f0ebc3f88890a1c7198c79550bb8f824e827a0c04504553b3eaa289669c1301a46e745f599462792109c53f0995030e061832d0426130645b8ee70c62438c26085d510bd130645b8ee70f8621f45ea92190c62438c133883f0ffe211c1358fab10c2217c19184c1043217d40f5421381863eac90c88b7042618c4704887b1dda42ec68342138186486445b922f065a084c76790e31e822b52767cfab116e21ec43f8d070fb215dc08a88610c063b1c1908ecf007a14dca6b50e38c7618f45ea8d0710fa099c6c14f419e8239a2109c5710425360e4238f850acd084e06192192a8a48bc7d588b7065a2b54b5a9491243222dc10990e31cd1084e45b887b10fe341c3ec8577022a218442f845d0c063b1c2ec8d830a7e14dc10984c6a1c7328c302863d17aa341c15b887d107e3e141ac826b0fc6206414c821705ea2ae4871901f111548be0618ebd1146227414d8fab079248bc0a0863124c22f12917c0c31f5648640b484af065a228c42f886105ea22741d3949119d60bd419085d5245e2b52a48d0ed0fa63542917d54519462b6c9178ae315722a74a488ad8a45f2c4c5888b0b20b62c1a675d54515aa2b5c56d8ab915c233ac53f513b929248bc89d40c38ae2030aaf1d5e316815ace1ce81c7043e086c15781eaabc72c6c5698b89160a2dacaf18a98ad372c3c8c88a8ca5c7144438a439d83824b8a061c32d073a312406156858a321c52a8bd5cf1522399c8e5cd031bb5030e1ce80c323962bac1969517212736143e08e1927421c542e78565212655aca65551795aa2b9456d954515720cb46c288c706ca29fc57386e51096326482b8fa71539472e1ce80c3065a472cae5951715c9572e3e087151c32572cab5c8c524d60aec25b8846aa2f0e74aa291cb2a2e2be457a8b0515fe198c818551781860e748e5925f9cd223147d351cb918a1316262889c873b0e745754e19ad6607da4c7c5d32a2d0e76061839d1c32472c19688c324be5b04a968ad515ae414c576898f15c9414e0e3831725c53afe10f821b056207aa4c7ca63131e5a145738ad910922a743f2874f1d7d263e1d6835f131e299453983df264a222c14f87ad20a554b62e9831910cd4fee36b956b0c0538661ce8e19018507de3e087150e2e568c0fb4e19865a38649fd55178642219aa03c7d70e294fee461885f0ba62b5caa28ad52b922b6c5768ab9280e29fa92fc8c324bd4f2613288469c33230c1968ebb10c2173c2e983230af215dca7a800e873b2bac70c95cf16724f2457e80c3065a22ac1ce886115960bd49fd4e19ad6e5a6c70c80c3065a5b04a968af915ea2c143319517189657d2a96c32d01865a6ca9695c715c15b063e087150e2e568c0e481c1285d5ade70c969b01860cb456a8e6926f65ace3e087150e2e568c0e281bb285d5a6e70c832d2d365a8675d88ab272d0e7619688ab1a9a0e72b4dd5452d3658b45778abb1a8e2bfc6e586e522fd5a6e70c80c3073a5724aa2832d1a8e303c4558809100e227443083c90642051c2bc857720fa003c61081bf057a211c3d687d51d8e18144398a652d0b259c3728ae6ac730704610535fac724a4c3d452878642218270cc49326be2b6cb428af92c5a2c1457a866315de3eec5398a7114ee27444ee8cb1140238642c0859d10e24a1c27f846f06e250eaae3cad70c36252453295c713a21f04b45ce810e295a169af8adb15c2186c56b894914be319c56e916715d959ce4a48ad6ab8f297c633951715d956ee57c962d15ea2c14ad4866314be561e6338fbaa6f755149bd929794ca297c6339517252e2e0aa96cb352cea571a75bd05f2b0e3adc71d95ba9d6f186ca9687c10e2a10ac75b55bbab922c3c563940716d554b630d95a92a5a297c3728c672c322e0aac3ca8d15062a2454c955d8c3656ea82fcb3516622c245a08ac1150e) (ReplayFast.packedGroup 6 0x323645593eb0ef6218417a8c8d0ff6226c1d383c9051a20fc3d68aeb0e031c04663d3252a3621b2380ca6b11ce1c02646caeb0de20844535803f11ce460c1d38701991a2b8222dcac715a2186cafb4419902622cc15987c12206331a0cbc06115d103ce22d94e480c35b9c32b82cb01e61a0433e867f00c2065c57e803f0dba1b9457d8aff08321dbc849441995f62bfc16584191e29065e33e86810cae065c572942710921b743728adb0e02386245cc17b063e22e270cc2cb106e3adc3b78e1915cd3ade00e82cb16e62d1c5928a8f06ca37444ed8ce320ae3adc5564e43863a1e0443348b98ba64bda0cbc1970c6222e4b4d8ee71945065e424867f0cfa1a0435286570bc2065c721803f16fa2c4c5bd82732c464f649ed888d0c4618945388cb112f645dc8d088f912aa3dba721c6570cfe0b2c36e86e51c863c5678a8f3f0ede3864b038b4b1e6a2ca279fd60d168e2c9479ac88d1896374278acb7517061dbc70c4e438cae19fc33e86810dca1b7472196f11e2a1eb43e08b8127b62c5278ac897007d390e01f8b75170610663e0889680c35b9c079867f0cfa1a0432b806115fa2df481d8a710832390c7d58b7a9c87231c59c8afd057e25944b48995190e0d9441b870115222c9c0348de720ae0b6c21d8aaf05ea3c545b6441992362c4a030d6e701e619fc33e86810cae018457a803f08322bd4165870115e224be23595451c5910665828af3059617844978631117221ec43f826f0736046c20c8af10f5a2bccb4d87c315f6566c9e8441991721062497caef04e62c0c7218af108d637447168d3d13b6277416082c318ee29cc99d888d1e560ec44838ba71382234426d842d125d390e5778b030596225c3d695df17590186b7380f30cfe195c0308fab117218c443f82cb10f609bc1cd811b0f5a0afcb4d87c315b610647218b5116162c7c5a393cb075a10ec3a388932cb629ca721c99513ca265c5388dd1160e2cbc93a83ad112510662e7907880c30afcb7380f30cfe19f43408657083201845a78995132e37445968701906e1dec72140618d0219f433f86570596106456d82bf106e1c0456e8995132e3744030876f21510186721899513ca38b44cb8a7108d65734597909300c1390e2e7856524d6006c97948379b0a05ec18f85d32dde3cd2380c365057e20dc3be877b0e022a245539113163d1c0615f8e2d0e0211ac54248378de20d9415f82cb1c8600fc5448837163e00746b79680906f173c44b926b23f21eb441b8aa69c87231c15f905b12ca279452f8a711cce4cf49c28a3b0c0a188c3d68f3f1c862cba79fc8c70b9e159495696ed23f13cd63be801f25ed3ade3be8d6f863a3d349354419857e10645a8917f161520de17a89ee88330afc1658f3f132a25944f2899714be29c46e88837007e1eb420c889791861dec2b28d6e88332c1c48d8b2e83e30ac4ae44197857e2c245a08b3f06b64f641d693db123614245388cb112f64692079d6e70cae17840f8884901e62d8c59c8b4915fa3adca138b1306b6225c5be96231236273c5398a7113ba25ec4c8859d067a0cec20c913722d2065c81a4eb781e62d2459c8b6315fa195c16591c916f63adcac695bf2a2e42547338f3514ca2c9c4e889dd246e12542ce4eb796f647245b18afd1626372c53290951f9e27444ee859d0a4a4052079c2cb0dba1b9481680f31d6e2bec57f876f2b953ade36e902d01e60b2c75b877b1e913ade7d5865705963adc3b78f49898239a275bcb732a4a57341b289f79e9221c2260c8c5063a0aec7c386a1029e3d2a079d02d0dba0b2c0798afb2d3656ec58140f3a05a1b9436e8849059603ccb4d8ca319261df426040f38596567c734877d13ee3cd40798e19252e2e049078b6481e72dcc5ba952501e62d824fbc2cb1ffe3adc4fb559f95e62c245988b35168239a482f83ad1e6a550c58e502dab1a40b2a13cd93284e328a7e7c2cb0c3656a484a8a6513a227747e7859ca05b567c34a8693112e22ac37286dd109240b401f880923060a34b78876f1fea5bd64228cc1998220fab78c6dd15c5225e455969b19461fec77387c3112e226a816c03f15d62b9c5f38b11151e40b45b0559f8d2a1a4c36e9531166e00fc5f3cbe7230507c6572959f03e14ee61e093b8ab3f567c56a56ef863e17548fc559f9f56567c56d55c39bb62a62acfcae12d822baaac6c6930d2a00fc8ffc3c1230722ac86ec80911353cd62ea80190f023f8c350814d02863cd280fc2f914fd07c60f88ad497cf1f04a9d41f1adce195c0f88be69e7f2c6479f8b8897cf0afc576901f1f7527deacf8b6883e35b9c5f381f113c75a6c57541f1adce2f9c56d82bf0cae0b2cb7793eb2de24a1c0f88b0b168e0dae58f835b2b1907c632b8be7057e2b6c34986952de207c4a388b0683e30afc1ad89f716c257345928aad139e276c4ef89e308d61d3c17b8c7719c635845fa88e705b20dac8c1872b21ba23c491281f1286623f24fbc8ab23fe18ec31e8bd50ace341c5e6826713ed47fe6c382cb10f63b9c8ff87ad1416570c21d963aade32d3ca388b2caddf5bbc56b51ff859621ec77387ad23fe3daab77c35b057e5bac4b4919114fd5a6e45b876f29214a1e45b877d250d4fae3bd85d51d754dee89293ea97cf2b5432b82bf17ce4dec4b396c114e62c3c48d8b6aa6f70afc32b8b091682)) (q (ReplayFast.packedGroup 6 0x1df465d4195817e4e3c0ca47b18c36198c4468bdb0b05065642681971c4e02fc6c9884d032e065456d87b115c1268e18f85d88f631dbc7a48aec832b1dbc85d8fcf0f82471438b819503ee2814788844928fe4c5401f800f077a5bfa0cac8c50ede0aecab5907d108d02fe56e8adb109a065c71387b1177a02fc90c90dd109a065c19585e115ca2bac6518ae1032a0c64571861b13463e0c4368a6514be283c4e88c67246e40342c18435008e323455b8a9900ce49da646d0e315cd268e3d78ae68f632ef405f921921ba328c47d87b116722cd45848b371682481459d8b3f0cc6380c3d78e5714e629c430f8621141e286c6588a252d3a21bcb7d95b106b223d4a9c899f0346314c38448fb915625ca3d8cae5017e486486e8317177a21340cb832b0bc22b840cacca31e6a0654575861b191a21b45388a65141e27442c1805b05de068c3828aed26c21c8c70141959e6a06545b287af16d1065679a8ca3059606547db87af0f721eec30d8663162a323471593f913b627f491789a2832b2c645c495371702561469e888920621ecc3d88a7314e229dc4ee8a25140226442ce92a3009611b447a88f111f626dc0ca8dec9e6b2d845ba8b732446186c79a8e02a1bb21340cb80bf21532f64849c23d20f2542c3fe803f01de0d5489692e4a0f31ffc11d950a977b21340cb8e2717793c463ea8f109d9f070498f4bbd909a065c05f8ecf0ede416c5de800d0382308c01595d1070a03a4a068351046e0f3c01d84f12acd2ef682d8bbd20a5416e01481c91845414e972802f01d24c8a5dec7d517793d265758ae715ca186c99490e29e6b32345384bbd977a1c5278bc561098d3b3e05f876f0f8250f438b4bbd889652aa4f1c3190bed1aa63bb90528bef4b9497382ed039201ec01744e78af23b32062c7c909ce1c6c0768716817f2b74354884d032e2b6c4f18b1315962ef47a48b7b2b9e0dbc4388a6513a24efc3b78ebb0bfa22ac43085f7017e031401f8695078e3c5a5decb6316262df45de969b16f6573c6e58a5f18ce333467f828720b52ef65be8b632d362decae78f3493c71aa442681971d9e1f8c4f18bbd20f22daa5dec7e30fca2ef45b249e3909a065c3548ecf2d362b6c4f18b19157a389c3f186f11636198c3f887e521ca2c543e090bb1f9e47143d187a50dce00fc21589db024e30fc91b859d008227343929121058225924f1c84d032e3b3c4f187e320f317f44558c0f0bee513a4f1cadb1d9e278c57687ef0fe22ae482dc6630c36372c8cf8a6514d227444ee8a01224a2644b5b8e44a0af4024120503586462182816d3eb15b1404e2ec8eba9f93198c5764ecf9d9e2b5a665c46d1995278e4f186a89d9f2b6c3548ecf1f922b1c569876f2d362b4430d93291c053f265708adb1d9e1aa44f1861b1f913f3e3b788e09f930dbc4388a5f18ce380c5764f4d8d2a0f1c44e4f49914644548768bd09e7f056c3594f359b96352470148d38baa1e04b1246a9909a065c3548639916e18e496546a995722bac56e8adb1d9e2bb43548b1116c2549ca92919f1b962a3c5328a6913a2277450092372b9a1674356842b0ef6175462346a98d522d8c58995cf1b96299452f89d11876319c6669237224a33fc21d83af11a51aa63548ae09e5f223444483a70fc63f7a354cad70cc6186c6e58a6514be29a44e889dd1876319c5009125245e1ab435486ae9e2b1dec7974ecf909a065c713c5fd115617dca278e2691a7198c30d8dcb14ca29a44e88a01201a48dc46995ac987f13b461f4e27915617f45e3cbc71139349e5728adb018619f469392190cfe0c4c46386810cae17847138b51169e2d1c01f8b1f0e8e3f2415987ff0a96103c6138c0d0a2d389e061867d1a4e486434086571c4d3ade613840e9c4f5bc45758ae3007e2b641598dd108761d1c4ed95551d42283401585630fc65844698cf6d2ad9225e44b8ad49a4f1dec46185cf0aca219c96b92f2912f2b9455c921915ba030c33f867d0d02195cb5a8aed111a29cc56b803f15d627749ed8dd10f5a225c56c46e78c3631dc65892f9246d131645984c50bee2f849ff90dc898b22cc26244c1914a34c45ea838d9a4e2f120cbcae9032e0e3457286e7098112de25b87148dcf4864575938f15b61b9c624877b15c2386630d94d097cf175454746e7ab1a030a260c0c315765634734877d09810e361c68ae488b71494a1d438d95aa0e340cb845a8a031ba437386dd06be186c4388a6514d227444ee8a01246e160c6e8859f0d5a010c280901288b7030c32b8be708b6486456d86dd1c322b843b795c715d538665b98b75162256bc5b0445b9582116cb4d8dea97cf030c34986950dca5bc401f8be715cd0e360cb838d15962c4c57e8b4916722d8c0618657243229245bd438d95aa065c1c68ada991b31dc6588e2717e5292630d894914ca29a44e889dd12ce280491b8583253a0b1c16292a30d5e23340b0890900d91c060b0914a871b030c32b838d0e024864569893d1d9e29ca380c65715d62b5c576967527b1116e5698ac715a2186c524438d871a486455c438d81861a54349845b071a1c0477d96a08e03030c45593eb0ef6218417a8aeb0d261a544558701230600fa380c3a7222e0f2414687010f5a20fa1c6c8ab191a2bac570861b1c321fec44d83c9051a0a4c80c87ad07193866573944915b1) (ReplayFast.packedGroup 6 0x10ec064955908d229945398f48987f03bc2bc965d1bea30fc3d249f5817e230c42c86d9108618142e987ad15b22b6c571930508d11b1e05f92cf1ada0514b3e87a10e86230c363882503424a0c3028aeb007e1ff456c8adb15c610ec6e1944a8d8f02fc9678d6d028a2bb436389af13e91b1e0a280ef0d8e0af4133825d06a527d605f89f5017e59f446188430f5a42a456c8adb22b21ec47b28353279e4a0e94185d30da14f3e2fc803f2bf611845728ae70fca4f3c5714f659eca302c006803f24d3123cafd50a9a8da3db2363c145017e59f42bc87a1118603bc98790a9064602740a888630d9a1b1cb3288430a2237d2854c0bf0ba605c4a4296b12bb11e860a28d6d017e4b3c46192692a1a0f3c01d80ef0f4242a440c47a1a9ae158c972835527de098caec87a10fc1543605f88c324d254b40a28d6d259e15e44d7950d034200fc2ae8f850ffa4a0c8ac95d901063cb2a86c517107e4b94b5f87e122b209b47665269828a02fc4619269206951ae5a78b3f16f62dcc9e88b2ca4d351ac05f49af857a0974133834e834300ec9878818828b02fc461877d131e00740d0867d0d0200fc1588145062e219c10e86b9053221120a2c0bf259e230c3be898f034219f4340803f056200746b6814505621df496788c310be1ae4934884483e309b40e741a1817e230c3be898f003a068415881f1062e08740ee8bd883e306841588039017e230c3be898f003a35b496781f1028b0e9c9038145108a08742a689ae83e3068405f92cf25ae03a40f887b12a17546c1a741f1856202fc461877d131e00740f854119f6e4efa96bd51b06ad07c60f89269807200f414a93af06ae0d3c10c80e92d05068605f88c312e602fc461877d131e4b3c0d083cf007e157494186332bb20adc7c282631b4f1ec41a741a18efa02fc461803b01de369c0a081a1103249a478186d7107a211413495d89e07158c3628df4834302fc6d383a711861df46b692cf03423db4a36854d10c226be17a8aed041b2b745758adb15ae2b9456c8ae3157244e4235843b0e8e26ba0d0c0bf1b4e15dc05f88c30efa35b44308f03056e083410395d90af25974a558c3f03413c0e05f83a7118620fc3f18aed11862b7456d8ae515b22b8cb3c846b0e8e3c0a6d3c0ef0076230c3be898f0af24c3c04e881902a2217c36386cd2cca37d4288883c9adb02fc461876f1b4e19f434092d7282200fca868d6d240e0a341498d09107e1f5ca064d6daa1603a4b1a8d171e5a00bc2b18d6d1a11542e1a8835725ca0a246845411aa1602fa9fdc00d21054b5e05f8da70d0219f4461876f131e007401f82b125ae051410c81bb17b14b5e05f8da711861dbc4c7801d0d0219f401f82b11a124fec07488c3007e0ac442f86b9108a0a541ab4da78ede02fc46192d71b4e00f42ae83cf0af2545ca8592830c5e18ccaec94112069545e2ae876f1186263c94186332bb2345c15b8f84a5071b5cb10817d222b046c1a84da7817e4b5c6d3950b2a2e00fc88a862f0c6657642bc9410a22b230c2bc92832d1a4452a8dc579046e2f5a941d2e5070a158c9415517aa1654363b788c32069542e3b7946b9186174c42f4da7817e369c3b788c3131e007401f82b11a124fec31980e91d8d4fee158876f1a2e00bc0f881c5275e08626d3c8c31f9e568c2bb8da708ae158c36885d327f54b5e3b780bf118600ec01c885f28d64b5c40c86330d8a345c41e546b9f9e15dc98795a31b4e559aa27cb4f16f62cb45c09585007e2ad454b846b0dca09cc3a780131c0a347c74f8a1f0a4e19dc4d98ea8a84f2774a1342ab85560922a24c119081d50ee463831f2ab5509e5bb8dd1165150460e496aea77f2df45a88b2f27a22dd29d2c12d07c14c3e2bb80ef0af2567400752d781de59746fa95a325c53e861908fa0a52f0efc44e522f80d20b7a8d2d205167145fe50c8e04a2f307ac10e4f238b7a3c8a43cc8bb10f24e9242bc85716f544b630d930f02c251aa70cc77d1c31445e58a8eb91621445676680e911dd414656d861b20a123be477835491bf0d6446f5113908e20f414782bca2071abc0b08a7e9f3f186c7cf50ed967e2a5c5688b73156a49b459650e5acd6297a86ec87110de583c3d79524a1770ac410e5051ad4e50e47c08b10a063186c56b8a7f15723e7eb0e8dca9a6f34dc6fe4f8190da372cb5387af159102fe2b880be9e93222c92596a72b093cd65758dcb157133ce18c8cf29c4f2be459a8b0f151a2b1c1ad91909c330c846794dedab4a381265dc1c50e2d1ec613783a4817f02fc56e4195a0a221c205fc0bf109a065c0ca8cbb1f460dec3d883bf11f6364eb6e834e8f6332ec05f8313109a065c1bd82ed00b63eac4628d9316722d8c5be8b7b2b9e54d42c187b118ee0e9c4fe91790811364e56d8ae1197602fc189884d032e0dec176805b118a597c7d181951f5638647138355069e58d41d396ef1bda186c2c189cd18ce3cd46c987b1165d3cd69118e0316e9389e7cf96dc9c330dec7d19093177a07343e394109bdb2dcc5968d938dba1d1c6874cbb909a065c7138ae515b62b840ca80bf1f562bac5718fc9177a231470c877b15722bb443082f51a7a1b7430d90b71f022a749fc8069139a274c63b89d10e9233fc69d8c3312ca2fac47189fd1d5a54348ed846d058649fa646ca7317b727446ff4bbd918a))) (q (q (ReplayFast.packedGroup 6 0x30e2042c6e50f2d0186270851e804b02fc426802500c2225c55c938f1a4d009605f8025010a3e8c1bd831305da4e3c0d0801d2c6a0d54b6e877d01e106866c2943b0efa007a042c025017e4b3c4618085077a0eec0d08145003e2bac273803f2cfa2b6c2ae81f70ffa42a416780ec83ef1b1c57681f7055a2b9a0d0c0bf11861dbc01f855d0cfa03b41068f850fae345caec817924c103b62ae867d108a0ae41f995d90dad021605f92cf004a03b401c8837010a05148768adb03421f8c3ff86c703ef328c56c8ae308d2512c5058c3303a334bc56e41a1804a03b404280bf028a00e441b92cf15b643b415988c303421d0c5eb81d10f5a2bb4116840705ea1af415681f70f42074c110829c855b54cc3f28468845b1eb41ac822c83ef2b640fb8ae308d234dca25422d95da0ab487d41f796ee2d2c9e88b6e83a30accab6856328fe542a0d0c2b31186145c42282490d9a217a042c2b3017e230c3b780851a120a5424740ed817e4b3c01288c303a21f8c0fb8145003e2bac27381a1007e15742a187fd045a206c41380ed269251fc20382f50d7a0d3c1108adb28221e8665182ad144e3f543cb422d817e4b3c0e8802503ee230c0a2801f09ce59f40d0803f0ffa328c2ae8aeb0fc608347c287ad045a101c17a86bd0f42289c46e47a194362b8c6c39519277e0ab65718d87055a2b6235ed63116dd08b646187bf07f621820fbc0bf11861dbc6c2801d01e207dc40c855d0cfa08346848f8528fe3d1c68b420d91860ae4aec86d7080621820e8c0bf259e00940428145003e074411684e72cfa15e404e8f19007e0b3c8ac8f65041a123ea3f834e859f157446195bd01da57642bb86d7091e05e4167802e89cf52dc34088b8845b30346f941d1817e021496788c31b0a59f42bc81d1013a3c6401f855d108a20f415c87e1041b15dc26e926883a359f4987803f0aba42a441e414591861df46b7898f0039021605f88c30ede361400e80f1010a158ca3f814525b2350a0a2c56328fe1f5c68b88352bb205e4074928f02490216422883d05721f5468b95d928fe05e40748085024903c6461831d2cfe49aa012c0bf259e230c6b68145004a00e40e880f10ffe0a5414d828f19460d3c1ac92e50ac618bc9418657041a1d0c35e420d918654b442387ad041a139a078c0bf118635b40a281d1004a09cc96780f1074e0a34149822d0e8641e43d08563105a4b94a0682452bf2068c5758aed19462b8c56c8adb185e282c5098beb18ce321c533888d15ba56446688677267e4cec4ab47a1817e4b3c01281d11ada051446180f105260a3411690790e8653643d691590f42195c5768ae315b22b6c21d965b2c011e861498347262a23bc766826d2bb21b4436b85d32c410d1e97283470e7e144430144e797125614a35422d8a2e20fc972940d262a00a44fa40f1817e03c41ac92e50ac608b432b84e70e862f5c65186bd8d7a1e845a08b2f16ea38e45c147a195c62b6456d843b15ba59a4b44942714e51af65a78b7b17122cb4ac28ea089cf02fc07892e50ac6230ca9684e681e30d441a780e901e25b7476644e795da00f401c80bf11861a942738845107a195c14487a1069e0d64a27820d95b22b6c1068d870d7a2db2106cae308762b74b44933283a3009405f92cf1ada07443f187ff15d62b641068ada8d8f361c571420d95c62b745728fd527a107460128145017e4b3c6b688c30d8e195c3d883a7051a0a5c1498aeb15da30fc4468a7314e2283c65881d1041a53620e8c7430f5a21bc1ac9573262a074456c944b15b530fe05f88c3108a1ae442f4c0b911a352443747b18d8e195c0128145017e4b3c6b688c30f621ae4605885e8f631b1c32b8025028a02fc9678d6d11861ec4605c74317ae2bac5768ad915b659a41568a7297af08ec3d087a48f63211441e82890f4245646d347a19eda03a41ab46c7804a051405f92cf1ada230c3d887430d8e0e9c5758aed0f4208362a6820c8f432bb41d394d90f5a42a456c8adb055a2f5c56b46c78f621d0c0128145017e4b3c6b68579045a20ec3638aeb15da2b6456d82ad14ca546c14e81e71e720d647ea886e855b283c50d944b2aa508b601c88c32506576411682ad10860a7439f87a08f6300940a280bf259e35b457684e70a9a1ec41d3820d95ae2ae49e3820c97af29cc5328bad259a222a0e8c039007a15dc3e3800f03a254823d8c0bf09ce158c96788c32a364b5c074802f055a20fc14e87b10f433ce40f346c79fbe2f5a273c0391186211414682ad2bb24a0a012c1451ada02fc461967d0f42009427388250d8e0f3c2bc92830c5e18cc9728d932d5d1b1e412803b034220640a09093181a15dc42c92e5001e4e1caec44e7817e35b40a280252cfa1e8436385630aba20b401f92e501de30fc1aa86332dba139a363c8c30d8e0f3c2bc89af2506210c31786332bb227d613696ae8d8f230c363814110b21b6431786332bb2174c42e85792d5e06f4b4846c781de26bc1a8900906ae210c1c295d918165972012c0bf2cfa1e843638025104a206c1e7803b0282206442c970f2bb1009636380bf259e35b40a2967d0f422bac1e780ef0282009442c89f52bb2099c12e8354804b05146b680bf259e59f43d08aeb15da1b1c1e7814102960e9c3a1801f0ac620b461f86050c66576436280250af22b6456d8ae3010e) (ReplayFast.packedGroup 6 0x195c3478c3f15b6005c5278a4d1a723e84a8552ab95862c2c9d592ab169d3e8634786570dce55a27c0cc030d1e30fc32b8f81169a3e845954f818ad6300c61f86570d1e2b6c7c08b8d2a224eac8e492e110a5300e1e28c0328e934de5278a4d196234e42ce820e987f34dca258db30af230fa88ac6df28bd34de34786950d2634dc5ec436b86d62b0a0c0c01f0bae4bdc0c0811122293d263b68f4898072f542f98c02aa172d8c5918dd11689531e01c803d07f653eaa4ec2b9107d51b6419946b85121e92a28d28d0815513ea338850a707214c9c1944f1c022b22a27ce011bc22a3aa25c765002d50ee40087650e7550b63a28ae4a84f42a457454118e8a2b8aa06c73f28a1501e0d195aaa7df1de4a4e53d1ac6e2ae29e7c75f280d3e5e18d8f96a78f4b9411b45058a0a13fc35653c3ae522c0a9dfcb810dbe2dca865c1c92195272645489c8a70f1eb43d351938b8e464a9a4cb6d164a2d1c3a58d2ea6670f14b5d5315856e070c10f530fa5822b9270ec54d1c394b8e97195a914ca335c427885327061d2c58382fb157d4b8e5bd8b8116322b44aca8b02a5b335cc81d8a4ea22f2ddc75c8b6c9f032e344298a4f19622bac88b8b8d10a6293c6588f80a5af007c06341bf837e1c5a960c7450e962c92947cb7b169e2cb45688b19250711ac83a8d72a4eb38045fc94589f432c5c5bc8fa1170a2b3c5d6918114c949a615b821f04da210211bc03f046e599a87cc315288d43b667893aca15b202c85684ed09164eb4678829124ca20ac3d250ad9ade3b4c1499264a153529c429509391421b3c1fd507994ca335c82ec84f20af2b643a88ae284e30ad4202820304e13e6e7cd8ae28aa3154482e505191664ada7fad60315f13f1e2b388409f432dfc5b887af17093e6e3a8875315453e660f094f09ecb11ec2614f3991561d8c4008f389e93078439d4f399b4e226444d869507f53cd621287369e33122c39b46cf902a1b3a781c8ab20353b564008c0e9b771b7c6dd4cd38b92334a763c5cd0645396e9928ad49c7317348d54df38f5a53626e1d64f15f9369e3498cf8901f203c9604d938916139a6c3d4c7148935be40787aa9adb12a46b688ab1e9935b625488ab0bfa53f269bc00d007e122c40b8fc69a4f0c6451f4c3f902e003c23d873698574c5c0c04c1f878a5072606c815090a1cda4d1c9a310c12fbe6d9803e97af396c4444a51adba0d5231cc1e5073d12a61068657004a1d8c31c882d17b236cc01f868101de053c7b983572b3a12a41ac819d0fc62bb44448a7119622bac86e886f0f5a431a513ca7313eb27744c7c59d15b9225e65884b4905b15142a487368f7f415c1ab47a18ba63e8235fc28f05161ce21a3c6b90d7e217a118c291052a1ce2106c231004a0d1c3b188c3100615742348845107a09a4aec86d70da2180c2e9820d2c41195621d81af15451386507870905a6259a255d5c316810d1e11880250ec6230c1a38bd9001200346d9803f01de15c4430885f0b9e174c78184e109161cf40cf835506ae0f9c0a083230dae18bc972434791861d8c4ac85770ae20d1a1d2c2350f8e1e921a3c85f0b9e122a156d3130f4108c60128763074a2f64004800d1b6608c401d88031abe0b3c6bc873703be066c0cf94c3003e0f3c04f8fa3118a21141f983ef07d2219c1aa8a510bb108c641680250ec62f646d9800d0c720e941d383fb077a03bc2b882310956122c3df8655112e4b941c183470ac20af415688dd8e6a2102156c3590e721f8c156489780120d540ce8ecd0056574476346559e22030c0e08655024256aa3dfc009062e06e43df44ab8ec61cdc39e87e30336067c1aa8359070a308c156caed111629c465890dd15d508c65ec83a50c7200943b183fb077a15c4077882d1b6600341d3889706aa0884118819d033e1cf439c848b0fc612ac15e82ad15da2b844458a711962414457542ad801a1d8c78890ad103a0ab2255c7630e721f8c2558aed15c6222c5738aeb14e21ebc36f965889571d8c39c873d1e221c6485684ab1042086244bcf9b1d8e20de0158f98905b2f6431c8025074a0e9c3fc823d1f8a1e9407487ad06aa0d642b88aed15d658bc6054827acea2baa3ffc23106a912d656b8aeb2cea3cd2156c86110be003400482ad1fea0c8c60d81df037612d410c43fb89ce33c460f8738854b1e54152888a874b15c431c8579004a1d8c1d2803b007a200c1678d790e6e121429c800f1fbe077c0cf8f3906ae03a41fd88c5108a0fe443043fb86b211843b189af1e021eb468b83fb16822dac5978ab717122dd430d843b1b2e55ea1fdcaeb21ba29944e889dd0b2e2b6c570861b26c2160421d8b1e874b15e40128763074a23145ec8db3007e03bc1a88861063e0feca1643a58c7215e4012876317b200346d984a9007e1fe4077900906a20d5c0ce819f0e7a122c1d2802b02463b1a1d2c3a50f7e0c6404e8bee8f7f3c5476a47b1884a003a3d0d0f916511af65a08b2f15a62adc54c926d16e912a639c81e3033e12a22cbcb4716ea549c2ce44e78e7a4ebc39b44e18916306c00742ad89160ab461044698a8614fc39b42cf8e72151c39e42adaa961cf2061c6031d8e14349714025817e009433f80c30b2e22b49e1429d863230aa116d275164d07de461877d131d00962b880248343050436c4025817e0094078c5cf0ef6)) (q (ReplayFast.packedGroup 6 0x32c456a8aeb0a022b5a262d0df15d2139c2b584c500c21a541968bb115b603045728aeb15c2186c56a89f717c2293a601c7c125f527de378884f10a61d2c3a682f5171a27dca238b9093ef214c17a89f7160d2f8665896729763139c0308695098a43fc0608ae515d650445708ad7109e293c30d8b7f9962215e4a48ad4901f2b94390ce0115c51a5603083c510122282349d41115c91a3e61181c5005d139e2b584c50b3600e401e8061283a307c40b83c1052e15dca44868f29c6139c574468fa83a0a5c01c803d298e35dc85644e7909e1d0c84944c580c212fe40488a51131056e0308ea481e71d74273406197c20184079815b230510663b5880e82b715ac01288130d2a1a4c347829705260fec9d687ab0ed24f52079c15b00c212fc347856b098a065c0798d8f0782204c32b8ae111660acc00b8517107e21140ee854d05ea214c52b8a010d5a186c57540a38c36293c5268a5719ae31dc69c8a011d5a160c2ce859f0d5a1abc29280a282b715ac03084bf01e6363c59f84c516722cd434781970782204c34a865711660acc00b8419107e211459b87ad0a9a056c70044c5a0a203ce2b5868f098a03cc32b8061097e065c56d8add15ae2b545728b7f0bea213c429872105f6215a2fac5f5149d2dfe2ce89db0beb32c42f9caeb0a0359d44a440f381e60182262cae900c2131423080f3258612fc34786570ad634dc5c98852898b204c34a86930d1e25647df90ac81e7204c45280f287474c945794061898a01820eec407081a51fc613826f02360e8a0adca4f14ae32c4500886f0d660d6484540618d2615ac4048061004a460c4558763052e0a34676873b2dea12b46cc40618d1e2b7461f868f0ad6056c0cb8061002e195c0ee85f305962b6c2fa8853109e0bd45728e010e9a27dc42b8ae115d61b942808afe93ef2c4455082b1038e087c00c90a890af2b845758a4915a917d61658a4f149a295c66b8d37196234e450088570b3e17d45b28b1515fe2e042808a488beb11b42378c77196209cc37289e5009617d4575861b246e1abc438850513ee3ab42c180a38256028c87549f78c364a8cb5b928e8beb2c3c57c8b692906331c162933f0c465b1a2f9c56b03ba30fc347815b032e195c2f98fa1149e293465888570bea2d9457f8acd241e2e022fac6e527862dfc22fc61b2b51077661f868f0ad6056c0cb84c1171a214c573856b0cae20243478c3f002e056c0cb88a50982117c0308493149e293452b8a010bea1b945bf8bb103ba27da5d8caef2dd62af24fbcd390b3a11bc506827315724a8c37296eb13ee2bea5bfcac72dd62be22faca4f15962bf415f94910be9117ea988b0915e64b6456041dda0fe1f4c70d415b80c2124c3478c3f002e15ac1398657180607745bf8b67169a2c5c5bc8b3d170a1b9430d815b159e34645b8943914ca29a44e889dd140240342ce86ad2d6e11bc794415b8c362de45a68dcb14ca29a44ee89671402056c2ce41dd8ad6300c1e28061187e005c34785e103ba2d245a58b0b27562d3c3728ddf1586346473a8b4683bb15ac60183c500c2124c3478c3f002e1a5432b85e1176215e468c845f10a6213c17a9467056242a404f801927624c5410f829103ba414c1a7802b05d245aa22fc3c52506328c1398a4f149a295c5068cb11a7228042ce8aeb222e11bc22f8b65162a2dbcb0792a30e8a4d4c8b095ec88bf32c463b845f16222d84a92933f246e21c4b5b8505251f0dc44ab5117a392445a941cb3b2a622ce459f8b371ceb380422f8a4e9a331a543498f1120b64f1c829445f8e8a117a5d8cfa10ad6195c61f8c030be601842498273149e293452b8c771a7228042ce859f15c2346430d92370d5a1abc28285250aa604ac5d84d1998062baa0adc46d08de0b0c1609121119a5adc0ad89c30c324bd24fbc7451bde19440138bc113962e9c2a98f3e8be72cd459d953116122ce45608b3f06de0bec6b98f7f149a335c3db87b51a723ab447889650b3a0b0c160845b88da2332030cc3f0ad61a3c4fb84c100c2065c22d8b49163e083c3a58e7488b715ac32b868f187e27dc2608061032e116c16585f3109e2fb4572874b16522c1c5788b2d18d71b945244bed96c61d2c59145f3949e29346588d39297e374442b445b96622ce458e81818e9611ac83a884e80c327dc2608c3f0d1e09cc32b90ff00c22d9c5a68b1716f22cac5c2861b1ba2276c4ee8cb113fe21c4b5b8371257901862b589f7098230fc34782730cae01845a48b4516162c7c9d58b4f0e96213c5278a571962280443886af06e2056c95e4061a1fe27dc1e2832b0ad61304165868f187e005c34a86930cae2fb422d885305ea0e740c08d19069e0d5c00792e50be641f43ea844b00c106061e28291051242a4635818088b7293c5268a5719ae31dc6588d3914024caca85859d2ad2186c91b8ead10e221b435685830a0a337c3db845b28c12fb65f6930f109d3e063a88b6c97db293c5268cb11a724caca859569287257324fbc68f187e15ac32b89f7032e3e045f6928f25c64aaca88960f2392186c23586e51c7638b25f6cc3f002e202434988a52dea0a345f64f8196622c2459c8b1d25062b024fbcc3f0d1e195c2b58adb18063e045b38b4d16f22cac5c296b91ba2186c4fb52ab95862c2c95592fc9f033e047d0cb8d10a53e067c0856b1806) (q (ReplayFast.packedGroup 6 0x24e3bf809281733e4c2c14093812602ec18d8019017200ec04b816f2d664dc405e800d276d02f605d831b017205bc7be80930032052c75f82e91a4502e604980bb0636006405c8ea3017a00fc23e809f001207ac64b40bd81763a8c049831b00320abc9d9821d0372124404a95f08173024c05d831b003201fc03a807b017214f4b1480bd099211e404f453d801a06e41ce8d67007e027c23e93b4817b58a42228c27005e0ad47a6409381760c6c00c876d215a024c01f847f1d46132c03a853d19ee027a049c76d063600649f280bb0126052c0b7800f1efa11ec03d84cb0992144c613870d005d02ee18d80191ad21db49f280bb007602f4613908b1e2d02ee00c831b1ad21db485680bb0b7e172c01f90db0eda42b401f847f19c2027c005845d0ab6131a86dcd690eda00648459092a15b0784157821c9e2f024c007847b1e2d02f605d8d690eda0c6c00c93e5017a0bcc79c803f0126052c007840508f6080439e509388fe155e2ab84c6a11702ec6b4876d063600649f284450a36003c1d482bb18323f72670cce108a23a1283fc4c720a7146c4205051916634a27d0c7792d6535a605e831b00320aec3bf93b12766066c7a68c27063600643bf85611ad206e4263851b0576210410e829903d53e4e9de860716b93d368bc8f39807a00e4157821d19e21012751c31b00323df426584c902ea144c73acc2729e600ba6b4c31b003239d404a847d08f2025c0078d69007d39d618d8019057608749d9819b092307ac01e80390921396e14c85168923124470dc00b013d0ea6049816f1e750a8e15183a9220937d618082c300ba0b726f7ca0d262632c436f96a89b4f1d7c38a4d9f8a7a152436c4d8f838235f62b6856f001d2fde15e8289051a0d3a529c391117621f24fbc2ed25ce0204a1149b594de161249dcdb9103a220240bcfbb1a9256a23ebcad5270a2ae2353c7cb0e3607240e0942f0a1e00ba33fc2290f3503b65a089b516e9005e2b580171e72009200bc0ed0d4e005a330c7c714a620fa00bc0170cfe436a25fc1c90e2d0cb63b08fec81db2ba45fb80170cfe1a9c25f8da7065a198440380ed113d19865fb80170cfe1a9ca8784bf8ae22b9c25f8661002e2b5c6b2803e8cc3205c5fb86a7097e27dc00b867f113a005c33f83d312761f8c01f832d02822b54572835f0dca19845ec87d7264a3dfc53282f5294e286c66b839d1afa38049a447d78f5a1f5c7ea493b9276005a4fbc6a713ed34663da87b711e931b655083091505205e353881715d52fde25f86a71e9a53f24fbc0170cfe3a8a40bc817097e005c8dc803e902f005c33f889d0c62051cab38c051be91f5e0e08716897f2ba400b867f0d4e12fc3eb8817065a2b940608809113e0a3441f88450f5a15944fb8b8d949e32c472d8ad693ef27dc960884e897f12fc5754817902e226225fc0170cfe12fa3ebc6a7002e19fc99946a79162005a030c16f0d4d005e03080170ad63b5401246cfaba23b322fac4250915131636f8794896b1f5c42041698eb61cda0adc1df2415005e2b88ae902b6005c03081691022226445984832469056e00b815b00c24ffc2f9415b896a056c0b48061098a0cb456a8ad70ad617d417a8b8d073a2f6225ac56b02b605a426284b527fe13142b5815b00c2005c0b484b50be722ccb2a44b595ca2b5c56a8ae3096a17ca2fac5f510a513162b5815b02d2005c262806129f6202c01f8899078615dc9e2814115b61b3c4ac873909162b5c5fb8ad50bea214c85482f51722077c606d45d1e752fde5c68853149e32c45758ae10c36215c56b46cf90161d943b3882b09161e949d68665833e07920cbcbf710a505a600b8169102213ac60e8bd882d305a41e384c5007d05a603080170ff622820adc01700c205a200bc56b00c2005c0ad8d191762065a0adcadd181a018468c832d02b6005c26285e121fe2bac3678ae70cca213c57286e50e9a2b8454e8ad518da5b0455c4d379f264eca332c3d3149e293463b8cb1144a2b8469c92370c36160c43688710f6a1edc0848bc1004e27144e08ae50dca290423786651dc2477c5d39461044a1fa43ce46cf8d9e2b92636c2bb061e31b41ce81ea9a33005c1df806111662272606c061002e2ec640088b31131005e00b8ae8912f2d8c7008b608187071c38e4017818615ac0ad801721fe225c5758ad715c259d46ef8ab90dce293c42990a921f22e4244bcae515d61b3e5708ae715c650e425accb31c01030e2b5815b098a018425a86cf100222848ba8adb15d6225c52794e319621d6c37380c30c0a520a44bc853109e1d0c5ec873903be2e4a25ac061100222841e3856b02b6131425a8743007e303468c947b17622e344298897149d3466262880100c222841e38743007e2b8c3a98a9d17562f6225ac15b15ce15ac4278a4f196243fc030880111420f1c2628d190eb651ec01f8c0d096a2ec62b58bb09a33213c5278cb115c22baca1c8ae2976350f4610415b9f56056a332ca4d1a7219945d88dd10aa5130612f824082b7056c2b584c1273a065a67cc1c7062a0baa260cae702b64e7457286e5098219865c6953e88df11bc3304c3f913a33e46cf4be1a01a32046f74bb194ae28045268d390cca167c09586b28cc319842ce4bab83be0b3a34ac43b1aa9140659a8bab16c11316030856b098a009440b8c0e89cf) (ReplayFast.packedGroup 6 0x10ec5b943b996aa2ccc5548b5907722c82041c08305e20e5c88f82e58ac6444a041c2e50106048444143a190021d8c461885f0b8a32541a68c491b620e821dcc6df08761d5446743a180124564766826f074212a42bd434d8ec615d400681c1218e0d340b4881d10be0ee42e785c518410ee61a6816910021d8c2ba839d001a0704863881d13ea217c3e987c10fc61f541d48c230f5a0c64ae887190d523124570869f15da0ee4b1a8aeb144e195c3018fe8944f22245388cb126ca2b6a1dcc2f12b560d6456d939914e229e465888e726ca0ee24fad0ab1d06308234fc59515da0bc4ad5939906b229c453c8cb111ce1a7a1a6c46113ea230c1a649f58ec615d40e087190d5236cc0068c4910be129c61090ab2986122c4f1c80329ad0d362ba81c1218e1f543e987ad0ec60e7418c82f5184636cc0068c4911562074a0a819f069a15a47d9434d8d520d340408aed05e256ac85c83591f7629c453c8cb111ce2b8434fc86f07710d36610947b15da2b8434f84a901c23f9c1a683a7144e223234fcd6915ae2baca208a7e8aeb15d44fa84870aea27d420f8e851cb61d8c38a881d282a079401c8d170e3222dc45584611d46230c62489e322ae0bd418c82e305ce1a7c0c18cf7041a33646b38aea99b3336472d4d6795b6186c6914cf78c9a2bb409280d31afe2b724fac76302d233dc6b349e39cb6230c3b185751d7e3a8c2ec885b115622dc0058c491d0a1c546b3801f1a2e1f5440e846100f6278ca0a81e50072027c06381530aee165c7f389f513fe29cc3578fbb16d53afe224847b1d0a359a751c56d0ae9396e2ba87631c2a109c6b34da795122d1471e8b0a9aff2b7c336859d13b627842f58d4d95b618445754c2b9632184458445758ec61aa42ba8c2b10be359c6bf85c90b9e129c8258d4c9aff530c2458c9703ca0b3a6a6c763001e1aa46158d6710c20bd442f8d4d0aea416c62485d91e2200bc253847f095a3f3c38c82e3192e00fc0f280df1aee15e499185971a45325e35f8d98985715d43b186a920b630ac68b802f0e2a11442898c97100620149d14c2b8ec61aa46158d679b4205a21dcca97156a2c641dc8b029857230c45b8763001e15bc2bc864d0aea22ac02c805700a61aa46248d671856060c09283851afd30ae18c8d2718564b5a6bfc5971fce2b6c5768aeb26523eea6b3c00f0ade15e42ba805900a61aa401d8039091607946b34d6995ea2bcc9b08b029acf230c45b85970c9a22ac7f387630e72207486387150856129c670915705c604940a98adb1a6f41dc3574d2395c22b5c5768aeb14fe44ec56a434d870a0d3267bc973103a3fb2670c85f19b3230c5704c978e72210435f81e498c71df463a4c57a71a595c8fb49f3a14a2b8246eca6b112f239c448cae1157229fc56b918915a91cd6b09802e8e1b1df445b90aa8d3b231466c4597a77a2d745b48607167d155e34194ba8a7b1d445d044f1a3661bac3de44c992e20b043de86ed13c912ce1b78edc88f31dac43043a988d213c2138c9071352167c2ce8e45000611ca0f7ca7111222bb20e1c47b0892131a05ecb3d28c6160a039c019063642b404982bb2a064ecc0ef803f02de01cc014826d04be09ac0e28271081e315c0a583bd078622fc46485cb0b7e031c02d8087286202f439a84ad24d102f600584c70a9a0e9ca558aed1fce22345398a7114ee27446588a01017a2cfc05c8b68817b4ef4a1440738032024c15d831b2a064ecc0ef80bd02de00bc0e780732a9611ec22484c703860184207814b023e031a0e1c8311b4d01ce18d8073075102f6015802d0ac2073c2288d1711ba131a049c31b0032024c34e80bd0eda42b49f281ef005e0aeca8193b308ee00fc0b780c700ea070c23d954a88ef1584849880320a502f623b83910d3a02f42e585d106360aec3bf8fab1a0e495451585150c9d11de18d847900b61dfc15d93b109660bb2222c445007e11dc2ab44b388f2016c259820101260c6c79d869d1cea100472d84908967024c18d8f3b05e60ff49d94479817a16fc2e585d10baa0c6c00c847908c212cc2568fa105764ec40e984c911663b6424844c989922d345a4853d168d13262648b3d170a2d9ca95861b1a7513262648b37167214f63a28e0118c63402264c4c90a7a225c29e859713b631dc2c195cf0c361d145b945978b2e1674700866316f914f65278a4d18ee34e42c185970e8a573a264c84f149e29545268c7717ea34e42c185971a02573a23cc69d0a7a11e401e84c88d3b024c18d807b02ea3cea29ec03909931dfc15d84918636006469b821c88f30c6c00c847900ea00fc73a82af0efe08749d7856120fd11e63bf8019063614f40e1c31b00324c5401780190ac2131c222800e817b024c18d8019019a02f47cb807502de11e4248853d0d3a070c264849101263e5c0b7801906361db4350d0ad007d13263bf92f30992144c98a802e83871dfc0498f9700320c6c0668075017a11e4248816f0a7a1a74007847b25e63afc0e18561005d1a76af885ac8923024c00c831b019a01d43bf831b00320aec2ad821d2766132c0cd8477001d11e600c84790efe3f8a23cc0190636024c7cb816f0a7a35fc23c84908a7b06e44f9803e8923006418d809328ba033223cc573056b1a7400b86a083df070c15a877f276502f618d807b02ea3df205dc1ef005d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c32e86a880eb0d345ef8f190ec6455c4eb80831892294403a8b3516122cfc5988cf3150e058435789fd1962169c6bf407594a20d345ef876322ae275c0418c491ace01d45a28d9d041f020c1a68b611e32455c4eb85a716ca3ae4681850080eb1d8c624834d13ae455c7818f1914a201d458d8b5119e616f454c80ed1a6d01d63b18c49069a020c4eb915717be3c645288d6705961c044e68c7713a2319c4fe8a651d5a1abc356886d10e2140c12c8075041e33cc896910923b101d63b18c49069a020c4eb915717be3c645288d6713a22994438825906b227344c98c671ada0bb403a8cf30b4e1aa439985e909a63ae43c48b112dae223a2d3c7630b4e2562399ce79162901d64e88a6518ee27f45a38da70e6601ec03a87b116951c063b18c49069a020c4eb915717be3c645288d670e022d1c46f8d6d0b0202e421d805b163e0bb469383591ca6369a46fcb0b27b22bd2380c76318920d3404189d722ae2f7c78c8a511ace33cc2de85810e0235b4714843b16222a3c46f8b549c532c1c5428b2111bf058490986af00b627f446f82ec8e0338a421d8b07150a1c04a5f4e2996222a3c38095c49acf2da458c8b4f19e616f454b85751a6f058469b4a51869a2f7c78c87631e06275c0418c4914a2349c6b38b6916322cfc5c48b73165a15d42c089cd13a631dc6338d3913262fac4fe891b0b3a1ab45818461092e35b44ac8b5d277e2e0444485e90f121c0a6b3ca511a4e0d345ef8f190ec63c0c4eb8083189238a45a080ed1ace16046b689cd13a22d7c4c98a650bd221b426787ad2c36233a714c08313ae3c645288ae101421c7c7148a6514be29a44e889dd18ce28048798e0319fe0a1c56d91db0b3a48dc66f82709c531d8c624834d13ae3c645ef8a511a4e3cd4afe895908c23e4ca1a95c527b238a45844f9395f62bc47148af29e6b1d8c4eb834d1e3221c41ac8a5105da016c03d80750f623cd46bf47b192b21fe47e287b11f853cd62c18d3b139a11846338f3494a3020c570876318922b5c1a689d71e062f7c78c859b14a229fa7a6c0792a813c668ab85b326c61d8c78189d7010631242b58aed15c22b747f38ad71e3227742ce84611e6a29dc50091029e6b22243f187369e3327fc8814f179e6a11a478c4d879fa22e22522cb45169e182c5a1404f948a013c6c345798aee15e400781df206d275e4eb831717be020c5708aeb1dbb3afcb3a4ecd981e535c1e3853b05693afe3058ea38ad62b7a735d697163535a6006903693af35a4041860513ae15ac5708ff915d5365e35f82bc9ad31814041838d0742275e45b9494871b181400b88ab071a165a106c20d074248542de8bdf05ea0d3427392190ec633cc0418c4915ae2b8453f8adb049f2b7c0b08cd9049e197435789ff124b27442a8c5811dc62b8a127cab7160a365c59780ed002616044e989d718ee238c6b0892511ce27f4864815d0546093c09c855087431d8c1068cf30036020c1a68c4919c235a42cb8aeb07422c6c54c81611c5e25244368b050f5a233c3fc8e5b8f4a390611e8b9c9c5f2d045328a6913a228042c086b501da153472043a18ec6312456b876319e629fc0418597069a05844f98adf0d5e27f465889e110da17a43d683a113e935a63b18c49010608346798d6d1ad22b5c5318d229ad33384b388aea8a032cd4280858087431fe4807420d81062b8456e876318920d341068d6d01063f9c2738d6915ae165c7178adb15c62bac53f8adf1a4e0e8456c8cff1c0610eca508287076214a491b88fd13a2453c53296fa9c5f1d8c1a68b8916822adc54c8d271b2e03b491b957b139a38bc4ac43a194ee28045388cb114e627744e880830b2e0d343b183191a4e007c2cf859d0d5e0224230815312b2031c02d83a10d3e2cfc6bfcb371d722cea6b4c20d1ada0d3427380830b2e1d8c6248fe719c22b5c528cadd02c21abc4fd8c6713fa32c44ff89d115c62b6c5768aeb199a40348b096d719fd139e45b92cb070e21f468395d1022e2942106c0830ec631241068d2709ce48645708a7f15aa2b5c7f38add15b605845768adf22ce181c73544e78ec63124041820d1a4e2b6c67084e715322a045418a892aba2a5a670c08315c1139e66c8ce115da33fc2738a7099c32d3cb228b5116162bd4531913a841b020c1a687631892338418c8bdf041a2dac5c48b410c36359a106cd6915c233643318cff14e62774106859c9ad32d3c5a3964516622c7ca76820e99c3020c1a687631892176490a8ce122ae0bd46b48b4f2c8a2a245a88b0b22762bd26b4cd69041b11844ac820c9ad32b6c66c8aeb0c3634fc6b3c0ed16362c14a978d03129108361dc820c8107020c3b188c31c2a33de00684271b45289e57186df15cd0ee656b92ef15d5020e3b188c310be173c70a8c9518920ee404193950ec6230c70a8c49192a217c2e783b91b45278e1aa834f028e481a2bdc3a7069e33621dcc48b298600f44f140838ec6230c70a80831b450e8635483b8841b2b6c5718ae7153a2b6457589f50eaa10ecaf040838ec62564461886110be171470a952d069a312400487370e7a1f8c4008803275e0e84041857b0d0208345134cd9ad6a2b52513c9f515ae2bb457593e715a927d67ea8aea8af71d8c461885f0b8a002464a857a919f3edc5c446a996aa2d743d78b588d3f484c2c28575965a) (ReplayFast.packedGroup 6 0xd541e7814706c600fc34b88112776216c2d6853f0f553e8e7d1837b06264b5eb6e82ed06aa15a4b1a52d386de4cc2815d02b0b394ade5e888b70c924b2a8d7c5cd063201fc06648bb9ada193445b88ba8b0f283c4e88967185e0b4c2c3507393c2319c8f343cf86aa0d3c0a383ce993b5adc35680db137b148c4de48bb95c22b6c6b686050c9a098c45d8c9d20e635b4943864ca33f2b6c8d78ae120e72b5c55c919f14fd3e965068c7726f5327632b8d6d0c9a327444c889d05360f1c8394c9d95da35b44f948bb9ada193418e83811f4a22ec28e864f023a3272955c65d1cb14a3e7dd8aec817327744e8950b01725922945caa5166e2ce436e87490e094a0e9939412a43f484c2c0933b00ce017c90f5237847a0d521d9c7f10766222a91ac60b23323cca90cc8c9285548564589404898715bc2b6800f08a64fba223c47b088e130a662c7170e2a072466246398c7200fa903c761288d1e7e28894210f3d47de591865d165d476e1de834ea31315bc18795411fb3077c0dc87670576085a03cc2ed05d601e40dc95408e6b0c3c7ec8c270e691e7e3cf8736a30715a42ef51799b9a3cca8bac7f90f8a210428587a2a2d718442c051658c222d028a7c7c50ac620f289dd47f077a102a7cac77d0b9a3e52896c5d320c5282636b86d50aca17721cfc80311663ad49b78541073e282460b511788fe3efa44bc8851fce0b2c7dd889714f1444645a92b69e931a5c34c84811e9200fa882cb130e9a2a82881ca4d18ce293c4f0930ca1ff200488850fb91621a1444f50f998b63eea717c5d1003238ba878c7d31a6540fe0d4800124e60b64084903ea1bf2c6c00b8b0ca1b7264c52f50c98ef243e2856c751109d1e363c685e8a14f2224143888c99930c6c66450a58eee598a850c7791a1926168b28984a1170efc43c507f8cda5a8a83bcaed25362b72836c87b0e2a414e28c8d50a097464456b4ff990fe191c8534b55961a2aa451e8b549fd3120c44d85491139163e77e858f2915098e45b82629fc710ec5424263870e21fc7f18263002e18dc2544fe3870e21f443f851d1fa2002436790a7005e3fec02894528d9f00a4090928884c70e1c43e887f0a3a3f4494582631dfa00bc3678121033a4a227e8c38710fa21fc6278cbf0fbe045cae881c12645109e81b84270e793f264578ec3a7724eec01f83c31d853ede32e891a9f671d4caa74fa18c463e4e3da886c9f1f14142c04f3580263aa278cc84905820b0c46a909f12021fc4394425b8f92096a774c74b11ca39da61ed6eb0ea230f2705c6dd1c1527b64f6850911e2189c12b93309d9b19b481c859d082e136273cc2fb2271394e87990eb0d5d38be2b2877f099538a615d877f1e25330e15f8cc29b5b10b446a8d189b43172434e4d898b9e36226cec6411dcd36263bd90a09aff01f40bb80c89acf157c6d64bc58fa62f1269bd3390bd1349e45f8f8e99c316dc24085ac9983144c28c86d697bf2d0430d8b8887435bd41d094d6812b025c04a8bef001d2c8664b86bf100a330257bd2d31111275e1ac9216841b275c1064a51862e01d24d0cda1207925fe00d84cc91bf0e443e991f282fb1b4436c811d02f9233e46385cf1c85108639f81230e3614642109695005d22563a9885517f24c4a278ccb118ee485c436858104b2042428388f111b6009c48789a11466233c46f806d05a2225427889e491bf000c0239334919f31dc2c0850713c210ec21687bd112a01b4023804513ca1e34a57489598ee1604283912509922332447c003008a52bc2f587b18a5a1362399c6630cb22bb4380c01715bd1aa68368a768b4f4c2c697450198f643ea12ec08315c2140412e86571daa2bb21d0c567005a0af212ec50110d201d418b85a704ba0e842b48b5084bb169c35480750632275c041834d0ec6312400b88ab0e0209745a18b55236e3ae45ac425d8ec631241a6808313ae01d418c85a70d521c0440088ab062e3ccc3d6883f107a153435689fd13c221c41ac85e90bd6133c06987a32bfa0d5412e8bf68e0322ac5328a6913a228043578da702c23a0c8558ee916211aa628080750632275c1a6876315322a3c54486a91156299474190ab13a22a145f48a868b4f140403a8319062e275c3b18c490b4e2a6445588010d52299453489dd1402167435684610a9a1ceca6b828b10891aa603a83190a022a6400b8a8b10021d8c75d88ab069a2a3c4eb8eb91e662a4c3d68d4712b220f425684271129169e3b18c4915ae166c2808075062e275c04187631892058435789fd196225245768ad5115620042fe8ecd113514064348075062e020c1a688850742169c2808ae28b4f221485c450199c201d418b8869110a0e8418c89d70ec6312456b8a7f02c21abc4fe89fb1962319c75c888d11123eec57383a70fc6083e7ef8d7c80eb275c041834d0ec631248ab8f0317be3c6403a820f15c214047f386a919e616f400e87010cba2c342d38af68e032c6c54c8b0502c238bc4a4435d86ba25fa280c5710a01169e1a68f1913ae252453289d122ae16f42a88ada8a032b740418f0300ea3f24570420f80ea3c645ef8f0322ae275c041834d1ada3f9c2cd85bd0b4e14041078b688a031404354886d14ca283c4e887010cba362407685808e032ccc5908b5516b243c421d86df00b61c240d182ee8d532e2432e8b5c8a03)) (q (ReplayFast.packedGroup 6 0x2c6c5978dbb156d1aaeaa2906d116e3fa49d78bd50d791a6e45b886110be027405f8d07095a21fc1ca94950d361704191469b8d9e22dc256887f292a027405f87c320da1aac442885f1a0e0e5496587ad0e1a174c649954511761a6c4b28abf15e22a8c6958b069177306c36f800715fd1a6e4f28a710d362b6c3aa8ed68e1b22dc43084ad10fe525404e80bf1a0e0e5419146cf910a22dc05f8d07095a21fc1ca92cb19b11aae04e88b7095a525443080bf1a0e21fc1ca8ec710bd1a6e5558cff154d0d1e5588aa32aa22a9a04ec0bf1a0e22dc256887f072a4b2c3e1885f250e5254aa2835920da02742e2834712d2289c4b24347aa8a1b3c56d409d817e341c45b84ad10fe0e54965834719b2218417a928710be525404e85c919d5027605f8d07116e12b443f839525960d1c66c886105ea4a1ca4a8ceb017e341c45b84ad10fe0e54965834707961f0c94394952a8a046c08a906d0ad61c3434d856d0ade003c04e815111762eac6c94347916e4a1c25694952596551405f8d0710fe046c1ca87c320da12bc7f48347275e1aac35e94a317ab200445dcca3112f2b945708add15b211ac3998e2c868f0d1c9308c0e868f4b841a38ed890f353949708bfe8d5712bc00b88b71fd241b49d786bd1002328c3558ada8d9f29fc8258ab88d5755144258c991c4e30c43038ade895b02fc3ed87c320da22dc6d48efd095a208435584af1136226435e886107de0a3415a82bd11763fa2355c4ad017e1f6c77e8bd520da1f0c6d486ab10f222ec15d86cf250e225a43cd06d017e1f0c3ed8da917aa1aac77e84ad1a0e045c39f87ad116e21e4367860517ee217c7f38ca3157227944ed8beb166e57347778be697d7258c5f58c872af24a2a643c995190e258c5f58ddb13aa10ec6468e492c95323653d85d515452fdeaa28bf706a20fbc4304879a0da02fc3e187db1dfa12b430288b7203608346cb83ef10f2551455c8ae3216e2b9c7788ada9837446456446ab817e12b43ed8efd20da1f0c6d488b71d0621843678c1b177a0fbc43c86aa983722dc36780bf0fb63bf45ea906d0f8636a43028aed183627cc8cf4c1b916e217c2e086cf206912b605f87db1dfa2f5483687c31b52181445b86cf095a4a1c45d8bbd1836225c8cf89f315d9225e55c889715d9306e05f87c30fb63bf48368da9095a22ec36788b72a8a4a1c30284af191a4ebc35e88011946306a35ec89b029e2262256c6cf116e218483680bf0f861f6c6d486bd095e323425693eb251e4ebe01f82b51012303a947cd07023a1cfc1918faf8786102a256c4ad017e1f6c77e906d0c0a1eb45728ae327462b6a646cf8717f91af605f87c320da12b436788b710be1f6c77e8d07023a2f546d4873f0c0a1eb47d786bd0b822b6c449cae529a22b8235ec6bd10c20c8c4f9840b074e2b8c6468893045a2b946488ada9f5f1f0c83688b710be21843ed8efd1a0e04745ea8da90c0a1f642de85d51fce006c191928f049244ec01f855b108a151c26384231b3525464b18beb0e0a2544abc4cfd960a0afc5694cf7829e226a256c6cf116e218442f80bf1a0e04743ed8efd17aa41b43e18da90e7e181467b8323081612b42de8cfd18320ef4355d5450d5525464a88acd15363ebc55f495192a22ac453d8ef18dbe3bba4a8c1af12a22a4c7d78a848d572ae45718a9d15c242dc56c86ab15b533f66af96f4895b176467e8845095a3efa67ec3a70fc620047f38aed191a224a67bc85f0b82439c67b8cfd1cfa368a367c8b710be02fc3ed8efd17aa41b43e1873f1a0e25cc77884af0d9d3bc6302820d0d9e16f4ae881a30d8e328c56d8ef115c51b3e73e86cea7572b949d1cc9115b14a3e651954512ce26545398c871bfe5bbc9474c31aa8a306e4ca8c871bfd28de5a4866d16ad099e55c8ae3146e2a7205fc8b710f621f4091886110be4e8c017911f1912099c42386c51b0617542e484ad186202fc5ec8c1b06454e8e45b8861024600b4aaf86450c9214541fc9113117625cc1cd506d8fa61dbc45b906ca0a7414c43d428b85320a2c41f49bf915e4db2114c52d045225544df80370ce60b229cec17b1192103a788c7711e214e5615983c108194e3642083ff10794d269a48ef6a6f71f8c9b3537182f64ab4a5e534987264ff299cc17b117e0c441c8840f287e0ae46838ef726614cd637489e503261caa7f1cfe3150d4cce336891a9deb0c5477a533187224c3646088828d531aa448d528588c24a12985cfdf17394bf60069638a50b1f8c81e5067829e0ad265fc399197d38563bb8e149fa30e44683882f28920bb2618c87b20ce21f23efc2bd10810e5e3ef8397073232fc61847df914e1f7a618cef725091a9e7e887c92592313c61881230d4d1f7e43e887f0fbe3bda03bc077001d4bee3ef84bea5eb1294a8952e18d124b82977c54905694b8e20f89a09a8722b442f4c058f82350a12dcc050a32096a970c68b007d33f624594c319f94b662a2814d007d40de2e28c3880e302d405b804300e10b3e167873d206e56249fd4823904a208c36d81430da11cc600680092a961cc438b49a38eba268c62852d7a33221b2219c8d108662f024f7c36513dd3e8e4458aec9f231e942a187a89c8320347c8436386c600f411d834f0536216e2b9857110231e943d5851109dd0d8e1b192d705d50d8e7d18e41069e) (ReplayFast.packedGroup 6 0x15c00740418082003a005c00b010d03d600580f48013002407a409b8012026a04fc009013d3b2e5438a8b242e2a5a763cc2b16193a8630393a09d13183c21b8e8a9aaf01f43218d5696872b0c5a18e8915112d765ae8b690cb22d3a74ec11b022248da744c0692505397602d92129c93298c56b4813915a227444d881325c1371659f8b3315e62a1c584898d166936ee3368adc9b73542459c4d2b9a5658b26cbc3a7081134ae9928cc7161134465ef8b6a99d70e7403b82ec998741d44294cad9d12214a649c4491ec9155e2db8556991b14742048407023a09a40174c878ea65002642d4dd29f1028e52680a318ce429a631c105021a1aba2b7c01f235e0c642e68e5d027e15bc2b4809e98af182c9554c318c3e21b25fbc039079d2f4e8ce82e0871342c41c48bd320212fae01880330fe52f9e1df840897bb344416c4bcfa2720dbc7ad4bab829e0fea5abc60708761d546e24a5396c6442c5b54a3f8efa0c7493588c5057617247ca803d2de924f62d98c629223306439d419984362bac57689f515ce29fc5708ab915c62b6456e8ad711ba1b7c3f687eb02c22eb41b78a6514d229ac605896d13ba280447383b128aa0a0484686af07ca47d4480862111e223540d882470582066210dca7f15720be456b41cf843a086c6b482b7039d237657085798e662b72270c56b095112ce2ad84ca895300942548321147e00942b8876b0af112a65de80170952009448884b30ed6027464a95e3234e237410844b39222005c254809d127a2ae466c8aed15d62b6caa28ad7203e12cc0348fd518ad12ce5498a85151e44e425986df0f5e10ec270493d813a24444a88025002e12a449e85cf20c5289e39c8207108924f67ff91a70422299452f8c672c321b7c3d78a27127a417c579493d927a2d145858f9f158524f663389d112ce38ec92086631279289e5438a81151a29f415f8f8292a3005c576491194a2009245cc40f080e050494648b7890e1cda23cc32108f1225e14b81e891271dbc75d46858d0a2262425d3bd264e372a417d1e11539206e6ed85811fc62a3a386c84b15aa326452d415d82ba184c5ee891e8d9f217c8fd88628d2f1a5c5fd46ab96122a0c55e8911161908e65ce823910b517661d3944c89cf1974795445f96322c2422f8b0e87cf499475a838d829e3fa415a436b88d63a746e8424f996e2b6a04ec09d116e4a541278ada813b093c04e86ab15b5027604e876315ca093c56d8bcf013a1df454e8ad51572330c65b8ad6849f02743bd877d20da0e3412782638afa1c32127c263049e02743bd877d003e22dc824817b063e22e42e994b7269205349b8426384c602743b1824f0ef641b445b83e720920c7c1b5887b0c0a224a257d5d7157d0f9e5e7838d0afa02743bd877d0d9d0e3604e824f116e2faa1b5c7d9105e32247c54263849e027445b838d063e098c7e88a5284c70274127908b23fe0dac01f857d2372289c257877b0ec6098a1c6c09d0efa093c84588b723fe0dac01f8807113615f48dc8bfd0a822f8c513853b095e1dec3a185d9190a3abc17a83e72a9255145e790d30f5a18144a8436b895e02743b1824f211615f43bd88b70d7a359440d8a2714a6098eaa28896849f15f404e876320da22dc12784af04c60dac7f48bab1b620e349d78ae30d7a10ec3f18581139a30cc56e969d15c90dae1b5824f095e15f404e877b0efa41b445b92cf09ce1764191886286d7093c257809d0efa41b45ab92cf09ce0dac32b923317fa0f1c9d74b5784c6093c5ab8baa944f289c04e876320da22dc6518ee70f861fec83887a2975712bc04e87630efa1d0c836836b2a8a195c6078d470fc6328c4b28be712d247346e14b5784c6093c257857d144e02743b1874320da22dc14e838d1fd24ebc35e87e30ff6328c571843b0b022b744e68bab18665a745ab4bab95c219647508ae484c7452404e424f813a1dec56c824f144e2b7a127cbab1b622b5c5d58263144e15f45fb809d0ef61df48368a63049d2fde5d58bcf04c6289c04e877b0ec61d0c45b8e4715ae36c47f38aed17ee2d8c5a286dd08d638ac83f860525922d925fbc60717d227346338d391f6e57d25d5c09d0ec62b9456b906d06d62b8c04e8a270efa2a7455c8aed13e64b3c5d54beb86260e447e8887c97ab1f0c3d24bcfa0da2b8a1b5d06d06d62b8a34dc261179d0dae04e876315ca0dac2578ab9013a1df43bd8ad90d3602743be8a9d035e1b743a188b725961aac3028ecb15b50dae8368ae3013a1d8c572836b0d5602743be8ad715722a745d5ccc315a90dae56d809d0ef62b648368ae3116e0dac9658605013a1dec3b1843b0b025a1c4e6436b813a1d8c3bd877d20da5514571836b15ea2bc45f58afc86d72eac5ea8ae32a8a2b9436e8beb06d62c2a5f5c6dd28e11a6e34d8ad497cf2d1c57a8ac316162a9c6618b4897ab2c9455f8af115462c1c6618b2697572cdc5798aa516722b046618b08944f02743b188bb8ad60092386cae30d9f2ae454e8adb14fe49b456c46ab916e4adc6dc469b95ae2ae454e8cad15d912b65008da6849f2b7c53f8ad715c2181c12740bf807600e440c409d813a22dc256949510c202fc683887f072a217c34d85d506451a6e45b885f10c2027405f8d07095a21fc1ca949525961f0c3d6906d0d360c8c2e985c10d562b4c5ba8b83160a))) (q (q (ReplayFast.packedGroup 6 0x15a40098ae50d4a2b5c56e822915da005c56f823704f3286483f423790d232c4436886f0c0a0d641dc93b51afa48544118236845311ac6f683af1365073e8858ae50b8a230c36f90ab1d762b7457687e527ba4f9c0cc8a1917ea28345128a7526261c0c3ca80851e56492c0d3827f045106663f28e051c9e11846c48ad880eb010c17a862d15ae1c2453f8ae715c63f540f6877d062e2ae403a903715c101d61b786df02c223b45d68a6514ce29ac507896d18f628a4473870328aa06a47ce82a707ca256c4ae8279129a233421984131bd219fa021c62d15c62b9c36f870914fe3f54021877d00ea066457088650b6617244268adc8333230c2e2886680eb3f543848ae30c5a010c3be8ad710d2442c8ab8f0300ea290c2708ae10b662bb455c801d15be3f9c0e7836f0c16074c0cc8bd680872b5c53f8a63153a363402180751571010e5728ae70eb22b640098ad71b1a2ae44a88add0b66218c45588c315da2b840b08333123e26b450c8a71016a02dca198dfd1c0a3d6402196c492a32b9456c8ae70dbe11ac4268ae1247e2bb4199917e909b2b645728ad715ce058483a8adf278e25423acc77b0b922192316cae30c5a1d6454e87550e922b645218ae48eb318b43a18ae315ce1d64a5185c914863c8c576886715ca230c3f28ae111ba3afc72b47598c5a1d0c5738ae30e1221a456c801d0e8e4afc57288651156230c03a84e10b662bb45708adf039e237430581d30332395a316cad715c61c2453f8fd518a618b456c874715ca442c2708ae115be05843058f3314d22804357856911b918b63848ae318a60c5c55c8ad71faa528c2e48aed175a297c63387591d0633b456e96690cae19b446e862d15bd1d667ea831715722b5c5d68a6b11ce297c633849306de29fc57388c315c23e743ac90e31e562b742b889f28eb30ebc1d881ed15ce2b8c426875909c2288456f91f511fa134c6094c5386462a743a4825d15c91c262be8fd50b9a2b8c57386df27aa124c3bd94a32dde2bb456b93ef11862b849fd936305ea0c8418c8a9d15720dbc5d681af14ca297c507896d18ce1c241708f590856016c2b4859915ba23742b586051c062b7c96b91f51336314a9b1d36315ca234c3a48a9ca7f75bbc56b8f1506420c649fd53ef8b9a46ac43393b7153a0c64572874927dd4f565718fd515b24f5418f832106322b5c54e8ab90eaa36329eacad915c62b9c36f8fd526c62b943a393d515ae500445588c315da2b843f285a715ba38649fe540195c62b649b18ae50e8e4f5456b85cd1faa46ac9fec56f27f72a749f7cd8d15714f564629042a78f1f942d34f5987623d62393c54710310a1639582850e4d4e961d893a49d8b22ac2fe86971d8926ce2358e051bda287c5fa83b1136629d49288f34a78b16cc75748cf918a17f497092968663233c0a2412b8cb2182c5278a4d14ae32c469c8a0110e209644f0859f18c61abc4f285eb0256012c478833129cd4f0646482bb2781251e3db8f2b2496251c70253c393764b129e0c56528053d7630b8f5ca77b26ec8c953b98aba4d729dbc5cd19d94ed645893b398f24e869708898a6e320045f8482982e62324414856322754b4e34592d2a21b443426c524d88764932634c85318d24a6a775cc191dd54db630593c10b39366e6cd86d09f034b047c0535d9166579a9a2c83f1f0a2062993c09d15d54ade30884f0a48b232460c9245256d4b4e1e194d2a56f306401f82b3107d4aae30884f1149d2e6e5cd8b9c890f14542b34095890e122404a52958ba24ab2947c67726894a364648c270812101c0bc928b857200ba943d2e1113d49be459880126d94906400875b218e22cc919d41505164e027d7c1731f5d48268c584bb25c12f0e35686af0a062f0a3f7cd1d0fde48226cec8bd1b3947fe0968166a3f7213c659933ca3871fbc62f51b9a082198486c51af8ece0aec976884111924fda8d3c673076222328cfc17b119233228cec36f242d465e37d91c2a24b160c2c0912523394466230925a909701a4425510b8b8a418a817c5c9205d42c60cd81ca9e7f19a479f508b918e49ba83fd50720e130e63b78c38a0eb182c730c6591cc24972838c46b135a276c2d08c41011a3aa2836c9dd0b393f2e3318a6514e63d7c9288f05214e255a608c5cd10c926763bf8ed88d371fec77386471dee1a6c7fc488f9be24d7229ac53504f623f216ac10907ba0b54a304441888226742a940338bd617a444780db006613622a4c2bb0aca1dfc71488470f861f4c3ed8d071b5248640bc8549130630442054bf98ea242b45fc8fb09b1f363c7e54ce18d0e025c67050658c4a417e0338dcea097214c5278cb10c4632b4283886c9f434cfc7d088f12dae41268fa888aa06b1fc4808501fa3de490c4ab4f0587623c12808c3af1115058e09681629fff19a409686ae89e331dc27892129fa30b0c03182dc9f874b8444e4f9f9d4a1d9c65c8fe9175510ce6ca87050e0606a421947cb8f9633127cad385232e46827c5c1730dad125624a85809147228c44d436b8dba0daa7b2d0d720c934ae4348d2a82bb019c0ae421190d20842713ce3b1c4d3d6e00694f49de30be49694d79901635e2147c28f28d908363fc8fc281d7294410640e590161e8a007c0e5001d037e06f800e810f03ac007405980b2003a029c053001d0146028800e80af) (ReplayFast.packedGroup 6 0x920fbcce319620d944348b5516a607dc7654d4399622eb415f897b075a45dc6e585091a42040447c8a310f7a468467ac78f2075339667a8e02994f1d9c97641b58df206d2612cc251b95326630b93a899030acc464817b273a103439f94d898f70d7c9d44c538e9a2ada625c2d10b05311e9968b9c8e1b172c3864c258c0a1662295c65f1d4111c6238852b0a6217a260fc6e318270b144b24bfb91b623d449688d5082647b25eecd8710e22e225e9c105021202da4a3c7b5128d2f1e2ea8a2094c7298c4444aa9adb21fc41d7930895371ee4981935294eb1dd451fc7c1147d299e6a49412947f1c5c51f871494c736ec56f455f8abe11442664a4ba52600f494c4a3f940a1144224894a9443160421586ad188e167250ac775194d284eb0b87c926be1c5494c8451089200f4949894a942306bc17b836f1b9636345ee8a650f760b0c160896d17a64b1a13bc2770f721eec47a88f912c20aa41b78337244e23524f7d25d256e276a4d9c0eb004902d60b08303016926169bf834d1d620c8a4b7c46b12de338c5fa828520e1256e3a78a1122c525460b9913a92971e943d4854309dd0a5e1a789e3079e0a5c39c491f807a00e435148ed918e3e9a046c08d01162ea2456c8ad281d233e01e8039056a307a451cebd1756228a456c4531afa066c38c48678a8a3af21a5cb9d0e6e1ce4244834a90c30c4cb31484d9e0a312c99741578762055ca6f48138b8a33923eec75d0e291dde61284d88eb31fe43d2475586ea44d4638470d8622292a316d1a711fa47d484245fd8cb2198c86f400180de00047a045cf89b217a2294c659208e48e2280c60b29350a7601687dd274d09e644c889b078a3b7a0d0d2e1178d0666972836282bb06640ae8c38833306640ae88ad1a8609e444e829b100e20940d0803e84f3066440492e0846f184456d41cf853657a20ccc8ad0d0a08dc0cc88ad02ba218c18b8d430e860a745718a9d013a2bac0e78adb00862b8c456815d033202745758add053a29fc11b8ad910c60c5c54e80131a861d0c9d98ad50d4a5b8c57288990dba11ac32b8e2d0b3a3a7c16382c513b6277c5068d611bf237dc25088d10a5227142aa41cf95ba29fc56c801715be10ec308858103f6274c5738d612dc6495c572419983322b940ae8d430efa2b8c456815d10c60bd40e793b30dba02743868aea846f05743bd8d42839f22b49d995448333418c0aec1990106174c53f81991e060bd43b1809d02ba073c56a85c50b9e174c456801715b62b6455c827924da2b8a0aec199039e05742dc85c50b9e174c4569337046e120c191875d1002482c81e82032b121c6211bc75d078232f421941998b722b740e78ad50b8a173c2e988ad046e06644d689db14320274b288657002e2b6c56c8adf14fe2b94235866f0cd616840458501153a1d3c009849f085a427c8c7450183da38543bb8fa7043609e20ccc237039e2b540ae85c50b9e174c56d8ad914fe2b940cc8ae70f8254ec9708d468333005c56f8a41033255141cb8aea846f2b8c2e285cf002e0274572823718ee2b6456d8adf15d610ec8b54237813a005c4ed96510cae351c5738ad90e8e2b7c56d823715d5073e0ae83c7078a00fc45692e117f505760e7815c89c3478455c41e395362aa455291d514f503ce1678433007a00e40f18d9301e6107c8414433a0c20b3a1f2cb5916762a4c5668ab105fa475211bc61103f508a6308921e83f710ec3d7858119023ec20ccc61118ee32c452082c5243e0d9c3db887282bb204c573815d03322b920aec1fb0b8a173c2e988ad0d4a1b9404e8ad5002e057411b822905ea217413ccaeb14fe2b7c56d8a9d23aa3b6a11bd54511f62a72114c71f132a265cb288657113e1f8c43087430efa4734551415d813a005c0ae809d15d62b6453f8adf15b61d3c308822918ee160421d8efb10c105763728ad5002e0bd40ae83132a8a25944e68adb15d62ae485b923115bd05765758ad706be2b6453f8adf15b61d3c00982290c22057463b8cb11482160443982c7058a36b20fdc5b915b9073e45685fd1f8506664568075a90e3f0a021c7091faa2b8c573804300ea442c2e28ae524d6006c54e8749039e2bb43f2819915b215946c4912908c210ac76441cf8b8a49ac54e910b15ca527c4678237247d066603a85c524d62a748858ae50e92006ca39910b15ca066450f89970ad64d1c56f4075918a29fc57080750ec632f480d902f195242ac54e82f515b22ae456e88dd00261d540d7954f1416284c50a8c67124628044a58c9903f607fc523827715aa49bc576850119fe42344c24075918a2b9403a87470e922b6454e85c91c8501d65728ae1118a1b7c03a8a9d0efa49ac18e8a3f21561724b3187e315ba2b642d38aec80eb2b94570807515b2073c4ed83e504f22bb21f2c8c5002e2b7c92e8add0b663b149e28863046f2b54aa28ab905ea27ba0e7cae115ca01d411b8ad880eb528c2e491f915da0c4c55c8279141a553a021cae315ce1b7c3848a7f1faa2b5c316804300ea006c19181cf15c2058412e8ae507ca2b643bd94a30b922bb413c8a0d0ad21c0c215912287cb2b8411b827915da005c56f907528e509e6538856921c62b7211bcae10dbe32c42b48f3315ba237456f80172d1e2bb20e7ca9d0036073a114c01304f1073e88585c515ae29fc0e7877b15b2)) (q (ReplayFast.packedGroup 6 0x22c49da8c79100e06825afc2bb16bd2e560e382ea970f00046454549a7823fcc2a44b5f86364ec2599c00f005d2c3652796ca94671d4442a4a3191660e4466e90509427181428e8e6f26cd25de2b188c9272a0f0c970803f0dae14749ae49558ee63422487d389037235f2456c46123d51f269a492ac8f1f1d7c81788ad103a421a37ccfdb109d143617f82a086db1f043ac40c5ac2e031497d87c90e2a4d7c509850d2b463bf41ed40c5818a45f2198cc891a4d0b7e1308ef6836b488435741b386224e720d2c0011ad5040608086170c2a23e2080c87110da0dcc3dc88f880df170c956400186da2bb4080800119620d940d2887119c60b2c7f7806f05bd0406658836505fa06944388ce303da06cc5ca8f54800332c417e81a5270a0d9443885090002095c4bd82bf162e0eb48d08d21020223e451889e504ae1be43c787bc834b243c198800112f632c41b2938510e2095c2848955034a46840d981af19ea4a9a0d2c00119624e141b288710a120cc4487895505fa0afc0d281b492ab0bf44bd8ce306ca21a415f82cb065603e431081011eaa2d9c19e82f5119205ec1d38dd2921f0f4c4bd8ce319620d9415f8871121e18840808f55067a0e9c186490f80de06ca198c2fd15d2338c658836510e201bcb1b82df9eaa06ce15f800119620d9443893850a1206d2037c00119624e1412b836510e2142467181b305fe3d5403792a68457031c06585d1003d03760bd939d00bb15747c288451f0e1cfc930400199c60afc1b282df1d8225ec658938510e2142408580010de2017446d92a7125a243c65e830113ca1e3c19d83410266011411580dc80df32c49c282fd12f60afc4f281a50f1e468202ecce3057e0d9416f8cb110e2042c9c28ec106da0bf44bd824d22ee0d04099804500de184491780dd125625dc1988b87075a0172198cce3057e0d94658887112f645dc037861b074e3b046f2830d85960c347f5406f99c60afc1b282df12f632c49c2824d068201148bb8133074e21c40858ec1059632f46f283011fd601bc484892701ba3184186cae115ae467cb1b405d834a0c32000cce3057e0d9416f8cb110e2042c9c285091d820bf44f28001060201745b891b32e55000615f8cb1270a3f543c28ce306ca0b7c0008ae28457485c037400199620d94438810b270a14244bd82bf147625c446d88f9125a243c4aa800104561844658933d270a25ec15f806313ca037409991a11a420cc47b741b5836a2792264c8b5101652321b6c4ab002e338c6588365057e4e1443887ad0a120db465787850f6e3f5465e8d8505b63d5468c802714662d7c26482bf161a2ccc031905913c913263db850909912d7e2558cb1270a1eb41b68caf0f0a3f5465e8b5f1b0b22c416582f51fd60aec3b993b9107e202401f83c3249d2d7e65893850afa1edc1b288710a121a946718f5522be2c362848365057e2d7c4f2468ba72a4b821b6ccbd06da32c41b28871270a14244bd8ce3057e0bec6f289e505b63d543aa92a5031e23d495386eb0f1e0d0402288d486db32c41b28871270a14243d684ab1162005c4bd82bf161a27946c28b5f162a1e94110868b06da0cea345c2bf06ca12ac65893850f5a36144388509002e2c344f28b5f162a21a476386890d16589c6be4b5f8dda1edc5af4d858ff6200458a8a411625350e57286dd168d32f617e8ae8995f2b9c2558c3591621feca464bdd8ee64bb25d5c54125321c6a5afc97b21461e3c5af44ab89561c025afcffd06812d560ae8b110ff63f245af42fd96aa0bf465893851faa25ec0fb87ad16a506d612b94d503692d7e5ee889896a705744558d470ff6226c1d3814f234208843d385410ad24eba0fbcbab03ee32c41b28b5316be485c5a04b53975632c4434815d16a52f7644d83a7029e468415a82210a821e9a17ec2fd1757005c5aac1f715d9296e22a8d8285fb0bf456f445f905a2eaa17ec36503ee0bf422f815d095712ac432c60b15c112ae6588e6688bf32c463b886916be2f742e285d31682184425542fd99c632c43b7886505ea4e1461a87ad211107de0fb8ad708be0bf446185c519c60b2c9359043105e296c448c5c51871117e5708cb106ca318456f856b05f90cc601880dc85fb32c417e8331241e2b82198c2fd08be22440128cb106ca21a419593850f5a0cc437890dd0ff223143b191b90f490cc66588365270a1eb40128ce3166e1d7438b81a31d820bd4462933685fb117c44880250596231c5aa82fd166e422c65e875d195e03ca17ecb5508be22440128ce305961bc43b18d8506622a1c6a182fd15492d5622f8891004a338c5aa8365057e0bd418e831f186a0b6c6a181a300d22a3c3ae87192116361a22fc89103ee32c443482cb0656117c584802519c60d9415f88c3203644b417a8dc91505361e610800d25c5350e1b282bf05b630d41658a47216655e25aac8c7203522464488ade96a7165c733489195b632c41b2921683ef25ec65882bf175a0eb43d691a10442350c3788fd503ee1d644489005167122462b58cb1175a1eb44bd83ad234208846a186f11faa1d641e988910de2338c15f82cb065640146e148918efa15a481b877d110a3f9c6a18cb1175a0afc671836511220bd495289e49123246c53c88e707a60b2c1958c11112107de1e98ce319620d9415f857d241e464490b81f70eb2) (ReplayFast.packedGroup 6 0x222453989d114c5234e18b88d3172931d68728cdc978f0c5c5708aed0afa2b540fb8a71178e31d46ffc65d1b3315c456f4c758b7a2bb49358fba978f2b8418b920f14ca27442be81f713fa276c16587810c3623746ff8bc715b90c5e2be8317004a03ac55c4317977a2ae45708aed15be0c5c3c0857d01d631d42de8ad715ca2b8c56e93f90e450c5e5708aed0afa186c9e98bbd172a3a1483f8adf0cba29fc55c8161062e366472a507f804a0d3455c4e85977a2b5a5cac2cb20622b82228cb951d0a11446134a75802e29d2607c419181d41d646290e0830b04640c24bb9944625943ca8797058a1354268822317712a6e4ed89dd18ee29cc2c08a9b0b05256e539895b14ed41c60438350a0c729c44f08a7313a2184c2c180fd0bd541868d390a7174d416659f859717d1411e8fa88f09e53339c7944ed5a3661c1a2b7c77b0add33b64ff89fb13ba319c7a892852535303e00b880b0e721cdc23f847b1022199614886648a7705744008ed50a6a14ea34cc8ab0ec620046769047181e1a5c34c85a91dd5411e4558cb8a06f003424294f8a05f00e41e387bea0171f54b424f41977a39a25ddc3a7067524660318bba8547004c15189190121227644e8899078e201c7a049d993b22272451c2bb0ece228c39b46498786018207bc6491dfa18dc5e880f70ffd3fce3bf85610999246648c8900896711fc2594c2586de0b84638805b0e0e10ac6124f4f86e24d6c7bf4cad8c0a32b25a9c76510023624a6b4a4785ee06bc5238d051b1a25a47a787ad12f22d4a4a8d56d0aba158c4a8803e82270bb417596dd06aa2fdcb1a8113001203d4a2e4fcb8cc646047e5495b93a227744ad43218efa0c827f7c8c30b8a1df442f4321864230427f3ca0527bd3f6e0b08e54866f0dbc0b08e550c42187c5328a5f14d225b44ee8c6714020cdc14090a71eb247f4b294fc3851a5bd27d7ceb508be499229ac03d00720ad21ccc12107320bb2064c17127ea032205bc53511e102d6644930c8123058418180b5012202da3bbc31d2149110e20984f90eee110a7d5c14f27c13e9e22991228a7722ac60783a10a76535a7cecc1d25ca4a222c7c58f1af93dbe01e88070fbd3d5603f94c11af93d161918caa9e830ad401f95b711393c8e03f8315038e0bba77dcd691af9399e22a8e669ad3077c6b444b5805212d41328c229db7496c400846102d13b660408c289d97524c6be4ec9838e1de489f4ec78ee244fa75ec07d02493a862e58598888713e42214e6f957e4e145784e678faa1c7250bc1b9142d395e086915e9ca7519c4274e1ba8ce3a4a66ecfd510d9082e06580c904160c925f2c8dd11192d6e3db87b511e12bde5b38b4d2a56196400b8b5a94433fac57446ef83821bba4b7ccdd1a51256e5008a20882327fc20849459e8a2ce22fed2dd079d10e658785fd161509de227851e83ff19b423586dd153a06bc4178a7f002625bc4ad836b1c5a23a40328439085e0b0c505894524ee09dc0ff47239a7a19b4308929b111a3cac85391a7120e27043918d3b0b3a2f944ed8a9b886a2bda391c6dd0cda1844391846d1536136496b85e90f76266453496d69bdb0dec8ed4d2b9a5621b26e9ca0f22c537267ea8e629af72e4463d4c8191360d5c0a492ee96af2b7c5718ae1153a2d5c56c4bd58ff62f525f9c17b0b7e32049564be787760d4a47fc8b30d2e374a386c8b3002e0c441bd8ca5077e1c3447f816f01ea00243e4d45d05d91c361bd8be68d1727140da4411a14e3ab4729409f801a50ba02bc3d300ae2b8404f85cb0b7e2b6c3458add11ba1c3456f801715da10440518fab15d5027e02b8311013e551c3868adf0822293c7d58c7715b6209c5f9470daa8e2b6c02b8ae10c0e0c440508411149e31dc95b858315d6016c6bd44118822395a04fc05715c20d64613839115d61a2c2b4807f089e15ac04f88dd0b322b7c0a9860522963182345ce5707222bac02b8359104e21c45328cd70823213c6fd87431b922b8a04fc39115d60d6402b8ae10ad21c342b58add01122b7c6f6923880af23242e887c915d61a2c576831102f60284208865700ae2b6c2b292ad013e103c20482b9074e57644468adf256e29c204fc60506b21cfc5eb88710fc62994b69938c80af05ec2b4870d029a386c04f80568d170c4445a817b0d16104272bc0931539390e955884e990315948c58c8123091f260bd831111821f2270ac17b252937b6a4b89da9bd3260c36c4dd3818200fa6e4cf111b87416ca584b9b8eda12045cd4db991362264a9d8ede90eb4eec43a4dad861e2e543b981c7071e308a6ccc3591729364e46187c11f9e20f42ae92990f450cbe2f5832f111936263b28d99051a32e26c3cb7b1b725c8a271c23d046a021c07084e3005d308604e8ae895171dfc9764a638b2e37fa451d6f50a72211210ec21d043e077ca2b486794c635b49cc441988320c84781476b8e32107c61044198ed6202c4338aeb002e2b7c451815d256610646c388dd15ae2b8430581610d5e27f465889e10bd2133c79987ad01c9228e0ae876b10164acc39b84610832361c433801715062a245468a8b152e1964528936d14f9219e39b88671145361e76f8ed49b0b188c8054d21973a066c38b4cf58aba3e1c3684cbd8c7e36ba657c77f0aca3b649708e2927820aec403803f02e63ebc39f86d68343)))) (q (q (q (ReplayFast.packedGroup 6 0x34e44c98a6515ca17ac6e580d315ae22bc089882f23aa2b544df83bf252e1f8c29a92ef024e2b7469d846f226e2a74236909f02662b8c3a493548267005c2be8e7d2ca229d43df411381d6005c56f8a7f15c2242c30d89d114ca372c56b877715c603ac00b8adf14fe2b84485861b13a229946e58ad7063a22bc07d8ae50dba3bbc77082bb13b226fc1df8f4b25dd03ee075801715be15f407d825d05161d8c12e8317026603ec2be80eb002e2b7c0898c0f1e0649bc17a8ad52a8a0f940f1831f151e29f436f9130863f475455c41138ec6044c07d80eb0afa404a18bc34d0eba04cc08980eb0afa0c5c4578c51134620043734317826603ec07583231e0504ce07d857d01d6005c56f81330eee0d34145cad71572212c53f413394a203ac20c80fb0afa2b8430d8a1482271a6407540fb81d622ac23c90e701d61d8c75d901b0b820c7c29d404594ca297c53489d1132628042c185eb1c7a4a8c022806c81d715f457080fb15be35b456a802515da186c0758e69177a205cad495631e1623745328a5f26ce38644b6897904363d9455c40fb81f629cc4e88a7102262b8430d85810ede186c65892f881f72b84576865d0226186c14580fb0b0210ac7e7966881f72b8407d811305162bb432e857d0c361d7444487e3207a1ce4230876b033604cc3d68e810fb904ce576865d214e2224446861b1e6648d49b08a6514be14bc4c985eb02660c5c5d344ad808a03f406d43178fc61c7c576865d0afa2b6456e88b70b024f5c020842d01d61e444688bb715710a2e576865d0c3627344e8899314ca21b443880ff84b217ac07f85e909fa223444490a7026614bc4ab411381f62b84576861b062e2b7c32e811315b22b8c57285510dba4c143a389cd13a23ab475587b90f76319c4c98bc1111a429c2f58133174d044e570811301f6186c145892514c90a2e462876310da33743d68bbd0ff2410441e828b27ee07940cf87a6862f15f46b68ad5022626cc7a0411381f62b645718ae10c3603ec0898adf29da0c5a089c11315da186c32e8ae315b22fa44e68c7713a2264c4fe8a650bd61abc43688710252096485392bc8227186c5388cb1062e044c56f43178afa21c40128d6d01d6558a089c57d0c362bb45388cb119ba1e14438886d04b2278453989d10cba17a42f584fd01fe4a9c5f48b0706de4f6455f8ad501d615f430d8aed14e232c432e85e110e20d6453b8a0114e627445f48b07164e0dbc71e93f9157e2a1458f8e19022503ee5708aed0c3615f42b8802515be19742de84ad062e03ec7dc93d916162c4c9fc8b1081f712b4570857115da15f40128adf0cba124c30d8ad5096e299452f8a6918ce264c5008889111a429c57185e90bd62b9429781330dba2e9c4b38929009a036c01180fb1e521ac225bc3170ae215f40128adf242e1a7425b41138632044a34ec76915720c6478a44b78afa15c40128adf15c22bb490b8359095a186c66e83170cba2e544ad8ab9111a3cbc1d3857b06a208d4b1a9288862f12b42be8571004a2b8418b877b15da2b7c32e861b07a6312446296ef1cd22b5425b8889111a1f8c1d38e5105720acc4d0921706b21a724d0c57d13411a7643687ad107a15842ad802f007e03841a844b78cba186c5398a7120c62744658858315c621b490b8675145d12b657085710ef62bb42be802515be1974434864d0c3612b41e9869d1892231492f9075096e29cc538906313a232c42c0858310da485c2838a2fa8c2175603492b6896f197430d88890fc6394415c840307f23c4401784b70f5a3ccc9418a5f00b6264c7268124896f12dc41e44ad8b7a2b8418b85710ef62bb42be802515be197430d85d5172a2ae4256895b1f76222444696690fc60e9c7e787c1097e3c3c7ee823b0579256e30d8a7114ee280456b87818d5e058495b44ad8afa1dec576802515be1974517878114ee256c25647819f762234b348f2f074e3f3c602844905c601641a845d58ef62bb42be802515be197430d85d518fa2b744ad8a3e8b7b2b8418b85710ef62bb42be802515be19742de87810d3a298c6798b43147f28fcb344b438c3629c46588a9baaee2ae2531c7811c7e0bd443485bd0d3a2b84576857d0ae2009456f865d0c3629fc56b8d231c7a27ec63396691e5e2e72469cc671326479a3c0cae1062e15c43c088d315c20c5c2b887810b7a3abc7248aed0afa009456f865d10d2186c53f8ad71a46058471e8e5513fa0d64658836319b9234e57094a920611e063bd96ef19e62b94571861b15722a7456b874914211da61b78ad68ae315c4a5487810ae21da418b8ae115da15f430d80eb2dde39a456a8d6d11a6256450accdd13432f6c53248d388c211fc23d88d30f5a3f5493390410ff207940cf881091a74d845a147818ae21da418b8ae115da15f430d869d01d652a446e932911121f8c373c7370e72129c84045718ed20c5c5708aed0afa186c2b880eb0f02237456e88170dce35b499489db15be222479b8f508f031da450a84812182268439e881d0e6115c63b48ae115da1e042408571199e256456f87e31faa315a3c0c76909262b8446e871f15da15f430d80eb15ba2b8c40b8d6d15be2a6c7a8846112b23f5466e923515724a0c53280631876405a18bc8d315c22bb42be8bc71ada2b7c32e831705961e04434861b05762314b778e510fc6) (ReplayFast.packedGroup 6 0x364cb34866d279628da04dc57d01e602e4041802515be184446185fb12e603ec0ae8aed013632a41898eaf028a1eb47ea81e713d22994539921706b204cc1768121039a0baa099c02d05724a340f183a71d1e55b2090d63506b2230c0ae8aed246e090c56a817902420cbc20786571076216204dc09b027e02e40ae80f3010616e42be802515be184446185fb12e603ec5768869026605143d681f7033205f456a8ad71b764f620ccc02d05c905f64b9857d15da4b941e796dd046a56ac15e805b107e1a7c3f189cd18ce219a09fc09b01f603cc05c88c312e6020c36385fb027e15342b1855d007e049c0be81e9141e07ec114819919462b8c6eb8ad8845302e42be80f30106009456f88c3027e158c04d855d007e049c2a6817d03d2283c0fd941314be27442fd897301f62b5456c8ae314fe2a745728c1f227a08a20fdc0f30172230c2fd89731faa06647ea81e9017203cc46185fb0106098c52f81fa84c727442be802515be03ec56a8ad915c6307c3dd822914fd07ee07980b9010615f40128adf118617ec4b98869242e0d641b183b883d303cc05c808302ba15f40128adf0c22230c2fd897310d22bb45328a732826485c66e835904b20d8c56a8cd91b0e57149cc836919a21ee43f8895682fb03cc05c808302ba15f40128adf118617ec4b980fb15da05140f381e914e6429c43387f1146d04fe04d813f01e602e404188c30afa009456f86110bf625cc07d8133028a1eb4089413f81e602e4041815d1186217c2be80250bf603ec57687e3104a04fc43381e714e504fe0be803b0d0e1b6409f85732b0105f601f868302f9026e07980b91186020c2be802515be18442fd815d15da00e404d87e328d2337452f8c6711124a6c32b8add0b7232548da882502f9026e2be80f30172020c0128adf118617ec4b980fb01360c4c75782b303c6210c3d6814483c71b342b18eb6813715f407980b90106009456f8611118617ec07d815d15da078c2dc8b9d007200f4006809b091a16b411c865718e9078e0f180fb017203cc46185fb0afa020c012815d123e09cc01c8adf12e605140f481f70a9a05f20f4c0b902ba03cc04180fb118625cc363857d004a2b7c3088aed03ce2994539921710ce096457187b903d210ec2c089d31ac22b5c24e933f234e14cc4ab41f781720574079808301f6230c4b986c70afa009456f8aed10ba079c5328a73242e0d6457181e92e62343a0f4cb27160e1c8c58f41e795be184407d892483c715f407980b90106009456f8611118617ec4b980fb026605143d6946b107d0516308857d28264a0c5328a0f13a216045718fe3086a10f421d805f00ce2a8c93b8b2682671b1c7ea8ad915c632440fd8b7682271e949f6884281ff00fc2ae86832c65002e00594e081e702e407f88c703c603cc07f80fb0172051413140ff81f615f405c80ff118604cc36785b902262b7c012876320361fe44ac8323144e15dca6141338172230c55c80f301f615f42e9912d235600943638ae515c62b7c36e86110ed221c456c8a650876161a07fcab9017203fc2e980f31faa03ec461912d23561b1c5718ad71b1a2a7207fc0f30afa02e40898adf004a12a419187632cdd03ce05c80f30b7230e2079c13315be184407d857d0172057457681e701e62b74336965113b6277465889e114e6485c07f886c83cf02e447687a10225078e2e99026826702e407d857d004a04cc3ae8c9501e71d740794133817223b42be8d6d15aa009407d815d15da230c80d81e30fc604cc78641e38eba53c481e82030ed504ce53881f71571044e55c8a7f0c222b5c8e5919c81f703c405c40eb83ce07a444b82991fbd02e608980fb01d622ac47d80b927d61dec741801b10c2078c44e8c7902663dcc0a792e50706226c640856122261fec120851b001a3ef426341e3822603ac45580b91d0623743bd8861059603ec5708ad503c6351c3fd88ab1fd233dc9d741e395ce2b9456e8c6b15ad04ce4558c79113a1dec9d792ef0ab6535a05cc0eb1156044c2be81330172224c3b79396817303ec075811311f6005c13c813311ba03ac08988ab01f6005c570861b0afa21a46a387fb1136053c9d7854103c61eb43e387c51cfa3f047ce805b017235120f1cd470a821fec3d1413381d6044c47d88ab0b363b1472381e31f92351c3fd93bb1dbe226c1468293026640620f1c11301d623ec07d801703c609e66518fd516ad078e075811311f622ac723938f1c923b1456a801715be2b8430d886915ae29fc1dc8161131a176472a41338f5a392456a80eb002e2b7c570861b10d22b5c54e8a7f15b20ee46638161131a39545328a6b0756196c49088e70545044e55c813301d6078c3bb8113082a20bc00b8adf1d8a2b548ea8a7e83c7044c075828b0266044c0758ae1260e170444941338266044c07d80eb15c2186c13c81e305173b1477042799156005c56f8ca31f92351c3fd86571dbe09e46dc889b0526558c3d687ab10e6133c8cc41e381d622ac570861b1dde259c4b2897d14ca27346e58ec515aa0d9443987ad1faa078c5f48b5483c73f547e48a8327d62c1a099c11301f603ac570861b15962b244558ec51d065514257411395ba044c07d8ae482272b8408980a101d6005c56f89ef205a03aa089cab914fe03ec46e80eb002e2b7c570861b00d2242c4e689d11866)) (q (ReplayFast.packedGroup 6 0x3c453f8ae102422b646d08ad727ba2aa40b0856915ba237475f86dd0d5e39544ff89fd13f60dcc50d8cb118ce5b8433a8f0512ad048657080b90632020c572804315c603cc54e94730e921b7423587330b4e23a475587e3141644f46fc906d14e63ab467f9055074e083c56a40b98632020c57280f3153a03c453f80b915da097456c874f02422b7423582cf15c2237447489ab221e10ac7e786bb15cd0b3e448831884bb006c3ba85c90ad23e9a05cc3190172528c56c40b9813a2bac0ae8ae1002e2b7c30586f1063215f40418ae501e62a740788a7f00261d3c3b788ab21562b7446e846b24ba276c4ef89e11ac217a48a9910f08861d3c235925d13b632c43728e9f0f123cca041c0b9010603cc078809d0ec62bac012825d1e8a2b6a05cc8c5010602743b18aeb215602e2041c32101e22b7457088dd010600e4079809d0ec62bac12e802515b60c8c5768e6915aa15ac56f860b066e26143c7834d19da0b3c3f186af210207940cd8bd702a6164c2ca8c2306b203840924337813a2bac30580f304ba0c8c576802515b6020c093871f00861e1420a93d714be2a6a191c08301e603c44558f03100252cc191408381e603c404e876318322bac0128adb22160d34021904112b2199412e8415064632ac52188dd15ba2b640419387066d10563b190410cca25647588da10b66020c60b434d813a2bac0128adb0ec603cc078834d130a50542c59080866f02740798a9d01e2138455c8aeb004a2b6c8858ae114fe2b5c1918bad1e060cdc57640f381e229fc079841515c2048446e809d14a22ef45758ab915ae00941b7816115b63afc72a44198ad22b6a20ac0f306434c9c012910b15b503ce18c80f31fde2b82079c09d01e60c6475f8aea824315a418c40f3863202745758bbd064216cc20a8ab9024203ca20ac321127a0c62190c0f114fe2ef456b8161013a2bac352831911ba2b7435789ff13fa2774658965119a62a6a090c77d1d7503c6078812115720c844628ad68243048418c856f0efa0482190c1210efa04843b78a9d02421d0c078831915c602745758d8d0f761ee445588c30ec61dec5768ae115ca105456c412182420c62078c3190b9a217c8a493270632173442f876f06422b940788ae10632173442f87431a9e2ae471c8a9d20862b5c571870908322bb400b8a471a8e2b7c56a8657062e2b74235936c88332b8c18c85cd10be1d0c6a78ab920862b5c71c8a9d1b1a1ee43dd832115ca03c457084159f9651ca190d3b7063103c618c85cd1a9e2ae48218ad710be1d8c078431995b6009499341218ad60274575802515b60c8454e85cd15be4df4608885f1d762b5c17a831911862bb455c8ae113e6182c54d8a6514be25b46338993082a04840d78ae28243068c04e8aeb15ae30145739669218e308c3d680f906de4f6c5eb87eb024110561b78d0505c217ac2f48bd701fa14bc09043e9804a528c56d43e595ca36b439043c593fe29945398ead0d5a21b443891090a0651821b1ccb113c234dc436432f8eb6117a18fc3c7078a00fc40387c317fa15043d3834510f90c7649484ac862f1a5c76843138f861fec6dc42fd890250ea17bc75b218e200491942e5ab8231b2151c86d10e24cfc12c92a8817715742b188c91ae2309c694814102f233c405d428d86e659da078c0f1264d0a2e1e083c3007e0fa439f935c84f30efc9438807007e05cc41486d7137618fc131c2b92275094e3b884530b861594261897e827f37841808a4f14ae3dfc7bd8cb11ed228041ba87ed0fd604fc709422980f6308a0fdc4d10c1e17a20fbc31b1f11066652b8a01149a319c7ff418f831e07dc0cc91f283ef06643f18885072232241c0940b0a2a1914acd957d14a60aecb72418fac9a094c04e9143117e22140fb84bd031e322401788830f5a1f4c9118ca3237650fc565418f917e22143ec888307220e04a05959b2dca294c0bd818f1b5d07de45f82bb063649546048c8883d331dca9885810b0643dc21b89190dda1ba45bb418f8fc6063c77b86c52b65063e2dd85d1196e05ec04e9143117e1f8c0f484f50fb2158c441907b266255f436b835907021d0ca0582bb0cae566c25e82bf05fe21545278a4d19c640ec69c8ec105b641ac0c7953126561bac48c41e9910a1744116809d228622fc64480b50f5a1f4c9118ca31f024ce4a0581e7097a0bfc70641e785765c820f1c405106610220ccc8851a0e191c529863d013a450c6db87d3244655345bb8b3b25a22d620cac15f1ca904866e58a5f132622341d8836f20c224a42f584ad032a0b0c06d40f395da03cc56b802515b635f42b590b915be048456a814514e232c40becd4115c105167979668827f187c7c9412195da0cac17e8a711f7503ce56b80f195ca02e42b480b90b8a15ac56f88c310c60bd409f812101e21b1c0ae8aed06de2b8c54e8ad915ba1b749ee8d8d155206bc3368eab0f7203cc6e5861711e223f407d83b114e62f3c5078c3b05864924466413f9fde02e2099c36f14ca29cc6e5886f01f6185c5ad4121912202e207dd1a7204223f2079c2f70dba299452f8a0f12da286c633924905b21fbc8d38f188173009456d409b8cda1b746198d39132623a4b6c96e1265e17a4236910c810711a42fa402581e615f405c815d15da020c0128adf0c22026c61c938f0ede16e499488670fc6) (ReplayFast.packedGroup 6 0x2ae56e87e311621b7c3728ae315ca1d6c39b84610b3a195c44c40a992ca064c9788e2318ba3cd2052c01715ba007453f86a515b22b7c0218ae9141629344d582cf15ca1d2c23586e502b21fa43f38ab91b622bac12e8e2310aa2a7417a8dad05762b8c98981a3042a074c1b591330cde02ac7544091813a16bc56e85c715b20134573804315d202444ef8d3917ea0b3c1078ae48123027445880170b5e2b742e38a7f15b201345738adf00862ba492c83130632024407c80a5186625e44c9820f15ca20040d08ad501522bac683948e8153035430b83690bda17ac26a84d30cae227c1d3833d06860b1c162822517510296458801715ba29fc56c8adf00862ba452682cf15ca59443a58e7702b2083c32b8ab9143e36c4575825d0c2e215406082790152029456a80d506d2043a18cc01715ba29fc56c8adf00862ba42688319149a0b3c57286e502b2083c55c8a191b62289457587b50f290c6600b8adf09a2288c4c981a115aa0c6457586150f6a17a42f687990f2a19ac06c8227044a1bac5d44319a91e19045e287ad098a2b8a189c01715ba2b6456f804315d20c4c6198a2312f2083c572880103422b54111831915d64c6c0ff887906b22eea18cc2230f6e0d9c3cb879910921b7c1a08ae30bce3a340b4431391622b7453f8ad900862ba452682cf15ca59443728159041e195c55c8a191b622894575825d0f6e030413c879704462b52048c01715be02742e38a7f00862ba42d78add0d4a2b6401389cb012229344d582cf15ca1d2c2358e771882155425080ab10a90b3e52688b11002523412ec043284d024646d89f1002e02742d78add0d4a2b6456f804d15ce15f40218ae9186625e44c9820f15ca068456a80911d4a21e4434931b03fe195c1d3862b06b241ba048c04315d201345738ad9013a16bc56e8c33041e2b9440088b10b8e29fca4694a50121083e3a58e4e81232bac458804315d2200465c81a1012222640a783c91efe1ae46f940f393ca0b1c5dc409d8086460c0268ae70b6a237400b8add15c22b7c04e8a4d1a72496c4d8846101e62a743b388010e6d03ce56c801715be010c5748a4f19621d5c0798ae30dbe4d3c84c8aeb03ff53bc45294772a8903ce00b8adf149a34e476d40f1949e2784658860b1e661e34095409d95b2010c574809d153a1d5c427409d80862ba456c90ad15c63c8c55c8d73109e2b5c3a588b315ca2004451404d80862ba40268a9d013a171c2e585b515c22b6446e80f115d6272456b80f3132e295c8568d7315c63c8c55c40f3802e2b7c0798adc81e3005c56e8ad90f0a2b7c0218ae901e227fc4ee80f3a4b626c4230876712b103c630590910d5a153c0788a6513ba335c92d8497109d03c63058f3310e2096463192a7004e42b44e08a4f0256278437085ce813b010c078918301e203cc572804d153a16c43bf801715ba2b8453f8adf03fe293452b8d39140248e4045809d13922b5c0b08d590c0a566204ecae115ba293469c925b149e32c446e849315d602747998ae30f5a42820ffc04315d237847008ab917322b8a079c04d153a202c07981398eda048639c81df1af903ce0788ae114fe013454e80430bbe46dc00b8adf00862ba43b388b3114a357c9618ad7294a2bac01f860b10a64dc45bf8a4e81e3013454e804315d2170c56c80f10e9603ca078c04d153a03c4079cae50ece22c47d740f18b5e2b742e1871f00862ba461a8d13149a34e4b2886570ff65062041c6dd1a020a14978404d809a2b8c3fd81ed0f821e94332941515ca010c5748e8715b21d5c2b48add01e223746e8899714ae020a078c8b1291a226435c95008173377c55c4091a91a4ecc1dc404d80862ba40f6801715be1fec026859b0b6a16c42d78a7f1fae2b6457080131c46293c52b8cb11246280405c8aeb0c163ccc43881390f761ee45e98bc1122e024456b88b310e902e64528312809b07b400b8adf00862ba456e804d0926172c2e18a7f1fae2b8446e82a1149e29346718d39247240ac045809d196e53bc452838915ae2ae451e8ad4813b293c4f08cb115c22bac3058f330bd21ee420d812a809b005c56e87fb00862ba43a981ed15be013453f85c715c223740418a4d1a72496c4d88461275a19945ea87ab0f4a2bac26787ad2469020e021908e809b2b6456e804315d21d4c00b8adf0142388c2ef8a55149a1a944588d6117ea34e492c804d0cae19ac75a8ae50dba11ac1428f34809b22c456e89b10b3a132493281a11d6a11840a78fe921d9010e0788a7f01e62a740418ae5063202e457186dd0e920484576801702ba2b7c570809d15d6182c0ff85b30b922b7446e8ad908d649741b580131c5a276c4ef81d5008628344f08d610f0a37e42f485eb1bee454c26c804d200d07fe04e8aeb01720484576815d01062b9457186dd063207fc4578eb32946010c7618ad926de2b7446e892e83ff0484576801715be0574570809d15d6182c0418ae5063203c453f8ad707d2058456c8e6128e50486993820f0242020c57280b9118649c456c83190d4a2b8c0798a9d0e9203c44098ab90ad62b7c2b481ff15b9083e041831911762b7c107866d28e5083e0798a9d01062b9405c8ae315ae2aa409080f10632230c9388ad90d4a1d2436e8a7f1d5615a456e846b109a23a44d58f34824302e418c808315ca2b8c0798a9d0e92))) (q (q (ReplayFast.packedGroup 6 0x19ac16380831bee427a11cca4d15b234e46e88adc8307293caa2900515c5014e3fd80531162523402988b10ff61f042fd95010aba1e8c00b85632725014e323818300a6028418f85fb0ff61f049bb860f04721e8c267801715be0d341a28b8f1afa165c4298a4f13c217a45ae84f120010d3602186470306014c2fd87fb0f824ddc3d1834d0472106c470871b0ee21dcc00f96ab06a20b8c1c282e9234615dc2eb441b8ff61f043d1801725321504a6441838bf61fec3e093770f460d3400b83bf11662f7465285f32d562eaa029c7fb0f82191c9bb8d7d0ff61f043d18647063e17ec9bb834d0476005c326864b11420f1c1a2803f030613a426f8053024a106a325c647063e005c2cb860f0ff61f043d184cf15be195c2a085e9253227a4b6988e08c8f1fec3e087a3002e17ec32387710eb61d0c307823915be213c5268d3915b22b84572925d15b9191e3e0871714962382322c4392906252480142398ff6191401e8039047119163fd87c10f46396c00b8edf1142191494c88388c8b1fec45087c11cb612bc24142a385461602315c043002e2b7c57b8b851fca17a2307c04315d117ee3e08bc88beb3f542c645e7a4de26bc42045df802e2b7c2cb85ea8bb301a48c345d3a55e4eb22e7c7a5069a1e8a2e6c8b10dad17266778a968b8b16042c18067233517065398cd7289d16f6021854f1c9516e62e58fa68b6b22e444144c5898a127a1f3d1b707cd16ce3338eaa8b63035c19f44c1833a13020c4c1890e5d16b611d92670f3e35ba2d3cb090c0e2c3a27cc41309f232722cac665143a0d4a2c9d2e513ed1636799886f158e0dbc587458b9ece00ba2c3d02120c107d673881f50ee60d6479045779fbe3c3c3e084790f460d341a845738d5a16742928bc28a070dbc17d8ddf10a63dfc310861f149a335c3db8c6722722f047ac83af0a0515c63e087a51d0e1e8c9fb9500853b48b489042819eee1dcc14e41a985f60a043a888d10ca249cc0d48a031e1115be9ac8c308ad71bec6aa420b91ea466c486820a8a9f01fcac1432f9d4a0cbc246453b91020d3c11a8efc863f1fec452831f1135140e2708667174d138e0d7910689c3293c5268cb118ce23cc44444d185761d9c7c344c5a5723b7a24fc8a9257230fa232c8bf07020efc5ff889b25de260c4108f42802b1d1436e8a4f141a30bc0d7843b08ca591c00a44658e8a1b745278a0d185e06a40d88dd914aa358463b843b0946127c2818465123216121bcc8a918a904261418d34820b43ac35a402384b226044e18a2d06f2008c0848105098a1ef2264c37b05e20bb418781cc898b162421d81b4897b187c3da8e92896f1edc1b38f7e895f22cc2578edf10124ad2257c8b3257623fa254c8bf072225ba253c3911a4d03de32580f6894306dc80f448d914a32e223cd2e508aa3b2a237c74b1ec111a69968d7c88a315944588b52888715943b8884488375bcc4a5441591923dc405a4411857625521f4c5650ee220f21c4c74d2a0e1b943f7924b24563caa13fd28f23ea2e9c444888b04fe0d0a1a6c23b046a138c01f84df283e2cca1a1c7970f321bac27d852d11b2135a19dc8c90aba158c01f8c2701820f04159961e866f0aec1878406864709541288fd286431ee45e04319916a44446b2948d102a00fa189c30f08a10b3e0bd85c7197a309caa3427992ee309a13ac6dd0fde407a10dc2bb273907d645287d3179a4b2c28c8bd0825304248ec410386b60afc17d8a7314e229e44b68cd712f6239c6f282db10a20cecacb83e124220f7c0fa810304ea04a44af420b8b0a58fc036420390a62934666904b12ad0096400802482bb2cfc59e8ddf161100963af845f002e04fca7887371f3251ec0ef847b029605041e180531132080c01293d300320572101c47b027e1d7c5cb81c71fda432421592f5094e0bc443b873f15b61b4c2cb858118ee293c12e415d818e082c10184a70e31009622f8ea507860f1c00b83a7004a057456d8aeb04365514ab18ae92aca214c5278cb10002485c56240258436371413c802515d509e610d86ab0b2e2bac05c8ae8841f319c82241ef983250520b1c231048104fe10784c308a64f3c3af871902c642c4a0787e31f5228142b48d7d034634343d684930fa61fe468b878f1aee2fbc13c85990b86172c85c8e69027e03841aa835706b20e9c5758a6103dd04fe5808b0515762c0c57f8af5150204fc57c42798f5a18144dd873f022e42e47348355160a3964581420f8986114c9e7875f0e32058c858940f1a1a16342298d17103e01f44bf416388a635f40e0871882b30c3ca23410f8ff2210206aca57140206648798d3481570edc69a8989228224dc0b140a999ae066420840a58f5a345c4368f330fae01f40ba860525aa2b7a048c2bb22ea1cd2026c04315d2005c56f804d0122172c2e185b114fe2b8404e8a5f149a378455c80a515d6182c799911d19ba1eb47648a9c814b29fc0218ae91bc253bc55c409d95ce027457588a503fe259436f942515c502765708add00862ba400b8adf1326237453f860b19de17a456b84d1116603c4427911d1bc21d0c54e8ab905760f9439a88010a2d024600b8adf009a2b9c442804315d22b6404e86a50b8e16bc53f8add116202443f180a51a72496405580a904e64e82054cd39224e30cc01b8a390fee1d2c23580a90e55) (ReplayFast.packedGroup 6 0x25c49bb88f511e2010446a8a3504710d8e568860b158d0a464298e0105f62b22109c031002e2b7c029811904c20c7c072819f04120f9c3fd82910efe00642e591230f46113c277853704250a461b18ddf15862b1c92e8abe8063014c08c8261063e03940cf83e70ff600c4487829086c718d42ff4291802e2b7c3fd811904c2014c18f83e7033e0394104860f059615f444280b110ca2baa058c0b116d22d742e440b18f0a02c45b08b45151a1d1436e8e01060e576c5278a55149a31ec749837306e227845fa8d3915f21ee44788c4d24b24ddc49389b7146a010406d823909b217b2058c291168e350c54487451c020c1c0b08cef2bb6295452b80b10cbe196c1b9837117ea248c50088f511e21ad448688fd22da01c424c8284852319646778a8f0dba0756700839b0093293c09594c48063010c00b8adf041215f40188b67170a2dc45a68af715663f9436e81d500920d8c4ed41d5873604040ca88f1124e0754236925b13b6277465889e113fe25242f596b701b5075647a899f0e9249e446a81d506d610fc1489163260231020cac37303290e6e3dc94c5246a27f48b74291a4f223d48b6899f0d5a10fc6e989fe820345845d1913c8093167c0259137132a26642f54031802e2b7c10488850f0a519c4278a4f14aa29345068cb111c62fd469c8049148a31040a1860b0c2e185452e8aab0dba0c1489e9099020223d451c823900620b1c020937715f108e62368239199500c646a927f21fa00c43fa4143909e293469c8c4114b2239c52a8bf511c6293c5068b6916e62ad4306860924b648e436e830508da4264025927f24ee04dc98e90ae8093519c4278a4f141a295c5008a4d1a7229545fa88e313c2005c56f820902862da45b98b4f16ba2ad435786dd24b6313491c96b70d5a0c140af85e90bd611b402484f724fd050e021946707a6005c56f95db06b20a440a193772be658f20a1c3d328ce213c5278cb1290619140a142918b7a5b743d2420980862d8c5bc8b7b16da2d2430586591bbe33bc5658a91121e2abca338305269a3a4caed8a4f149a1eec3dc837313c234e4478812b0bd644dc8d9419f833e1fec1f38e5a82fb05f455c419f8232192c570811900a6098418f83d301ca183c00b8adf033e17ec5278cb107723182103d0ad15b1067e5b98afb14ba19344a44143a8ce33bcae08a9718f62a02072c3e70ff6005c0cf937724ce03945f894cf0ba60e6a072c3e70ff6067c9bb926701ca050c78b918d0ba5050e02183e7033e499c3fd937701ca0c7c1e982610232005c88b8d770eca3efc6bc847b18024a64a109071114245d441b850b0bce4b640a18209040e35f47f98c0d0bb5067e1f380e50ff61e9400b842521b20a440cf802d28424abc4ac466b99c60f4c2558b0316e62ad451e8ad0895732c400b8adf2ac6318457c84ab158d16b60218017170a2c047f2862b21b62522212c04307ce03941308119063e014c00b8d77275a4104212853f0e86122c2d68b8516e22c047f28b2b129229944e88be90ad22cf22d6c5ad109e293c65883d3002e15a42cb89492b8a2bcc3238af08b5b005c5b98b2d215a293c63b856920b10f9e18f83d30232005c3e385ad0cd60f9c415879f2082436460b466b808616b43d6826102320c7c0298ae9002e2b7c57586390c9b299466b880e8c734c947998af88b5b1f147b687ad063e098408c80530ff6005c56f860f0b5a2fc418b882b0c960e6c31c464b84c22baa2d6c60f02323db43e287ad04c20c7c029801715be16b4575863987a6203c5278a0d196221b42c68f330b2e29740408b630dba1d14a0387048bf7380457245ad82321eb413087fb002e233c2d687370f3e118460e85fb1802228432b8639131e57544ed46399afa165a2fdc7fb002e046446785ad0e6e118430787ad04c2014c56f91170bfe21942fd45ff96d22d3c596925b132e295c8568b728bf721b453289dd11ba263a2d6c7fb0ece20ac44c85ff1136053c2a08c1d0c710e6e2d68d5f007d0c7e02182610bf62ba2130c7fb114a1f0c7738bcd04c2192c6444261914a3b9c326831f0ff6048c1cd8261286d19363e188a50ff621f4964911f0c97143c3d146478ea25c2a2fdcad7073f0e7c02984af0526005c56f857795ca15dc57145f3a2da1ab22bbc6dd1c02293c6588aeb15ba3ccc20dc7b902550e7e08c8ae0852712bc45981190ff62ec41cf94b3056908e614287f482331fec08c88b1113504660d081190ff622c461a848315ca060e00b8eb5029e4b846788293275a35bc21288108233010c5748053282248546008ad50ff6014c4588c35074e4854600869b04721a1400b8adf083618142bb81190b86353208cc043068a159445886db0da231bc0a194cd25c204644ce94d906521eb457196cb149e060c506932105e515de2b288b10ba21b6c368817725c23db4a6c441b8e3e15945758ad707724ea46bd834504bb1dfc00c85d125e508e6342801715be106c021825d01422b8c5748ad707722b5456c8add0dba4b0442a8cd508d62e8452c82391dd23b9409782c711ce19ac9128e448837010c00b8adf04ba0284b0a8aeb15d24b045c9884f149e4adc1a6c90f15b5097612e83458086529c574425d80862b745718ae915ae0ee456a8a7f15b2097436e92c119aa11ac52a8a4d04722e84774812f014e3b946b08bf5183e)) (q (ReplayFast.packedGroup 6 0x1c52367c76119751b36b6b924a8d7318f435c46c785da0bacb1a86b08d8b0f9c864868c86af19ec1ab403198ce333401846bb8cba0f12121c24326591ae631d802e8d630d5447784c08d5700e426085dc8d4722fc7a1469f917e4652335c8bf070217b4a5a88831006121a322c66b0c8a00fa34ec8bf0d3721f443d863b191117b645f8ca68b631e2c2d891f4875727841d584d50bd10eae4f089e50bd60b147fe4247902a091c0b4433f91624a1a123c5450a72534c1234339914e01d2123c32d0eb6416c7b741839016229c8e7818324c9023e29284731352247404791370bd5089e51289e110921e6c19c85ec82ab181c323412f8756035c19f833d07be0f841238227058e05540978dbd0bdd1a6637292252a0916b637287e718bd094e12985ad1a2e3a1a079ca4f01e6293234ac37117811a46427861117491a3e9e8919f07b90abe1ee88b507820abc17a91bd27a103c652780f10f6a5312346cb910c1d07be67881ee8d0b1d4434a468382ee18cc3694621858240fa306c3450c19065631081948147198c05146819092465a2e7d3770b9d177e40a85de8cfb3e646424465895e11922f0c5e10d45194e2f086528c9f178432740098bc2002207ac5e101e913be2f084ee89e71784279467bab4e2b7a073c0e715bd17c62f88ade8c7b18f456f45f98bf22b7a071c0e315bd03a60748ade81df03bc56f46018c022b7a31bc63715bd18ee31d8ade8cd71a4456f465f8d022b7a32dc67d15bd192e33d8ade8c6718cc56f46318c622b7a317c62f15bd13ae2758ade8c8b1a3456f44dd89ba2b7a276c4ed15bd13962728ade8c6b2f6456f40338c2200ca315c515142518364138d228c1315f440d460391623e7a2ffc03d164117ee43490dc81231dfc04842f986ce5b6a06ec8c901b9055e17c815684cf0f7413345f38ee61a3a220c4ff0881179e1848d8a8bbf00f481b430d85f60c322eed1db17ed176e460934888ef1d9423b40738eda01ca2ebd56f0231119696784648ba715a477d44b38eca12ca2e4c8b3195d16f639f8c8c8b5b172c6ab45978ebe324a2a4c8c10a9115de40191168a6f1de4b74450b861e39d20e1c75f038514162e18d6689f3171c6bf42ab805a0aaa27bc801282912fe3e684be89e3005c57644e997da0a8a267d465033d131e20f92f4863f3fac18f44ab8c062b7a24cc841107a0acc0ea442595d60f96b3a886c839b0f94854415d805e01dc6148c070399010e021815c87cf010cb0a43dd808628821cdc04314110dae021969286c7010cab243298086392a193c0430bad0c960218328863f010c55942a380862d9a148c043162d098602185da8427010c192420980860c9a0eac0431195067e0218b848287010c595411980862d32080c0430bb903960218b3c817b010c56740b180862a52029c04316f10116021878280633d6485388fc802f010c3c2801715be1fec029811904c20c7c1f380e5033e00c42cb80b1008a2d9c5c28b7116f22d3457b8b3d020238ac0ca839b085602f42c04045802e165c56f8aeb008a2ce48008b35166225140ea8b36808b01145b08b4516c61d1470086dd2bb63a2c84c8a4f14aa29341af837306e210d421e89e117ea34e44788c4d124e26dc09ac4d90269011602290330cb2196c3238b490e8a3804aed8e8b149e295c1b98371087a13c4500916d1d4d01166ef8cef256e27f452786af0d5a214c1ee887114ca297c02289d1132624242c085e9136e141420990688203010c00b859715be2d9c5c28b7116f22d3457b8b3d073606547158b2b0efe02f42c08435020227fc4fe89dd19622784620916122e218aa080c0430d5a38f42a68a95256e00644ed9119098d02f64e68c7713a234e44fe8a6518821ab48b0916c8163010c00b859715be1e140a18b67170a2dc45bc8b4d15ee02c459e8ab307361b740ca8e2b0e92284408088f111ea292449389b7121a2b549bb8041017a273463b8c331a7227f462685f2817b010c59e8af716ce02f42c0806d086a38f44a980328287005c56f9467109e293c52a8a4d14ae283463b89e111c62fd469c8a0102862da45b98b4f16ba2dec59f85df156a14ac92d8c411b7e4a8c89b830508da49fa0a1d467109e293c52b8a01196231dc2cb87850412050c5b18b49167219643c0420985462cda0a1d4670b2e576c1b88373109e293c658894910da27843dc86dd11e24264493900f026b17a42f6813527d100c62b680308163010c3d184e9099e003400b8b850c5616b47f289990b9e300453491dc8063010c0cf80e507ce098408c831f00a61fec00b8adf041200c40588ae9002e2b7c3c294670522293c52b8a0d13c219ac500832b26ee01040a1821316d22dcc5a78b5d2a2a1abc36e85e90bd61c1c0af84f88427293c65883d30b1a21c46e5957315862b1c6f5841a82870f4c1488a4d1a7229545fa8a4f002e2b7c3c28a4506c631041b58142816300c400b8adf00a60464130831f01ca067c104857d07ce0f4c3fd8885042610949c18a4f14aa29346588bf51a722bac0588a4506c631041b540b19b9602c2212c04307a62d9c5c28af72d722a547f28fda8427183c018801715be014c08c8261063e03940cf820907ce0f4c3fd8291149e29545268bf51a72084c5228c4106c60dac2bb8b6886d7005c56f8cb1110a1e1430b861514ba12ac51d87450dba) (q (ReplayFast.packedGroup 6 0x47c08a837f10de2b545328a5f14d2277466b8c671402213c8e890eb043e357c33e8f99012a00fc06585a902a1087e0448ad903e21a9456e88dd0d66125c2ce421d857607740fb96f506fe56d20f8c60f00ba2bac1ee801107ce0aec55c93d105ea2b8418688c9273a10441d3947f2a8a2b540008a7111161f8c5ee87ad0f821f5c7ca8ae703c729943c9896680bb22141ee80110ee60f9c15d80890c1e2ae49e883d305ea235c3e985b91f0a0174570830d02f6078c9ce405d8d4a41f200acd690c690046008808915b2183c571875127a22ae41ee83e705ea0aec00a8aed002e22cc3248ae703ee101c1df83c115aa00fc403805d15d60d9437c405d8e024e7492a8d07196e55f428a864e802b0f9c1e9860f15720c049e882f500220f7415d939d15c2022456c8ae3215a005492a8aeb00ba06965268c670cba182c054405d95722b8c30793d107ba0f9c15d82f50022005492a939d01122b648568a4f19622bac51d8c771d4625c456d882722490056571860f01122b649e882f500220f9c1ee82bb273a2b848568a57140229346338a5517ea293c6588ab90c0a00540a9816f22821abc35a86690a9a01746ba8aeb147621b47af8cdd0f5a407ca348d5b15c901761f3860f27a205d430283dd05760e9c1fb805d1a0e3a3cabe405d95d6222c72f886c802b2b8c307808915b24f4417a801107ce0f7415d939d15c242b452b8a01149a319c52a8bf5149e32c455c830107a6101420783a7117e2bac67f8cd10332222c000867514763d7c56e901d0fc62b5480f8273077a2b94a6787670e6d00460448ad90c1e2b8c3a88ab927a20f741f3835900221d9c57286dd002a2b84186817b034a2bb40f18aeb2da2183c464817b00ba195c36b855d2bfe551484c405d80ba183a0f1c8c919120e541c08d0722f6158cada94d925b610520d2d3d107ce05ec15792e127fe157414585cc802b2b941f381f107022b540448ad90c1e0f9c8568a4f18ee00545768701196e42d456d40158c1e022456c90ad149a319c57286dd0ea22ae41f385b323a20ecc47e88eb002a093a02ec3a72a51004657181e315ca1b740448ad90c1e1d449e883e707a60f7417a82bb00ba235c2dc8c890726153428b934b0fc6004468f846b15ba15a456d843b094626b44d58a0d186630bc798872880bb0f741f382bb01122b64307875115724f4457581f115c20c340bd88c900ba57fc0d28ad483e32bac1ac860f0d4a38045278cb11dba21c20f1c60f27a20f741f382f503c605bc0ba840107d60ff460c8ca70a2e341c0ee41e395c6183c9e883dd07ce078c0f88cc9074e0f741f382bb06b2022456c860f215a293c5268cb118ce08746c18c890f5a425a10ec3dd07ce0aec28b87e310023e8a0f8c08915b2183c8568a4f07ce0ffc1ac808915b2183c3a88ab9117e2bac00086f915aa2b9c8ba947e83c7183c1f381e30d1e00e401e83fa83c70f9c46481e30022022456c860f15c61d4455c93d107ba0f9c17a868f057601741d395ff007e2b54969814f15da07c436b91930a9a158c56d8c8908762bac2518001135907c61ac86050bb61cfc575937b107d078e1ee83e705ea0aec10e400ba6e6002a044c60f27a21db41ee801915720f9c17a82bb0efe2d7c10f819b03e2124468b871302ea02240f181f7236220c48f180728113183c9e8876d07ba07c42618ab905ea0f9c24887d30f5a109453289dd1a2e05d408f8f7d1e7616fc0448add11ba167a248c4c30a6e0a643bf8b5f00320aec10f819b15c22f7442088bf0a9a156c2b08aeb104e01cc01791b102ea101408f837f1efa2b542df88dd212907c61f383dd0c1e4f4414c82f50efe2d7c00c82bb043e066c55c8ae32696515c79e81f10ee90a665af877f05760a64248880300e51dd63ba8b5f00320aec3bf821f033649a42ad807315ca46c4307874515d6213c527834f0eef000456a477596be006415d877f043e066c1e988d71aea103c54591b10edf05bc60c476d8c1e4f441ee83e70d1e5af47178fab16bd16e645f82bb14561f646838c8903ed0c0e94d90a7251e4b7c8938c4484fb0b2c17f831e83e71de409f80190b71064646a89c6806b00d437285310a5a3814397879d04fa06441af83ad03b20c0c0f983de8d9b299453986cc8ed71d6c9e490c68ec7304c8d640e381c605423b0c62f0c6600ba2a3c4cb0a8e4bca3afc1731831150e464855d0a864864ad04411919210423aec75b24890a56159829510851d3e3178633251623247c288472bfe5ab23a4c8c90cbe05cc6cc839a8e8f157432d86d68ddb082420446eb8dd61bb239ad53d007d1cce2b28e7a8e471dcc46482bb02e6342489d471b81c612aa376c6ed12311c262158e728df705e436a42199192079c3b982bb17ba00749a2829904311afe9c0873a894b3a1c3b982bb14b61c521abc5e912a61aba123c2ed05e2071c1924169865a1d6c86384f710021c540e08a1d03ca05a412386bf1082129483e4231807e2fbc11883568dd3319c4b2878711110d4e3b0880503c20ac439d8841098e1c520cec773268a20fc14d8295069d0386863875b037e06745f7802f01c20d4a373cda30dce00e404384c106a51b9e60c8499299d0fd609f8dab0eb61134a3f90c70dce0ef41dd8c1927022444a618f0107ea20f2373c75b218e3d4c2268fe706a2003c662444d889a) (ReplayFast.packedGroup 6 0x2e747f385dd1e02555c775405380a6183a151c8a51d4a20041c6876719f63b7c7a482b12de9014e02980170546066caa283b707ce328ca2f43f38a7e13ba1dbc56900a607fc151838d914a32e41c68ea4854751e4029caed00a6066c0ff860f21720f9c87c405395da066c0ff805309260cac85c860f1d4635f40c383e728e6214c5278a4d13c2319c69c8ccd214e2234444928f1ea2167c5d38901035223444d3804b08e61c944f24291911a0e9c29d41a98006105c81c414383362ae206cc1ff15c1014e0cd81ff03522bb42b480d90522050c08c8ad505460eb4734954300a60cf63b385d281b3036475141a995da183c751832b03fe15a485c819b07ce51cc4298a4d18ce34e46668405214e4a3c47b8987076e07fc2b48d7d21723a8c0cd83e710a629346338f2f28e62b841f38853149a33346338d39251e429c5d3848914ae28045278ce3141a2ae45738ad915c606a436f82c312c903661f390f907ce197471d8b0f16c22be456383f30a720d6c4288a4f149a29644bd8c6711ce0cf474b83e101b24ac46ca903a8a732d843a88b228a6f197457043f387e62c3a0b7c16f01de51a226bc853149a319cabf866d16162bd45a493cb1cfd130e3368af521ea5baa0ffc60f098636749678ad5033619045e2931b03fe0d6455c801110a6293c571893913ca328c36f86031561130e96785690c1e33640cd801110a629346338aed1d46128e91d8adc884b0b1c46843f396d60eb457c419ba9de0fcc307819b070e36c42b48853149a319c2128ea2833753bc0cd43fd87fa35f20cdc58f03350fee62d840483370fec9ba8db11b1e153cb6e860f07e65b246be8ea303362bb42bd893b21a6101439c85c087f7163c1fd449998b6122694d88890cba2d121fdc4891fe235f41fd9480882b1054b048b64892f101433691e489232d142438da68913163c0408ff0878f0f1c07a44878cb219745a8442599b2101457644158cba55fa202cca124762d12200ccd91942294c9cc43ff96ea49d45be43f780fe0fda1fec2f107f70bb40dc832487ef113c75043f3868a243c1f543ed910a336446e83ed20ba293456e8ae115aa319c8b343ed96222c1c3a8952887d71a345c9829087bb05ec2e38cbc827704ec9a143958cba3a6a1c9c75b1aa10d96008885286a715747e28c1d047a3a741bf8541209e1b5a186c00d1f8a307401584ee81871dcc06142af82f20fcc69842998c5e1d8461382b90f8e1b2420742178f361e5c3f584d6842b085410b877f00390a2e27287a884e7173c5d7416f81d2087c7e2867a828f05bc15d88471b06332428a814f028e12aa127d1af0f45067e610819e843f13b43d1421d89121cda0fbc8bf07d656d41e88883090e5362005c77f0a6e130c0178175001506ee0dd81df263d07c627581e3a5d218d20eed26726ee1e8c27584ed09ca57fc01f947f20e1038e40680e2822b04543d1411f8f460e9408ac4e5005d041614c8a8a81bb222470e86ac81571c0c38586e304aa5902052c6110e8d017615d8d07117e017204ad2370c69002e2df8019012a0294068803f0016047c79c40a5812e02562df8f9681133d6c31a405d872a07da008c3e707a60f7417a860f15724f44180801105761dcc02e8aed0e02005c4598ae70c9202243d687d31a2e1f540ee80f9074e0efc1e08ad5007e148440388450a9a025406e8ae0812b2bac3058f3314d23e54a748a01044a035c082408991660aec9768f85191d01761ee80110ee60f9c15d808903e21a9404a805d0fc621040558ae5014a41f2055c1f10d4a022404a83dd00221dcc1f382bb00ba1f8c42093f70fca1e8c57340a5812a0f74008877307ce0aec02e87e30229017604a808915b2183c0f8805d15d60f74008877307ce0aec55c82f5015602941d3888b14e629c466b80011cca2b5457295ff077a306408ac8410a7219f2055c09501122b6430781f10d4a017444283dd00221dcc1f382bb27a2054c0b780ab111629cc53b8cd7140239945728c1903c6357c42088dd1ec502ae30793d107ce05bc0a9809501122b640f886a500ba2bac442801115720c041e983dd022a00fc13981e315ca39945278a4d14ae32c40008c6714023d7c05586691111078e01f877318320d4c24c8dab0acd045604a81f10d4a0f74008877307ce0aec08a8ae51006357c4208add11ba15346724115812a022456c860f03e201745758ab906020f9c1e9874b1cca3c9c5278a55149a295c658800117ea319c5008f5f111204ec05582831bfa2b9c3fe80e389d61e8a052caeb05762ae420280a506b21a94307888917ae29cc538967519ae00047328ad515ca36aca3f40a58d4a37fc46e409583e2183c02e8aeb07ba00443b9808915b24f441f387ad1a2e05d40528a6514be335c6338e6515ca078c56e8d5f258600fc04b80951116315c1d3864501c50256008860f00ba2bac0448ad903e20f9c9e880a514ca335c7328ae507ba1dcc0f18add1abe1f045738d1702ea1eb415d82f5012a10141d395ff0229078e1f3860f27a2004402e81f1014a297c6338d1702ea0f7415d82f51c0633fc04a8e6c814b1eb43528aeb014a109208acab92a8a2b543eb81e31f29025617a83e707ba183c9e8808900221dcc442805d03e21a9468b87d50fc608743e08ae70fca2b943f687eb02ea03e43d68aeb15720c041e9835907da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a177cb0f1616438c58942d395da026416980311b320bba29ec85321521b145728e6515b10bbe56b88dd2cd229cc4ee8cd710a642a436289b085a7150401887d30132413473981a3085614f416983e710a6293c5268c671a72366456b8ce318ee0f9c7ac88dd1112429c56e8ab90fd626446f38fd11c890b4e3e98e7308560cb46cc809907d6214c5268c6711ba3eec6568d1a84e3517417740318062183a0fdca0d0ca231dc36f897113ca0b0c8cd858505a6548a036c6df0f6609c2018caed15ae07ec018853f0132001c0368b61166e2dbc3038853109e153c5398a7114ee27444f08a010b020bee2f486ad0826134c24d844080db2b9c0fd80070a7e00c456d8e310dbe14f43038853215a0bec2a78a7314e229dc83189d112ce278450085831b7e17a4356804709a6154c03689131395153e3038889111a469c48d87eb07b24184357892913fe27f44e8831d93c2160c25685ea83f700c429f8099000e293c5268a5718ee27846338a01214e0c745848b0f162a2c442d381fb216a1ab40cc8f28863b00c404c853f149a319c4448a4f13c231dc00391a71236153c5b08b3716de181c3f5831d0b05153e5268c67006202648d3853f000e153c59d8b650c0e4b449eb454f949a319c8538889149e278431687eb138615040fd853d054b295c5008a4f18ee181c85a96de806300c429f82a486bb10d498c42a5acda203a018cad715c6150429e853f006109c60d687048063366438f80311c6242b49a68853109e42a456c8a9d05ea0f9c17d8ae70e862b7400c86df262a4f942a78cd915aa3eec69f8a7314ee27444ee89671402403416382c52546405c13882a50f661bf447a93110b0909c64c887eb0fda09c479f813106ba45b22a7c3d7070e4c8c31d8b8b05d900c65738a5714024a8c5278c77149a34e46338a0d0dbe22248538f5915ba1fac4c889e5201a012c0188e451bb2058479486b28a7f14fc32e853c8a7f366429f4541800e2b6a29fc09911b914f604c8ae0863b17ac18e90608063198c3d9803111e114ee15f835b23523792293c06928aa26d47034437886e10b4292c76311e1050e2d686e508d6050c6e896990cde427a274c1af0dbe21546438a4f05820b0c5068c770ca21c1c8cd84e78c2644ba26bcac3259a4a6a23ac7ad1a0e1c1438180f914dd10862aa847485bf10ec931411b966e2bcc5988aa50ea629b204cc60f023602646cc84d71b621f0c45e92cf189e21ec16f8eed08423bda26bc4d71b624b3caa284e72e662b8a273c01118b1135e04c87c30ff21e9416fc8bd1dce0b7c7fc409995da02649678cd915ce2b94372924b14e6259c6d89544845b1f8c1f4822c81334b3c08d88bd01321f4c13340999b620044aa2809915c62b9c56c86df0a79130e63b8a0d0022026456c8ae315b62b9c55c843b0dbe1d442c2870705a62e82210c26b1f221ea421084ee8237046c6d8801110a64b3c5768cd9149a319c25188bd0c623b9a231c7670225046e231811b15d9118e6d880108237046c9678cd9000e214c5278a4d19c625ec63395d3111a4e64ac8959b1b62135c23192cc8237046c3e988bd04cf1d6c8298e7283a30044708411b95da36c456b801103a24b3c66c811b04ce214a239cb3b0dbe2cda1b1c5d7168d046e31895450aca22f4003887f10f60d64683811b0dae1b6c32b85d11f762ae4081836284cf293463384731f75074657680071b6200444298a4d18ce29545fa8a4f12f6338c1338ad72cd20744ae9888b259e4b34acd84d708c70d6c7b241d199462b944438ad925820742133caed1b6200444298a4d18ce4b3caa28fbb08e6118c3188a4f19c622f443f835904cd118e6d8801110a629349678c671f7611cc9cc87e30ece118a239c4c31571118e74a863487c705949ad43e187c64d5c1f044158a4a149c661410991164a3c0844395832607621c9c435175107fe1c381ff173a08f44f14291941a31dc4f28a07185d0a0632f803e83ff4c2c5ce9557047a216a08ac7cf0229066e11e9070832f184c82f4143885a1354231890481ef293c57180d9ad962b92029cc01102a4eca003c60f000e014c06c8bc51ce21f4c77e826b1d8d03662b4819b000e07fc1f38853149a34e406c8ae10e022b7432c965081b3014c00380d9114a36ac1c940d98fa6014a003c0d903fe066c58d80f7161e0f9c4298a4d18ce001c32e8fba800f036407b8aef03fe2c6c0cd8abd07ce214c5278ce3000e0afc02986370fa61dcc440835921120b6207bc0d900a61f4c07b8e87160d03de06c81ff00a603dc58987d3161e2c6c0cd83e70e9639945268c671d460e5465084e70fc60e9c58a8fdf0a762f4422a828081b3014c3e98e8701b2050c0298197033607fc7518291165e2c14ac98cfd16fa1dcc7328a4f19c637940d19617071729045c1429183360f9c62c819b03fe014c148865d2b0d0a461f38e3b15f213a41ad800710a21dcc5278a4d19c6319c16c84150346585a06ccaed0336014c1f38ea301b2214c5268c670fa6197444688890a7e0e9c3f182911e5e0e945e8838b08e514fe29f80d91d46139c573453f832e2b92239cfcd1eee1dcc7f343b78582430a158d3471689065e0cd81ff07ce014c82681a3028603dc751819707ce2c1457c865d21f103de029875b0fa611348268dab027e066c5e888811dfa03dc367826504be) (ReplayFast.packedGroup 6 0x130c5274183800e22fc3fc87c3194d05d62e184cc82cf0c440ba807b01a1048e30388d2822b496469a40fd95f62bcc6ec8af081672b6c02ccae3157229fc4fc8ad880a7433c18f40318026179c059816701162ed2003c60f15ae014c0188e71178a048c30283590fa6005c08a805915720f9c380800703061a94327885309ea3bb45278a4d14ae0cac07e8c7719c634e45008adb0c3a14ac8808ae503c6290416c81f516962ac492d846d0355078e57388dd05a5060e0298031178a18143e98e71002e01641f385410306078c5708ae71dee1b9484d826b13aa2a7421591e883c70164aa292cf15c1060e08a8ae482bf1d2c58e411580a60cbc01840f781b617ba029c60f0062005c02940c392320b7437a856a80a700c400380591572014c06180f707ce214c5278ca313ca03f4aa240f795b62b8c56b8ae115ce2b9446e8d730e8a273c0fd8a4e818700c438080c30a82016402983e71572001c452848d10023a9407e82a30d2e1af4aa2821319e20bf47cd801f10aa293c63b8ce313ca56e42d485ab1f5a389c30386088187001c0298adb00621c7c02c83e70e02214c5278a4d14ae31dc4f08d3914022b5c57080c315b9014e3078031002e014c651805907ce4b3caa289e501ed014e01894eb0062060c02980592a8a0ce424183e7114e200475286030d7a195c2288cf11f3621545278a4d13ca34e487a8e8d2b71014e4538053067103f6452831681e70c94363405980b2183a061c52b011f181c2c085830cb2496c91c93cd0a524a7424a808e80b300c400b80f300b2214c87883ea80b301642a0811501e6293c63b85810b0610ac02d8b9d265a32fca49405995ae03f402c80310e02150408a80f30de214f45278a4d14ae31dc69c8a010b0210ac3e980c307d62b7432c925b279a337c94e841508810166018854101e60e5c07e838d00621c041c38059171e016c8c340fd806203cc1cb8ae080b30e5c1c388cf24364cb435884c100b203f49754115806203cc3028bc481fb177c60040f38062005c08a40d78dbe293c5268c7713c2279469c8c1f1b7e16042c185eb0bd20b1c2ce83ab087603f406b90170f6603cc3f49120822b2b8c01888a501c62b9c6d88031114a525430282cb0a822b5c01887010c8e1b7c4528ad503c6293c5268a5718ee279408a8c1f140236fc2c082c70f661bf421a8ae10b8a082c468815f0d15078e01888531c020fac1518ae4822b1c0463b86df13ca0b1c2c08435058a23544e3822709a62b846df864714ae0a945008657036a22640af87e301e5038ea4a8387193e341cae881170d610316303865d149e293452b819918ee278463393d714020c742c085e9214e4084209910c813319743038099075a3edc35495290a9e29c427f849b13c217a4209852309b22ecc2a940998c0e197404c8a7314e229dc4e889e114020c742c185810bd217ac29586ad082626f425640998c0e19748d38ca1214e222417d83d91b8214bc1ab40318c1e2bb456b80c50062038c3c28099000e00444298a4d18ce2b6c8d38ae10cba181c9eb8fb705f503163078aed022a038c04c8007018a078c58785a715de0f5c1c38a4f20e62932062c0e30062045404c832b2d6a03143a185372a51078e01881151a5a0fac07187850132001c4298a4d18ce2b6c8d38ae10cba181c17d93d6822b038c01887c30132001c0f181150c1e2bb456d8ad715c22b8c968865d0c0e3edc5728a710ff227840ff41e383c6183a0ffd00f0bd1078e57680110f0a14dc0c2c853149a2b6c5718ae125a2181c0cc93d6822b183c56a8aed00621f0c68d80e30132001c08a82f50732193c287820d0309045601887c31a3618141c380e3013207fc08a418595b62b8c57092d115c904564298c5b149e2b744f0849681c7001c01887c301c6061408a809915aa39a43b98ef30c6906c63fc9414822b1f0c35380c50ee23b4c27295a307b6432c08a40e381c6183a0c2c0310f86061401887c302de2f4404a418589ca078a08ac63d005d038e57680310f0a02640718185022a336456b83e715c2214c5268c67149e25ec67193991eb2334457287f1174e2b544a7853b1571045656b8031030a001c04c80e307ce214c5268c67149e31dc5708f5915b6045457283af15724e2c4808ae30c3a1d1436e89711fee27940d8835d076d04563e1888b0fc604520c2c09901c60f9c4298a5911ce29346338a4f12f600c43e187850e3e1fe43d28221030a336456b95452732087c7ac946f04f62b5474b8ab8843f2be464d8ac6830b00c43e187f9022b4ddc31a40e381c600c408a8ae50e4229346338fbb01322b84331811f9b322b7208ac7c302de0e1c68d83550c7a18ecb7940e380621f0c04c87f901c62f8c10f87a509ca447c1ed863d0be217e408a811f0466097c11783cb05e200fca2e9629030a054218ec6191f1d00c6018860e85a727842f482d309aa0edc49542fb8c0e19746508587234e24a416989fd149e1abc1ec885285a731dc18e403185a600c43e98099000e14fc5768cd90de22b6c2b0840114e229dc4f08a0115ce2b8432e86070a9e0beca9445619ce610ac570854f9942181c71b453f95da0b4c01883d7149a319c5278c770132001c56d853f15c21974b34453f80621f4c04c8e73085616043038ae087af1f4c42990a905ea0f9c1f583d70bee146406142d385a6)) (q (ReplayFast.packedGroup 6 0x78e4298a4d1a72319c947820283a3138c54e41ab81b22ae4039805915c60284008885301c6293c5268cd7020a32c451d8aed031f2b748258ccd2dee2b5a0aaca4f256e3662039c059002201cc06c814781423664071d2ab10a501ce06c8fd501c60164050807316de2dd45a3904b10a63dfc5278a4d06ea0ddc6588a25256e319c69c8ccd178223c413f8cdc80e70364071805900e6051c7ea8f7f06b20dbc56b831b0435051e7ea8f9b10aa293c50682ad0caa58ea039cfd500b2051c717847f00e61da47bf41479faa214c7bf8a4f06de28346588cdd0c0a385458a8fb31541038e0718ad2823b33843b28c190695038e02c8365149e32c408e8ac3000e2b445668ac9149e29345068cb118ce34e466680e319ba4a3c55f86051c2a2af4b7d8fa0823b001c5688fd528263662071c00715922b447ea8c1b1bb1016602c860e81670dfc0f1405995b62b8c55c80e30022036453f806900b2214c5278cb1267a338c63b80b315ad01660088853149e31dc9098059020b23243fc87650aca3c4c8a78661056600bc3b0817924321d1c14040e395722b6c06c8fd500223dfc4298375149e32c466e8ae314fe01764298a4f19c631dc03485850d02017206cc00715d502ce1b7852680c303bc3a490090ec10176059906505820b0c8cd400780c2001c4c580611b62001c65b800700c240a402e40d78d92102a02ec60f00ba07ea059c0690dfd017602e8a9d15c62b9c0088753157213a456d40618166183c0038061072201740fd84a701c6036468a8c37028e39c43028d07287e3f5c54e8ae715c62b6c56a8add11ba035c15040d9800e018446f800700c2129c0fd805d153a036457640e3800e129c45f80e281b32b845738ae315b619743a98607109e3c9c5f081990fd647d44e182a480c3183c0038cb7157201840aa8007117e1f4c06c95450022017408283791ce249043028359191213d428c811d0e2a1d0c3b88855149e293467189e51ed641ac16d953103d21bac594411d95fe2a7c84d8afc820b04740828060823b01840aa8007117e1f4c06c954500220174555811d16c901860038cb700c207ea0c1c667016b1fac74d40618022017400380b515c2018423280171572551406a849f091a20041e182b50a42151439b874310aa293c0c1847313c9060e3038a4f149a31dc4f28d3921ea496c80a8ae281ab519c6518ba080c32bb457080b500c20cac06a40b5828e2bb405a814700ba39a406ac011000e0f4c56d865d10a6293463390a71942181c06a40b5828e001c45f801100ba2d845558ac7166a060c5b287c31e8602d20c1c75309d1047684d826716c504160aa8007117e1f4c06c81fb00ba041408e4155800e22fc02e8c4f1dce096c644411d84fa04745c18ab719fa427208ed6e5153e566c57e874d1e4d04163e98007117e099a06ccf43000d02d65768785016a5b9457d8a9f15e603146fd40b59cd22be2030c05d000e0f4c7348abb15ea2bcc13e815480bb001c02e898b000e01743e98773145622fc15d80611a16245202ec05d1b62001c02e8549020a00442788aed08ca0c64aa281830c1d017602e8007146202d202ec10509e2001c45f805d0022183c08e84652a8a03640c1849f091a1344833418399464c3c5d040d9820a13c4003811d08ca55143078011057622fc3bf8d0b1b02322457180d92572127c4c1803e81b3328c4f28a4f01b104765768105823a4b3c08e8db102090476307888500ba001c1e980b5002207ec08e832b196e2b6c5708add02ab19b43038853288a316c85380d4823b221405a81058022183c5719545020a445457340b5800e0aec45f8391061e34a419b92911f1a050468380b503ed04160c18ae5000e40a40038cb703061f0c25387850c1e0aec45f81fb020a2b6c34f81550efe342c7c2864f023a07d2082c0112a8a382c57140b5800e0aec45f877f1a16041464485b4816732dc0034061800e22fc3e98d830a2a453202ec06100ba1dcc77c40618952001a02ec007196e051c57680b3000e22fc05a805d020a183c03081ab000e22fc0c7869b261e3c9c57041ab816a02cc0308147184206ac98781ff04162dac5ba8b2f168242d463b81d08417018405980b503fe06ac610878502aa2b6a0ffc00700ba1a720aad30f002221540628ae0816b051c576814700c202cc0aa81ab03fe1f6c00382bb0efe22fc6858c89016a1ae443f41ff800e0aec3bf88bf1a1632245459345110602fc14d9450816b05540d580b300c2051c30780b5166a2cdc59c91a50e8a3c9a05ac06101661a4c0088ca3000e21545278a0d13ca2b8caa286a303fe02d456341ff858611d20d5c00705761dfc45f8d0b066105563078adb00c24c3c0088855149e31dc02c40b5a5a22b2a059c007016a32dc05940b5800e05ec02e831b0b76176c6d780b4828f12bc00340b380c2001c2a4860f261e004442a8a4f18ee02ca030c007196e2e6c56d81ab0c1e001c15d87670022060c26288bf02aa01742dc866b0bda4fdcaa287e31832051c03083a715da2b8c0ff86df13ca4f8c5278a3323ed07fe5b28b290ea23c9a0aac15503f7001c45f81fa82ab00440aa8b61151e1764564415583fe2b1c0aa8abe83ff004457085d914fd07ee34d87db1a0e1ae46c841ab8ad22b8c30780070a92060c0d541f5800e0e040f1d5ff081506ae56c80111466) (ReplayFast.packedGroup 6 0x3f542fa8f3324de3fd2166c041059a3e6c18c8450859b036402082b59572214452780011bde005c0d08afe854b20044598ca68353328432e81a924b50a8e151883c851f59847dd41138f5a3f543fc87a50f460a243b293f71796044a144c7a50cc220fc14482bc84431fe43d287650aca07dc420828f27d904ae69c8c67251e5a92020c0411d46014a020cae315da214c00380d902562ae45278a4d14ae32c450082210ece01040ea858d0bea1eb43fc883d0a9a04ea151d3f70f4504ee9cf8ae08083014c2b4800113c232c402982a30ea22b6451d8f5d1a72319c1528bad10da2c2c30a8041253648ec09d9046854b1ebc02042a380022784658871f00a637bc02080f795b207ec56e40418ece28ec7ae8c670e3e15942e1844700822eb41418b0a80831c7c7ea87b911f2236c51c892d1b7622248538fbb1e5e2fac3f980410a5e03da110c0d902560884029856905761d9c5268c670912101444380dd15c10a467998ae081bb295c5008a4d18ce293c6588f330c161eb406e4221949e32c4029876704fa21b430282210ba50a0e69c8c670cda4a6c666928f214e370213ec7670f5a3f543fc9408835306a4181427b949a19b488193d6825704ac571426b9a72319c106813b247504ae5768ab900a604ac06c826b0e861d4c7cd827d04f655c4550427fa34e18b48fa901084fb45e4555427b83fe18144dd886d0572297c7898c670fc64a6c2b48aa684d71c7c2be88511d26293c52686050c1632c45d68def03b62aac550871f03fe2a8c0fd947284b72324b81918483b73a4c30b8851149e283430a8cb1147623d44cf88f912c2250c5d68a4d18ce29544718ce303b504ae55c80530afa04ac06c825b04cf1d4c54e425b8f721eec38f8851149e293466b8cb119c627840008c671eba2f04478892704b60dbc89c91a7075e2e9c3388e9b0a5e2a7471284ad0bdd096e3dd87b910a2293c6588f5d11ea267c47c8961128629346338a5511c6338c50681db154104ae55c871f00a615f41e9812b01b22a740fcc7bb10a2293c6588f5d0f7223e44b088f5133e250c5268c6714aa238c6718a0d03b504ae00387ad099e1d4c7cd86f31faa1ee48e0822f154e04ac55541db835e441c15481f903b6001431086e31fa610fc383422f91921d940ff8565228a26ea0bac7650aca05d2113c3a71e8d0886037875f1c51087e0bc80b2825704ac4294071802601c2106cc6703f647d494d420b821a1c146f8951e83ff1d942e18e152c56006c60c84b30bca3c4a038ca57124629346338bc111ea24cc48691ff00e107ee69c8c6724764a6c9478467050e37020fbc5650eca20f2061c5d5149d014e307801115b62b8c55c8853149e31dc6588ce300a6036451d80c313c90776b3a8cdc81871b8c06141d98ff20772061c6e11b0a030a029c05310a6293c6588c7715720b0416180d914764cf48cd96750b01014e029860e82df38146fe924b05064482041cf5d1b31019633b9529026e3c1a029c05315b501764b89243196228ec8f7800113c219b47ae923b11e2407c81c88cd082e169202cc745109e29545fa8a4d18ce490c3f78a4f196228ec69c8ce3213225c494782c32242407c2d080831c8a06bc17f806480a72b8c02c805d00a61c0400b8ab901b24c3c3088fd519464e8c593843b25423b5c1668d5280a7016402e870115720364308805328ce1d142e48ddf1625014e02e801701b23f5402c8ab90e02184471a8ddf02de014c0fb8855149e31dc2738fa480a7005c55c870115262a0c2e4805309d229ea0b7c01715721c045bb8a91162607dc2e484e9155d051e0748f6d02dd02364278a4f18ee4cec5268d391cee11ac52a8bf519c632c48fd83012c8e022c21688cd011a23c43aa828480bb017457140a5a1320b0c160884f149e0a7472291ea80bb016455c805d261e07640a3884f0dba4c3c52789710149051e593843b109e051c52786e30dc231dc6588685267628ec48c41d9800e4c3c596857516f61b740a3c84f0522293a02ec059285a2ae402e80d915da07dc02c8851149e29545268cb112e22fd46338a3b267a051c57291ef248623e44a181d91dca11847178a9c83ef0f9c13e96bd1c5e2d7c7d5919e80bb2ae402c8011285a017406c41d18b6e159486a86db0a96461202ec84f149e32c451d8971014a212436e91bf00ba2a42052c84f149e32c451d91fb21320b0c8cd9173263101ce30280a480b3183c02c80731572005c0d080110356074458e8b3708e630f457941d180b201cc0d58ab90022068400b81d1000e2dcc9df8b03187a2cb20e8cab90e0218446ef81d106322c420e8cab90e0218446ef81ab0022068400b954503a2293c5198319160d0746000958b13c906ae4588801002e1d942e885651b12211441e92e104d236a4368407380e62b6a0a3c753035e14345278a0d1962338c4b88a3b267a47c47e888f123363b52039cab9002201640d5811d00e607d47cd8855149e051c0038ce318ee28345b98b2d0aea25c40e841f58ff21d9c0f3ce95173907460038ab52a2a31fc85f8c2f17d24924638850904b224620d5cae30356036455c801100e61fe402c8aed10a6293c6588a3b19ae29340c788c903a2079c65381e986b248720e8c853149e32c499e8a3b149a319c52a88e318ee28347cd89711b0a07440f18aa7163e06bc64192491231))) (q (q (ReplayFast.packedGroup 6 0x32c45fa8c6702562d8c563832f168a2c3c55590351e0a00843a686e50fca381487e829c8257319c09582ef083a11fc231846d1a722ca4af78b4a88c7114c3b8846288ff2b2c2818b7688c7118c236d0e30a062b0a231cacd1aba2eb2095cd7d21723cba032caed0ad2214c5268c6707a61014734804100ca04ac1978463083904ae2028e690ad211b4570804107a6214c0328a4d18ce118c0958ac328163dea095c853149a29545fa847f149e32c47af8a57140229346339535164e2d245bb90a7211a446c095447f98ce11fc1c48b291696198c0c0447f9562438c553446388c63a8a236c04108a61dc447084051cd20f4c236885280cb2934633966115fa2bd454f8889111a429c68e874d2b361f047438af100ca34d223ac85114aa29345fa8c67071111b652a8a4d17ea319c572846595ce0e2454e44638cba1f04650888908833cbc1d387e3074a173c0e58fcd06fe0d42202c041080a07542b4844115a62b1c5618f7b0fc615c4a05444190a6293c658840508820c845b58b1b1d7e372a220c0d90ad2214c5268c67080a0104570841505de140c573441d86620e34795835c85df0bbc58a4417896e12f45e0440581b20aec02087730ad2101420ac7730f823bcc6be440595da3a8c429805314a61262200c85307d71ddc52743e7874a162a1bec9bb02f60f74a3f802f09f2015475e406f8b861594037962b1c2a4b140bc801b0bc215147b68c7307cd035e46489bb05720df406b43e79192170c962856500de58ac70a8fbd02f251a400d85052b410a8e3fc92670f460a8c9fb846287c316543a08e4129b6533caff9070808301043074007800e1b9a1edc0070ca50e7e003839e8087001c02143d9800e27d21ebc0071a210f2e0038c2a8773001c1dc43c3800e2f7a1dbc007104d0eae003860c82ff001c0bf4399800e510a1cbc0072c1d0e460039682871b001ca9b4387800e56121c0c0072c590de600391c886ef001cb054375800e55d21b2c00722b10d760038b8083ab001c0ea4357800e2c621a5c00715a10ce60038b3e8663001c5bd432f800e2da2190c00717110c7e0038b2c862f001c5a742fd800e1f8211cc007156907e60038b0283b71eec1904137800e2dcc7998b60804332c46e58bad0a1200044f08ce3149a296466b8c671a72239c73c92511e0a40d45d388fd1372279c4f589310f7a00849ad82570c4e05946fa8ecc81074f04a4c808281bb214474d8e93149e178c387405991920c5a029c65d01b901065718007008201640298701026e2dec5b1860b002e372209bc05900a61c0455c8745002e214452780d919623f547998def16c9014e06c81db1572014c576412d93ca313411c83b680bb1ee430f8e9280a701643a28851149e283436e8cb1060247bc5268c6714aa2fd43f78ae11ebe09d4334812d111a04dc02e856900a5017652b8a010d6645b47838adc80b3010402c8ae5002e03647ea8ab9161a1b743a28a0d19620bf202cc0d900a601640ed8aed00ba3a8a0d7c74510a229346338a5517ea4da452791ef0dba2834658830114b2239c0d7812d076248a45df83e0835f1d1436e87ef26d209d401b837312c243a49d4405d8e8a21445268c6714aa2fd436e9369149e47bc5068cb106020b7456b405995da076c0d7805901b2014c75187450dba21445278a0d19620c045268c6714aa2fd43f78d390576232417f8ab91eba017480f81270ce651a444683a715ba2b540fc8317aada25442b1823b091d0c063dd886f04aa1c1217fc74510a229346338a5517ea293c146836919310a3665881b70e8a1b743f791ef203e415492941f98b5e3db4321817906fe096ca0d41af80a615a40d741db80822b920d7c0d91faa010465186a500a615f40d787451d2621445278a55149a28346588bf518ce34e46168df110de095472b81db15a637bc5c141db8e8a1fbc26b805d1bde2d2a0d7c0590576036402080530afa2b2c5be8b771692214c5278a4d03b6319c33690a7035d076e7ea86a5196228946f78a3b19ba21bc3a1930f1cae3c4c27d87e3182906be65181af149e29c4428929b0e864c3c3f18f12835f3f546588a25000225c44f28a3b19ba3d7416186150569020e2e18e292c5651a202ccaed01b22ae4020944f149e32c451d946714b2239c5268d3918ce29545fa805303b62b9402c81af1542020c1b793a504e906be2d78cb119c628340d78c2515ad016636e87ef26d232c451d828d035e07e42e38f6904ea016458581571511016636e8058851b32c451d8aa715423c146e5901f11fa480c14641f999c632c450681af184a07e458542fd985a5a7c43742fb919251a441e883f0aba17920edd44f28ce29545268c6703b61b745fa87ef28e6293c5268d3918ce29545fa81f99d46017636e89e5058601720edc3d30afa2abc75181f903b50b764288a4d18ce03ec47882d986e6326208ac11524750b4ea4e802e859b0b1c9479121120e2e9c7a889c111a2136c20e42b591e236f44a6867e845f056c6be41ff8b861d942b281ff045e26ec1378269108a30640b98de88083010400b800700821c0415a8b73059a2d843058dc8859b010400b8007056a2dcc0208ab91faa001c5b981a1238e2bea15ac0d9056a0b4c02042b58082036415a8751059a005c0d08fd51b9a39bc43785c92ac50b3606c8041059a0b4e6e68701002e) (ReplayFast.packedGroup 6 0x2b6c2cd832b0d4a293c658933d14b2239c5268c6714aa2fd4512966915ae0dbc5d69035274a480433c8ae7110e14b429886e522362d6c0c4879c811b018c0708147011a0cc4589885319ae063a046c007008203840318d991d4603643e081f1238a00fc32f87850d4a1bc4144824d10a6293c52a8a4d14b232c45fa88e7267a0aac052810104ba06743a6808d1bbe2eb43028623254e52140a98f4e811b2c1c5858a8308d6333499a808c85571dcc044424d8de21e141448771049a214c052819c85131a945848b310042214a12ec853149e32c499e8a4d18ce338c5538aa114f63334782836f175a372c81a88fd13d9029642987850142293c5268a591962338c63388e7267a2b5c1b78bad1b9640d49d28a9d15ba1424953874d199a1d54052424d8ee21f040f8810310a606760a38a4f19ae31dc0ce818f9cf20e9c0c7419d9506300c6f341038aca0972010c021149d018e5728041000e03840ce806306560f4c081406b80d60d1a111c8c92d7a05ec70a865b0cbe1d84155803e83f32a9459d874d08e906763e0814703e257fc0c7d59d0c69040e4298a4d18ce29545fa846480c710443b9806328fe18cc68b874e81c32bb43078ea3000e366407080d90d4a214c5278a55149a31dc658897b1ac22fd46338d3908022b045658abb15862afcb6783b3209611ac69e928f1cee1d2c47b8ba7120e078c99a892d13960d9c8b485551efe1274126842d084a0d02070cd991d46001c070818f06960d5c19c81f906ee214c1ad8103149e246c73f8ce312f63d920c7d56308022b045658abd15762b0c1d6885324523dfc5268a5918ce239c1d9931d03c50386352804101c20d2c198833903f20afc06d838706ba1b94b758963139a25a45268a2921ae21543a6823927821eb468b87970f2a18cc1118e1502fe13ec31440db91921dc42b287c100161ccc0b9865f0572036a070c8c900821dc42b28c8b18ee32c43bb8ac115962aec56188532d9e29346338d39251e0ecc1018245096e1d84566800b02e6197c36b40db8ec21b5a062c40101b102ce3a6806b8e962a8a034c65f28d1018e15d8411119251fc0ce8d1702f21d1c059400b8f820bea003c60f15c2001c00580e1031e031432e806906960d5c19c8853230e181c5278a4d14ae0664035806313c2319c50085eb1f6e43cc06d892920c101a632e871f0c16214c0348ddf149e33bc95b8ac0831f0384003818f06422b4c58d860b1bbd063e06c8041001604fc6d580e1000e07543ad871f031e357c2ff856700ca0e843f18c570f5a1dac889418f8c16214c0cc8a4f02c232c4a628dcb04f62b0a08fc7f9051103860038ea301c20316062832081c3001c75180d91b3203845608abd07aa2b0a070c853149e32c466b8a4d15b6186ca4d818e81872d6c478861510d9014e30888530186373a003cae101b20f4c005871f000e014c034c853149e058463b8b41071a2b4a029c0410016014c034800710a6293c6588d9901c22d041e18ad31706373c438886d0f6a0b4412c86eb13c9038642983d301c20c6c56040e187a6214c08f96750332038208fcb3b01462d2a070c57909c1001e029804100161d6c6d5813f10a6293c6588069023e51fc7518f330f5a0fd422690c71abe57fc83e80e1000d05863058a57140229346338cd70cba2224853819921e6370427083c4823f014c42983eb27e101a61b68a052199014e005806915da010442982bb07a61d6c0298adb0146047a034c041001601963ad813f0ba5002e3078065001601a41908b6b018b0f0c5698ddf163501a657080410de20194062800b8016019402086f100d22df45a0832116d60f0c5698ab710a61d348fd8a4f1d264ea463b8259189605841c5406995c203640328adb10a6335c1e980410c364e440518069078a37fc5614069949e32c430d887104b231dc3788f5f02c201a2202c38914f5002e005860e871b242c95b400b80162bb20b0c7850719002e570804100ca002c37880c582c203644298a57140229346338a4f196231dc02086f10c364e440cc887121e609640628abd267e3e841c6d2a70a0e1602062ca4f1962186c4388c77241a312c58980a31616031452096a6818b1e140628d9882c3214c52c88e7149a319c5278ce319622b0419c8b391612010ca8e8f5f27160dbc28190351eb2187c47e92a712123d3c12b816127350bbe19c800115e5002e0058ae0853b31dc3088ddb256d002e032829d10a62934633800b15b60f4c177841d014601a456142ef90a6293c6588785018a03640a3861b10e20d6404a429d95c201043b9885301b20aec0298d9880d3293c658861b10e231dc6258ae514822b9a005c3d300ca01a40058853053a0bbc560834b0637028c56142ef90a6293469c8c67057e2e1c1988317071a1674444872528bd0a7657981f901462bd2034cac7065e2e1c57c400b87a60194005806915820d2c5658abb159a214c30d9391149e293466b83c5096e1ed46588c670cce455482a924a80d301a4579838103f22bf457f88530dca293c63b8cb110e2312c4f2400b80ca2ae40058069970e0362005c0410f821e143b98af30702214c47087171de60314527842b038a31dc2c4942f00d2568c27584e515020c6c005406580ca183a095c7c111121104446406595da01942028e690afa01043788ad50ad2214c5278a55149a)) (q (ReplayFast.packedGroup 6 0xd400386a500821bc4005804300c602b406b803700a6214c6ef8a4f0c22089c0108b4081af2b4c5658abf02122b0a056c153064100de37880ad16fa2c6c5a88b2f06de1d2c2358e6527523dfc5278a55149a296430a86171962338c5fa8d3911ce31046e8866f01ae24045d3803711fa2f0451c8b5b0eaa04b206bc36f0d320a143aa92a6815b035c1b780ad16922c9c4298ddf1efe293430b828304d62d6a056c0d70afa1a94378802186de214c6ef8f7f149e29545268a5919ae055c30a861719c6358463388e7204240d407d81331336270c47880210aaa095c9ad8b1f05c202b42374157949e293452c8cb118ce239c7ae8dcb175a469c81a80fb0c2a24c41f188f081af2c4c5858109160d014e0298b08817f067406c408d8a0e0dc4953404395da2ae45728063001600d400380d90d4a0104378808d0ad2214c5278a55149a29646588ce31ac2319c4739021053a2a1c5848b1d0086055c1b78bad206a1d2c30a88fd05ba266c4e18f4f04ae155417080ad1ec1023605085690389018e55c8041000e00d4005825301b2214c5278cb115b6467456b40599e6a004c0eb81fd0e59002e5768063006a001c020805906962b2c0468ac302122afc05f800a811b0d2c56583d30656001c020808d157e1d2c4288a4f1962063c1de81cb03c2035a0c7c34b15960104003808d157e1d2c4288a4f19620f4c19596c9033e035e5608a7d242e504c744906528c101660318035000e063c0dd815300b2214c5278a4d1a72035c1138219268e0a7458e4219853a2cc206bc15300821c8c4298a4f19623d745268d3918ce29545fa801f07a60cac11880d7043104ae13580c281af0ef4391817311921f0409580d70446378a118c17311920f74131837c80b300d40c781bb02a601640ce4227853a2ce20e2c0e315b5016601a818f0376054c03180070082071402083d30656214c5278a55149a32c45fa8c671a723d7402c821984322d245938b7704d6446c061421980d60e245a5866d22b501663e09469025601641d287a30cae26ec26f8542838b23242088415057651fc0e2864302f2092411341c58822345c01781c50431089e15d87730822232401f85f30aba3e1c90c4223877a05cc464856303e351fc37641e18d0e05cc46485bb012e58cc36a81510ac6045c1ed41cb8d0e05cc46485af197a1b547ab913a8377036401a96c903390166a3488c9007e57fc159821f1a2e01620cfc8c90b7605ec07f82b32a7a09241ac8d091b5e1d0c30293a8833b014c56d418f831e0362046c0e50119063e003804104a6018c01a819d031e02fe00380e5077a010439181730ee22324195819f10a6293c658921728260d643d6840b07d20ae405f8f2520e2072c224871c833f094c46483d3166207e4552866d0f821d34af583e8833b094c005818f80a62ce2005c08d0ee2002c129849311920f4c1958adb0c22063c4298a4f14aa29346588bf518ce504c3d6822d25362d2c1c48aa6831f232420893c1057638a4a3f87ad1a2e1f8c1138d4a811b1dc4464808d031e067c00d8bf3033a51fc1fc955e833f02342db82530ee2159446484cb0abe11f41ed803f0566087a0cec8c92d7a05eca9e9184831f02342db82531192104415d8e2907b605e46cf821e81cb05cc46485650d0e16dc36c406380c6183a058c0e5033e475405841898c86308a0bfc209081d05964288e9327522954526836917ea319c1d9894682a70cc418b831f02131d2c4729346820f2bf457a8af1268e388473240e1960a2a648ea8b40811b16dc2b288c9255a1b440bc91851a2e0acc39940358c1e010401a800700c636640468107021203bc02080e1027e214c5278c771962054c302876102fe21c41ac87ff0c69054e077865f0eb612ac31a84291e220ea43e081bb0441041e6cc810702131d6c31a8ea31b660422085c1e12175041e3ad8577021502366cc875b1d46023401c810702130224219410782e2197c3ad85650ba21a0c3698d170ec206fc31a408d9d461d6c04681070212042e5f78634821336643ad803d0865041e3ad8088811b15942e885970aee0232070cea3020e03160628061877a0182062c8c90eb6306407081790189041e4648d990eb605ec11180e1020e18bc1318760820f03bc32f836b095620a478b40e191921d6c60c80a5018b345c41e883f0ac64a2a052c8c90c660dfc3a38734811b1d6c0f7823080c7031455c40358c1e2bb455c80e106563a8c003804100c60234052803506622ddc5898b3916920dbc82588531efe293c5268cd70f6e32c466696d71cf100d601a8357062e0d744298d3d0dca2954526945f17ea319c16082c3206a3c140b79121006e1d343978943072900d635286f1020e0424429836f149e29545268a5919ae32c46718a2517ea319c473933d175a372c81a93a50a12042c3f2911b1e56251c68c8b5b0d9a23e446d874d128225344b08935006a0594153410b96964a9c0a98ccd1e9e0284862410996162c5482588530dca1f9469e8a4f14aa2934a2f8cb117ea319c69c82c105864cf488d810911e2116c39741078d4a2c245988b3b10a60dbc5278a55149a29646588ce317ea319c4738bad1b96446c92890351e0a142401b915f12c2042c08382db054e0b04161874d02dd029657280a501b1054e54992a704ae3bc2052c853000e3a8c0708063011a) (q (ReplayFast.packedGroup 6 0x1eb468b82b31d2605e4319921900e60a020cfc88b20aa12dc573416f800205944288a4d18ce001c25c87e315ca1f940b78ae70f821e8c3d284e50c6a3a8ca498233013d05be0008ae5000e2b543b8816f0f821c5c0cec1c10c69055e0ab885282cb00040b28199800e36b40c4418f86ce23c495382f92091062654e874d15c902ce0598b270eae2aba0b2c0011b3215a44288a551ac2293c658859b15aa001c3788dad02ae1a940c0801b15b64544308921728260d9c0c487ad031e3a2c7218507254e2f040b29103134a27145938aaf0ce210820c7c8c90ee216dc2b2873307d2132c159872683131bc43c292a91d150606050817f9c862b6a04fd5a3013e115a0b7c851149a319c1d98a4f19622b848aa91d127162e9c20b8ae682af335c1e9813395c2042607b8108825b0eb49144007800e036205bc7450dba2fd4b7082c7251e223c1d9816f07260b32011c36710e5001e5718aed15ca008c00386dd0e8a21445278a55149a28346588bf518ce0c043f78ad515ba004480f915115b5008e5728ea305fe2b52003cae315da2b9406c800715aa33642b4874515b602dc56b400795c62bb457280070ad22b5456d86a50e8a214452791ef05fe04b47ea864b149a29546b0802302ae007453f817d0e8a1b7456c843b1c2e2a740d386c30266498a0bec00111923f5418782bb01760a647c58142825303dc90b81292425055e000864b119205ec18885bb05321b52011c0010c963f5446485b70aca03940e886d90286100c14c400787a62b8c5768ae510a629346338a5517ea293c6588a0d0ad21b743a28301000e008a05bc35f10a231ec5278a4d14b248a43118cb118ce239c0db891b1cfe4e9405b83de82a718449098c1f00be17120a1c7ad1faa51a44214133a35a270a096c74510a2293c50686dd19620c045268e9310de51641b48e57086a1492011c0f710a2295c5008a4d18ce29545fa8a4f196231dc57e8af315f20e0457d924326ca4e2c9d48eb90046066447e4119996206dc003c00715c1045e07b8b7516c2042630586ba81ef0b2c00040f187c208ec5f340e1876a494a06bc7b1006502fe799886d0c222cd2051cadd01462b6a008c677076a2232000c011000102f61588b2281732bd4b30818115e10126146804186d2185c4384007996245548e882748003183c0008049000e22c440080410eb601d603a845f1131009640088b108a215940128d89250d012606c800715721c040ce80490003000406c40b18c162cd2000c001000e1c044298a4f196205f456b40ad9a2e3de401740018002183a04ecadb15b2050c54e406582f622cc2b285d11c2a5af4904873f0d124b849ff960480a711ac02c40018002475c00340498082094c003801715ce068457295451482293c42a800b8e962b62000c0d90002001c380819d1571000606c8053000e2ae400b8701001649bc000400b80821bc40038701002e2ae402980650016012404e87ad10a6293c6588290813b22cc252404980922abc5938b4916c600d470f404981662b8442a86e5097a012456e400b80a6002c003801700a601f6429809d149900060008852801701042298771000e2ae438085cb03e63a1c3d68d170e3201f450285990e7e045c1aa800a80cb2d945a5860b0cb2214c5278cd719622784a628ead0a0217a427e92a680a712bc0034001949e000457c8aff15ea00d632c80f08017214c8e38a4f298a2be2003caed0c1e002c1958007015a00d406c8adb006e184405c860f0162214c3368a4d18ce34e4666928f2476429c69a403781420712005c007015a002c38f8035017a014c01b954510a602c45278a4d0cda0a0c65880650dd2504c06c40bd806a001c30780a110a6293c03280e301b102c608c831715862a2459886111c1101961778ac0806f0c840708ad2800f02b4020800b0eb61c7c01a80071b5604fc05880bd00ca084c01b80bf01f2308c017839101ae097c5fb40d7983204fc6d5875b1a2e308c017844d037e099425a8f010aba3bac7f34037827e007c01b40bf95da183c8548a4f149a32c46338ab901b22b6407b911b018609fc1358b0a806f02fc0b88036817f36ac3ad85c725ee05dc68b802f037e35f205ec0b119b202b401a8aed017e19b408c831715ea2e1c56140b1801601046d580ad000e23240588173017a035c39183bd03e1035e3078041000e00d400580ad016202f406b820910a6293463380d902121f8c83b410982e600e401d88c91b561d6c07d864302121eb47bf8359081e102441a814f2431042609f875b089a431c24586be81f7345c16940d78c1e02b44298a4d01b2319c5278cb1000e002c464803520ee1f8c65387ad0fad02f60b9813f0eb6174c01bc039027e1d6c00f80372702109a01bc5c70eb6308c01b814d09f102c600388c90082002c6d580ad0eb600d40588065017a51fc1fa8d170c8605e4a9e817f007e20d44169218817f083c52680be817b0194020800b015a001c01a80b10412002c0038041017a02fe429860e817b23243ad8a4f1962036492287ad1a2e21bc0bc8359081225ac20740658082019400540b198321d6c39b80b10a8a1782058c5c702f623248c593bd006e15740f79146815b183c01a8569017e2ae2031d21715b5014e05e80b115a9010e2b285b709022e6ca6540378eb6431c0c4941a8043299c444400b8c1e) (ReplayFast.packedGroup 6 0xc64021410580021d9482d8f11005e18cc0eb40438002001c03e8057008623240c4856510a6293c5268cb118ce0414189801b038606b43d6886d0c0a08dc0ebc0010eca416c788802f02f2010c4648189038a1d1c60c803f0566110a0d6c0010eca416c788802f184e33ac0bc88c907d2491486387e303820b9c06f812520ee1d82082c001000e01f402b88c90312214c5278cb1149a319c082804307a63f5466e8f7f0c0a04341ac81bf003606b41b381cb024e07143088615167623c45a081d3a3ea41da0e5c76518324914789836505660ae4017803f0a36424a0e2c8c902e6197c1cd41ad81ee2bcc57f8a9f15f6412c44a81ad23b106fe0008e290ebe5b32082c8c903121fe408281f70f5a08dc43640438eca010a0c4c001231207fa048c00115fe2a7c57d8753066501f6000800701221c0400b807d03761eb40b48fd480fb01f404880170e02001c09f8fd502dd01f60488701000e01f40c481bb90a6066665980be8313005c3d68fd5054a490203ec0010122005c02b856900f905be6e6812f8c723ccc5874091800e1d94048816f0312214c5278a4d18ee32c46338d2b0f5a04bc739842b2a5e23747dd412f90a6293c6588d2b0f5a2934633812f14b2239c66c81d5000e08443fc883f09e20a7c7dd8fe1087106260b78091000e47040c483ab00023c443b2905b005e120439e807b1a4207a462341899b9a08420b7c09119b2001c09f856910a6293c5268cb118ce04bc0b78fd5264a2c6c21c888c82df02442b48853149a319c66c8be509e104be1478b0481230f4c048812f10a6028e57680a315c104be0008091000e214c5278cb10eca12048e080a721820c4c39e8da30e621eb405f8d98814f214c04eca4f19620772048c001000e04fc2b4805710a6295c5268c671a722b5456e8a7f140229544718a4f19620f4c249871f15da2b8457188dd036e12e433a9155214e384c5e087eb19d214cc49f895d15ce168c1548091014e2a743a99024809b00042e3807f062205ec068890f003d008e000845300fe172c2cc8d7d1d961cfc996400b80020c5445885650efe17447178019133a133420f931525c24f0c6cd400781b20274003800b15c9001e0038023025e0134129870100c7018c429412f8046001c3808ad710a6293c6588ae10c16215a04ec023000e005c380809d10aa293c52a8a5912f627845fa88e715ca2b545738ad915ae16b463d835f0d3212dc30a8617025e255a02cc46b188201620b2cae115ba497456c412da9fe000204ec023009a027412980070e022154031ca4f19620ee4031409d8046001c3808851149e32c457083b918c1008e000804d1b5a0624011405380ae0002011cae5000201346d68007002e1c04096809d0d4a05940118ae710aa295452688e31ac22fd469c8ad90b5a29fc54e805315b9016692c805880470594003812d002e1c042b48855149e293463b8cb115aa29fc56d8ae715b218442c085830dca10b40338763004610da0b2c001000e0274096804d1b5a005c3808253095e21545278a55149a31dc6588bf51a722b5453f8ae70dca290456e82c5058e313492c8adb153a18442c1950700ce23f4218802396b6008a0a9ce43150d02760038017013a2b8442a80070e022b9c01a8adc82672a4c01a8a88825b000418880a1009a3d54003817f0e01013600380171faa01340a98133002e3f540964157a64a0f2a029d25900a5054e42a8007002e3f540268b8c82671d1457e8065162504b657d8b1100cb0d7c7bf404d80ca519c003930f0b9201340968c8a80cb2b9442a8007002e3f54026813302ae328c3808a4f14aa293452b8a0d18ee2b8c5fa806515aa29fc56d8a9d227a054a04ec4af000d019669c8007002e1c0403284af15ce259456e8ad5058e02720abc00710aa00040ab85c905760c3c00b8ca3149e29545268a0d17ea34e45718c2d034608540e987290fc64dac0b291b1018243ec32b89b082cb00049b581ea82af000415d830f02f6467c13c821a826701340038e11025b005c7ea8701196202fa026c04d15c903ee5b1860b1d25013600380171faa1c040268e1b013f182c8eb8ae0809b504400082bb061e001c45980171faa1c044288e93149e18143058cb110de0d64828840702820f04570833b25c20134368400d81ee2bec18091d8800f03645768ae5000e003404f8ad4801b003456b409f90a60eb45278a4d14b204b46588c6711ce4c944a4902101c20ecc98e850912ad001e5768ae5001a336404f8ea3001a001c06d87e318b64e6206dc0010f821e8c31a81c12926558438b409f98b2319cb61407391ee51f47a7400d81b20034576402b86b23dfa006c16515aa001c378800d02ae00ac4298a4f149a31dc6588c6701c241dc56d861122a2504c90b858106ce141c95387eb031d00ae000800710a6293463390770fc600ac1c78069810211a2015c001119200ac22a80fb0e221644614402b8002345c765402990a6335c099400d801a0664000400d8002001c0b28ad510a2293c5268cb118ce05bc56e80731d462b6c8a88ccd01b600343e0802b0052027ca498634801b000468b8635001a524cad184570a2614643d1806906d5036e825801115ce067c25b87ed040501ce0b28ad510a229340b78add1192319c5278cb1000e124c12980db0aca2b6c8a8904b199a067c3f1822d0886))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c58d812b1615060e5828aef024b09fc1b880c28123003400a8fd500220244032c12500ca052e5838751162102462be800d002a3f544288e93149e29345068cb118ce21bc6e3814b15f6024436f86a50415052e00680151faa21445278cb110de3a4c9928183163502465828aef15f62be49cc8fbb2df6187c3f68c42801b067c1e980151faa0044003871f03a63e6c6e48851149e29345068cb118ce0034437836906ce07fc04881fd0c2218540708b1d1662083447840c78002232418881b302f60acc15c8747081200fc0a5865f018e0dac03d95e4812300541e9801103a63e6c428819f1b9207cc0fe860b0122054a0fec011002a067c0e983d31f3621445278cb1141a00340ff81fd1b9107fe0768fb483fb00547ea8851149e32c44378a0d0022060c56c8ae3087658420fdc8c91b4a0ea42b185110dae05cc92241f39f3606046cc41d38002001c3b3830f033e00547ea801103a6214c7bf8a4f06b232c466e81f303ef54943a8855883a700040038767061e067c00a8fd5002221445278cb110de0d640e981f39192086cb668337003a05ccada86a083a73f541db8e92833f00440cf8f9b1d460f4c00a8fd510a23a4c5278a4d0c2e18545068cb118ce0034437836711e215a457680e103a62b9a0cfc00700220cf20c1c0151faa2b9c571836710a229346338a4f141a043436f820b1be247440c188f123ea067a006cfd519ba21bc0868aff15f61b7c6f8800c824b2bc43a88afa80c72bfc9898afa802b049400a8063002e13c466c8c5918ce128a0ebcaf115e6493457d40638ad204940318014824b000400a87850022001c38f8293024a07cc3d687c51eda309c0eb81f71f3621545278a4d1962504c0f541f7800248f40dd41f3824a001c14980150f0a004438f81d7021e3e6c42a8a4f149a31dc0f9828303d62c7c9268b4683e72d04076916a83d72c745a081fb1661075e008800701963e6c0928293002a1e144288a4d15da0586003871f02af0a0c56e4141968a2c8c0fd8b6a824b001c00a80110ad204943d681f51f3608dc7494125802a001c2b48011024a3e6c56d861110a2293c63b8550812303dc5278cb10022184430b8615163a2d045798b3701222a9209fcb4102c22cd2058c611016104963fc87670576357ca0491751f8d02460db8070802b000438087850022001c04880151f3621445278cb11d46055c6cc81410f5a3db4437863306b204945768325020204fc98b81ab8cae506a092c0010c6605dc03d812505e21804b6e8c16828336640038015002205020abc70103aa044c6954015800e00443b38d990029046e3b3801481231c043c28d991d46046c0ab87ad1eda02440088f9b10aa293c658886d0c0a2bb4008810110aa0f4c09f86570146232437d41579b320044003811b02831fe43d187a5231a19943a0413f802221545268ad518ce29546b080070e3e223474d90a715b22a7453f83b5217a370208dc0011b3200440038ea3061e1d9c15d9175184e043c3e3811b003a540c9f290d9182e13b40ae411b8002214c15d83d30e0206cc051410f8ff2093a065d18900010246a1f800080fb3f5418c81ba8087090c000402b858e321a012c0010c6a06e494f4011800e1d9403e85650086004400b8801116211440128d89173607dc42281ab25c20cfc13493c3079205046d4839a8023010c09f8001000e1d94087802b008601f411080cb064a214c5278a4d18ce00440488e73073a10ac5ce81d701bd02466588fd50122055cafe40118002010c003802b0196043c192807d04421d946cc8011073a18d2065c00700fa010c0878221005633643b2811d0196046c0f0d05b0001032e000807d0ba2001c08e8043021e088401585650eca07847888e73218e165c017842b038218d4065860501bf214c5278c7719621604aee40cb800205dca2e86d303d20af44208c1927ea037c06582e3024907a601e80390bc1078666c811b8022046cafe8a6514be2bb466b8c6724760d8a008cfd510a63dfc5278dc7196221b40088e6a827f1eb409f41ad800215942e890c9062a006498a84cd0a360bf2087c10f0f5a010c09fc3b91efd043e000802b0086001c196810f1faa214c7bf8a4f1b8e32c4afe813f02e30f2c30883a2827f010c0158d9900222bb2064c0010aca1d942e88315003238bc9f284b308f60784a2e80c8821f01f42b280070eca043c15b87f90f4a4364820402b8002010c03e8007027e07a40f5802b06ca05c400d832502ea113c16b82fc82e300040b8826d04de4dd20b8c00113760fdc017402b8002001c03e804303d207ac09f8fd519b2052400d81750b2200ac1fe41498aca1d940f788410fc630640b8814903e618140d641f38002170c6be86d3037a195c0f99374829300040b885c313760fdc369802f0cae052475e81f386b207c66058aec83df000403f876510d60af46d98d7c83d73a8c11087f90aca1d942e184470f8a41042bb84ef295907a60038b9b1d46316c83b87e30271078660c94b9007d04863b287f90241075e1e5861116822bcc9998b3083871d8432f871a80233dfc0868853149e29346338a251962070c992836716162c240088203214e1fb411283428387319c5778af315ea2bec78296fb199a3e8208dc3cb0c22046c5a041ad9a962bb20b6c5c30aca4b1463786db02da1782021c07d000e) (ReplayFast.packedGroup 6 0x35aa010c0d90002001c03a8021009202447eb8aed0142015c16780b30173213c5268d391c862ce45989347163902460008049004201d4464800705ea3f5c576805702f6007c059808380fa4e742068359184e0e9c31585631bc654a203ec001059e0acc15c807d0ec2031c3e8836a80fb196c14040498002008403a8dad01222bb45728ae30e8a01249e080830f5a01f2024c745020e213c5278a55149a32c45fa8c670091020e15d88c90aca38a43bf85c30106036caaf8cf50da207a440c4091800236b415d80751192001c17a80b915da02f406785650efe024440740db8002309c6b896cd2b6a0a6c9f940cf800201d46d680b9017a001c57682bb0042232417a930f003a213c05d8a4f14aa28346588bf510de0d64b66833702e656d41e88cf10536085415781a319461c14aa940bd80020aec46487ad2782007405d817d0cbe050a05cc0011b5a0aec01080751192001c17a8057059e467c10d83a706b2309c317856306d6195c32f814303e102465278a4d1962319c43783590121008600080751192001c17a80211fae2bb402b85bb02f6007c04bc0cf012e03fc159840f081a0d6461383a70c5636ba057cab706122a62048c8452682101a010c00100ea001c17a8dad1b322bb42b48adb00424c3c0eb884f149e29545268cb117ea319c0208ae5051a2b8a010c611057623242b28e2901ca4f040a187e30042352c32b83a70b7a435203ec84f149e29545268cb117ea319c43694130c2e2bcc59b828d167101d600083d3000e01f403a8fd715da015c057800100fa01d405c86f1000e3f5c02b80b3109e293c6588ae114ae280457680a107a62b545268c6723a2455457283b3271643ac2b784b90fc63a8c06d8090817300040038aed1fae015c059884f149a319c5728a5517ea293c56a811915c501d6000807d03da36b403a8aed0002015c987884f01722b8203ac07515a902e600080f7149a319c572938b07a6001c050805701720ecc8e888fd12ea0c2a057c0b3109e293469c80a9017a2d8a054ccd7021102465278a4d18ce32c48aa91d10152198c3339645012102a65268c670152222430d91a480fb00041e9800700fa3f5c05080570166213c5768ae1034a3662048c86d031e21c203ec00115aa36b403a80a100ae36649878e43083101d600081cd15da293c52a8a4d17ea319c5708cb122aa47445728ae327161282031c7711e3d00ee2ad87fd1081005616382c50b0640342c080af086a06440da401180021d6c032806324824bf40e08d170faa3b62006c8c90311001e06c8007001a004401588010eb600544588074802b0044380801502dd00ae00087ad065a05a445882f6802300ac00a801110a6293c658803b02e221b201dc007001a00ac00880150f5a39cc215823701bd0046000800d002200ac03e80068057000400680070eb607846d5802f010200ac6e6800110de0d64234402b8002001c0068dab0eb60784017808101f23a8c00a87ad218e07045ce8cd910a6293c526897b18ce11a4576816115aa0d6483b87b70b6232c40614015801a0044003801500ca0384015809100d200ec3d68853149e32c4a0980e7963a1d5c552403b8002001c008800d0eb600ac97e8063002a024403280690e2a1d7401d8039173a56240f2873b10a61f8c5268c6720ed027e55b8757165d01a600080691a2e05e4464838f0eb607843b092fd013e019400f80c7038a1d1c01f82b308160e9c1cd865710a62934633888d01cd02460008007002200343ad802b25fa018c1e9871f10a6293c63b8091016206ec09f87ad2d1503860008007001a00443ad802b25fa018c07040e780021d6c97e806315d901a63ad87152b4601a2031c00100ca1d6c459806281c303dc0008851149a319c5278cb10056001c0068065002200541e9809101ce02fc749886f1e66232430b86110c2a0d6459d8b1d16822bcc55280e106ce01c40618a8723ea0c440bd8d971115039e00080070022003404888510eb600ac97e83d30e3e1eb438a842b01ce1d740938237173a3a2c5a0827b1661039e42880b11d1604fa04fc0650eb6192c6d281fb00d212ac0738d16812300ac0038011001a000403ec75b25fa18d2034c75b0e2a0784464875d0cbe05cc0e18cc1005d0196000875b02b1018e27b81e5007217fc19d8c9680570004006802b000d011e000802b9b56309c3ad81e100d200ba00ac75b03c20db486c81b0801b00440328f9b013e01940088f9b00fa003438080151faa21447498a4f0c2e18545068cb110de371c023932506ce2c1c5888aa111ea4c4c7d881a7085e00ac46a40478002005403e8fd500223e6c4288a4f196221bc6e38359141a00343808e930c2a185c5778af115f62a7c03183711f62068c0d388f5085e2354643804700964dd466d8a8080cb01f400a8fd500220194048809f80fa0054008885101fa293a048c007045e003203ec091001a1c0400a807d000d00c67cd8855149e283452b8923149a34e4b088a9d14fe2b645718add085e225492c81a7006102460088007001a032c7cd8701002a3f5404f8e92801b0054008800d0122322c07ecfd5141a32c44378dc701fa0d7c5838b1116121b7c6ec40fd95f61b7c07e4091801a00547ea801100ca15a4048800d002a3f5400880070e3e21447498a4f149a185c6588c6710de371c0c1932506ce)) (q (ReplayFast.packedGroup 6 0x1dfc18a8019262a002c48780070656015c00f8053002a2e6c08593e504820f3c1ac85fb14ca297c46e89dd18ce2b74570888d214e333494783d51a69005600a864d19b9015e000890f109e293c65881dd00a7000400381470c6a012611e923725ca1f14145401f869a000200ad5250e8a0de2005c001000e1c3406c800100160c4400385f706f60bb4377945d089633e4b3d83d301421f540298e730166005400f817b119254f420483bd01fe02e4576401f909e293c66b8048802b000400580070dde18d2008cc77196204a2005c0d90002001c008870d062259ec1bd80a100a6007c7cd800b02f623240d9953d08122b6c1de80ff1c8601f2008c0d90002001c1bd831104360044b3d809315b6028400581f70a724c3c00a80571faa337407688d314bd015e000800706f613c408788d30f5a297ca0940158002001c1bd8093014259ec188821b0022002c98780e10c69002e4278a4f19ae32c450683d3000e0cac00a800b0093390c05e8b40802b03dc66e85fb2a4a1564086958f0dbe0c046fc91d88023000415d837b194a0efc459964280170004003837b028e0252003c00700220d140038011172600040058f23038e005438087731a6603646118b970f5a3bd4215835915b61844895400b8022001c5c9800b20ae036400a8017018e0122005c0010022036400a8701002e002c7ea890f025e299452f8a6913a227744c98a0100ae1c7c5cd80150e02036405888dd0bd62b742cf813115c2023c56d40578022005438080d91faa1934097404980220122026cb390e8a2cda008c007012e3f5c06c8001012e02ec56d8057002a01340508701002202cc72140bb8002013400382f51ea9013606c8097009a005456d80530e023e6c00b83d90d2101360008057009a000404b801500ae3e6c3808ae10c16213c5278cb1073e337204bc0011b5a005405d8ae30e02036404b8adb0c22005c18c85c91faa4eaa05dc00115c6005438080d9012e2b6c308801711660aec7ea8cdd015229943a1874513a22b9490982a51002016c1b285170a1502a60cc884e812f00046d680cb002a001c17a801719462b9406c8ae30e8a3f54048c001003a4d44707408381222c22020caa506122a1a010c62f0cb61374255401d9eea213a00ac001000e0bd401080151726481c003801500422bb400e808317260d1406c80c700ee529482b80410235020e000800717260d1403b876701b20bd40fa80c7240e03f453893990fc6079a03bc0010ece4de40648f6d035900760008007002a03645768cd9172600840ea801d00ee237406f83ed1f760cb453887ad196234aa03bc001003a001c5c980d9068a0bd4b64920700ee1f8c3fc8fd5020d01de0008767116e3a54a2e807706ea560a03bc76700ee211441e82b703ea0bf203bc21d0acd0076000800717261d9c06c834505ea2e6c48790c90032237408593e5262a3eec11f8a71196234ac10887ad0eb100560008021000e0bd404b80151fae015c00e82cf02f601dc3ad81e1073a020c4018c190152158c3ea900b1ce60dac225814d28ba08aa054c00102f64a3401781cf00f608aa041c75b1192020c2b187d51079020e000875b1b8501de0008097000e00547eb8057003a0b3c0bd88c9003e2bb406c80a105ea3e6c0208082803b000400a80071fae015c00f8aed01b2008417a809707a62b8400e832702ce01dc42787431f3607841ce8d17005e39cc6da844b28ba1f24068876f271901de05180d8803b011c1e98f9b109e02a475140158002025c010800705ea1d9c15d80151192046406c8077003a02ec42288471832036c8c4851d02e604046d740778002019413e88c9037e4f04714818906b2309c28e87e3183221bc03b81c48233000446482bb0ece024c167919f0436309c2b185172abe30640a7836a802b0084032801501b22b8c570833d15b6186c08c8cdd10da1eb4087411994ca335c10341079116352c53981f71ac503b60768b7480ef352483b4015800200840328097000e0bd42498057020e098400a87f900ed00560038ae101b22b6c30d8ae31faa33745328a6913a2280456a8ae714fe1b7c00a8f8280ef1d9c08c807708f6256203bc00105761d9c8ba8c2701c23efc82084b1040a210417980771ed9046600082bb0ece45d461380652a06042c98a84b321b200fc017816b1a52046423d87a508ba20c42664119899620c43ac410781c235f204bc001000e0bd40838fd715da015c00f80d9023223240bd85bb012d0466000800700420bd408c875b073a2e7208cc001000e041c57080d91fae015c57683d31f36213c0548d98820f041c01040ed97062cbc0768bf8820f001c17a8b9d01c33f6400040cfa0f202fa020c0210e3e075c4278a4f149a32c402092b716622c7459b81eb04d606dc06140bda56e02de0848b348043001c17a80211726336457680bd019e04b44078ad515ca2b745718adb149e295452686dd183e28344f28c671a7202da067c0cf0001037e0008007019f0d144878b92817b000400380d9068a2e4c17a80bd0b76033c3b981c71fda416c11482f318461eb41ac839902ee06ac60540cf800e2e4c1a280d9018e5294407815515b5031e4878000817b0364b6480bd0002001cb64834517261dcc86492fd173902f61dc8ae515c60edc3a295da81230c145524075951e0c1c588404981fa) (ReplayFast.packedGroup 6 0x364000800b000e007c00b87011faa008401b88cf013a02c405f80a9019e06ec52f874305ea2e4c46e899302b600642f5931501a64c8c81792e5007e1114a2d8477040209c204ec001003e005c7ea800b0e02031c5c98f7f10a60d6452793751962068c7998137155622545b240378042007c00b8fd50e0243fc2b480ce8043000400f80171faa002c3808015018e2e4ca33944f1c363dfc07d8a4f0c160d645068b6126424dd200acfd515b60054054401f81b22bb40008021000e007c047800b014200dc3a180b3014e2e4c97e8853149e025431a4037800e007c0508037013a05fc053c00100fe36ac9728468813b00dc003801f011e002c5c98851149a319c0c0856900f636ecb34407b800203ac7678d7c806f0004003801f006e01ec0ce90c680f700043e08d17070a03a403d932d1ff500de0108007003e023c00580a11b3202743528ea3109e29346338ad700922b9c01b924b15c901ae5a4928f014d00de4278a4f14aa2fd46588a4d0762029c0358305006d029e6338b4916722ddc6668fa10f6e5b5201bc3b1075e213c5278a5911ce29545fa8cb1149a029c99f8037163e4f2c5a58e9b0b5a19e2053cb1d16624814a988d2e813b3664003884f149a012474c408f80020c54096408780021f048e284bf0fbd01ce552874d167100de666807303c5008600080070016007c01090c91726008c01b407795561d345b14021809200043b88f1120b64b9401780e900f64cb4991401f81b22bb4043800b003e01dc7cd8b9310a229346338a5517ea293c65880210142001c047823727523a4c66e83590f5a096404e87f90b9e0d441d3923b1cb6390c598409d814202747218b36813b002c0508e431612017659c91a700b9023e7cd800b172621445278cb1000e023c6cc809c810f0004005801f00ee3e6c5c98851149e32c45068021000e01fc04380010c0a26ec66e8383281a08d42fe40878002171c03f80070b3235f421590d108461164974961080ef008400f80a7010e2bb40058b93015608dc03b8e628157002c5c99467289e020c5278a55149a386c5fa8c6715c6002c5c993a904b22b5c8d3837304ea2b92043c01f0016029c04380ab15d9021e000807f003e002c01085650ba2001c3b281ef088e02e44dd863f281a56ac1108841108e06f47ea8c190d961adc0a4808727ea0e9c0a840b9800201fc1fb92e52b565b7414b40ab9726513c5268c67000e35f4a39866d0289020ea338611079618545528b3701062ce49ee8aa905b9029e010801f15da002c5c98853149e32c4751807d023a02744368cdd0f5a088204ec00b1726214c5278a4d19622834352800700923f547bf809d04ce2b8a04ecfd500aa2b8c0058ad72df602666338ae715ba025e6668f051f4101f65c98853149e32c4003807d011f012466e407d81ee519c5c98853149e28345268c6714aa2fd46588cd7000e0cac0248ae31faa328c56d8df1003a0c0431291d915ca2b9c3f786cc80ef1eb41108fd480af2a943a98b368043007c00580a1000e07540108f9b00ae01dc0548e430f5a3f540478b4080ef015c00f80211f36002c0ea8007109e293c658807710ca21b466e87ad054501de5768001003e0084022800b00ae2e4c7cd884f149a34e40ea800715b201dc6ee835926ea5b741a783cf13c6555c7e140778c165b241588b6280af007c0058ea31726014c053402195da002c0ea801f00422e4c02b80770eca06ec3d6811f1fa901de050946702fd01761b9827480af002c5c98493000e0cac02b871f0ad20fec4298a4f149a295c4f08c671a722804244813b050e339c57081a915b9015e0058b930142513c5278a4d14ae32c46338d39140215a41fd8489050e221c5708add1e662b8c30581a52df615ca010c00b03aa007c7518b930042044c4298a4f19620f92010cb9328ce00840298fd527222b82010c84f149e29346338a5517ea32c45848aa5166e020c59a8b391eb22aa49ee805d00fa09d200fc0d90042007c82b8056809b09fc061401f803e008402b80010efe15942e88019099a10ac03b890f009a18442c08c77149e203a04ad2b715b5007e0008021062a028400f809516ea2dac597860b0ea2576c721835922ba2d0204ac01f20ae007c01080950016075405080070152024c72187ad011f0a8c047409580020c548ae835920ae2194aed401f80422bb4000800b121e124c02b801f15c61d14a168b9b15c2197404a8fd5298a48d457389db14e213541818adc812b1e1432e818501322b5a02bc0a11c86007a010c0d900ae008457690570002001c0248fd5121e1a940f6800b003a213c5278a4d141a32c46338d3919ba366402a809516222dbc5928b471e0a0dc42338fa0812b03dc311801d021a3b8c0554055966e11cc10540218002001c02b831500321dfc03b85d126f24c5401780951b32040c010863500aa06e406682eb00b60d6457680011faa1dfc00c85d10aca13342158077121e025c02685851a0621ba04bc07719461dfc00c85d10aca13342158e2f08c2213c5278a0d0e062db4a998c64812b00043bf831500324c549bc802f00ee36640a380210205015e02b80c700a6415c049c09d109d012631a8001028e0122047d30f109e293c5268c6714aa2fd46588b09166e2c7459a894516725bec33a91c31eb24da480f807d9886065202bcaed0002))) (q (q (ReplayFast.packedGroup 6 0x2df454c83ff17062d4431195070afe31345e0927b174d017602c80151d4601f202cc01500263a8c1e980e30016001c1958041168207e459c4035802a002c17280351621013e009801500160f4c022cfd715c600d642a8a4f141a32c46518fd5002a001c1958e1b003a0c046f8810d0215004e3c28015001601640098053008a213c0138035149e29345438b3716722a9459883d323de008404d4045801600545a08ab716ea2df454c80af16a218446a98e3305421b7421e843500ce017c5278a55149a49e450688e317ea34e4382927d24b231040ed8ba6806b002c003832b109e009c52a8a4d150e2d0459b894516722cc45fa8c671a725b8401a401380b21e1400a800b00260b94a278a4f14aa29345fa8c671b32008470d93a904b2009c5848b4100ba2cda010c08322c9004e00a8e53000e02f400a878500b20f4c6cc806f04b6232401080230016293c52a8a4d14ae32c45fa8c67124621b443887ad04b2004c07285650b6e51a401f81430db20d4c2ab8403009d004e00a878500b20f4c037800b008a009c0a982fb00822d0459b8b39154a2c74093902100262f4c80f406f909e009c66b80b7168100866cc83d30016181430880b10c16185430b8a8700822d0459b8b39154a2324a2781d1149e2c74506802080b3001c3c2800b002a006c03782e5289e293c52a8a4d1962238c6b08bf518ce34e42b48ea300fe023c07986a5064a035c302861500b203dc084c7c50231016602c903505ba5bec5a39347164901660058ab715322d4402c8b2e8207469c13a40f78b8615946be937728d2208c2a340f380fe005400582e5289e293c52b8a01149a319c52a8bf513c2001c0798e1b275212441ac849716ea2dac36e841a81e728343058617168a2d845558b6b1e0a44f413a40d7802a002c17280071c364ea43d6835925ba0f3cb6e80fc80df002c00a80071fae15a42b680a128d201bc70d87ad26ee35f2037c007004615b4050803f28d23a8c302860b15c22324037804505f60d4c8a787c702b9028605e8145077a066a04ac10915d900ce55b81091555008689e8070802b00840198007012a1c040d08014804f1844003832b109e0044aed8e8b149e0dcc1b88c7719622784909886d0a0e009c46d89c1125a47b420980d6812b005c019401980322dd2019c03319463f54050802103da002c1a28d131d26293c5068c77196221bc5718095021a361418080199c1e006484c403381420084079878503da001c04a80490016213c5278a5517ea27846588c77149a001c195807f0c22484c90b808f02a64cfc1b8858110da017c2838bfb254e009c46d8005266a46fc4e0892d006614c409a40f38b361e14050802103da002c0298d13149e295463b8cb113c22fd404a8611242e21b412c92b70022484c2c0933f00be141c95385c511ea191c8df86f7086a064c4d384710e562b9204ac00b150e2c245a08b37012a2ce2071cca31faa001c195884f003a293c5068cb1144a33743128623010902860108adb07a60094008c84f149e32c4308801110d90096005803700490216085830104962db45ba8b6f2a660212011c3bb04760532008c611000e0cac42795db1d16293c12c850700210086010870100f2008c0f6800b0142328c1a28d131d26293c5268a0d19622b8c06ec6170c2a1c141808113031a2592050c017004301e401181ed0042328c00583451a263a4c5278a0d196221bc0868ae31be20c043828113030e35f2010c78500f215a40f6800b1d4601fc1a28d13149a0084047409181222b8a03cc007017a00dc03c40759946002c5ba8b6f2a6601d406e40239faa005c0114095860e06ba011c00b012a008c1a2407f909e29545268bf518ce34e403f40959d463f543c281ed10a229545268bf518ce34e42b48023011e01fc010c02115d9023e5a4828316f901fe005800706562c6c5418b1116162c4c8108035a6d20452011cfd5000e040c0a7816702b100860d78ae2803f056c0aa4019831a044a005c0d9000e007c0d0801f001600640478b930e0202844298a4f012a00840038019011e007c03f802309ee233c6d5938101fd008e00c800b003e005c0478b930042214c3808ae700462d2401a8b6280470064011808f0016007c5c9802110a6293469c81650e010086005801f0032023c5c987010ad20084015c02b0375008600c801f0ad2002c0478b930e02028401080e300e501c607b8070800303cc000407980f200020b8cd33000105be765800082d709cc0004169848e00020aec15d0001059e7a6800082c334b4000415b88f200020acc4c900010556234800082a30cec000414f942e00020a6d1d3000105269968000828f33ac00041459bda000209dc4bf000104c66528000825f1f2c000412dabe60002095ccc50001047697e800082370cb4000404f809e000208cc5930001044e07b9640821f3b3c000410b81ee4762083c3330001040e1b0800082033cb400040ffab56000207ec329000103ee07b946081db4b9400040dfa5ce000206dc0f71205034e78e800081a3349400040818102000203fc07f0001033e5d78000819b0bc400040c985da0002063c383000102fe1c28000817b0dec00040bb85d2000205cc2e7000102ae0e480008153070400040a7838e000204ec1b9000100de18780008043007c38085690301006600f80070342) (ReplayFast.packedGroup 6 0x13c57640558006017400a404f80aa0054001801f00ba36644288a4d18ce293c6588ad715ce001456e8f0515b64cfc666804e80bb002c003875b008a36ac0f0832501da00bc04080c880ab011c00f80150006002c02a810500d101560238d9907a6028c4284047802a011c001401f800600540038055003e0db43ad81610ff219944708087098e1cea00fc003002a001c3ad87c1025e020400f4059817e02040b4405580060054003801d80ca0db43ad87c10ff2199447081d90f461cec7bb8b9f07e500663089217282602342c040158032007400a805515da2144527857d149a34e46338cb115ae01ac5738851149a319c0028a4f19624cfc52a8bf50dca492c3f783b1009d015600e800b003221445278cb118ee000c003804b0091005600e801515d9013e47e8ba716b63a4c7bf86230d2900566cc8851149a319c5278cb118ee000c3788611242e504c12c8037267e16042838015254d012e90b83591cba05a200ecadb0832007456e8aed10a2293463396690cda3a8a016c02d0156037a022c0a70ee605c47338d170083020407f401d803221445268d3918ce293c4f08003000e058420c807b0f82002c0038b3916822a1c5848b31206a49440248007065631a4a2292470cda1f8c045900f2071006600e8019000e0f4c024803790a2293c6588c77000e0cac30892171c863a4c2c09065006b141c07d402799ae025200cc019003b2bb457280070006034c1e98851149a319c52a8bf50656119200ccadb0006001c069807a802729346338a5517ea002c003832b15322a442028a92800b0ebc811400381b2001438080030016001c00b81a124de3f546898345149e29347498a0d1962182c09b8b65020e1b7c19281ed01b9004603081ca800b00440098fd5006a213c00e8a4f149a32c46338cdd021a001430a83cb0c220dc45a08b3b002b09fc478400580263f540058035003a213c5278cb119ba04345068a4d18ce29546b08a250022001c195800505ca006435280550c4600541b88bc111e227144a689b71b3200dc0ff80450016009c0208fb123be0b2405a40379b32004c7ea800b000600d44278a4f141a32c466e801d00321a9402a8623021a001c1958011000a00541b888f105ca006c01b8ab716ea2d445c18fb5190e4c4c215818d01b64a0402588ac808b2dbc04b8b468083002c003832b055a009c36f879b182a062c6ea402795262ac416f8b288033004c01a8092800b004c01a884f149e32c466e8fd5003a283451281ed000a1a9402a8623021a36640138371006e2dd45c186df003100de7ea801d109e293c658837101322932002c10d1faa0e5c1eb952526261b7c12a8df111e2044c4db80050316085a00acaa11622005458a403580260044005803505ca2144527832515c6041c573403580263f5400880031d4600d419e87670016001c5cd85c30aca0d1468984471d26293c3028cb1027235f44378803013a077c1ac816d09e603341a4881d010200bc2c8851e806b3a8c0098fd50022213c00e8a4f149a32c46338cdd1e66185c5b28b0f024a2daa013c01115ad004e009878500a6009c56d40338ff2170c6be84b306190086003800b0eca047c19281088027004475180030ad21e1438f800b09e2344c0ab8a4c8023001c19583d30026213c5278a0d196200847ea8cdd003a043401980350022185459b8b3b002a2a9201ac00b00260084019801b00063f5400e884f149e32c466e810d0c0a283452a88e307a6001c19580350d4a1d2402a86230216094412a81cb055a2a3c5568fd3164900d60098021012500ce0018fd5003a213c5278cb119ba043400380bd07a60cac3b3803715b6038400886230216091499180ef0cf6306439b81630e721214678814c8043000c009884f149a1c7c0038785004201240138b4105062cc2018c0cf096657fa010c02100061fe43c2800b0026213c52a88e3149e32c41e980071b3247040378027163a1a940208b41150e2a9401887ad1eda007443680f90c2a0c8c0384031817a173c9bb80f080431e140098adb004e0092009c007017a0f4c001832b00263f5406580210d4a00342b4884f003a293c6588cdd021a3a8c30a810b048a00c402d80cd01920564b6e88c9017a1ac4355814d183200241dd83ef06ca2542018cfd5001600744278a4f196233740868fd700622b9a010c0030026032c7ea83d3000e0cac427801d149e335c5068cb119ba04347518f330c2a00cc08b8b65002b01b40854013800e02f4001871f00161e143fc8023074a032c7eb8851149e2934658856900261eb43e28f6d0232020406681591d464e04792830d1e660f341f883530281004e1d2816b26ee57fc0ac808107cd000e00180171faa00540058ca300260f4c19280908027005400580448007004c7ea801500160164001803507a657040108e1a806b017402c400380b2004c6518fd5002a002c003832b0afa013c1728075006a215470d8f7f1c1e293c52a8a4d0c2a185c1ac8371034628345128bf518ce23c447a80cd0e06267c02d805f156e2df454c8b83034e541c15a80d50006012c66d843e80bf040c13f8b7680bb004c6518fd5000e0cac427801d149e28346588a2519ba185430b808480b3004c6518fd5002a002c751805905ca00d442a8e1b003a0dc452a8a4d14ae04345fa8d391246366402e8b41156e)) (q (ReplayFast.packedGroup 6 0x160401d92168033002c0078fd700220024006871f037602c442987ad149e04fc7398c771d01005e0018743001a00240f08f11005e0044005800f0036001c6cc803701d209840184013801a003c0048007003a010a008c00d001e002400187430016001c6d5803901da032402e8324801b003c004800b000e0034380926f0342005c172801e801b003c001800b15da004c7ea800d00ae00441728f7f10a63724526810d0c2236646338ad704ce0dc45a38b6f000a078a008c00f0006003402b800b0012004c7ea8f9b0036001c7eb93911b92184400880190005003600780031f36002c00d8009000e0034192802102ea113c076859101910086751800f001600341728013003f000c6e4860b00332d843a98aaa801b003c0018aed1f36002c00483d3001a3f5c0148ea28027003c001801300ae002c7eb80148027003c0018f9b00122bb4005801b000e3a8c7eb803300520f4c0ea8020801f003c00480030e86029c611800702361f5407f8045001658d405f816103c2004ca7b93228027001c00780d30012046c3d6800b2152293c63b80a70faa03fc02d804515b64a0c016400f8012002c003800f0e0249bc0d080171faa0d140dd8009045e003e00780130032007c7ea800b068a42a46e48f7f149e293430883cb0c2e0dc46588c671682013459d401f8026003c0058345002a2b6a00cc0531faa004c005800f068a42a47bf8a4f149a32c46cc8adb15ae0dc404c8aec8027004c82b80028027001c004800f15b602f41e981bf0026184400c8cdd14be2bb40918ae080331844003832b09e200a457081230cba273452f89fb0d5e0c74909921705aa21b2009c025001f000c03c8ea30026003c0a58019003e0c1c6e4401f8006002c5478751150900662b48018801f004c03c800b068a003c6e440139d460024009833c8033002c03c80090e3e000c3c284f1215229341418ae30ea22c7a009c60b0c0a01e400480030e86002c0038569001e2b842e185651afa04e4223809d03be200c279834902da207413b8041005d003e09080098006001c004800f0e02004c198874d0e9608e418f80450672006430381a1065d004e003800f0e02000c0058013002e007c01180730002184474890a88047004c001801f0016003c7eb80b30e0200243a1803904a605a403b885306b2182c65a401f801e000c00b80b3000e00243a1800b017a04c41df84af1166053400f9635019a052408084c11dfe0acc0608f130a69007e005800704a63c6c0234013801e1c0400986110012001c069800b007d0066004800701a6002c1a280a7003e4bfc0664013800e00240228ada801f0364007802700121bc4001800b00460b940598073220a00f430880430026214c6ee8a4f149a0dcc63b8cb118ce0062009c0130005010e00187430016001c09d87c11e22018c076802f064a051a01ec00f0046009c003800300e602cc00582e5001201244298a4f18ee00b401e80cd02921ac4074867b1a2e018a01ec01f015218d2016c00b000e0124001874300b658d401686b1066a1c62016c0bb003d008e00780270012002c0168023007a184401fc3452152373c527805b1962275c0b4403d8006057c59c402d8012009c00187430112008e00480a700061d0c00f80cd0e32016c215800f004e002c8548a4f18ee161456d401f80061d0c00380c7017e02b2009cc5316f9003e01380030012001c0698023005a01cc308800f003e0f4c19588531b9e293c009806718ee32c42c08871007700d4436402d800e02f40058061005a010c31a402d82f20292011c009004e003c001800701a601cc059801f07a60cac03b88530c36293c63b8cb110e221b412c87ad00c6008c2c085070251008e00380bd00460524066867b01564c8a011c007017a002cb1a80230d620342011c0030e86016c05c90ef0b11003e0018009000e034c05980bd0e86008c09d80eb0f823c440878063005e051c050800f007e033c1f7803a804f009c01680090006002c003804505ca02cc882856904a601dc4298ea30c16121c67781328073020468b812a805b002400187430016001c02c812e804f0024001800b000e0f4c06980b304a601dc7518fd7004e214a00ac853149e32c463b8003000e1e140248611256e160490b9413032e141c37e941680131a4c001c0d90012002c00a8345005a1c040018855149e31dc01c816900b6484c56d4039802a00b400383590342005438080b12bb500b601e8009000e000c022804f000e000c00a800b064a00b4380816901fa020405480390d620f1c02840398e020d3c1a8824100a200e407a404f8006001c07684550faa05ba01ec017002900260038015077e053409880bd0006002c00b84af11660024b1a8149019a040477f84c1113e00f4159953d0a6a1b0410f8d170975002600a88b3002e001c1df814d02621c04001800b008e044409e8f1b1a2e002407a8151052a09040968100808f02f4205953d0572130406680811f99005600a80d8806f002c0628006802b0054001801f00160d1200fc0070016034c7eb401580aa011c027801f10a2000c00a8a4d18ce293c6588c770de200dc16c80191682184474985810f5a1c2200cc05f00322cea01bc03716110156023805480bf09fc0618b5b2da9011e02383d3009e00dc56d405d800e02f43ad8dab03c200bc0408154809f) (q (ReplayFast.packedGroup 3 0x44006800f0012002c0038fd700021c040d0802a8003005c00980190016003c7eb800d10a6293c63b8cb10096004c001800f013e002c7eb8019002e00544298a4d18ce293c6588011000e36640008ad706b22b9c99f886f000a1edc0f18adc802f004c00c800b001e3f5c0088009001a001c19583d310a6293c63b8cb1002e00dc30892b72426504c2c0921700ce00d200cc011001e039c0014017800e0034004926f07a6004400187430026047400c86348027005c009800d1e22001c0768011001e002c000401780061d0c00681e11e2200bc07c83d3002e0044005800f1fae001c1958853149e31dc6588adb0c22) (ReplayFast.packedGroup 0 0x60f01b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2837 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,Z3762,Z978,Z978⟩,Z1629,(R u105 Z2320 105)⟩,⟨⟨Z466,(R (R Z3209 u122 122) u125 125),Z466,Z466⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2412⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1391,Z4087,Z1391,Z1391⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨(R Z789 u72 72),Z3598,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1511,Z4160,Z1511,Z1511⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2693⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2889 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3793,Z1004,Z1004⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z527,(R (R Z3263 u123 123) u125 125),Z527,Z527⟩,⟨Z1164,Z4035,Z1164,Z1164⟩,(R Z1824 u44 44),Z2433⟩,⟨⟨(R u70 Z677 70),Z3434,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4104,Z1421,Z1421⟩,Z1958,Z2597⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3641,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2736⟩⟩,⟨⟨⟨Z368,(R u120 Z2908 120),Z368,Z368⟩,⟨(R Z1053 u69 69),Z3835,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u2 2),Z2367⟩,⟨⟨Z566,Z3306,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1843,Z2470⟩,⟨⟨(R u71 Z720 71),Z3501,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1453 u61 61),Z4122,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z1999 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z880,Z3670,Z880,Z880⟩,Z1569,Z2259,(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z428,(R (R Z3100 u122 122) u123 123),Z428,Z428⟩,⟨(R u70 Z1091 70),Z3874,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2387⟩,⟨⟨Z609,Z3333,Z609,Z609⟩,⟨(R Z1295 u58 58),(R (R Z4069 u27 27) u91 91),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z758,Z3550,Z758,Z758⟩,⟨Z1486,Z4140,Z1486,Z1486⟩,(R u120 Z2049 120),Z2677⟩,⟨⟨Z931,Z3722,Z931,Z931⟩,(R Z1610 u64 64),Z2276,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2841 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z3773,Z983,Z983⟩,Z1636,Z2331⟩,⟨⟨Z474,(R (R (R Z3232 u59 59) u61 61) u64 64),Z474,Z474⟩,⟨(R u71 Z1139 71),Z4022,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2416⟩,⟨⟨(R u6 Z650 6),Z3412,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4091,Z1395,Z1395⟩,(R u6 Z1925 6),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3611,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1516,Z4167,Z1516,Z1516⟩,(R (R Z2143 u44 44) u58 58),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2895 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3806,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u105 (R u65 Z1684 65) 105),Z2353⟩,⟨⟨Z533,Z3294,Z533,Z533⟩,⟨(R (R Z1187 u8 8) u56 56),Z4039,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1828,Z2444⟩,⟨⟨(R u7 Z688 7),Z3443,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1426 u91 91),Z4108,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u7 Z1968 7),(R Z2616 u59 59)⟩,⟨⟨Z854,Z3651,Z854,Z854⟩,Z1536,Z2201,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2927 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3841,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2372⟩,⟨⟨Z575,(R u120 Z3310 120),Z575,Z575⟩,⟨(R Z1237 u27 27),Z4056,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1849,Z2476⟩,⟨⟨(R u71 Z727 71),Z3512,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4126,Z1462,Z1462⟩,(R u71 Z2004 71),Z2651⟩,⟨⟨Z889,Z3692,Z889,Z889⟩,(R Z1581 u91 91),Z2263,Z2784⟩⟩,⟨⟨⟨Z437,Z3158,Z437,Z437⟩,⟨(R u70 Z1099 70),Z3878,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2392⟩,⟨⟨Z616,Z3341,Z616,Z616⟩,⟨Z1312,(R (R Z4074 u27 27) u91 91),Z1312,Z1312⟩,Z1890,(R u57 Z2503 57)⟩,⟨⟨Z766,Z3563,Z766,Z766⟩,⟨Z1491,Z4145,Z1491,Z1491⟩,(R u121 (R u105 Z2093 105) 121),Z2681⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3737,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1615,(R (R Z2297 u41 41) u61 61),Z2819⟩⟩⟩,⟨⟨⟨⟨Z141,Z2846,Z141,Z141⟩,⟨Z993,Z3780,Z993,Z993⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z3236 u59 59) u64 64),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1798 u67 67),Z2421⟩,⟨⟨(R u70 Z661 70),Z3418,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,Z4095,Z1413,Z1413⟩,(R u70 Z1941 70),Z2583⟩,⟨⟨(R u1 Z804 1),Z3619,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,(R u105 Z2152 105),Z2712⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2899 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3816,Z1035,Z1035⟩,Z1698,Z2358⟩,⟨⟨(R Z550 u44 44),(R u120 Z3298 120),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u120 Z1196 120),Z4043,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3469,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z4113,Z1434,Z1434⟩,(R u7 Z1976 7),Z2627⟩,⟨⟨Z863,Z3656,Z863,Z863⟩,Z1544,Z2251,Z2759⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3860,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,Z2378⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨Z1275,Z4061,Z1275,Z1275⟩,Z1860,Z2482⟩,⟨⟨Z735,Z3521,Z735,Z735⟩,⟨(R (R Z1477 u89 89) u125 125),Z4131,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2022,Z2661⟩,⟨⟨(R Z897 u66 66),Z3710,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1586 u91 91),Z2267,Z2788⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1105,Z3882,Z1105,Z1105⟩,(R Z1768 u3 3),Z2396⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨(R (R Z1320 u89 89) u122 122),Z4078,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2541⟩,⟨⟨Z772,Z3569,Z772,Z772⟩,⟨Z1496,Z4150,Z1496,Z1496⟩,(R u121 (R u105 Z2102 105) 121),(R u120 Z2685 120)⟩,⟨⟨Z954,Z3746,Z954,Z954⟩,Z1620,Z2304,Z2824⟩⟩⟩,⟨⟨⟨⟨Z187,Z2858,Z187,Z187⟩,⟨Z1000,Z3786,Z1000,Z1000⟩,(R u1 Z1656 1),Z2340⟩,⟨⟨Z513,(R (R Z3258 u123 123) u125 125),Z513,Z513⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,Z2427⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4100,Z1417,Z1417⟩,(R u70 Z1949 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z814,Z3629,Z814,Z814⟩,Z1526,(R Z2169 u122 122),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u120 Z2903 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3824,Z1043,Z1043⟩,Z1705,Z2362⟩,⟨⟨Z554,Z3302,Z554,Z554⟩,⟨(R u120 Z1204 120),(R (R Z4048 u27 27) u91 91),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1837,Z2466⟩,⟨⟨(R u7 Z704 7),Z3481,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1445,Z4117,Z1445,Z1445⟩,(R u71 Z1991 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z873,Z3663,Z873,Z873⟩,(R Z1559 u27 27),Z2255,Z2770⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3095,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1077 6),Z3864,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u66 66),Z2383⟩,⟨⟨Z599,Z3325,Z599,Z599⟩,⟨(R Z1291 u58 58),(R (R Z4065 u27 27) u91 91),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨Z746,Z3534,Z746,Z746⟩,⟨Z1481,Z4135,Z1481,Z1481⟩,(R u120 Z2040 120),(R Z2672 u56 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3716,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1593,Z2271,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z457,Z3204,Z457,Z457⟩,⟨(R u7 Z1118 7),Z3886,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2404⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1387,Z4082,Z1387,Z1387⟩,(R u6 Z1912 6),Z2548⟩,⟨⟨Z781,Z3589,Z781,Z781⟩,⟨Z1502,Z4155,Z1502,Z1502⟩,(R u121 (R u105 Z2109 105) 121),Z2689⟩,⟨⟨Z973,Z3757,Z973,Z973⟩,Z1624,Z2311,(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2838 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z3763,Z979,Z979⟩,Z1630,(R Z2326 u125 125)⟩,⟨⟨(R Z469 u66 66),(R Z3210 u122 122),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),Z4019,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2413⟩,⟨⟨(R u6 Z644 6),Z3386,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1392,Z4088,Z1392,Z1392⟩,(R u6 Z1921 6),(R Z2562 u58 58)⟩,⟨⟨(R Z790 u72 72),Z3602,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1512,Z4161,Z1512,Z1512⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2697⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2890 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z3801,Z1013,Z1013⟩,(R u105 (R u65 Z1675 65) 105),Z2346⟩,⟨⟨Z528,Z3291,Z528,Z528⟩,⟨Z1168,Z4036,Z1168,Z1168⟩,(R Z1825 u44 44),Z2434⟩,⟨⟨(R u70 Z679 70),Z3437,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u91 91),Z4105,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1962 7),Z2600⟩,⟨⟨Z845,Z3642,Z845,Z845⟩,Z1532,(R (R Z2195 u44 44) u59 59),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u120 Z2909 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z3837,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1718 u2 2),Z2368⟩,⟨⟨Z570,(R u120 Z3307 120),Z570,Z570⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,Z2471⟩,⟨⟨(R u71 Z721 71),Z3505,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1454 u61 61),Z4123,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨Z882,Z3689,Z882,Z882⟩,Z1570,Z2260,(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z431,(R (R Z3101 u122 122) u123 123),Z431,Z431⟩,⟨(R u70 Z1093 70),Z3875,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2388⟩,⟨⟨Z610,Z3335,Z610,Z610⟩,⟨Z1306,(R (R Z4070 u27 27) u91 91),Z1306,Z1306⟩,Z1884,(R u57 Z2497 57)⟩,⟨⟨(R Z760 u8 8),Z3553,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1487,Z4141,Z1487,Z1487⟩,(R u120 Z2051 120),(R u120 Z2678 120)⟩,⟨⟨Z937,Z3724,Z937,Z937⟩,(R Z1612 u64 64),Z2278,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z3775,Z985,Z985⟩,Z1637,Z2332⟩,⟨⟨Z478,(R (R (R Z3233 u59 59) u61 61) u64 64),Z478,Z478⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u67 67),Z2418⟩,⟨⟨(R u6 Z651 6),Z3413,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1396 u27 27),Z4092,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u70 Z1935 70),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u105 Z2145 105),Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2896 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3809,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2355⟩,⟨⟨Z535,(R u120 Z3295 120),Z535,Z535⟩,⟨Z1191,Z4040,Z1191,Z1191⟩,Z1829,Z2450⟩,⟨⟨(R u7 Z691 7),Z3445,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1428,Z4110,Z1428,Z1428⟩,(R u7 Z1971 7),(R Z2618 u59 59)⟩,⟨⟨Z856,Z3652,Z856,Z856⟩,Z1537,Z2214,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z3854,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2374⟩,⟨⟨Z576,Z3313,Z576,Z576⟩,⟨Z1269,Z4057,Z1269,Z1269⟩,Z1850,Z2477⟩,⟨⟨(R u71 Z729 71),Z3515,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1468,Z4127,Z1468,Z1468⟩,Z2005,Z2655⟩,⟨⟨(R Z892 u66 66),Z3696,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1582 u91 91),Z2264,Z2785⟩⟩,⟨⟨⟨Z440,Z3178,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3879,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2393⟩,⟨⟨Z618,Z3351,Z618,Z618⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4075 u27 27) u91 91),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1892,(R u57 Z2505 57)⟩,⟨⟨Z768,Z3564,Z768,Z768⟩,⟨Z1492,Z4146,Z1492,Z1492⟩,(R u121 (R u105 Z2096 105) 121),Z2682⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3739,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1616,(R (R Z2299 u41 41) u61 61),Z2820⟩⟩⟩,⟨⟨⟨⟨Z161,Z2847,Z161,Z161⟩,⟨Z994,Z3782,Z994,Z994⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨Z501,(R (R Z3237 u59 59) u61 61),Z501,Z501⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2422⟩,⟨⟨(R u70 Z664 70),Z3420,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4096,Z1414,Z1414⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨(R u1 Z806 1),Z3620,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2154,Z2713⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z2900 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3817,Z1037,Z1037⟩,Z1699,Z2359⟩,⟨⟨(R Z551 u44 44),(R u120 Z3299 120),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u120 Z1198 120),Z4045,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1833,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3470,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1439,Z4114,Z1439,Z1439⟩,(R u7 Z1977 7),Z2630⟩,⟨⟨(R Z866 u2 2),Z3658,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1549,Z2252,Z2760⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1073 6),Z3861,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2380⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨Z1277,Z4062,Z1277,Z1277⟩,Z1866,Z2483⟩,⟨⟨Z739,Z3522,Z739,Z739⟩,⟨(R Z1478 u125 125),Z4132,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2034 u8 8) u56 56),Z2662⟩,⟨⟨Z898,Z3712,Z898,Z898⟩,Z1587,Z2268,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z448,(R (R Z3183 u58 58) u61 61),Z448,Z448⟩,⟨Z1110,Z3883,Z1110,Z1110⟩,(R Z1769 u3 3),Z2398⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1904 u69 69),Z2542⟩,⟨⟨Z775,Z3570,Z775,Z775⟩,⟨Z1497,Z4151,Z1497,Z1497⟩,(R u121 (R u105 Z2104 105) 121),(R u120 Z2686 120)⟩,⟨⟨Z958,Z3749,Z958,Z958⟩,Z1621,Z2306,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u120 Z2886 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z3787,Z1001,Z1001⟩,(R u1 Z1659 1),Z2341⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z3259 u123 123) u125 125),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1811,Z2429⟩,⟨⟨(R u70 Z673 70),Z3427,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4101,Z1418,Z1418⟩,(R u70 Z1950 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3632,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2170,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u120 Z2904 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3825,Z1045,Z1045⟩,Z1707,Z2363⟩,⟨⟨Z557,Z3303,Z557,Z557⟩,⟨(R u120 Z1207 120),Z4049,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1839,Z2467⟩,⟨⟨(R u7 Z706 7),Z3491,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1450 u61 61),Z4118,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1993 71),(R Z2643 u113 113)⟩,⟨⟨Z875,Z3665,Z875,Z875⟩,Z1562,Z2256,Z2771⟩⟩,⟨⟨⟨Z421,Z3097,Z421,Z421⟩,⟨Z1079,Z3866,Z1079,Z1079⟩,(R Z1743 u66 66),Z2384⟩,⟨⟨(R Z601 u5 5),Z3327,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),(R (R Z4066 u27 27) u91 91),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1876 u5 5),Z2487⟩,⟨⟨Z749,Z3545,Z749,Z749⟩,⟨Z1482,Z4137,Z1482,Z1482⟩,(R u120 Z2043 120),(R u120 Z2674 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3718,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1595,Z2272,(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z459,(R (R Z3205 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1120 7),Z4015,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2409⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4083,Z1388,Z1388⟩,(R u6 Z1914 6),Z2551⟩,⟨⟨Z784,Z3591,Z784,Z784⟩,⟨Z1508,Z4156,Z1508,Z1508⟩,(R u105 Z2112 105),(R u120 Z2690 120)⟩,⟨⟨Z975,Z3758,Z975,Z975⟩,Z1625,(R u105 Z2313 105),(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2839 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z3769,Z980,Z980⟩,Z1634,Z2329⟩,⟨⟨(R Z471 u66 66),Z3211,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2414⟩,⟨⟨(R u6 Z647 6),Z3388,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1393,Z4089,Z1393,Z1393⟩,(R u6 Z1923 6),(R Z2563 u58 58)⟩,⟨⟨(R Z791 u72 72),Z3606,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1513,Z4165,Z1513,Z1513⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2700⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2891 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z3803,Z1019,Z1019⟩,(R u65 Z1679 65),Z2348⟩,⟨⟨Z530,(R u120 Z3292 120),Z530,Z530⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,Z1826,Z2435⟩,⟨⟨Z682,Z3439,Z682,Z682⟩,⟨(R Z1423 u91 91),Z4106,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨Z847,Z3644,Z847,Z847⟩,Z1533,(R (R Z2196 u41 41) u59 59),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u120 Z2910 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3839,Z1057,Z1057⟩,Z1720,Z2369⟩,⟨⟨Z572,(R u120 Z3308 120),Z572,Z572⟩,⟨(R u57 Z1234 57),Z4054,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,Z2472⟩,⟨⟨(R u71 Z723 71),Z3508,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1456,Z4124,Z1456,Z1456⟩,(R u71 Z2002 71),Z2649⟩,⟨⟨Z884,Z3690,Z884,Z884⟩,Z1575,Z2261,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z433,(R (R Z3102 u122 122) u123 123),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3876,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2389⟩,⟨⟨Z612,Z3337,Z612,Z612⟩,⟨Z1307,(R (R Z4071 u27 27) u91 91),Z1307,Z1307⟩,Z1886,(R u57 Z2499 57)⟩,⟨⟨(R Z761 u8 8),Z3555,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1488,Z4142,Z1488,Z1488⟩,(R u120 Z2054 120),(R u120 Z2679 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3733,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1613 u64 64),Z2280,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z3776,Z988,Z988⟩,Z1638,Z2333⟩,⟨⟨Z481,(R (R (R Z3234 u59 59) u61 61) u64 64),Z481,Z481⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u67 67),Z2419⟩,⟨⟨(R u6 Z653 6),Z3415,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1400 u27 27),Z4093,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u70 Z1938 70),Z2579⟩,⟨⟨(R u1 Z800 1),Z3615,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,(R u105 Z2147 105),Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2897 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3810,Z1032,Z1032⟩,Z1695,Z2356⟩,⟨⟨Z538,Z3296,Z538,Z538⟩,⟨(R u120 Z1193 120),Z4041,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1830,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3446,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1430,Z4111,Z1430,Z1430⟩,(R u7 Z1973 7),(R Z2619 u59 59)⟩,⟨⟨Z858,Z3653,Z858,Z858⟩,Z1538,(R Z2221 u123 123),Z2753⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3052,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z3858,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2376⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨Z1272,Z4058,Z1272,Z1272⟩,Z1851,Z2479⟩,⟨⟨(R u71 Z730 71),Z3517,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1475 u89 89),Z4129,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2011,Z2656⟩,⟨⟨(R Z894 u66 66),Z3707,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1583 u91 91),Z2265,Z2786⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1102 70),Z3880,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2394⟩,⟨⟨Z619,Z3352,Z619,Z619⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4076 u27 27) u91 91),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1895,(R u57 Z2506 57)⟩,⟨⟨Z769,Z3566,Z769,Z769⟩,⟨Z1493,Z4147,Z1493,Z1493⟩,(R u121 (R u105 Z2098 105) 121),Z2683⟩,⟨⟨Z951,Z3742,Z951,Z951⟩,Z1617,(R (R Z2301 u41 41) u61 61),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2849,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3783,Z998,Z998⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z504,Z3247,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,Z2424⟩,⟨⟨(R u70 Z667 70),Z3422,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4097,Z1415,Z1415⟩,(R u70 Z1946 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z809 1),Z3623,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1523,Z2158,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z2901 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z3818,Z1039,Z1039⟩,Z1701,Z2360⟩,⟨⟨(R Z552 u44 44),Z3300,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1834,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3472,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1440,Z4115,Z1440,Z1440⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R Z868 u2 2),Z3660,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1550,Z2253,Z2761⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3862,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2381⟩,⟨⟨Z590,Z3321,Z590,Z590⟩,⟨Z1281,(R (R Z4063 u27 27) u91 91),Z1281,Z1281⟩,Z1869,Z2484⟩,⟨⟨Z742,Z3524,Z742,Z742⟩,⟨(R (R Z1479 u89 89) u125 125),Z4133,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2035 u8 8) u56 56),Z2663⟩,⟨⟨Z902,Z3713,Z902,Z902⟩,Z1588,Z2269,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z450,(R (R Z3184 u58 58) u64 64),Z450,Z450⟩,⟨(R u7 Z1113 7),Z3884,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u3 3),Z2399⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4080,Z1375,Z1375⟩,Z1905,Z2545⟩,⟨⟨Z777,Z3581,Z777,Z777⟩,⟨Z1499,Z4152,Z1499,Z1499⟩,(R u121 (R u105 Z2106 105) 121),Z2687⟩,⟨⟨Z964,Z3754,Z964,Z964⟩,Z1622,(R u105 Z2307 105),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z2887 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z3789,Z1002,Z1002⟩,(R Z1661 u41 41),Z2342⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z3260 u123 123) u125 125),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1158,(R (R Z4033 u27 27) u91 91),Z1158,Z1158⟩,(R Z1820 u44 44),Z2430⟩,⟨⟨(R u70 Z674 70),Z3430,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,Z4102,Z1419,Z1419⟩,(R u70 Z1951 70),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3633,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u120 Z2906 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3830,Z1048,Z1048⟩,Z1710,Z2365⟩,⟨⟨Z560,(R u120 Z3304 120),Z560,Z560⟩,⟨(R Z1210 u72 72),Z4050,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1841,Z2468⟩,⟨⟨(R u71 Z714 71),Z3495,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1451 u61 61),Z4120,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z876,Z3666,Z876,Z876⟩,Z1563,Z2257,(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z424,Z3098,Z424,Z424⟩,⟨(R u70 Z1086 70),Z3868,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u66 66),Z2385⟩,⟨⟨(R Z602 u5 5),Z3328,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),(R (R Z4067 u27 27) u91 91),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1880,(R u57 Z2490 57)⟩,⟨⟨Z751,Z3546,Z751,Z751⟩,⟨Z1483,Z4138,Z1483,Z1483⟩,(R u120 Z2045 120),Z2675⟩,⟨⟨Z925,Z3719,Z925,Z925⟩,Z1599,Z2273,Z2796⟩⟩,⟨⟨⟨Z460,(R (R Z3206 u122 122) u125 125),Z460,Z460⟩,⟨(R u7 Z1122 7),Z4016,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2410⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4084,Z1389,Z1389⟩,(R u6 Z1915 6),Z2553⟩,⟨⟨(R Z786 u72 72),Z3593,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1509,Z4157,Z1509,Z1509⟩,Z2117,(R u120 Z2691 120)⟩,⟨⟨Z976,Z3759,Z976,Z976⟩,Z1627,(R u105 Z2315 105),(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z2840 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z982,Z3771,Z982,Z982⟩,Z1635,Z2330⟩,⟨⟨(R Z472 u66 66),Z3231,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2415⟩,⟨⟨(R u6 Z648 6),Z3390,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1394,Z4090,Z1394,Z1394⟩,(R u6 Z1924 6),(R Z2565 u58 58)⟩,⟨⟨Z792,Z3610,Z792,Z792⟩,⟨Z1514,Z4166,Z1514,Z1514⟩,(R (R Z2142 u41 41) u58 58),Z2701⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z2892 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1022,Z3805,Z1022,Z1022⟩,(R u105 (R u65 Z1681 65) 105),Z2351⟩,⟨⟨Z532,Z3293,Z532,Z532⟩,⟨(R (R Z1186 u8 8) u56 56),Z4038,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1827,Z2439⟩,⟨⟨Z686,Z3441,Z686,Z686⟩,⟨(R Z1425 u91 91),Z4107,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u7 Z1967 7),(R Z2615 u59 59)⟩,⟨⟨Z849,Z3645,Z849,Z849⟩,Z1534,(R u105 Z2198 105),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u120 Z2911 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3840,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2371⟩,⟨⟨Z574,Z3309,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4055,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1848,Z2474⟩,⟨⟨(R u71 Z726 71),Z3509,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1457,Z4125,Z1457,Z1457⟩,(R u71 Z2003 71),Z2650⟩,⟨⟨Z886,Z3691,Z886,Z886⟩,Z1576,Z2262,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z434,(R Z3104 u122 122),Z434,Z434⟩,⟨(R u70 Z1097 70),Z3877,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2390⟩,⟨⟨Z613,Z3339,Z613,Z613⟩,⟨Z1309,(R (R Z4072 u27 27) u91 91),Z1309,Z1309⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨(R Z763 u8 8),Z3557,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1490,Z4144,Z1490,Z1490⟩,(R Z2059 u72 72),(R u120 Z2680 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3735,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1614,Z2291,Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2845,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z992,Z3778,Z992,Z992⟩,Z1639,Z2334⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3235 u61 61) u64 64),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u67 67),Z2420⟩,⟨⟨Z656,Z3417,Z656,Z656⟩,⟨Z1412,Z4094,Z1412,Z1412⟩,(R u70 Z1940 70),Z2580⟩,⟨⟨(R u1 Z802 1),Z3616,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,(R u105 Z2150 105),Z2707⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 Z2898 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1034,Z3811,Z1034,Z1034⟩,Z1696,Z2357⟩,⟨⟨Z539,Z3297,Z539,Z539⟩,⟨Z1194,Z4042,Z1194,Z1194⟩,Z1831,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3456,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,Z4112,Z1431,Z1431⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z860,Z3654,Z860,Z860⟩,Z1543,Z2250,Z2758⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3859,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2377⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨Z1274,Z4060,Z1274,Z1274⟩,Z1852,Z2480⟩,⟨⟨(R u71 Z732 71),Z3519,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4130,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2016,Z2657⟩,⟨⟨(R Z896 u66 66),Z3708,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1585 u91 91),Z2266,Z2787⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1103 70),Z3881,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2395⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨(R (R Z1319 u89 89) u122 122),Z4077,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1900 u69 69),Z2511⟩,⟨⟨Z771,Z3568,Z771,Z771⟩,⟨Z1494,Z4148,Z1494,Z1494⟩,(R u121 (R u105 Z2100 105) 121),(R u120 Z2684 120)⟩,⟨⟨Z952,Z3743,Z952,Z952⟩,Z1618,(R (R Z2302 u41 41) u61 61),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2850,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z999,Z3784,Z999,Z999⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z507,Z3257,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1805,Z2425⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,Z4099,Z1416,Z1416⟩,(R u70 Z1947 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3627,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2161,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 Z2902 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1041,Z3823,Z1041,Z1041⟩,Z1704,Z2361⟩,⟨⟨(R Z553 u44 44),(R u120 Z3301 120),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u120 Z1202 120),Z4047,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1836,Z2464⟩,⟨⟨(R u7 Z703 7),Z3473,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1442,Z4116,Z1442,Z1442⟩,(R u71 Z1988 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z872,Z3661,Z872,Z872⟩,(R Z1555 u27 27),Z2254,Z2762⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1076 6),Z3863,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u66 66),Z2382⟩,⟨⟨Z596,Z3323,Z596,Z596⟩,⟨Z1286,(R (R Z4064 u27 27) u91 91),Z1286,Z1286⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z745,Z3525,Z745,Z745⟩,⟨(R (R Z1480 u89 89) u125 125),Z4134,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038,Z2667⟩,⟨⟨Z905,Z3715,Z905,Z905⟩,Z1590,Z2270,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z453,Z3199,Z453,Z453⟩,⟨(R u7 Z1116 7),Z3885,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,Z2401⟩,⟨⟨(R Z631 u69 69),Z3376,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1386,Z4081,Z1386,Z1386⟩,(R u6 Z1909 6),Z2547⟩,⟨⟨Z778,Z3583,Z778,Z778⟩,⟨Z1500,Z4153,Z1500,Z1500⟩,(R u121 (R u105 Z2107 105) 121),Z2688⟩,⟨⟨Z972,Z3756,Z972,Z972⟩,Z1623,(R u105 Z2309 105),(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z2888 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z3791,Z1003,Z1003⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R Z3261 u125 125),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R Z1823 u44 44),Z2431⟩,⟨⟨(R u70 Z676 70),Z3433,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1420,Z4103,Z1420,Z1420⟩,Z1952,Z2594⟩,⟨⟨(R u65 Z830 65),Z3635,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2729⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u120 Z2907 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1051 u69 69),Z3833,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2366⟩,⟨⟨Z563,(R u120 Z3305 120),Z563,Z563⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1842,Z2469⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1452 u61 61),Z4121,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z878,Z3668,Z878,Z878⟩,Z1564,Z2258,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z425,(R (R Z3099 u122 122) u123 123),Z425,Z425⟩,⟨(R u70 Z1089 70),Z3873,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u66 66),Z2386⟩,⟨⟨Z607,Z3331,Z607,Z607⟩,⟨(R Z1294 u58 58),(R (R Z4068 u27 27) u91 91),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1881,(R u57 Z2493 57)⟩,⟨⟨Z755,Z3548,Z755,Z755⟩,⟨Z1485,Z4139,Z1485,Z1485⟩,Z2048,Z2676⟩,⟨⟨Z928,Z3721,Z928,Z928⟩,(R Z1609 u64 64),Z2274,Z2797⟩⟩,⟨⟨⟨Z463,(R (R Z3207 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1124 7),(R (R Z4017 u27 27) u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2411⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,Z4085,Z1390,Z1390⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨(R Z787 u72 72),Z3596,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1510,Z4159,Z1510,Z1510⟩,Z2135,(R u120 Z2692 120)⟩,⟨⟨Z977,Z3760,Z977,Z977⟩,Z1628,Z2317,(R u120 Z2836 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
