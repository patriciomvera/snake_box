import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125358687682646) (lf 286739) (lf 286739)) (lf 11611234469) (lf 14027448519) (lf 130307900350669)) (node (lf 954848893111279762) (lf 846777897163571364) (lf 15101272277) (lf 6577340466)) (node (lf 6375612447) (lf 139100906021021) (lf 17114587295) (lf 3162371)) (node (lf 1026915284316102818) (lf 127008023109831) (lf 135805726957799) (lf 3252619))) (node (node (node (lf 1417373) (lf 128658296356966) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 15101206733) (lf 69826438324303)) (node (lf 117658348617879) (lf 8120639529) (lf 14899970202) (lf 141303956054201)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 9445746397716005191840) (lf 3211535)) (node (lf 126455112851618) (lf 15638143185) (lf 136904835915945) (lf 116559507521576))) (node (node (lf 3422740499) (lf 11879686313) (lf 119311307415701) (lf 131407411994831)) (node (lf 10671595675) (lf 2287666513556575436826) (lf 15101304989) (lf 140754468700348)) (node (lf 3422904355) (lf 15235342531) (lf 15369789635) (lf 3178785)) (node (lf 8560118009301034123428) (lf 13893198019) (lf 495455339820105802) (lf 128654940913716))) (node (node (lf 46731190542357) (lf 12550824083) (lf 122610110881991) (lf 15906709713)) (node (lf 6241361941) (lf 855787295844155546) (lf 69825498701911) (lf 1153061708850118878)) (node (lf 55528357437477) (lf 15369674949) (lf 128108474425541) (lf 3162443)) (node (lf 129205167055019) (lf 14027432133) (lf 1071985919098699946) (lf 1835104)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 14966972619) (lf 16980484325)) (node (lf 47830433718291) (lf 846777897163456660) (lf 14564368537) (lf 16510632114)) (node (lf 4228112407) (lf 1135011022429913260) (lf 53332622934096) (lf 3227907)) (node (lf 2751782947) (lf 15637995717) (lf 8781695141208057757862) (lf 98966247473176))) (node (node (node (lf 385055) (lf 136355146301546) (lf 385055) (lf 385055)) (lf 12819243183) (lf 5704933395) (lf 13503516619794991923246)) (node (lf 252219172996694036) (lf 66524279119897) (lf 1810525) (lf 1121531562716496056)) (node (lf 123705863954585) (lf 139650796044446) (lf 1859683) (lf 3326223)) (node (lf 22542605918217) (lf 1044949476048404616) (lf 15638241449) (lf 126455112319016))) (node (node (lf 10403094675) (lf 3959857203) (lf 120960776315028) (lf 140203773452495)) (node (lf 102815008776339) (lf 279255615845777434) (lf 16980353229) (lf 69826438225983)) (node (lf 12013838499) (lf 46734412128323) (lf 15504007331) (lf 3309861)) (node (lf 8560118009301034107016) (lf 1053955576194228418) (lf 495454789460115498) (lf 1523770))) (node (node (lf 10182981046451145187346) (lf 33538661834773) (lf 1108007568621101206) (lf 17248886961)) (node (lf 12684861595) (lf 33539064504365) (lf 69825364418639) (lf 1148553160883421374)) (node (lf 10773348923201055662114) (lf 56630687883331) (lf 128108474179749) (lf 3277149)) (node (lf 1053944578930204834) (lf 15906480325) (lf 59930565189677) (lf 2031736)))) (node (node (node (node (lf 17716936713) (lf 136354475212896) (lf 17716936713) (lf 17716936713)) (lf 15906349229) (lf 16040845519) (lf 16980484269)) (node (lf 5838725143) (lf 34088618967062) (lf 136904298930329) (lf 17114783975)) (node (lf 12819112095) (lf 1564735) (lf 123710025212113) (lf 3178761)) (node (lf 6912548903) (lf 15638143175) (lf 15638257893) (lf 123155503644696))) (node (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 51132995625029) (lf 16040943823)) (node (lf 101715094446217) (lf 136901614182553) (lf 68725987057741) (lf 8389492828)) (node (lf 123156108132504) (lf 5033730115) (lf 6778806307) (lf 3277077)) (node (lf 252227970163589128) (lf 1663051) (lf 2040041) (lf 139649252048936))) (node (node (lf 12013756563) (lf 417827) (lf 1761367) (lf 17248936173)) (node (lf 837756402579759250) (lf 103916399648923) (lf 123709890928797) (lf 69826371108926)) (node (lf 12013887651) (lf 13758931139) (lf 1876069) (lf 3309867)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 131407411962059) (lf 125356808634426))) (node (node (lf 99516339626131) (lf 270246767524986900) (lf 136903762043093) (lf 1153052362330144944)) (node (lf 14832378013) (lf 68723570860061) (lf 15101321423) (lf 17249067257)) (node (lf 99517413499043) (lf 13893165251) (lf 1044961022799544484) (lf 3309923)) (node (lf 4094009387) (lf 6376005711) (lf 68726792429613) (lf 123159530176596)))) (node (node (node (node (lf 368669) (lf 128658162139236) (lf 368669) (lf 368669)) (lf 7449485359) (lf 14027448525) (lf 1957999)) (node (lf 118208171548823) (lf 1515577) (lf 14967087259) (lf 2039929)) (node (lf 14966579355) (lf 69823216705583) (lf 141302345490641) (lf 3260685)) (node (lf 127004935774371) (lf 14027366537) (lf 16712016103) (lf 139648178307096))) (node (node (lf 1543675923) (lf 8781505959783715651750) (lf 50583239802948) (lf 16040911023)) (node (lf 7969822190145161560200) (lf 136351858360472) (lf 12839366271999003951132) (lf 141304224653501)) (node (lf 2885984291) (lf 13356277955) (lf 7181459523) (lf 3162395)) (node (lf 101716705222823) (lf 129206509478091) (lf 1925227) (lf 117659824472116))) (node (node (lf 46730922074131) (lf 12550840499) (lf 51682885648454) (lf 16040927409)) (node (lf 2214830101) (lf 105015911211163) (lf 139103053717661) (lf 140204310388959)) (node (lf 29139809902627) (lf 125907840311491) (lf 59380406698052) (lf 3350935)) (node (lf 129204227498147) (lf 14027432139) (lf 1071986469458690250) (lf 138550948364346))) (node (node (lf 117108525703317) (lf 101716973740197) (lf 123709622509721) (lf 1153051262549885104)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 14967038159) (lf 141304224751841)) (node (lf 125905692598437) (lf 15503843527) (lf 60480052543558) (lf 3162479)) (node (lf 4094009381) (lf 6375989319) (lf 16980484331) (lf 136353669906516))))) (node (node (node (node (node (lf 548899) (lf 126458199326806) (lf 548899) (lf 548899)) (lf 12684992683) (lf 14966989007) (lf 130307900350637)) (node (lf 954862087519273109) (lf 846777897163571348) (lf 136904298930389) (lf 2023651)) (node (lf 2080595991) (lf 139100905971885) (lf 9371954918370892693662) (lf 3187075)) (node (lf 1026919682362613922) (lf 1035945575865442498) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 1679517) (lf 136354877866086) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 1843409) (lf 69826438324271)) (node (lf 117658348609682) (lf 8120639513) (lf 122060556288154) (lf 1153058410315186392)) (node (lf 53328528793625) (lf 140200551866527) (lf 9445746397716005126304) (lf 3244303)) (node (lf 126455515512999) (lf 14564335753) (lf 15638257833) (lf 117659019165736))) (node (node (lf 5570224147) (lf 97318457409704) (lf 121510330671253) (lf 131407411994799)) (node (lf 102814874558611) (lf 279256166205636650) (lf 14832804045) (lf 139104060407996)) (node (lf 6644129827) (lf 15235375299) (lf 15369789603) (lf 3211553)) (node (lf 8560081976655523119240) (lf 129206509461699) (lf 495455339820105770) (lf 136351522422836))) (node (node (lf 46732801155093) (lf 837768498751226002) (lf 122609976533143) (lf 17248919761)) (node (lf 6241624093) (lf 846779546229620890) (lf 53332690001951) (lf 1153061708850118846)) (node (lf 55528894308389) (lf 125908377247941) (lf 128108474425509) (lf 3342667)) (node (lf 129205167022243) (lf 14832771277) (lf 1941613) (lf 1867876)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 16040714443) (lf 15906676941)) (node (lf 2080579607) (lf 4228276263) (lf 136903762026649) (lf 17114800375)) (node (lf 6375596055) (lf 1135011022429913244) (lf 53332622934048) (lf 3260675)) (node (lf 56627600613411) (lf 13356277897) (lf 9076843046387410583718) (lf 102264782405656))) (node (node (node (lf 647199) (lf 138554169589866) (lf 647199) (lf 647199)) (lf 16040468655) (lf 5839151171) (lf 13503584176538449985582)) (node (lf 252215324504653832) (lf 101716973658265) (lf 53332555767885) (lf 1153058409375531192)) (node (lf 123705863938201) (lf 139650795946142) (lf 6913040483) (lf 3178773)) (node (lf 2066251531580122365960) (lf 1044953874094915720) (lf 16712016101) (lf 128654135607336))) (node (node (lf 12013707411) (lf 3557187619) (lf 118761551593620) (lf 140203773452463)) (node (lf 10671579283) (lf 105016045559987) (lf 16980353181) (lf 8523726942)) (node (lf 15235063971) (lf 55531042021443) (lf 15772442819) (lf 3162411)) (node (lf 1400875) (lf 6241755211) (lf 131407546245323) (lf 116560715481146))) (node (node (lf 86321931657363) (lf 29140480991253) (lf 1108004270018969750) (lf 15638077617)) (node (lf 14832345243) (lf 33539064504349) (lf 69825364418591) (lf 141304359002361)) (node (lf 95119098552483) (lf 56630687948871) (lf 130307497435301) (lf 3342685)) (node (lf 1053944579064422562) (lf 15906611405) (lf 68726792478797) (lf 2064508)))) (node (node (node (node (lf 17717067785) (lf 138553498501216) (lf 17717067785) (lf 17717067785)) (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 139104127590605)) (node (lf 10256777031044749778962) (lf 30789681332246) (lf 16711884953) (lf 17114783959)) (node (lf 14966595743) (lf 4228341807) (lf 141302345490653) (lf 3178765)) (node (lf 6912532515) (lf 14564253833) (lf 136904835916005) (lf 125354526933016))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 51132995624981) (lf 16040943791)) (node (lf 101715631349897) (lf 101716906541208) (lf 68725987057693) (lf 8389492796)) (node (lf 123156108116120) (lf 5570601027) (lf 7181492323) (lf 3211543)) (node (lf 252227970163572744) (lf 1486230763086635074) (lf 16712016041) (lf 102266661453876))) (node (node (lf 801725406134829203) (lf 417811) (lf 52232641470487) (lf 16040960209)) (node (lf 1286173) (lf 103916399583387) (lf 139103322218701) (lf 141304358953183)) (node (lf 15235113123) (lf 14295802051) (lf 59930162520133) (lf 3178801)) (node (lf 102816082665643) (lf 6241755205) (lf 131407411962027) (lf 126456320278586))) (node (node (lf 117108525670547) (lf 252230719546621972) (lf 119311441764505) (lf 1071986469257216176)) (node (lf 12684861589) (lf 68723570810925) (lf 17114603743) (lf 141304358969569)) (node (lf 125905692565667) (lf 14430036163) (lf 1062975421309026468) (lf 3178861)) (node (lf 7315234859) (lf 7449747535) (lf 13429720636300764741676) (lf 125358553464916)))) (node (node (node (node (lf 630813) (lf 136354743648356) (lf 630813) (lf 630813)) (lf 4228243499) (lf 1712335) (lf 69826438324327)) (node (lf 118208171532435) (lf 3825639465) (lf 14832722075) (lf 141303956299961)) (node (lf 12819095703) (lf 69823216705567) (lf 123709890961617) (lf 3293453)) (node (lf 127005338443943) (lf 15638143173) (lf 1908967) (lf 98967321215016))) (node (node (lf 1812111379) (lf 167129056133164) (lf 50583239802900) (lf 17114718415)) (node (lf 1269787) (lf 1531963) (lf 15101305045) (lf 141304224522429)) (node (lf 3422855203) (lf 13624713411) (lf 106993846205060452603936802) (lf 3195163)) (node (lf 101716168335497) (lf 13758980291) (lf 61030211084331) (lf 123157382692916))) (node (node (lf 46731190509587) (lf 12148170915) (lf 51682885648406) (lf 17248936145)) (node (lf 4093911069) (lf 102816351084699) (lf 9298167940976408625308) (lf 140204310388927)) (node (lf 55528088969251) (lf 125908377182403) (lf 59380406698020) (lf 3227973)) (node (lf 129205167038635) (lf 13758980293) (lf 1071986469458690218) (lf 139650460008506))) (node (node (lf 117110136316053) (lf 103916265447589) (lf 16711885015) (lf 811091)) (node (lf 1302559) (lf 103916399665309) (lf 17114587351) (lf 17249050849)) (node (lf 125906229469349) (lf 15503909063) (lf 60480052543526) (lf 3211631)) (node (lf 7315234853) (lf 7449731143) (lf 15906726093) (lf 138552693194836))))) (node (node (node (node (node (lf 141841429446674) (lf 128657222615126) (lf 141841429446674) (lf 141841429446674)) (lf 15906218155) (lf 16040730831) (lf 139104127639757)) (node (lf 1237015) (lf 828761849185206420) (lf 123709622493337) (lf 2023603)) (node (lf 4228112411) (lf 139100905971869) (lf 1843297) (lf 3195139)) (node (lf 1026919682631049378) (lf 14027382981) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 1679533) (lf 138553901154406) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 5839167571) (lf 69826438291535)) (node (lf 1253401) (lf 31339638497305) (lf 14765605018) (lf 1153058410315186360)) (node (lf 1297054836638056472) (lf 105015844126878) (lf 9445746397715736690848) (lf 3260687)) (node (lf 126455515504802) (lf 1044953874766020804) (lf 16712016101) (lf 123156577386536))) (node (node (lf 5570256915) (lf 1466419) (lf 120960776315076) (lf 140203773485263)) (node (lf 10537361555) (lf 279256166205636634) (lf 16980353237) (lf 1153060608667254972)) (node (lf 11208532131) (lf 1017924579749298371) (lf 15772475619) (lf 3277089)) (node (lf 8560118005452542083208) (lf 15772278987) (lf 495455339819909162) (lf 138550545711156))) (node (node (lf 46732801187861) (lf 1482805) (lf 1108007568621101254) (lf 17248919729)) (node (lf 10805813403) (lf 855786745484361882) (lf 69825498701903) (lf 1153061708849987774)) (node (lf 55528894341157) (lf 1026937276964839618) (lf 125909316706469) (lf 3178833)) (node (lf 837765199746654370) (lf 15906513101) (lf 68726792478821) (lf 1884262)))) (node (node (node (node (lf 13020446866) (lf 126458870415456) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 14966972615) (lf 15906676909)) (node (lf 5838675991) (lf 4228276247) (lf 16711950553) (lf 16712130791)) (node (lf 6375858207) (lf 1135011022429847708) (lf 53332622835744) (lf 3285391)) (node (lf 3154452519) (lf 14564335815) (lf 9076870068535266164902) (lf 1245208))) (node (node (node (lf 148439304618014) (lf 139653681234026) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 5839151123) (lf 16040943847)) (node (lf 252219172996677640) (lf 136901614280873) (lf 68725987057749) (lf 2072701)) (node (lf 88521290514584) (lf 1144019321196232862) (lf 7181475939) (lf 3195157)) (node (lf 252227970163589156) (lf 1044953874766020744) (lf 136904835899561) (lf 136350717116456))) (node (node (lf 10403111059) (lf 3557187603) (lf 120960574849172) (lf 9372022478413690945710)) (node (lf 12550660251) (lf 105016045559979) (lf 123709890928845) (lf 8523726910)) (node (lf 12013854883) (lf 55531042086981) (lf 15772442787) (lf 3195179)) (node (lf 58827831894059) (lf 7315497035) (lf 131407546245291) (lf 117660227125306))) (node (node (lf 99516071190675) (lf 33538661720085) (lf 1108007568553853078) (lf 17248690353)) (node (lf 10805813397) (lf 68723570860085) (lf 12913153249393488019486) (lf 17249067261)) (node (lf 99517145063587) (lf 1468220762757849154) (lf 1062977070778040516) (lf 3277151)) (node (lf 1417261) (lf 8707854109071898132676) (lf 68726792478765) (lf 2080894)))) (node (node (node (node (lf 11342651529) (lf 139653010145376) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 1712209) (lf 139104127590573)) (node (lf 87421443301523) (lf 34088618868758) (lf 9150593986187843240088) (lf 16577781975)) (node (lf 10671579287) (lf 4228341791) (lf 123710025179345) (lf 3195149)) (node (lf 6912598055) (lf 14564335813) (lf 15638257893) (lf 126454038577176))) (node (node (lf 13825851550) (lf 16040452263) (lf 46734814781461) (lf 17114718439)) (node (lf 7969714099905612644488) (lf 136351858458792) (lf 68725718556749) (lf 8389361724)) (node (lf 1335331) (lf 6644342851) (lf 6913024067) (lf 3227927)) (node (lf 101716168335525) (lf 1486246156383649867) (lf 1908905) (lf 1474612))) (node (node (lf 1220629) (lf 3959840803) (lf 47834326425623) (lf 16040960177)) (node (lf 4093878299) (lf 105015911276715) (lf 139103322218653) (lf 141304358953151)) (node (lf 8338730055520019054755) (lf 15369543875) (lf 59930162520101) (lf 3178813)) (node (lf 129204361732267) (lf 7315497029) (lf 131407411765419) (lf 128655343566906))) (node (node (lf 117110136283283) (lf 270245118056103956) (lf 15101272279) (lf 1153052362329948336)) (node (lf 14832345237) (lf 68723570810909) (lf 15101321375) (lf 17249067233)) (node (lf 125906229436579) (lf 15503777987) (lf 1062977070777794724) (lf 3309933)) (node (lf 3288703013) (lf 6375989323) (lf 13429788191944845393964) (lf 126458065109076)))) (node (node (node (node (lf 630829) (lf 138553766936676) (lf 630829) (lf 630829)) (lf 7449468971) (lf 15101206735) (lf 61030076833871)) (node (lf 86871620378770) (lf 3825639449) (lf 14966939803) (lf 136905775456441)) (node (lf 14966579351) (lf 8523341871) (lf 9445746397716005191888) (lf 3326221)) (node (lf 127005338427555) (lf 14564237449) (lf 15638257833) (lf 102265856147496))) (node (node (lf 5570207763) (lf 11879702701) (lf 46734747664404) (lf 17114718383)) (node (lf 1270031589472165906) (lf 34638710399019) (lf 15101305037) (lf 140754468831452)) (node (lf 6644080675) (lf 15235326147) (lf 15504023779) (lf 3244315)) (node (lf 97318121808009) (lf 129206375243971) (lf 59930565173291) (lf 125356405981236))) (node (node (lf 46732801122323) (lf 12148170899) (lf 47834259308566) (lf 17248936113)) (node (lf 6241394717) (lf 855787295844221098) (lf 1826911) (lf 140204310257855)) (node (lf 55528894275619) (lf 14295867589) (lf 55531914428452) (lf 3211591)) (node (lf 102816082649251) (lf 14832738507) (lf 1071986469458493610) (lf 1736788))) (node (node (lf 117110136348821) (lf 103916265447573) (lf 14564384921) (lf 811059)) (node (lf 2214846487) (lf 139100906021045) (lf 14967038111) (lf 17249018081)) (node (lf 125906229502117) (lf 127007486173379) (lf 56631426072614) (lf 3285391)) (node (lf 7315365933) (lf 7449862223) (lf 15906726061) (lf 139652204838996))))) (node (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 13893198023) (lf 139104127639725)) (node (lf 1677910035) (lf 846776247694688404) (lf 16711885013) (lf 1859763)) (node (lf 6375596059) (lf 851282596235411612) (lf 53332690051105) (lf 3219847)) (node (lf 1368103) (lf 14564253893) (lf 9076870068535266394278) (lf 92369177608216))) (node (node (node (lf 13691617436) (lf 139653412798566) (lf 13691617436) (lf 13691617436)) (lf 11879702695) (lf 5704933443) (lf 69826438291503)) (node (lf 18143619768341) (lf 66524279119913) (lf 14899822746) (lf 1153058410315055288)) (node (lf 1297089471455674396) (lf 139650796044462) (lf 9445746396616225063072) (lf 3293455)) (node (lf 1384489) (lf 972891882010476680) (lf 1908965) (lf 125355600674856))) (node (node (lf 10134659219) (lf 434227) (lf 990910679573102740) (lf 140203773485231)) (node (lf 12550643867) (lf 270248416591036442) (lf 14832803997) (lf 2089087)) (node (lf 11476967587) (lf 1613893) (lf 15504007363) (lf 3227941)) (node (lf 8560118009301034123400) (lf 15772246211) (lf 486447590205374506) (lf 139650057355316))) (node (node (lf 10182836931263069331474) (lf 33538661834789) (lf 999917878962077846) (lf 17248886993)) (node (lf 10537361557) (lf 1548349) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 10773132750418941878306) (lf 1630279) (lf 130307766132933) (lf 3342673)) (node (lf 1053937981860438178) (lf 14832738501) (lf 59930565189709) (lf 1917034)))) (node (node (node (node (lf 1122313) (lf 128657893703776) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 16040714439) (lf 16980484301)) (node (lf 5838659603) (lf 34088618967078) (lf 15101272217) (lf 16712130775)) (node (lf 10805829787) (lf 1135011022027194524) (lf 53332488618016) (lf 3350935)) (node (lf 56628003282983) (lf 14027382921) (lf 9076870067985174806694) (lf 117657945423896))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1744981) (lf 17114718443)) (node (lf 88520954929301) (lf 136901614280857) (lf 53332555767837) (lf 68726792364093)) (node (lf 123156108132508) (lf 4765294659) (lf 6778806339) (lf 3227925)) (node (lf 252224121671548936) (lf 1044953874766004360) (lf 15638241449) (lf 138549740404776))) (node (node (lf 12013723795) (lf 483379) (lf 990910679573102740) (lf 16040960233)) (node (lf 12550627475) (lf 105016045559963) (lf 139103322218709) (lf 8523595838)) (node (lf 15235080355) (lf 1459212463857246274) (lf 8634112179769926238370) (lf 3244331)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 130307900137643) (lf 123157785346106))) (node (node (lf 117108257235091) (lf 270246767524986916) (lf 14564384981) (lf 1153052362330144976)) (node (lf 12684894365) (lf 68723570860077) (lf 15101321431) (lf 141304359002337)) (node (lf 125905424130211) (lf 1468229558850871362) (lf 1062977070778040484) (lf 3318163)) (node (lf 3020251173) (lf 5436465223) (lf 68726792429645) (lf 117661971955796)))) (node (node (node (node (lf 11275534473) (lf 126459138850916) (lf 11275534473) (lf 11275534473)) (lf 4228259887) (lf 184723389923404) (lf 9298226494919463764140)) (node (lf 118207768879251) (lf 34088216215574) (lf 14967087307) (lf 1144050661371723990)) (node (lf 12819095707) (lf 8523341883) (lf 141302345490649) (lf 3244301)) (node (lf 96218610196643) (lf 15638077637) (lf 128108608659625) (lf 138548666662936))) (node (node (lf 1204243) (lf 16040583343) (lf 51132995510293) (lf 16040911055)) (node (lf 7969822190145161576584) (lf 136351858458776) (lf 68725718556701) (lf 141304224653533)) (node (lf 2617548835) (lf 3615931174303144902723) (lf 6913024035) (lf 3277079)) (node (lf 92919941079177) (lf 13893214411) (lf 16712016041) (lf 116560312827956))) (node (node (lf 29138736029715) (lf 3959840787) (lf 52232641372183) (lf 17248936169)) (node (lf 6241361947) (lf 105015911276699) (lf 139103053717709) (lf 141304358756543)) (node (lf 1351717) (lf 117111747289283) (lf 55531981545509) (lf 3277117)) (node (lf 102815948431523) (lf 7315628109) (lf 129207851638955) (lf 136351925076026))) (node (node (lf 99516339658901) (lf 270246767524872212) (lf 136904298930391) (lf 1153052362061512880)) (node (lf 14832607389) (lf 11658617006051033448476) (lf 140202833862871) (lf 17249050873)) (node (lf 99517413531813) (lf 14430101703) (lf 1892455) (lf 3342701)) (node (lf 7315267629) (lf 7449731147) (lf 15906726117) (lf 128657088397396)))) (node (node (node (node (lf 147339658756124) (lf 139653278580836) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 1712333) (lf 61030076833839)) (node (lf 117657945956498) (lf 8120639541) (lf 14899970250) (lf 141303956185273)) (node (lf 14966841503) (lf 8523341855) (lf 8302034753247350751392) (lf 3162383)) (node (lf 95668787273890) (lf 15637979273) (lf 16712016103) (lf 1376296))) (node (node (lf 1812127763) (lf 11879702697) (lf 50583239688212) (lf 140203773485287)) (node (lf 102815008792731) (lf 33539064487979) (lf 16980386013) (lf 140754468831420)) (node (lf 2886000675) (lf 13624729795) (lf 15772459235) (lf 3277083)) (node (lf 101716705222793) (lf 15772262603) (lf 61030076801067) (lf 126455917625396))) (node (node (lf 29139004497941) (lf 12550824099) (lf 51682885550102) (lf 17248919785)) (node (lf 4093878293) (lf 855787295844221082) (lf 53332690001999) (lf 140203773386943)) (node (lf 29140078370853) (lf 15369609413) (lf 59380406452260) (lf 3227975)) (node (lf 129204361715875) (lf 15906480331) (lf 1062978719843958954) (lf 1753174))) (node (node (lf 810733705035423890) (lf 103915996881045) (lf 136903762043033) (lf 679987)) (node (lf 4228128799) (lf 139100906021037) (lf 17114587343) (lf 1157564759124410592)) (node (lf 810742502202319010) (lf 127008023044291) (lf 495452590436827174) (lf 3309935)) (node (lf 11879686315) (lf 14027448523) (lf 139104127639781) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23de34a88f691b31a5446c47218d2a1a2238ac9ff0c4200b439087850e2a27f42f685eb003d282e0e982389413046416f4a078bf617f40134a058c0a1afa501c0e10d691c7e38f802c940308140f344f78d2613da4ffc4b305ea1ad24fec6b30d620bd417984b1003d27ee1118221051d27e618f89f789ce1b3a4fac0e104e113b6276802c8e37007c3b7871a93e7096434449f18a561fca382c705000923a647482dc93df007c1a787170eb71e043ad48bb8b6e22ea4f6c2610d1127ae0a3818493d3186449e49e784020b724f2c63f0dd1278e30d86ca8c0f181c01649e183c60b724efc37308d5277612c82dc93b71a3c35449d986aa15b24ebc37308c9275627d86e893a716b435249d185ce1aca4e7c5fb0bb127361af856c93970b9416e80e910b1238e30688e29393093c18b82c4938f131436088838942127c10880e910e6009a194c11b023e220a193c329005e0c9a4cfc4b3133e1ad24e2c31f09d61b3a4e1c4d909ae009a269c4d309aa009a4e0c285050203cc04049bf8a661a024dec5b312a526ee3788972937305bc2b749b78c7a0c8437149b5847e18f433b49b38b4a15d24d8c471089126be295852d10411c7e3c1871e935b0cec1e449ab81e6233a3bcc7830ef126a6124826e934f1a2c37886a2934b18fc370427984f215c2444c1631111268e2f286b09343175c253499788de265a4cfc0db0a152676299861b127109e613c86889337175c172499986221b324cbc6951085261e3768635130d2656131868891ab1a3446a499384b21ca24c8c69308c9263e12e8688931b14f40bd85970ae1262e34986e08e471c8c01649898b2215b24c3c6910dc1261600480cf1295260e25486b093030b9c25486b492ff0bb435a46d98db21762456c68f115924be295892e92fb091c137497780aa25da4bdc075050d25e615a807b057125de1a3844a92eb058c44245d38ba60b924b9c5b10d1e22a24b8c5e30ab125be031827292db14ac49c496b848e1a024b4c0070012153a4b3c05512a1259617386b492c7058c44a4961884a116a4afc425087125760a5868892b7023422d495986221b3a4abc2e70d85255629685e50ab5254e15686a492a3109421d4123824614324a7c24f129b1094340494b8792129a4a4c6ed0d7d225e3498896928f1bb435e4945800e00242a7868892870f2425249418a5a156a49fc61b0af124f627086ca9277093c1484939832215ea49bc61b0af524d604680aa926712b435849318bc61b0a497c1910af924b62138429109d24ae29685e7069a1562494c5990dee1a92493c5e50d65249634586889247093c34047058f0a1c1242ac8550059248604682928b93091c14843cd8b92170c1e683b280bf017c138491f8b461612389c713003d2476212891a8e070934380c7030e01246e031843a9233018c138477f805a18a4393876f0efd1d863c1876086170cec1ed836486130c2c0108308922f1b0435f84d9119d2456027809c922718e4488c19d0b0d23de1c088f6921f1a54005837f121b1614485c58b0c72067a484c3e706c9241e31c8676920b14f42b8490388d20e34236485d89962172480c48f0a4923fe1bc85849073122441c48fd8b36161a47dc679045619ba47cc197038923de31b858491eb178c2b6444f86c2113a479c20d004d23c61b0844a91df124c35448ed8c5e21d245dc4930d551db60bd88ba8e5314fc344470f82f616a429f85f70add0fce1f883f28e1b00b4387872889db1c94386876d09d923ae17682c491d31a1c2ed48e785fa1b0a472c0cf05c9238e305802691c3189436548df86c215b2467c60f119d2376295857891b714ac2be46498c921b8246cc37b0b09235e119803491ab166435148d389ca14341f9c3f30d9523462778468919f184401348cd8d1e220a27bc4f70dc915fe30d857e91970d7422247398f061ce2464c11f0655231e36783fd0d99231612c82de8e771e1439d48c389c21b3a460c45907f61b2a45fc2fd05bd22f613f8572917716bc2b748b986c6009a45bc4f9116b0f1425348b386ae1112458c615004d22be23886a8915b11c435348ab89ba1b3a454c47b0d45229e2db8898914b13f423648a3878e129a450c4bb0941227e23b888c913b0c04361489b8d1e11ec3544899855a1aa244bc4fb08d92256295855c91270dec4474707805a1c1c390489186d611641fe85788e0f1c1c39d80bc8ebf1e043af488f88de11aa446c6fd0d45222e12482ed04dd2226123829b04e5221e1f38026910b14ac2ad487387ba21ca441c47108d122062b8856f07d218340134877881e21da43fc1e30bc121f631685e090f71a3434448798a5a17942e04877846e00d243ac68b0de21b82439c3df0d7921c616884a090df074c170486d8a921a22435c63b0dda1b820cac193032a20fe41f800490d30b7c433c11f0941219606784a090c70234148486183220a3a42fc3eb0bb12136002816510992176264802690b70c0430248598bb61784108885787be009a42ac72110a7007c38387148e031c0400248518a960f1c2ef484f800a213600f87010f061c4a425c68b0dd61b82303c71f0f061d92302c6070c0a009a424c3c5108f13fc24f4845862e1b32421c37b08c921061e08344907f00b438287850e4120f6390802c90770cf419d85d8907301ec225483782f615c241ac29f0f69) (q (ReplayFast.packedGroup 6 0x26a416186cd03f6057a563c9ff158d143620b850c95af0a6c5644ac789ca139c4bf84b105d2214c563883c95930924176897f13fe0b1436784b109ce2b22535c039085a116a1f9c853107a139455c83f3096229ac2864ad58b7a0742569c3610ae92b461388055159f0d842264acd86c21112565c35b08892b2612482e904e21c2c01d873f0179041e19a810715822052383c0ff0a15041e19a831715821c1c367824905da041c16247078e0e2b1e366824905da087416147078f4a0a6c463871f12fe12d425b82e90e2516ee3d2824905da20441538a9f10161acc16186cd0bc616ec0e586190e0e176c4074ac58b7e0742460c4e911812b0e27488e0958312b44bf4abd854e0924176897f0d662a3c4d48a9d04e20f5c0ac805d08661c4c38b87090d021ce438e8539017a07441634ab989ca2ae219ac3350f692aee36086bf0c2a217202dc71f107a2a44545843b08720d341a5871300b61c12559c59b11b10d2638f883d15220d24545843a8693018402c871306921c1254cc5310a5e1c12469c4e112c10cd619a87e08e0f14f429f880d0c36203a19aca99066a1ebc419870711a61e5a545c42708521c1248cc53f0add234e03182a5049209cc18b80048e0f1ebc14d87af014a09b418b81aa84db0ba454e8159000a2af418d83190d9209b219aca99066a1fb229dc42510110cd65598707066a1e6c3d6433585361c1a136cabb024a234a0d5c24904e6018c02e82e9153a1b3436784e709ca086448c871f107a1c443a9873b017a0b2409f8011047606aa10cc219044206b20afc21d10a9001636784e509ce1b3454e8159049200140af815902c609242558a9115161c6c41e86810c46189c10e853b066a0b0c136843c800b2abc002842708722afe19a8680800b0014384873f0e4602f410e82c8957b2a7436586cd09ce139418c89198e3e1c8c41e871315220d2455787088e0f1e7c48c84dd09ce139442286c9156e2a7412486bf0d7a0b9c25482c505861c1c557c42900ba10ea1a4c427069210e2536c29113f629b4049491984921b3c18d8319153a0ba44698abb024a018c48c8aaf04e12aee3a087430e3e2a4455cc3f30a112ace3cf829b108a1e7c5598abb119e132c55c86c0955f0b9c55786c095771afc55cc2e713512ace51d84dd15662ade4418ab58996233a559c1630c320aec35f86bd09960c1c10487e30b4a19c248cc6bf05ce2462558c5a50fc52abe2f184cb10ba181430a87e70fc62ab62968aab82c6156a554c54d03b2176a54ec24905d601941384a9995322a744198a3b154f138426e8249108a1b2440387af105e0a9c3fd828f0322265c4124aa5807602f2550c53d0bee2a82551c53d154316442b74a9d953a1f722f3c52d0c46179a54ec79f05762a7254fc16313512a7626286c10d7a08442f18307110603a407984a5089a10241a389ad0bfe1f8c54dc1630abd2a6654c87fb0f5e20cc51d84dd09c2201c46680850536092453d4a9995321f72383c21d0e0d220e36088830d792a6615d89c6952f10244d649c7898a1b0435e8211138e2a5c079802710e612940248a44952f131454ac48708912a4e3168584952312bc2558852951f0a9c174c24905d12a3629e859111b110d6139867b086a1572545c15902be24b2544c42708521c02543c7e30b261f92542c4710d1e1a8a4bbc1630aba25dc1394a838c362112540c18f031620fa53fc5710ada083c0bf42e985d2057c1374a7d8b4a15ba53dc317052129e629c81d094ef14f42b645e78ab620f42f3885294eb0c6c18c885494e716643524a7184921a02537c68b0dc929b6397872294d70494385874494d30d3421c4a678a561a02469c50b11a612ac42a479b85420a7c3cd4a65849e0a3a531c1d50bb92986201840d0759297e0f189ca94bb0e541cd867288bf023422f4a5b85460a843c34a59846208d40aa4a57833a163a52ac1e3140e176a529ca070bb1294601984090bc21d640f24a4f8b361612526c11d0141292e2068382926f14cc49b4a4994761f22521ca43148f20b42f2881e948b04640684a43905a28f440f4a41935e28fe2f28558947b14b42ac4a3b862e1b3a497c81f0f6224bc4134a39805e140a51bc54d146b096c3444a338cae197c2ec4a318a961a22517c5470b0928b6141828904b60602515c0d1094928a622580f50889287e2618a1e944f07fc2ed490f800e09744874a258a56288e0c886810afa1154149474d828e1d32510c1631115287e24b84c70eb2009a487c0750f0b0a14141820d03011e0e24387818b3e1aa23bec3c706891dc6243876f8b561aa23acc5d9040a17823a6c20102fd1d2e0b088848e8f151c487401f8eb2007a016c76f00591c663be87188e171df438540058efa0012384c7810e111cd63c087468e5f1e0439a472d8f021cba393c7850e991c963c2872c8e3b1e0c3a5453b8ee214ea016c72700591c66392802c803f1c7400f47178e2e007a385c719003d001638580048e131c24002487f8a9a21fa4a2c051128915fe299857e91770ac445d48bf84b222fa489c549122521f62a2887c943b16ac44d49eb840227aa194c68f0651224e34a8892935b0f6c4d64a1b8b5a1aa250cc0f709b6285e012830e942b0f142ec44058ce2101433c4a13878a127a508c3c50825283e14e8862836f06dc1d44a0d863a1b324fec0150171) (ReplayFast.packedGroup 6 0x2c642504b8581e601fa197c80312361f32083c32f020d2e0e07b80eb05c127be34086b113fe0ccc25884ad13dd2e06244807e96fb122405a4b7b81d203425bcc20103c925f614f897c91231514348858e909b0a0c14382ad03010ed61a6834b10990cde4488369076a0cda540c52b16f62de45be8a8096ff11741fc845a96f322143a58b7895032a0441e81ad03ee214a5bec18f043215ea5bdc16116f3056c4274b7782ba092c1394b75811a02a25b9c48d11a92dc62a2864316692dbe37686e296db1bb43724b6b895a257a5b4c42508b92d9e24f8b6588221762080c64509fe1ba207fc0ff02021b3a5b1c6e90cae1b925b0c24d0d01094e12984290d010fc628783f1082d27464e8828696bf0bf41434b5d8dfa23525adc32105b92d66239844a96af1cd40b44b5587f215e25a9c1e10bc12d4611b832a969f078419082e4969b16843544b4b8b660aca5a4c48d0d552d1e310871e968b0c7c148810b0d9d2a6e2f78a9b07ef0f4c358408b863e022c148433187ee0cc41d945378a6e1a02383c4e30e0d1d5e385875705ed2d0e280849e93ef0c6c4fb4b4186f611b259fc0e301be254259ec4f30dc92cee17686b2967311f42344b37863a27ec3664b3583c2176a2a9c5530d612cce2ab843c966310dc1394b2f8c5a2aca2a9c6810aa610e2596c6370b0d2cae08f811905c12ca626e8a3a964f14bc2988700964b06440d64b238dfa2c862d88b1f891a1a8a58ec5f90bb12c6e1a6834b109d2c6620484a4962f045c1924113822604ba4a0c1651281180e3018601004d2c5601180210c2d2c4e2d883ae907f0da41b5883e96230c0c1828026910f1afc35e8303060a221a479c6bf0d7a15bc07b88f2961f0bfc18089c3004e0fa435e49c7938e131436086bd05fe0c04586c3e9004d2c2e06384a49613108c1d64b0786720e0a582c4230a4d2c0e07582e296030b7c10182e495ff2314171822f14012bf60bd856e95f719f41374af9822604b2426c15d10992a4e2a28a9295ef0bcc2f886b295eb14c4125868095db214c5764af3822a0272578c54715df15240064aed87f2043441e4aeb8522087c1494ae98892112c07b88b895cf0d744084a9f854e2a7a572c62d0b0d2b8e1b1898883df04e40f781d095c304f40b44add95ba20f256fc4bb08912b7654c868095b7186c3664ad9884a256a458c61311612b5e267844895ab1a5423247818d1a1e02564c4b3158f0bc435a423b83f61aca0fac2ef0d6506c60d881af03ea08ea55ec5ed0d65255e2548956926324c43da4aaf89422a3e09b844c94f302ec16349db8a721a02498c0050fd9210e1b0881188de111201cc03901251ffe2628448800b00143f0414382862b523d6c4930edd0016002879e820f10ac22c4005800a28ec18b829b158d001600281070dee1faa23fc47f13b51e0e34687828f23109422c478389261e023b5c5d90d6e127a3a2c47b1085179e34687828b7726c409b84a08313101c1e4415f8e8a127a002c00502be1eb414d818889d317dc2b644538406176a0c4c81103121eb20afc00502be1e9422987f10b760c6c18c8abc88a710bc153876a82bf0a7c002831702bd062618b8ac880bf164429e86090add0016002805f10261e944088a3b12621e4426e87a5054e204c12482bb031211cc2f3418989ba204c26284a101761e9415382490ffe13ac2748a8f062e21144fd8291051e0b2441e808f08a60624393870514f21a02498c4dd12612a9e2a686889263029440884c5094204dc226834712620d844054931854e2a7c54d82e71261017e02f8a3a95230464029474582321292152c1250e321d1209bc0e7009201fa02fc7e9000a10bc55382a50552138426e800504920aec02f87a308de179a02fc2a5000a2a3c18b86cd0552017c26e8249098a128405d82c505ce1b0c27284e7026d246e0c88a648bcf131422284490942127c02a80e70092034419d83db04e200c417383c90693181436142a5854a00120d5c24903550a9627084dd04920a943d78797100e0a9c239831714ca0a440c88085104a1a5423442a589ba1314250849f0176138415287a30f0e11cc2248445139201e41ed82e7004e0bae30886c2854b2a3c27284e704920c5c36682c505ce0bac36181378c1217e43f187e702c6179a002c7e1026e001451d426d8bfe1b0a0d5c2eb13e90016254824909ba00143d084a10176139427383170d9a0b2416281f1043a2a4441e41379476092427384e509c200143d687a10f360c5c4228aaf14da29944fd8063123620f41398137151500160d587dd0fd21394273826d063200120d5c7dd0fd20c5c0d5415982b209ca02fc24905d6017a002c063054a0924002827284db018c1528249151e09cc0ac834883570a9c13681aa95a30bbc35981f3058529ee2f8874a92ff093c53d4107820e1ed23b4c07301f10cd6367831906361ad4358850915720bbc1e8885485d3169c2b7410785d21ec414d81068207040c01f80bc820f041c17483350ed21ec2456c05515291da64bf84a905da1ff454f881f04922b42174c107066a22b43d2831705360924176897f0d660f5c17484b901ae0b1225cc4b90e161da23b5c2ed049225fc35989f507ae12e43b58a8f003d22b60838335062e2b5c3d0815f0d9e0a6427087a30f3622b43d6415f8d9e139427389ff05da25fc35984b10492))) (q (ReplayFast.packedGroup 6 0x2ea41a38ceb19ef290c26e895899eb339c58c82cf19d6127c1e2859b068e1b0c1888a4319ea20ac56d882499eb1b346768cf392821f9a521ca43106533c667686cc99df26bc366855d19db206430d881699d72c64063803109fe211c1db840707fe0e6c1cf85b5132233ac37a851c99d7009c097844912f202e409b8171174d2ee641987fd17722052673c5a70616339a627cc4f0f8d33a60198cda99cf127c27f8ce2989f1ec4627881e99cb090c37f867499c700cc018832a99c30ab41404963903a20943d789630f89337e419880709c2204a66ec54910f526be4d788190a66205a66dc1a302a9336634b868899af12b44054cd589460b3c3614cd3848e0a3a668c24710c1333e35887dd199b12b43f046498d221922665c69508d5294e01383bf14a5332612c85db0bf6281c616cba51859331e119832a998b045402680a2862b169c46f431386260c5441e4cc3831e187c2bd4cc18606184435f4b5f84b22d7a65fcb19197b26b42524cbb963212944d6844c983305b460c490188462402655c481195532e612b8680996f32343444cb58d0e0a12659c473175d32c62398b5900f611241f389c3162232be0bb828896b301ec5ac4cad8a7a165c2c34c9786f6325a26ac59b09a932ae29e859518752dbe31e8b6e985711bc6154ca9889628a403f4ca78a2e144c2224ca586fe0032651c2290ce9328633b866f0416090a64fc7350e2d32761e38c489937009c1b184449933151c0064c978b46162264ac485099a112261bc4f5186d324e3198c91847e19ca647c14d0292070a646c25d1917096c00641538bba17640a981e4968f188c5a34b0d8cd2197c10949b193622e440798b0c9913128424f80c7190f0efc0134c8585461e3257cc52715f21472641c4870b62269a0b7c16f0ae1320636086bd0c1f183c58841df83be00d263fc6670a410c0618082ff004d31f63768b8c98f70a044bc828689a71bec2694c798d9a231c3bf4c7785b2310263ac6310c6600d2639c631006931c60378bde98df07f43ab4c6d884e10a40ca4c6b82ca22140fe826e98d3166c31b83790b11319e26384c3004d3196078844898c708340c24c61841e0a1a62fc4ff18bb140401a4c5b82f62bf42b883e9174131662318a4c94d71a0c61d47438dfa25ca092c20d01b303dc1864067884a10ec2858a6b01b2029c09280670e4a1d0a62bc6050bb531562058c53894e225c24f8c5181d6301a504c11f1411313e0b1855c989b1a14343858b145e08d40cf44cd899a13440134c4b89861292624c5df0bb208c40f24c438bb2310c2ee4c478d061b6c2ec4c458c5e294c2ee86e318871534620c22f03c930fe26484cb162228125c5cb8b0d7930f607a828298770d84566856d0ae228a41f58c39841e009a5a6c68d16992a46343811d15210f0e00583c303cd30de1df8027098230d606084a098671a342d085869863192c3744c07822a301a331c5210cc6147a617c11f184d30b606382e298570ddc2324c298c361f025ffc5b517fd309e08b84a0984b18ec3704c23847a19d2610c09b0019307e08d805297a72f4c0df8016852f0c5c1278296983b02540064c1b83fe090a60cc1990389305e25689a2982b083416e41418282074238ec7130e3a073a51fc52d147d304e12787b298230f741e44c0f8fa2058c3ce4c0d82360c92605c4a7093e03ac0684c098042136a603c04d01a130063728c010dc1301618584a7093e03ac1f384da980703cc18743e187560eb41f083649803046c43b4bff802a071a520c235006900161328004928316e452045e98bd225022c6c0e7004d16262c685888eef19f43bb40058d8e0012571c60b15c529462088a50927f14cc49f4b878c722e1a52bc54914ad2ea62a68ba8912318fc448414383e6050a5bcc14716f12bce0268af291ff23fc01a4bfd80de014a5fdc53312712fe612789be97ef0c5c5324bf584be1a225f9c29f04e12fc602b827297df001c03f4bed80c60a74138496f853a25ba5f5c4e511c12fa603d82ab05092f9e348868897cb16542c34be3829a067a5f0c14703012f7e244844897bb078c2ed48fd8d2218d447e4bdb8c4e1b3410f8bce97b314ac2ac4a0f848e283a5ebc00900fd2f56270879097a72c4c58383ac97a30f5c1e8850e979f14ac2bd4bcd8bca14b4493855b05ce055c1404bcb8bf21af25e4c04b0d110426367810908b52f1e25b86b4978b05d41434bc3878e127a1a0c34107052f0606782e2977f09245dec2ed04e12eee2f786b094070bd45018276977312b421c40838926121c0414bb7867a0d925dac0cf09492ece0d281c282b3092c0ac48f5868e23d4358458d8d06163205cc0b70172011c0514bb1895210e2286c01f10a61d9c41e80ff0a192ebe03d8448975b0eb458383ae97570cfc2ec4ba983c6177a5d0c285050203cc5d04ba784b20a045d2c2f905f6009a5d1c25b0a860a14140856f0ae203cc1f48ba18422009a5cfc32103c2191c5cec6e90d06176a5cdc1e105ba08dc2ed4b998b4222625cbc68505be0b9407b8203004d2e5615682af002d2e4e00b83a8972311c42224aef87d603dc01344d58d2a0dec4498ab3145e025c57744d3971a135426988cf171f0bfc35f4b8d8d821af418088ce9717181418286c09713108c240851c970f16740cd85868eef094c12887088be7007c3bb85f29633) (q (ReplayFast.packedGroup 6 0x20ec16c84a7023e3502515c7f312be2002167c2cb06a60b3a196c29f0f790b3e165833d06760cb451582cf10ba31cc677c1db0bbd31ce167832d145621742cd839705960ce419d834718860bfc6b8832b062208bc114821302ae33ba167ca2b07ce166c19682cb06760ce41cb8d7107360cf41a38c73180a129c26082d9004e21441674cf78ffa257c4044cf1882600d2167c2d7059e0b6434486970fda26bc1888d6719e208a4680821298e70cb4165833b06720e5c6b8833d068e047c67b8d0518e620ea6b8c321064600d427f863b08250b2e2da82ca9adf1ac43f54d6d8656310e08f8c429acb1a546aec689194709843c3c25f00190b2e6ae836114560f9c2cd839707121e1c6ae8c67098a110c25d839b065a1bfc6518d651ace1a5c195811b019a047c6218d690d120b2c6b5c25f030535a6343854d065d0b2e0ed86890bb619641654d678656046c08f84669acb319c6b1c259174a294410081711ac30b8c662c0cf00191e1e6ae83610f0d2df627d8d5f10ee262a3c3ca2b1aba12ec19684c7064604bc1908c67098a110c1cd83e706220d1c1c4839f1abe358410682010b6a1e1c12c828305c60ae46628b7c9ac30c8c190831114a21e1a508c4ff0c8a28423c3c59b0b6a258c3c381db0c5e33462ee83c500691e1e3c38cf5102e1e9c66887bc9abf13ec4c84a5184b229426aeca2b1ab7169c4844d5985b2129a16ac11b00690b2e16a82cb0425355e34b8d4a9aab0a844304d4380120f1c6a14d538982009a6a8c7fb084a201a6a6c0f501ee0a1a67dc7cd011a1e2a196c5a706591b5649887cb19f610e2196c6d514560cb424b8d3d1a99353e607855c9a9b047c192432d865a0c9a6a5c98f146e00326a4c7eb19ab1f2435a8c0d85da1ed2197c05300190cb651586d5072e0e7c1cd832d07ce12a41a3862f10760d9422184c518ce2aa431788750b3616d41888cd5064a30340888117016a0ae40068053121e091419787878f361fa2197c7e50f0e218c1974cd58b6a166c3178311045e08a468286750a521a1c2a6800d1a2a243c14c8cd50fb2209448d87ae99ab1ad41738d3f050d0cb61c4832d0d2613ec1cd8464865b1b545158cd5023e125c69e832c99ab1b541c4839b08ca119c341811b1a0a0cb2651c23719451b5636a8326989f119c60384a68dab1b541cb8c4e8b1f14a42c789ae8dab310c36a8324988700c408b89ad094d1b565158c43072e131c019802f046e08a44d684a701a21b542cd89448dab1b5433a4c4394560f9c1858909176e00246218cd5094e0c9c00580090dae1b7435f8d4596222652686c95f0fe533565158909072e0c2c188834719aa3434515830b121200246a1cc43094d34b63fd895f100d33560048c43094e313e08f86d70dbe13fc6518034988703ac08b80d09457169c5154a51974a0a1a515cd43185e29446a28c431a7228ac6964c439a8a13745288cd514560c441a38237064208bc6828c431a6e14a434380cf077e0b8c5d285b50d9e313a6a3c865001935165158cd514a221945e1800c9a87294466a8a2b0616340c5da849f188634dc6a0c411006934de2ee82d90949310e11b883b0019294666a8c430ac234145158d37023e294401a4d3799aa310c2b08d05184f309c50980349887310c617832d19aa30bc62188490069346e68d84a0988728ac66a8c43185e0d1c11b8d051a7a20ec29483bf001a0e6c2248d1709420c9c114822f0dae1af469b8d3f82ae15743f14c438616340c69e8035093e29442088bb7004a310a69ec23714c6310a69dc8651a56127a69cc03508122ed24bdc25d12f533562d38cd4865f0cbc3d14d3780ea01cc1848213004d34d667d87cd12b61e2a699c9310fb534c63f38adb0fc93476019832499ab335468e8a2b197e34be0678d2d86a60032695c33b0019303e60787b2985330a43df4d298f8a201c50787969a4f112468b8cbe955b17945564d259056186c4124d2385560a0a68eccd5197e045c68dcd1719fd345633485b503060c241094cd59a2a0c2c68d8cd50d7a1b5c68e8d030655348640f882d0a5a313a68dcd1d1a360c2c18883471a1a127a68dc30b1a06346a68ecd15061628ac1888321045e08a425280cf059e031c68e800c9a3f20d43f44d1d868e0d44013821302ae166c6774d159a2a0c2c681832d0616346e42380349a332dec3614d158616345424f4d17809233e268ac229046e0e5c33a86d7064d341e23585029a03055c2ae4ce7804600941864a2b99ce30bc01a8d011456339c6178035064226b4683849e9457339c6178035145634062a68d04945700bc51580071a0232fa515c5a71455344e12f82331a2307740aa4d0f864234261918034945728ac673830b1a12127a686c4dd1a171b3c5214d09823e00d41908d0789ba0c4436787ec9457169c515478790c21e1a682c237045e176a515c00b06ca0c2c0118a2a99df26bc2ae8cef103d28ae5158d03823e045c2514a2b800e28aa67cc0e701a1339e67c8ce70062001c58c8d0181a2039c67fc39b089123ae12488ea99f3169c67c4cfd8a6615ea67dc7cd084a1f2a67ccce7006600c4005800706ca0c2c01180d119f20cb266bccd70fe533e627f84a299cf00cc12f8b1905b2339c2a185690b52164466d4ce78b62339a67ac9af19d715744a087c102c61eaa673cce716320b3c3618cf50812) (ReplayFast.packedGroup 6 0x186c3f342c5832e08e20a7c2c50b36053c2d389e709ba0d1c69089af0d961f8c614855d02c61ea430d87aa99d3207c416894110650b162cd804b19d2097c2d389e705960d1c6d785b503ae0b7417382ff05892d0e4d787e319d635ec2ae42c58fc6258c4a08818829f16d40258ce90b36279c16583971686251c16280c704be317c31e81dd05ba0c3c11e82390cea053c6ce4b438096097c1658a3f1b5e1a0c0eb8c151685344635987ea99d3012c69d8a9710512d0e025825f0d122d0c67484ff0da60e5c6884ce984be127c6d789ad03ae33a26d7c49f09420f6c06380269b4b36bc0134829976a003240cc82910321f046d287aa9b5f0bfc3614dad83ae05526bdcd7b0f5d36960b1897c9ab7078c17249e780960b2c12c8d5b1b4a0f9c2218c67174a279c5284da5873636926d5cda70fc536a61b18a509b4b356c224807500fa012c165835d1b49369e2f287e69b4b09645d2802705ba075c0064d9589ba278a6adcd5b1b29368e25687f69b2b166c2d3804b11ce0b2c6ca8bb5068e00345d48da18fc61f9c4a087ea9a2300d46888a59044e19d26cfc55d1acd367636986889acf359c40e4d9b97b62152492c2591249344668880349b33033401a4d978c5e294a6cac25907b60c2c5d2856905ba231452880cf0b1a075c6954a39806628e26c9ca11089136465088d8f997e26b40188d16809716c40254d8d895a1faa66cccd91049362e1438281055e020259ec68b0de62cf2645c25d19152ec62128bb09b131f744af87de981f10943ee4b29965212822e8cc0f13c61f542e887aa9b0f12145d74d858fce186c3f24d83908a1f226c0c4dd149135fe3ec87cf095a1f2a5dccbb90a7714ec3fe4d79804e01e464a4b67878a2d9a2e8c24f054217426bbc4dd1aad2d961e28b649ae31f3c27087cc9aaf29243f64d4f878a3456278849e858b128425284ff13590b0608280bc8437093c16041d1858e0b1410d81d0968714040188b4309420f6c4d6862f016d342e52280269a0f30343e44c8b99160ad2673c0c500191b6636c849e8097169c0254ce5993e059a52bc03514ae003266dc2b90f093366256880c99a3176411885de981f28ec3e94bf38c8e298a541cbf30f79291632381d50bb5279634889e4947f1ba424f81e9881626b2026c4dd1a16290a025c5b503d20e241cd804b1af2251c5e586c30cae1bec026835d1622054e49887c8809b35e41b2830b0046009424f84a502be17640a98a45009a1a0c0198d0692f311ac023c0470019174618b886080ff15340ef85da8097012c0f4834700fe24242218c671ad616d41cb859b12f200bc51f86191506126c2e885d5181e352c6688685001a014c3c280950571334612d817119b52a0e541800d0196129c26e811d1a9e09740294a838a9a07642ef4a3f8dfe19d40ff82070412176c343828712621fac68a87d692f31bfc63a867503fe08f4668407f8b6a01fa1cfc15f077e00bc05b84a1023a13d40298a3f19c902de06080cb150501fe02581e90b360e241cf839b19b2339c30c815f06161744224897900fe137427a84fd1aae353a03fc4a101ce0124603810f08ce02dc34b8d4b00fd339e66c81e90b360e5c1cd804b1ae20d7467384489ae300bc1b2830b004a127c27a8ce499b307a463a81e90b36012c1cd82cb1aee0d742248a11078a35c42a685d719b200d40d08027047a08e26bbc34706ca0c2c011849f094a176452284dd0a5200dc524815a9a9f24c436587da99cf0d1c67384f51a9e303e4988c0e9ae3176c0ef8d7103aa00d26b8cc13004d353e03e8075150728fc0134a11893e2a0c252404b83d2012c1c48397142218bc4848c670fd6353c280849714c600d26a7c1e90596166c317890918ce16d4221834716c61a0c34285db0402080c14387e91a2b1e6c68a8c0f8fa2303c44a87d29a2b1f8c3cf8a210f69012e2da8397073607a4317804b0d0617642ed83bf0616112467386d30cea089460d4ce7894216340248a3f95520032025c39b059607a431786e3147e1a1c51985db06160544224804b001928fe16581e916c6140431786e30b6a0e6c3f586890a52153466c8ce7147e0d7422480271a2e34542eb84a4947f0d1c18585dd094a072c05d892f1ae228fc6a74ce799ce35ce2248d2780ea0032673c3650616009467384a50302346e68b828699b3008c1b28449182701cc0064a3f858e30343f5492f848e304a0f4ca3f1af2346c1cd8d7706ca009418584a50046291400381e90b3625a40288d270b6a0b2c0d08cd9023213e401a86bd0cae35ca0adc81f0fb620c441387b10ffa093c0c882a10d021574213892f179e0a3c0ad870507f60c4a6bbccbf0ffe2a0e08c8d16947f35dc26e8d27068e166c5218a83147e1b3a685cd0b147e35f618b87d8947f0c5c51f4a838fb22094541882a947f1f4451f87d49aef35dc6b58d1b893e346c1854d7b82c61f12693cd27128e35e626289089a4f0e6c1cb8d790712357c6934d7989e61bd428e8d6b89762422693c59b1aee14043f58d270fd60d1c6b54d279aea349a6bbc7eb180a346c6bac4a91a81346e24f8d1b006226b26b9c669047135c63e887bd049230341634d6b8fce25046b3c7f31002335c4af4d418fc6268c3f3441389e2104a165c5b105950b3e12c8d6a85970b2c1aa82ce9a0308bc114821298e70cf419d85df1a0a)))) (q (q (ReplayFast.packedGroup 6 0xfe62fd83bf097a0fb21fbc5ef07ee2f620c5c52b08ae29ec0b188870aba214c389871706961d740c58a8916c21c22128c52b08ae2f6c364810d0af20fe412884ec9b0b169c3f14bc7897e1bec5e54bbb8c4e28324b8c3bf07d925b61ea86b0910f0bd45e348618ebe062a401c4b117751dd6240888680970d1c4b8804a8ee708045f0470392c20a344a64335926612b44cf8335100517d62fa87e684a313ac41e836d10a5016e273805a821721840c8825102150db625b8b3f0d69062e001818b06da15f222bc34d0bde1562085c57d052a115c0858d848beb1f942fa879f0c3625b22fac5a7133a1e9a0acc2a70bea1dcc3ba871b00ca056438182729b13043c072812c93df12ec5c442678bca17a467589551346249c1e980e304ce27bc25c4d8580b613b255ec9a3157a21e26adc3bb0019312603a844c84db31240be885d04d9312610685ff0a7e05d458883bf189114d627a84a081d7129c075860288db14d42bc439188da0e442344d53853e1eda5c0c07d170134e61768249058534862e782e29a3701dc15c4d0d98ce128267bc3c9176933d6063830e99e334e443245d18ba2211a612c4ff1849313e16f849916c5308e26e87aa9813097c17282391b312f061308bc097f7239c0be885c976f2e9416f4b8198ce11321cbc259019e0e5c4324b6786e60d125b2c04708952cd6250849f018e0eec0134abd89520ec424f4a43819e219458082df094e319c4f080f707ba136a290c44d170211121d0c523074214820f5c74d03d605fa515c9e11911282e3198b3493c312f46a94963878a18c42ec48878976111241dc2f31579200e63786b48dab0bcc35a466b9602319a2e8c3c10019144e1e0803488270094604439b8f4a26744074397894e0f745d282cf918a0b8c11781e68597083418741eb841a0b820a7c5410a860032057c035019a129a026c59b0097012c2d3814f07ce0134057839b071212a416581eb1abe0d941a385d10dda16d437388870c32104a0f5c04b0b4e0c2c0a783e706ca013405784a70012132c16780d1005e12fc1c4839b189e21745db84a903d621441018d8483d716d41b2800b068e26bc0f586d5110e2c4458681570aba28aa167c04b0b4e0c2c0a7804d015e129c066885d05fe0e5c1c482cb0b6a0b3c35f4413935e19ac686895f13c21572167c6570a260b3a057c14f0096169c0268c0509820c2c1cd838909520d1c0578c4f1b1102be025814f015e12a440140af829e0f9c02585a7176e0c2c1b2804d180a13040138cef07360e24165834708ce129c579800b0b6a06843f184130cae2404057883b19ea258a4f3c0eb094d201618b87ec90070d1c6c4466b8f46200c5fd88048827129c066866b0826282c01a4413883a104a335c66b047a33c241dca5104b208045b345d18c5e20ea289c1d319e1012e1a9814f098a0d8416583470096279c2da8b4318ce076c28986870a9a3314580451398ce177c24d8d1a8a2313844f1415b8406177a026c5b116ca144c165814f0932013442e85111a3221bc6ad84a90ba2166c2da89af09ba0d1c3d587fd087210a40ad45d18fd2164402685a916ca0b2c0a7849910ba144468c886f09ba174428987ec90df0bfc43745118a26053c6ad8b6509521442289c14f009a217427f85010dda0e5c01a863d1845144626e83470b361eac67b404d829e0f9c6ad851109b603dc5b2849909ba0b2c1a3851309f6367c521859b0b6a013446289630d9633d46764513829e356c2888b651a4212a41a383550b3634b46798d668a23053c1f384c1004e14442898ce916ca0d1c11e86750c32367c27984dd0d96290a6cfc3551a4136766a087ea96cb348419e814f092e20ec5b28cd10c32346401a85011ab6137425483470d9633da6c2ca330d7d356e1a98d21829e0b2c02583e71a42169c1b24d218932319c68dcd1b11d22c0268dc25f03ae0b9268cc4f909fa00d2674c4f118ff13d401a47a99b46203a168c7a90d95053e0a7833b05a2127a5cecb7b1a350d4663f851e85a3053c19d800905a20d44252815f1a310d460a7833b067a24e41aa83470fd61f8c6d38a3d0fcd0b460a7835105a127863db81630f410b460a7833b094a031c6d2814f06761294063833d1272278427d84f302be13fc01a83970b360b42167c2cf16190b461aa833d068e26bc1a98d9f02ae0d4431e802703a608f433a82130da60b443444b67974a0b72167c2cf05b927860a7833b067a24e42cd89e095b31f7456c878c93c30d541a384dd13c12966150879e93c31eac674493982be2d9c66880348ac324e43d3439f8d161bc44db414f8b6216d44f082cb0096053c2b08a59072e0e7a52ccba9093a21c21cfc39f1052266e343849d13350e7e16983db06022e74169849d11d20b940ed81e10baa009c079800d073e34e24f0c14f00960b2c52c825f13c129662b0804b059629625cec65900192966414849d05be23a6130800c85a7129416985de90e3097c6ad46598a0209840678b4f1a7115862da8561029e012c64481db0942033424f83c5059621c416e88e9059e1962438c86510e20834006854d14be296401a45698c5e2e722b0c04b029e32240ed85610bb615a469086598cb2084a690c14f0096127c1e284a1019a32240ed85610bb629042b4886510e236b40064c29848619d20a7c5b5029d1eae6c286ca8f53) (q (ReplayFast.packedGroup 6 0x340c586dd806a140425042578dba33e4250406780320fe45c582650d061a1c2a58895001a01b43c282990fbe33fc3f5831104ae2d8c3f0870709ba019c4b04257884a335c66c82571afd33fe67f87e498bb17d400c862f04b231740118021018e01042838b4f064634dc0f18cf11b4b0f1c0064d85809a18bc6cb80270d060efc4b88d370cce1b8a62ec5f5009a07dc01380190c5e2aa40ed82f9187e214400645f5803217d45c5c6ed171530a604b800c8beb0fe420980190c5e16d462e85f5185203d407b8d850bb62f846d1c2b9051130a620980191b2e136c6d187038d060efc62245f58b6a104c00c87031852368c01182b90be9368e33385b5002e104c02680190c5e365c26d86830a9a152c1df85dd18ee2d8c4ea8a4b191712541d34c5d8b6a0fe400c8c5d191533fe3e4891b92361e7a645c4130f4a18bc67f80f501ee28b46c285db17c2322c1434d858d0e15340c08d4c99ff104c3d28d97061a1a1c2a68181050e32ee036800c98bb00641fc85b508261c0c62e8c2984b23534209862f1b2e136c341841f136e30a262ec5b507f2104c3818259003218bc6a68d9709b61a0c2a683bf0bba078463b810118ba2d8a63bc6d718ee129a44ac4fb001a025c1c843f9803213cc37a83f9112a1bd431784f30dc21a14341898b0dce311c68285db078e33e42508cbb0fb933e605b82d9064932ee25489e1040608041438055087610943ef4bdf80f22f7a65cc4bf1105327630284cb10b61b02635c137197d30fe0ed8bc0987b132418086be985b12242224c1f89921af25e7c3bf06012f2e44287e4975f0edc1dd83829753123c1558077025627f25c5cc3f17152e263ac816082cf1cd40b345c9853e1722592c1e302a9275e34289d719190b0612482ed111609c40ae81ef007a07441608d38866f12245d742578a561a0412a825708ae12dc3898761164a1c044a0833696cf2a2465c870096c317ec3ba47038302052c0a38702964b0d2c218868104ae09543804ac78d82197c3614a8191ce197c5c6401980321fb253dc25f1b5929d609c871c94c7281c03f4a5f84be0b8a521c22f05bd27b60e982dc922f131448b8bcb0d7a233c4d580e9197525d60b182a70869043e21183a10a3a043c247812c92d3281c3198a62886b10d434048a192d227b2362c3010d8909ae135843c8caf17e402684c50942127c3618bc30d7a11341df86570b1a02dc17f8d16913b17c42ad81f90d650fe621083f8803316d400c48958cc217f444a8a06895f17f425741f58be207d244ac9e110c3148c07284a08fe32bdc389407f8a9a258c03f47a58016152c64e479d801a01fe01a863300fd1df62a583c70eb1062e12e818a8eeb0efc5d4476786220b923a5c2611486307c01a47038a0e0efc2ef45f5804e2e9407a82888a1f30f4013450d818e129a283c259185a009a257c2f90482076c0bb82128957033c1308a43116e0b9427e834d83c200d219ac54d04be297a091c2611485007e00f88530ece20f420b81228367041c1a7401980321fa20b0cc671911054e2a583c716cd00662d387e30bea00641508161098a17e45e5804d0d86016c22686fb01e6009c17f815282c317d400c82a102c20cd42fe865f0cc2281c633834d03661f9221bc7b315561e721a8cc67170201f467f434d8902149c0768ade866b1f942fa80190542058419a81b38f3e06cc36586250c4e1f843da87eb13fe2a6c57b850c8367238436783110fd601041fb8a7b0fc206cc3e44335809a1dd20b0c1610fc90a862fd83bf083e0d7426183ec82c305843cf418f85161a020b0c18f0bea006426e81610fd61f8453d83f70a1d09de2508bc31892113405b8cf8842f319c0ed82770bb9058624084bb11422e241a88d4f1786197c32b80e5021e0134096807f088e0166037800c80331f9400c85a70bea01643f185f9009a08645e381610f421e9429586cb11c2189c10b84a9095612bc02d850d126207b43ce889d004d05865e385f9009a05843ee427789360b8a0b0c2190d96189c0b042198bf20efc20f84c907d90586470852b0bf21f8410b84a9095612bc02d850d0e9605840fe8895086e1e6c13b87b4842f142c28480ff0e3e1d9420b834d07a215620fbc3bf083e0fb202dcb110d8501662d387e30f3e016400c805b0ff61fc41fb899f14f6063c470850c83672b2453a41598f8a35ec4ba8c6b112a0d2c0ac405b80b2006402d418b80920a1a085c4b7158d016e29586cb0c4a1b3c38187eb0fc20fdc0c5833480b317d400c87dd0a561b3c3f580590e061f7a02cc6cf0622238421183f908a2062c52487b500832e9412c801d85be0b74063875c803317d46c2810b0fca1e7c15087dd031e14ac5e3805b003200743a5816103ee22540d9834b0fc213942738a810e3e10a4388801100b210ec2838681008202a202dcbc700b61f82085c10b0fc906b610c86cd042e087c0d643f98bf601341fc410b8f3e2d846c282a102161fec409805b0e9605840fb8b24821729ec1fb818f02161fc4287c4e509ce20f438f88530eca12cc20b86b501b6143a085ca7b031e14ac02d810a84a3152c3be405b831e14ac27084e509ce016c430872282170944463810a96c336145b087ea831f063c3138bce9a5b1fec1a68d2d1b3f0f5c2ac4b618fba2f6c53d850504a2231c1508a7b0a56042a3aec1db004d) (ReplayFast.packedGroup 6 0x73430e801e892b36ac1604257806e006437686f504ae116e3f584539a82335c3d487dd182e1f8212bc45304ae0064376865f009a00dc13b84a118921134068807b022e2d8c2da868505721fac3f38bcd0fc5114e254803700321bb46ce425780321bb432f804d0dea00dc03384530fd635046bf8cd704ae17943e0880f15821fda229c7eb1a82113402a82c1125e1abc6d38a8287f71a4c1c840678952367201bc0370bfa00641fd806709e628aa033c019006e197c1fd8a07018e125431785fd0bf2019c2298c5f08b512565a78685136d116e3708c89094e1a1450c8d2088a700dc50383fb018e006431785fd098e058442484a50a0219641e38035086f0c8419a800c87f700dc2fc85e300ce0d321a8c351074f095c3f543518fa21f4c2958436869b1fac160c7c904af3034359421785da2a7a0c5c3a7094100de01b834d122e085c00c8067006e0d3412b83fb0a0213cc27f804d0b6a00d403f818306120864006818b092a116a0c5c3090c5e062c68086e284af00641a682c10c5e00dc03386570dc21b9c3418d05188e176c1e383f904ad0d3600c86ed00ce0d3418486f5006e01342da835109fe140403f818307f6086401a82a1001a114c0138495818a01cc22380f9091204c2229c1d516190fee28084ff092a319a1a8c03705420d3402680190c5e0d445e184a1016e0e9e68b844c86a30064376806707f20d3600c80370c5e0d3427f85010dae0d4432c82190f390d46633849903b6199a1a6c62f02c22e7c0ed85dd0ad20f146844217806e006410b8c671912196410c88490a021e7201bc5b5006d0b06011802508b505661d381588433152c1e3893883ef033c4d08bc0806f019c00c8351006e056642e8946806f019c1a882190f36013400c862f069a07dc01385f5006e225437140378032019c10c834d06a201340fb80270bea1e9431786f50cd200dc006807f0a9a14042ed8b6303960c443f5892f19aa35fc60682c2806f034c3cd86c7006e031442484a50942140427d86d7006a1f7c0ac85d70d12091422941598f361f7c10a85b90bb608e429481871a9235fc3f2857b0afa0fec31583690ef61cec393870504aa0b0440e87fb0f5e34b40ac42c19afe335c60686b30d0225342f882c10f6d17d62fa84f30dea108c43045f58f361a4c3ef892f08a71fac6a48cd70fca14ac4a68a250f410fe62548d48869b12a40338d490433019c1a8804d00320d34376821910ba1b121a6c06706a2006431783f91b0a031c2fa845309fe198400c84530a0213fc31786d7069a199e2ed868705c917d6341896314161b721fcc0190c5e278450c83f90bea3094330cd0f0dc517d600c83f90c5e17d401183bf0eea365c2ee868718ee313a2fac01907f2009c06384530dae125c00e86871465114e00c8b63116a343a1fcc62f0d061a144b185d91a1e0f7400e4351803218bc10b83510dda0e9c61286e10dc614041fc8497128d0fe669e8034874f0084317868318ae080c4a4435180320d4410b862f1552060c1848413074e062c61286e10dc614046808034831718bc01286830db2258c2ed8a45078e095c0c58034874f00641a88413042e0c243178aa90306009458681d5074e317c6138b62874f18bc34186d312c62f0c25080b700690d4631784f30dea108c37086750d06289a10bc0190c5e076c2ed85dd078a343c341899b16c5019e0338217140e17f41a842178b6a085a13bc0211701085e03382a1042e0d4401342178032019c02682a10c5e085c1d3827707f21b8461285f484ef0a84317844d1092312413b8a110a020f1c3ce43a78d06114c1d343f9803218bc554804d07f204045b185f58a02125624b8bf300690fe641c80190dae350c00682b9121d0e9e34186850bb6080463d4217955209640208ba5187e085c19083230ba200d21c1c6850505019e2da801917160fe431780670cbe1c0c2fd85fd140e19842f185f514b60e9c00583650fd61acc1738667002e12541c1466784b601dc14381570fd635bc5e58cd6874f1c0c0c08667002e12541d383c7142212940748da2874f0d941c1c3a710920e0a333c0770cce152c1e385e1094a310407486e30d0a0a1a52dcb8b0e0f12a46b7470389f6262a333c077001a097406280530942021404b84dd0ccd17d62fd85fd140e096417d850717c22e8468d828688b7365c38180268317140437340678b6a0064317818b0bb6317403380210f4a2f842fa845b000e096c15c89c088b7003412e845a8beb019c01080190c5e31743d280230bea1c1c03f8501016e128244ac31119fd1c1e03b8ce7001a128412e84dd09f6014c04286678fbe25843ee418b98ba019c01087a50bea1a0c343854d0b6a062c006845b80e2336a0c5c0210302006403b88950f0a0a1c006829901d2128402984dd010a1f7c4b0845b0fe61fd43d0867f1449019e62e85f5009a00640338d97004e1a0c1df89710cce3112033c01900ce17d438385b503151c1e3178aa90e0d062e00b80190c5e0fe462e804d0d06152c0c5831114b633fa0c5c01916c61b8c4ea8a4b0cce322a033cc5d0bea00645c580670316365c013830d0d0e0efc5088d22831718bc554817719b2258c2ed85d9148a080c0c54cd98556152c65d8cb480cf1f7400c862f009a17d40fb8027155207b462e80670e0f258c2ed85d9148a080c100818b878e))) (q (ReplayFast.packedGroup 6 0x8241068679072a26ca3bac85f0dee1e643ba89308f331bdc44147758952132c42e88cf048219c430c87b50d9a1e62075c04f10be1a2c375884b14de08dc192811701d509e63d2860911e503ae61281591106129c3ba84c9099622541e488cf00160d0c6a28948809f1ea413c868f113e1ea442682790d1e287445486a1009e1bc451a404f81d6013a51ac7c90fda28ce18b8d30915309e434787a91151288e2f1834c92bb25743f5404f88d214fc2fb86890ade013c0a4800c943b09e450e884c93cf05d45d144918922279a13cc84d04f2288c3d489d4944b124415786aa94471ea4379868b163d279e15886aa93ab1bf424684230d461aac292851d0d06193409589e11102238c1038678936f0ac435242798f9209e4461c8c30fc1269e5fc87e68f5b0abc3d649a181f2044409848ed999a335243cc2b10f5909e63788a6f0d16213443a863b0c7a23b419281170eea1bc4537868b0f521a9443a863b11da045c62184a1094e0f741e4854104f11dd625084a707ba0f2443c877492031bf424686ab12021932426c84d0dfa1ea44d0868f08ee1a8a4d0c84d134226dc3d489a712031bf421189010a3a02cc58983ad067235aa4d3c7a9134e193637e84230a4a147407889e1025a00c40178bd30cf219dc2fe864c936f123442649a1909a1bf43d48b4892eb0a743c6495d8fc225163ee889b895a3352426c7eb109a23b4229484d8fc21fac48e889b109a25143ee84ad1a91251634782af094211ec579846891371f8446e87a91135020602480e70101213642687e092730ac4354484d8952352446e868f0f5224e43548465082603645ca89d706e6242458983e309b603d46a6895d109924e623d88dc923b1f8446ec7c911871fb418b88c30fbd0e6e1cd8814917b281c26d83e30cf122d648e878c912b251443cc0090ef6129a430cabb0f4a2c4242fc6f719822174640460f8c1e1b0242cc29b1441203e11981a48f331ff4404891d0f311fde2a18a348f8312ec24184448f5316c400c47a799da207a3d2c613183d1e8e24f8c51094d1e86349870313a91e7630a81730ae51dee20583c88eef22f43614775801615044ca4759925e1a0239dc94d0fbd1bbe25f86ef11051c761e98d9e8e0700c468e46dd8c8a285236cc9e1186e127a362c40f18a903ae5e18413078e2f0c07587a48d5f24cc3f04675878a1d62186c8dd0fc5080e42c8203061919a61df885e8cb31f643fd894f100d195e3498c2a8033169c00c462b8dda245a30ec321006918461918123001917d629f89628afb0edc01343fb87ba129a1d0c4a1089a045c68b426790ba18445c7425784c2199a10ec3c50096279c42441b3878a2e220acc6ed0c5e17e40ac86e0821f0d9c2be404b940e258a00cc0190fd100de34989d480331f8c1fd801904ae00dc31581b30cae043c25483a0806f006412b862b0366195c025825904ce00dc4d785b507f6087426e85f5102e1e9c3f988010ac2359c661842512c2187408389bf01221ddc39145f58bea1faa32bccc110ba2a022fac4ff1a1e0cc210ec3fb003218ac0d98257006e26bc2fa821d0fc517d663e8cc110b9012e1fd862b122e095c0d98259006e26bc2da87e3009620e415c8bcd0fd50fee01b87e683670064315826704ae00dc2da83fb0366043c25486570fcd06ce12b83fb036600dc22d43fb80320b5663e885d0c220bfc4a4426789f60b520d9c0190bea13742da862b07f6245c21780370366099c40e41b3806e006431585b507f610bc2fa84dd0fce1f8c0d989a28beb16d400c862b07f6245c12b82bb006e26bc2fa86190fce19642b088168c57095c01b89af00321bb433486d70c560964335c7e70fd61f8c198c9a31282249c2f2895507a60b9c07181f905ba1c4c0e587610b860cc42e34667893219aa315c0190dda1bd401b845b003219a427d84dd0dda00dc4d7842f0b6a1e6c33382678fce195c3cd862b036726bc675892707a6038c493895503f233ac13387170f721d6c0d9466984ae00dc4d787e70fc60064376821d8fd625044d183d3134612a4493895503f2038c2f282bb157a127c1d885c70272087438e45f58fce1e6c15d89af0bea1964333c8170f4e20043de82471445196632b879b0c5612a424f83b1135e33ac3f289270bca255455e83d301c6171c0fc861f14e9195e3cd87e3134618ae41287c5100e1ebc1238a248beb1a4c4ea8c2b1a1d15ee3d4882a8743268c3f542578032095c1d080370b6a18ac27d8917135e195c2bd85f48caf245c4d7885d198217d63e487b5049217d43f9894d100117d612485f504921fbc4ba87a28c57006412b83a1122e00dc4d7888310ba330416a892f072317d43ef42d58d261c0c1c88c2516c618f416a45f5929a1f722bdc9470c1e2b1a24ac00900160d0c4ca43a184ae00dc00c849500ce043e27983a1094203940874495806e116c24a87ea8ad310b438244958af6137401b89af1a82125425483370fc612a40258569089a0ec4508457b8032095c01b89af1a8212a43f1849f07621284025844d1a2e045c373861910f21f9a1fdc4fb0d262d8c1fd846f16f90fee27d811b07f5095e01b80190dda1bd422d80190dda1fac00c825709ba00dc32f804d0dea26bc6a084a9092a113441c8a1107621f8c2b4c7c90fce17944a08955124e21e42e383d303f20bc43f287e10f1a) (q (ReplayFast.packedGroup 6 0x1e6434c88c304b2012c3418925012a28e434c88c30f320964025868300da24940de8c75012a033c195803519e22c0416f84031096090c2d88672837b025408f8a91133601544e94095819e07dc28784a680db012c34187990d32230c12c84af124a033c0368a3903c2129c1df850680db1a64461879904b20a0442f804b0d06249406782ad0b66152c0368c75065600d4678804102460b7c25489091096106452586730fba18540de83a880db1a64461879904b2217c0258683124a033c15685b30d5212bc018806d059a02540e28ba700aa107c1ce85fb139a25c2025c79910be0a0434c88c304b2259c169804b019e258c3098689006201b404a8071164a1a6c3d2869d187e231412188bd185d2c9612c896712c600c4067806d012a01545d383bf13a727345da42d38d32230c3cc896704b2217c15684af0096033c4b1803100da0b3404a8ce1174e01542fd83bf05a6273625489510fb9258e067832b006a33c416f884b12c50b360678259006201b404a827f178228241664095819e014c526874a80db01b404a805280971a64461879912ce0034607804a92cf18cc0f08cc880970f1c3cc869911860964025803102be02bc26e8a09174a0f9c128836708b1012e01a832b0096008c020492594620032433c4370f5b2d3c01a47a5819e09645d2827d077e014c52684a68c2b259c65a46138ee606041068bc08c230b9c688450f877e2e92166c0cf04b2322409184a7059a0efc287435f8c162732140c6150d32230c3cc86110f4a1eb42d585430a821a6446187990c26053c4338281055e2e8c0128413176a219420483c88503150c2a086991186096465a8281174e01b417c839706be292c2ba83e51725219e067868b04b2338415689d305f20e5c27f85010dae00d41728225045a07023d6c7a50a861a6446187990c2a18440a7817d0d161a644618259019e0e5c167850104fe014c3d680a08f4b1a644618799124a1852308c6130d16184234fc53f04b205d459246158d32230c3cc861304b21e942d2861510ce1a7c2a1814f019e2e8c580860d02fa104c17c8c2f1a0233c25d1c259072e033c52682cf04fa014a34fc25917f61a7c00581751102008c6a682fb018e141c46281dd065600c41e48d028d3f2fec34f8ba297f700840be888097472e9401380c7059d219e30a87990f4a169434c88c313ce2e8c012869f0a82219c1af841f02f62e4c525839700192e8e12c8ba5174e0a0c0be8081059d1a7e305869e8c2b1a6446187990c2a182c2d282af13ce1a7c34187ac8d3f15b41ed869e90cf2e9c430c60b06be26ca3d2c69911861e6430982590a7e16942fa8c1f0bee282c2b7817502fa1e940208ba5004e31cc1958a09001a01c43a547a5877e1a7e1ac83e7105118561578259174a2e9c141817d00ee009a309c25910c20bf43d285ff0c261adc26484cb10ba2fec6c58ba7019e2f0434f88bf03a635b42ba461385fa239c45886130c2a031c28388bf15020774433832a8bff14fc2ff8bfb05d11e663cc87de9563126c17047998fca1f8434c88c3174630c43cc87dd0fd630ac2a887ed0c362ac43f38c378a7e23d2618c69911861f8449e87ed18571a2c1cf86f1184a343c01a85010dc9184629f86111a1e13fc3228675078a1b8443f8c770bc1184621b81010c2200d2613cb0103cd11b61b4846c983f16942744c0d8a020c8c3724abb828a06923d2c6eb15761e941804bf3987a1af25a7c3230c2110de21b8261019e2d3a308c0cd10e200bc2808be50c2124e624985b712712f961e380ae886f191c0f084370a962f861e385e097bf0b642ee42678dee099c5c64bd3878a18c4518887f00192f361308a091602300c0294ba38f6a1f7c3ee87e317461f925e5c6cf0d960c4430c833497471094295896a91df16c4477450d878a14340254a478ffa20544198a4712652e7e01780cd0942129c1ee8a190826136c17180f50e962e7c1e4800b03cd2e7e1e381e300192e3e24685ab0d55248e295892296c72d8c3e44b7d8dfa123421186ab172a2eb23b7c48d0edd2d8e02784f3171523d625688f516d5251e0bd89e70389230e46187e8838b07240e282270349183e3768cc110ba183c4a344e98a7e13a25a4c4250eb1230e3f287c91692230c02784ff0a0214cc5be85290fce2d8c01a4b8b89ba28ec3f648fb91f600d25c4c2b30d552c162468b0491f71bf42d8842311f52e065bc85da96fb14ac3f14b638d162d8c371c6f10c7a1b8a5a4cb490f912d8e2fb8d0496931f74586c94f0fbd1e6637b85a50f3126de37b85b3136d2bfe1af802695df17dc37a862f084619ba38ac6230e292b8e2828004958f152c6b44ac1855632c24d8c84b13612a7e37d84bf19012a0e31f868b0de613cc370474b819e1d2a167c259059d2a0612c8afe843b13fc10e4a758886364252dc00b1899295627d8c52946b131c5ef4969804225a221bc647086d28766a18bc2936308444d849498a7a2f9248cc6911861234e2a68a548f3b150c3ce46ef89e61bba454c4c5088922561328d1e878700cc1e1484d8a7a2b8a425c21115dd20362ff89188beb17dc2fa403b807607423bac9af0d0103ae04688d2809f013c37b8cb9009e217c37b80eb0eea1f2445d893087370e6c4064775809e1bdc4b9804f01d61ea43e488050ee91e6655d860904f21af4341885d0d46) (ReplayFast.packedGroup 6 0x177e19588fe8a2b08b44304231805e003413088fe844f244c01a41b5813e0444346859904ce25640da800b04be244c01a84f5019a047c50488710222177c50c850d128506d6088868d013e16644ac81b515260d9c11384f509fa1fb43ee87e117aa1f7a113c87711f600d20dac1110bbe099c04f8227005e13d40668901001a06d419f815f082628640f38b2a836b044404f8227005e033408f82670d1a166427a895909ba16142c588e50c32067c2528a97036a1b2c52341bd837a1f82113c68d0b32256443b8227001a00d41188860844f1a342cc8959001200d44848639044e1bf428a867692b3103420885849213140c652864c9203047408f8bcc91ff309c17248fb8c8607842f088611b49089e11582270b0d145628a85190d4508c611682310b0d027e088868d013e1664477c6fd163d228e3de8801141e1e4a44cc0cd0c290fee0ed85fd0bb5027e0888267013e15242a28af1019e21941be84a7082600cc1db88ee86fb033c1fd8864813f04442cc868d06fa244c04f80310c6e23fa04fc1110d1a16641be825f04ce228c04f474b94321282286c023142d0df608885990d1a143431b840b0b0a129c1be8cc48a1b099c04f81110d1a166443b80cd0a1a0c4444c8c43094e0984006833f0b0a296c2c58619036a1b3452341b58b321a34482856d036a1944352450d84ce04442cc850d02221a343a5887691df136c0f380f717810fee1fd8984914721dc44cc1110bbe2e7a444c59f02211d2e066874a90ef193446b88770b0d1d2e08885df0942129c50c83dd078e136c00680f504c21e643a5409f822216641338123013e2bc447b88a11111027e1338123022216643468af1013e18dc2c2837d1132003204fc267024604442cc868d1112097c4898035019a2c0416f82e5028e027c07b84a0813f0c3c45182af013e04cc09048a391de2702444c267024604442cc868d1112003445188e5067e02bc2538639018e161c26d822707d60f8c33948a3893e1284066864d067e0032444c1231112281c00680c711452396133841302221664346858b0b0a18e452081e7019a177c50c82e090830df442048a184be337244cc25f10f5144e01980310a26127a444c15316e200d23a1c37514b50b36264830110ba132c30281db059903ae3ee87df0fc21fb4075878c8c9b162c52085848bbf096443d440b8816101c2c241118222012c34586f31641124625380cf05ae053c34441bf8dfa16cc248411180961d0c05940ef84be302416e82e5041233d2059c04b16c6012c24686fd0b62108c35580ef01662df451284f10c9903be2ef84f502221492059c889009612342d886fd0d461a1435584d3084603bc48084f109ea2eb405985b1037e00d433b867904622c5420c82dc81df16c437e89d509e213d447d860d11c627840638b0501de0b7a444c04b0b621bf421188891132240427a85df96a2177c19548998b62275427a88989113012c24685b10dfa1a8c35584d30846222444c890109e22eb445080b3971202cc58284bd09322e5a450c5b1037e00d43198676913317d42fb88fa8f0f1e645e08786911313d40a9486184c2239242bc24303fe082416e4631972e12822efc2290ced153e43281dd03a62cd400645358a7e076c30185de89f30e6c42b856c88ff091c5f6439b8ae2083c2b6433d819a14d20a9c14b019a048c438800c829700bc0188be481370ac450d404b80961a3c02784fb08f6357c23486f1180101ae3e282470f8a25bc3cb404f80d6013a04ac5b308fd01ae2d8804b08f61a3c13386a900d609645ca82af0d12026c19e837706e6025431888a10fd6153c27e80350296054c173857a82a709646c580c70f31025612c8689117a0034067809509fa316401a805304fa1e6204dc2af04b211ec347853f0fee1504318800d09f213f406780350f322e9413d886080d7012c23d868f0b621aa4133809b0566054c03587eb11320e6a035c2670b6211ec34784ab09f213f403587b1001a15041aa8a7e8f63150c5fa406b84c2033c04b803500a601ac471879914320b2c5da89ad13651e6652182e2895711a4232809706e6053c5fa800c82a7012c23d868f0b621aa404d82b304ce1e6445e815309ba24240068261019e025c029805509561ec43e38889103d24262a583c71a3218cc5a94153980a11a40a98c288f4b19e4337822b0485026e3f6809b0f4a012c4b986f708b522660de87dc8137012c34785b308f6226423f88bd12e61bdc04d84dd09fa141c255c9590955141e006809d13bd026e283800d10ca28642348507001a026c255826103ee258c1178bc08af71ad4359857b0bca335a461cc170fc522f612f8aa68f4b1fb402585b308fe1a3c23d8799184618c623284690a0e0ddc31847998d1e307c394835519451aee6c687dc809f35dc027469d92fe1f2223fc2b108fd1a6e0f382e08c632bcc30ac4a71822128219ec3ab067a0f82309c7ed0a1f1f943cf899d0fcd141e2328469067e2bcc253441984220c3a1accc9d17e50b4e35d8301077e2ed2166cab119dd0a061ac856c838b129c06384da80971f7c3ee8699118630ac02541bd8fc6369c499404b8f32217c02582810fc206f40e28da70fd50716405881f0f4e24f20dec9330fd5012e34c88c30f3201b4615804a80db09642a681e312ce33243188035019a0b8c5b08ba48097))))) (q (q (q (ReplayFast.packedGroup 6 0x187c0e7895502ce1d3a05cc4a1019a187425080cd04b220446248337093e1ba4348803516b602e45d28017083e2ebc1d440b984b2153c5ad823f058a356c5d240af815e0ad405c40af801e02e424f89ad015e0d841a3862b0e0628fc3488da0815f02e400780ef03d218f431d80ae81df02e415a800f01720d841a38c830c56091424f84a110ca26b420385d10836195c091813701de0c444518cf31a5103be6d78d3b03ae097c16e8211041203ba091c489075a00545a140b98246003c64182450172131c633817f11c605cc1cd85750a82081c00682cb0c76106c33942cb948e00d2160cc01094d05fe40c80b8824718ac05c84a91a9202e4633823d098e12a4007863d1906091431582670642074c37482390d061a140c3839b13da0b9c42582cb0ce605fc15b81230746072452087e882ff12243f48331002a0eac3f183670a4102e65fa800f801e13fc280803502fe18f454b80b9056a0d7465f8bb51b260314013823d1816297205cc17f01720ad6254836105690afe0cd8257802a070a122c59b003102e627f8501001e00d40bf835d197e0314013823d017218ac54b863d1b26288c52e41dd8582296a0bfc00f03ba169c0bf825d189201d46338c09048905fe00781dd0b4e13fc28080350c7a002400384dd0c5605fc25484c718ce095c471823d0ce6105466a8be482ff169c31e8009000e02e422680731422238c1e48575004a107c648817e83bb003c27d81dd04ba312403a883909320af6526805283bb20640ee42b58c5636720eec4ff001e140401a80b9190613ec00784470c56077422640b9801218ac0678bb504c20c8416f850d0791003e05c8361001e18ac03384ff0a020d741a9800d17da29d412d8c83197e0cdc5bd8b9d050605b415c40b98a0213fc05c8034848b05f42ba40b9801e09dc05c814f11c60c5205cc62b00ce003c226883909f6320c31580b903bb28440e5c3b102271f8c3f48c850fce1fac3e485e50a5a249c2e387df0f1a0afc15e40b9864209645d18b970cd5003e28084ff006a003c1b0862b00ce003c1a9800d0c7a0d841a3862b0a0202e40898a4312223682089ccbf026e18f428084ff0c562ac40638419061e08f4077ca5d089102e60078cbf06a6003454b84891b26122431e850109fe13ec3158c8306422ac406381dd08320c3c08980ef009a08f40cb8673056a0e6405c400f8a0213fc01a84ff0396169c0a78c3b11be15c41af839b0912178c4718c67089a04dc5c284a50792002c0bf8c67089a18ac1a6823f026e015464184fb06422c7c17082b7048a08b400787e88397072c40cc62b00cd148646d8821104a179429041c1838227ac11c4331935e20643f1833112f914863598824839713fc27d84dd190611142908b9f089a122402a8b8501ce12941e4800b06860cfc0e589950625072e25283b10c7a18ac190879912861a140e5822d0b1e1f8c3f587e70bca171a605c211041e25ea52bcbd90fc90e2628084ff0d2218fc52b8c5f001a0e244884c09909631823d6c1b30f592ef601883c51815283e15b81c082df16bc0b74569853e0a8c3c44369925e20d43da87c9177a1faa189c7e90fca20d43f187c90f6a2ddc3ef878d08be0dac507895b06d215a41894c078d2228fc6218324980b165429e839a9803101c19f861497eb30b455749ed864227b25adc54f16b524d60ab8272857b0af4431400f906a16bc0e081c702ae003c13987b9126a1e224a1c86112852fce64187e897db2e945584943888a11342448137128524463488af11221292e19f8a4a879f0f4c1e7850897cf20ac296881c97cb14244094bcd86ea0d125d1c52917ce26ba4cac69113292e7e011835d0a412e5e5788be6888f01bc244844697270fec0b04b819786127c25083bf0182281c05b4b638bee2e042b74b618a7e0e6a0d9c645078a21fc0d945dd8bba07fc3394b53886e00d259ac325147d2c96120817703912c8663384a91a821ad45fd817d0a861504173897b001905ce2a181730add2c7e06380f30f32317a558c25f006a077468782dc954f0aac62d4a5b903a1f1455587ae948f032c30a45678ace0132521c04d197e2c540684a418d6a20744bec7c51af625f2420c547108200d212bc32104ae0032517c2f50971289629e8a1b86b61ec44748688942f127c43285d18d22102c2a485d093bf066c65649d586ea0e924e9ccbf08891e8e3d183c90c2a008c60349cd833616224e3c25914a20be410082e293831a2c3788a72933718d443a48a9933602e2091c8a9088a32a433381228137122c04d41b389fe19141e281b3094e152c662499b825e03b463249858a7e30ea4b8c487114d259e3e48bbf0f691b7e24582b284a30944624800c892b0c9436f8117094e125430a4963938e22a24a1cb8505c1242627f864891f7097443d47458d1a1d123a5c3c718151456088868d013e14542808323181a279459e86eb11421a6e06683230a0200bc47f825909421d2c209869a8a2b027c088868d0de20e7c612803488c30abc3c1427d8c9600341ba8a2e84cf0c8448c409f8222027c0da85470a92151413380cd023e08c2133c8fb04ce04442cc81b50a8a15242a38687013e1a3457880cf0bbe00cc31c8a390f32240413e858911ae145213ec46308c2014c13e86a89203143450c8cf691f70444477c5990d1a23ba472c85d1431) (q (ReplayFast.packedGroup 6 0x8cc0c187eb0d5e178c339824f1aaa1f843cf84ad19aa05ec2ba83990385060e007845a82ff003c05380b70fbe18f401b82330d26252422d40b780a602da0a7c02f0e96003205bc987016d04c61bd889681df029c190863d006e1f7a053c0ef001e029c09887a9029e1f7421287e50fd61f843e48c37134d053e0778131014e02843f287eb084a053c0b3c4ad0fc61f241278552829f1f3c491880a826303bc00780a70066014c21b8321014218f400c86e90d0604c40a781670ada26b41f381c482cf238c30580c70c61053e01984a1093e031c4d684f8826310dc097c7e70fc2230c3f541238d6a25443588b3f04d217ac63740fd910205e401340ef801e029c22880530d222464133864b0466252405c89190466151447e40a780a6029c05bc63d00321bb405b8229156e19c205bc63d0dda1b9a053c21500a61a4448c82670c9608cc050842512921f8c3f087c9049e029c1b3845916d2138c26f808f15b9029e34888910b1e1a02029c05318bd01ce256899f12a21e444b085090a160fbc0534053814202dc26e8053086e13ec10a87c900e61f7c3f2842512c2093c04780910a6e20fa039c4dd09f601ca05bc053016e0d9c27d84dd00e6028205bc5450d22191c5274053801e18f402981110d161b8c3788599046608a446a8589071a241a029c4fb0fbe02dc27d800f00a6137407787dd00e61f944b087e706d6085429987e10cb212b4285899f12a2029e07e80a7054903be3f3800f016e006402986ed0c1e1f7421280ef0a661d62077c7bf0fa6092453887750a5209e2029c4fb0fbe003c26e87dd042a1e444b087e100a612b45b585090a160f3c1f7841701fa181a029c7eb0642014c63e40b7801e13ec28084ff09ba1a4405b85910a7a19341b380730fb902de348800f09f6137405b860f048a244c13e80ef0fba1a4431e807306ce293c29484530cb103be31e8321019e21844628225174a107c339884b07be2ed205cc45317ce196205bc69109fe13ec0078245122609f405c80b70fb902e6004800f0642033c1308b6f12021e6205bc92f0fce1f8c296873a8143003c3ee40738f221f7a037c5a31399014e42e849910dd003e00784f30dea27ba007c0a118ce003c31784c7140e2aa43be806f00e60a8431580b9024603bc00680b704ba01d4029811b0dd21a0c10185db16f225ea091c00f00de18ac3d640b98142003c25480730c5602e46a440ef801e320c122806f014218bc63384c7140e00d420d83c50bb902e631781b317261a0c68786e88143003c424806f00e618bc5c0803480df01cc6418245001e0a84317862b005e10dc05c84a9098e319c503812f02461df44b481d5047a01fc29486830d0e14fc24d8673001a1ba418880ef00de01d402980a110720d1c3f587e30aba055c4b2897a80df0c24109806f030503be237899108d20e145b2406f81de12240378bfd13fa021414c892f052103be3f480a100a601541b440b98172320c03984a1001e2f0c317824501a210dc1b08347005e345c150844901de031400687e300fe178c52b40d1805e00cc34889e50a8a21da05cc00f086e00bc0c580738a0213fc01a800f0172003c0398c83048a0a84317862b066e03440a7802100fa09dc2248361072a19bc4da85e30572184451640d180e60cdc64184fb001e0914150862f0da628dc0688353001a097403a844901de031415e40ef940e009c11e8a5c81a328dc21b84fb089a31241288a1104fa292a039c00f18be01cc05ccc67092e25a2039cc83048a003c150862f01de053c51a800f0c5e0a84641824501de053c31580b9061201cc1a983610a0204c415b80d10712003403f85e30fc61f9429581dd136a08fc0cb8399038d053e5038027047a19c2091ca071a15044e33282250bb503be5f98501001e01cc1a98123026218ac05c830902261b5c1b08c83048a18bc0a780d1071200342a680ee829f003c039862b01720c241b083470542281c01381d5148a084c2948d3e824731c451a8a630019044e1508665047a01fc013800d146a04c40684073801e01cc633849712d2317a039c50109fe00d405c84fb09ba003c1508c83185a01cc5038027148a151429f844d00aa0c4a077c2b706120da402a80f9093a1784668822d0bc607041a840d1818a1da2039c00f185a02e427d84dd1906091431784e9089a01545088073078e003448883128173140427f8b53001d02be00482ca801f02bc0078c830c56091459087ea801f02bc0078c83048a127c2508337017226b4018803301de29d4224839d02262cd453a89ad00620d741b08c830d0a034415c8383121e2dea068c9ad006600c406880c51a5605b45ce40d1804e03440bb8241000e2eca089c49f135a00cc60340ef990602bc007849f017226b420d862b06c207a41ae83b104ca091415d82591a7636bc5d28a17174604d40b881ed18f6069c12080ef0ce502e60578337001e128424f8c83048a18ac6248277102202e431e863b1b32048c0e540b9815e204413b800f093e0ec419b8c83048a18ac05c83a10dd21a0c27c8112817302bc13b8c49001e127c64182450172048e0a784f88173003c0578259057609dc6248337093e0ec41328c83048a18ac5d180b90836144c1db8a17080e00341d48027174a04d40b881d7002e07b41208213034e03be2f187eb0fce1f8c3f28abd0b8e) (ReplayFast.packedGroup 6 0x84c37b8c80842b217c109c599031608543a382131b3a073e3468545146e073a109c6bb0425085628a88dd042723bc3f04203801e14ea00ec01d0f9107a618882dd03cb20143e441dd94ca33ec14a41b584b633720c5c5990d1a07740ba8aa3036a040432886a3091a1a340da81010c6a16640ee89e70a7a002c0ba8aa30ca225cc35186090bee1864305818b11020abc12d8d4d0ae2080c0f481e501021b2c26e84a2840711043f681e594a2360a0dac36703ca1bf40da41e58a7a16640ee81750ae21a341c386a2836b07740ba8aa30c1216644f382990a7a220412d868d0de21a843288949030e2a346a681b500fa11220dac53d0ae207a43f081b503ee07920f4c34717710776346859903ba0d541ba898d03d107de4028a6483d314f4485810083cb1f345ea87ca83bb14f40e7c8fb0019072e5df87c8838b2c0460182de8383292426e88cd010a1a720d9c4a91721067e19f818b88160f220c1c11d029d059e1ba8355075105662a38bcc82a71a1c1a2414f801e140a051c00b02da279c47c803501460ddc1f04123855209345f840f58bd214b44d189270e3a28ba062c53d131102e62d5848714d50286121822504520b7203fc68d125101ae12c8283174e01f461c40538a7a1c8200ec78d049e01aa007c01d001e014c28a84f302222a0c03f8b3d0de6033c58b868b0dc2242430a82c10016151c2c5819f12a6125203fc053001e2222029c07f003a13cc02980a10066191407a80b90dc1028603f8053003a13cc09180a10f5218bc37086e70d061a1457781350db227846cb88d7064a12841178d05018a178c0a787e502aa055c44287e2826b17f451386708143028443341238d22269207ac3c50c8a0074279887f1456129c3be8cc481cb165c57e407f803a13cc02980e500fe03d4362898a80ff014c03f801d09e603d427b818b006903d63f387df01ca03d4091412f82f22202091c00f0fba10943e48bf90fc903d600e869109e6014c31a86e081cb01fc029812301ca014c03f80f50069039600e84f30032107431d866f0cee082c4f08523093e1284072857c824703d4484803481eb00742798323019a303431884bd094101fe00e84f300a601fc27b8237131501fe007801d09e6014c03f8123019f1a4432586e081431bbc00e407f80a6007427983210c7a1b9a029c6f5003b014c00e800f13360442035c8630fbd00de3068672803b01ac00e803700a603d201bc06b019e17d400e80cf014201ac03f863b006d01fe349805309221ec41e0807e820314f42c88584819f01ac00e8693025e19141e288b7020221fc06380cf05b200345038850825f003c050845a80ff01fc029800f001a219420981e7072e23945e040f58d8a1e82050c01d00a61a4c435806b80d6028429f805300fe0074349803502a62d3c0d98a1d022e128465b83f8814304bc035805300fe007434980350366046c44b83670fca028430c830c8143054c03f803500d62d3c3e4801d0d26014c03f803500d6054c0d98b4f025e003c08b84a1094e0efc26d80f501a602843f2841302b204d43f587e30d5e093c29586810be217bc4964159822e046c5638a1d1882176c6a585e3074d054e0a9806a8263026459c412f80a601fc00e806b006a279408d813080d70074029807f0d2600d40c580370dca060c32d865102ce1ea40ac800f0fba070452a88a503d2026408a87a309420d0c1d484a9002e04bc2ba8afd02ae335403541c1801e014c00e807f0d2600d40c58159006e060c0b387dd0c320d9c0e083730c2a032c00687f711da1faa0e0c7e5135e15e20c1c01d00a601fc01a81830317046c08b82c1112d059e03f8053001e34240ac8035019a1a6c005861482b3014c00e869316d902e61e286830cea17845de800703c9007605c81670a7e003c0ac87df0fba00743d4818b0fd5007605c801d02ce14fc03f863f0b222d8a0bfc7df0fca1f7421287e312461f220b3c00f02b200743ee87df084a1f840b387ea82b302e40a9c05302b1007605c8053003a05fc34186db02a60f146ac85e082ff02e40298153078a08742538687019e2f4a0a9cd0f003b02e40e086830d0a054c32286dd1092212c334801c82a705fc02980b900fe054c01a41c180a602e40d9c62f0dd105fe05c807f00a605fc3228d0f006a052c066887106b2003443282d303ee0b320bfc07f00a605fc0d980350d060f143b583588367014c03f817f0dd21b8401a83c5108e129c35b8bde832f14b405340d18e2e1c4c38480d1011e2baa0c1c6910c6a1ba2077c5490f0902e600780b901de048e3f387dd0fca14cc58687c881df1f7c07780b901420aec3f287e10fd61f9c29984ad02461cea05cc00f01de060c3ef87dd0fd602e42c8853d031723d43f041838fbe03bc3f380a10d22014c31a86e906220aec3f087eb095a305c35a89510d621f8c06f85eb129231bc0c3889519a503be3f387df01de0b5405087e50a66183c5a4417f819a0c8c374863109921282077c053130d034638f8701011e2dfa05bc05516bd029e123894c80ff003c03f81110c96014c43a407f8fd2014c07780b702fe191c05387df006e0c44050898b01a21ea41148693005e1f243f586af0bc601fc339814f1206021404b8c85127503462a280d10cbe34120bfc0ef02fe1ea431e800f014e02dc3ef803704520c443ee87e50f92))) (q (ReplayFast.packedGroup 6 0x33c2018660812f1a5466584650132025c184422786fe0e0434a822688170b2c339410989d60422203c59b083619ba093c8e10c4a2d5207fc0ff024d10162cb801887f30a7c1238b4485eb0bd44fa86b487df155c59843e189062d721ecc48b17ad0ede2cf809e8763169444641c18a82349a04ac4710d1e025445380eb03810eb624586a8846305741188af4875332341434061896e01821d3c4b512da257a1d1c3f71b350e8627380ff0a150c86126805d04e508c633d867f086908ae2a38549008d08763018320842b11bc61d41b580160872089c22b0225032604e8230818706d410a40b3801e02ca006c0c300190276064800c80a30144006404980920032003c00701390e7603c84d1089d0e366518728871316b41c4437d931e2492133c26710290dae21288c0864b0d544ea43078cf61ac421885588417082c0134073844601ca14dc2470a560a6c4bb42b185620bfc42d89c30d790ac636084d9140900ae014802b0c51025e04b8af08473047c43b41bb98ce11142248cbf06ba163208cc48706d500762d9801d09061bf4355801d05620ab41c64009803a121c00440cb85961622004c239001218e431b80ca801308e42d0868d0d462d3432d80090376160c1d640098b42007411c868d0d46196c198865d05960c94183858b02321a24004800d19520e2c64741198b42007411c868d0d46013c32d833105961fac183811f0232274c2548cd5114208c211cc01d169a0a6418385a10d1a0c9411c837d0196027c2c38585030e06640dc8375001a003c027839d070a19cc58a841914022f040f281dc873b00345e4844a86fb0de42c481bb059b106c1d640cb819600d211cc01d0b422d3414c8307064a013c0078033033601bc64b8c330d0e2bc41d087eb147208fc1be8327073a08e41c582cc8743084c3e084bb026e32f21cec44b00aa04dc0e2896681972bc42a48687001e032c00484dd023e23fc6ab438d84261f0425d8c6a864b122c1588b4c803b044400e82b10f05027e19288d8803b044400e85a10d1a013c44f845a803b0e34007809f0f6a07944ba801c801300240188a46871b06d408840af8d0e096c05743078d1a2e6213fc6f916e5098e079820d04fe0c1a067ca6f0c92033c684425d85c61e640f342338466068a101c6fd0d462d2c353414d80160024347847b06e61194235811d0a0d03ae4ba87b4815f0974652890c809f16c402740838f4e1582027c0af0dee020c640804f0d4a1a8c24982b2809f013c37b808301d502be02786f7010602bc075c68b0d8226ac54a868d0d1e02ca057c6f701062e3405786a30d4a0a644db80eb08ee079400e40eb8dee02bc4db86a308f6121c07540af8dee1a9414c89b7010632045c686c105ce320c36389bb04061f7400e83110f1a2db423f84dd12b61ee2041cab5009f1bdc35e84c901061bdc35e86bf01ee009c104867908461a3434586f7122e013a041c0830dee1af435f80f70d460e740138b110602082433c8671080a146c30c8487071a003c0278a930c72162c0578689029a098a057c00f015e079426e86d10fd9020e37b86bd0d7e03dc34186a3073a009c58882090cf219c4202851b090e020c1c6800f009e2a4c165863915e22a44057439d8dee03dc01284d707c61e9428a89bd060d08de11b86bc864b11ec2cf837b0e8a1044192435f8b4e0d7a1cbc35b0ae501c6038800c872b003c3fe43938a7e17dc53e41518f0e1e640a888e88713121c4c242618a7e22f43948a7f04c20d6c0064377944a29fa1b5c5b10d510da63468a7286b30964171415383860e4c1ce815286a30d84514411785c60b7408b832a869b1f7c45a87b4868b091c4b7434383c6297a18cc62706321b320b7c36102dd0cc61ba83530749067601a819d03be190c11c43259996097c56a4323899a326a190c56f0ada05f445c431380fa0c3626884488303083c0c0430992b2193216cc6cf062e34d216ac3d90bb10b4e06084a4859b27ac0e142cb8c7218dc01a42c58a8a2b9212bc257141d0b0612787cc84fb123c00a827c81470dcc05142bd855600542d7817b154e279c4a3890504ba0d5400642238d96088c367423787ce23ca03ac44508920fa42c6406b80d60bf4360800f098a027a035c2fd0a2a13144738075055a01ac1f48487088901d628a8487098a239c37587ed0ffe01d403e82370c0a143a15ac4b5054317ac35842958b2e14f42c5427d884616d41d64277891a09da13cc0b90ee109de2d88b0884d310ac4ed41b5855a06d20e4c48b002a22ec15888a9006200bc5d6866d17fe2aec0e440a388fa00541558099012e028c00642678ffa12b441942278132025c113800c84bf1a54231811d0c990186030843a84a319fc1548270825b1a145db40f1975a00c4530851d0a4a03c409642458d1e1a3424685ab08461bf45be8b8f00662e54650840f0759056e42580f70a960f9c19d815b004d08b61ad844d109615ca109c48315bd073e00787ec80ff01fc0c585990d1a1ac46a085e3152615143168bab039d06d611689c111de084c3f081b50fbd084e10987df045b11ec3c0421388c2179c56c41b589c21fb203fc68d11de06d4156807f0fc21fac25689710fb906d62548213045a16643468449088a06d403a800d043b151c10e423784b221ec66e8c98845b121c109421d86722432109c4a9001e) (q (ReplayFast.packedGroup 6 0xa7634286b10d6612a41738d07053a1122160c04f0d1e1a3434587ed19be349436542a7935a107a0e5c68f0d1a02cc342868317260fec50f8a53018e072c0798a94853b04dc0e541f18d161a1434181171a262772075c1bf0161036e25d80b28087151c2a48c20807f093c4228a3b062e25fc59b8b4507fa29b40168043007e1d4434089c9059207c4562401b8036036c075410385822d1206ac2c3059203540814139991a122403d8138851b168c13cc37b08fa025a13ac46f11e109b656981791385091608884830df209120f1c6fd022212ec109848308462c140768af8817f150c2a08416811f2584047836b0d9e088c1468adc813b078c0ed809d017e0ef40134217805e045a105c4b514d107ee2378350801b003401341f380f62fa40bb8c9483570d4c22241698bee082a0a1c80d0bfe09b209cc353089504162a28b2e81d70fc428540bd83b60b8a05dcc67083d015e01384cd1195011663584488077072c1e38ca28053003c3f68029008a0bb435a826515c61e6c00280eb028500a617680bb0d6a069c0148895035500a659d82ed0d6a0f5c01d81fb04921c2c13c873f0051011605d87e880531a0401480010272015c161402980762cec0fd82ed0d6a0f5c38d87510e2e1cd4385873f049205a449381d1008a02f401481050725050e0d5824900760bb435a8b3b07ae09e434081fb0a0a0c3413840eb80762cec0fd82ed0d6a0f5c1248217054e09c40d585f3061a07ca01ecaff0ae900ee12482ed04ea2cec35a83d701c200ec2a8803d02861c2c2f9873f0d0216f407541f39676092434083170b7a34e20a1c249001e02ec568814305da113a0a1c317106100f612482ed04ea1ad40708b3b135210cc01e814303e62b441638105017a1cf4396829c828700f421980e107ae1c2c398829c8077092417682750d6a03844d4803b086600f414e82ed0d6a2cec1eb800f04921cac39887390e162bdc0f98ad1103e015e163831b017900ee12482ed04ea1ad40708b3b07ae26a405d868100760aa402b881b164e1fc201dc249167636ac2dc82ed04ea26a405d826500760cb440d403b85da1ad40708b3b07ae092457b8af50e161c6c39f87310ea200ec0e8888705da1ad459d82490866017434080bd020a34e4475845b02850e4e0f78d38861b10cc25c427983f6327c22340bb801e02ec3f6423992b208e2075c2c3058e041455240bb88c202ec24182ed04921bf407587e30b4a1aac14c888b04e2055c02a827881d702ec23082ed049203ac42c879e81d7120c13281bf01d609c402a8ade84f3120c2d283b10d060c3444040bb8fc20bb412489ff16761ad42f183d7095202ec2a8827902ae07ec4d983930e361d2400281a702d204e453c8cbe84f302ec176846113520a6413c40bb85da1ad459d83d713fe09246d585b9017617cc18b8ad081772cec6d582ed0d6a12a42308249017622b413a40bb96760bb435a84a915ee16e41eb89ff0492057438d875103a202ec594429d853a01a2230c11105da1ab41248265057625743ee84610b321bf424686ab053209c451080630f3e06fc3c6446182221a342bb82ed0fc62a1c29e8b3b0bc615bc0ab89a905321dba105c5450415116e01480bc889f0a7c4d444478aaa2b82199c333157d1106633866716022bcc466443799460b8a097cc67098e04ba218cd3b152e1292042c08508571a545a04007932e224c08e8006884330a4197441f82be053c24f441d8b2a0062169c53104ab095434040f781ee03cc16983c7065d106625d833c815b036c06f80ac882f016422543698bd60da2106c20d01e6009a1f5ccc5094a2f3c0e543818e863232142c07b05090c3e02c8448848b258c08840f1804a0fac3d240b1891a02c45ae8110816303c424685b10dfa1aac2118245089602c458942458dfa16c454283e101e212343558423048a09dc0588212848b2c1c019840f194103c621186fd0b62123400b8277075e0ce41c0824506ca0f8454280f0848b1bf42d8848d076209145c4425d8a8e1524693423b8b2629da105c62d0bb501c6038832e8397072c3cc84a1094a102401a41cb819a21a20e2c2f304762bea0c8c1370389043e3da810f0fd2150c2a08445089628a402a8059009203ac0c889b30d0e212c1f588b1004e1fac10282e303950646341810f0fd215042a1844b00b203ac024844514521ed429f868702ae158c35482b302f2270c3f5830f111609743e4410f8d32104c3da8247106a14f43f285430a821a0c2948361088a112c514805500b2043c0c381910f3e24d42d782570aea0fac10544138d0e0e5c0e0844b089215941d48286821f1ed4123878d01d6043c49087de821f043c2094285845a05f4574844b05060d6c646422d850a08b4144441589c2073a01dc069000200ea020c00f0fda04443d58a490d9e2f2c1888041077e17ec26184a5043233121d4c9810fd508b6343822d19190e5e1d489c306060e5a1d4c415116201f4182844d0ad60d6c1d44415882e10543bb81c18a86070220bc44d082b0d8c02d439789b2270c458817d082a0a1c3438397191910564e1817d09b222c422185730f3a0702209cbd717de25e2208c20505c106ce2ac86b1068e06ca201c6fd09061aaa1c0c02308420f9c57c404d809a1f021b4c5ed13c62b6c576893e8613122c46a40cf85660da204cc6f10d1a) (ReplayFast.packedGroup 6 0xd844c6816f091208544828157180a178c0978bf5159e137451c8c1303ce2104075801f020207a44978b3b0f861ee43c4856910c5040651d88328177165429e8361109a32ac10a8c0502020de40cf80ba8203051c2ca8361120a14f446f8101052a194c0db423381e6212c56741478b2a14f461d8489090e32ac10a8361120a055c46f85e30c12213447185f7046605d40a38145029223f411a820d089a212c581420d826e0834171426189ba319c5fa4235926234cc6b8801e8467165429e88df11c630ec244848706c229fc1c0807d089a212c15c8282803f1f5c3ed87b30fb21f543e6878b003e1f3a0b7c54302dd08663168672838700540e182bf033200d402c80b480770ac4262803b19460faa109c017003a16ac3b8848706c2084c1d582b306e6104c65b403b898a00ec35c8218817f122405f413d896e12d421e827304e20fbc09e82f316ae1c5a101c0db196906fe1238aea8323169c1b08481084605341d78179002d053624084cd1599007e15486b3127a280c17986230c42068c00f414b80ee036c440411182f22b4a087c14d194600741c488bd0322203c6718329006a31d411f81e11ac216dc00e8c631362070c339838f073225e4225409584ca027c00e87dd090e320c2d887ed02221f7c0a58939029a025408784a9037e204422485bb117a25e46098d19070a281c649414b813e1f742438c830295043e132809f0fba121c2d8810f0d5a007464181190fda0acc0a680951946350445e819119c60ca401a81e10d6a0b9c6b0419183221104224410f86c2043c10a41bf895201160228810834712c415041118222027c3ee848719061f943f687e10296027c3ee841511c2088c16889f90e3e0e243f189ff10061fc20a5c1110fca1fb400287c90f3e027c3ee82650c26068c00e85a504c104463f28111090606fc3cf814b03470a6c3f140ef8a92151c65d80ee834307843b3418b803a080a04fc09f0267007459140c38342068c11982350669027e007842f0222027c21780c3126214543e4409f813e10bc3f681110a2a00242a287c9076e0b2451d409f885e007443c809f0222062c3da409f885e027c1328133095a0d32099c133085e003c28a80c30f9211843dd4133885e0442076c0ed026509163f5827f0489027e2d5804b0a7a027a12fc541067615b212dc25b17890196450801d0a7a164c1bb405d80ba0194427403b898a0d24063803b161502fe1b080bf062908b61bc82cc843b007445e402f806600bc0a740b58252307405a42179566265c449859b0c6e097a109c36107560ebc20083411875081e24582af050907ee3b0871283e316bc42181fb116209b20f1c53f0439075e12d886c83970aac65741c9983a0cba0b9c0330d122f8c596415f80f60aac0bd822c81930d8c064414b803a120c1d8411f804200dc1038880823b169c56940f7823a245206dc5410a8632ea064c60b0ae902e65d287988107038c25c40238106205a00cc02f019a0064011800b019202e412c88ff023e128425484c51b3902e606480230016033405c84c502be128421883bb01d60c0417540b9819202e400c80cd005e346403384a08193008c0a583c70a96057c63381db19de084459540b9801e106400c80cd01f602e426e8cdf1aea128205cc7eb0fda1b2c3f387b50e2a1f82011c0cd017212842628d0d001e328c01181db0752085a05cc0231946047c08e866701ee057a011cca30062226408f866702be0f2401180cd019232fc504844d088a02e41738019019a22fc3f58dab0d6502e62448bee8033033401880b90032036c651817316020b943418c671a1a057c08e80f7079203241ef814705d103de06682df16020efc43880f7004d036e06d85f710a208640ed8c6681b70d6c2a0800b01720064066802f11fe096406d80eb1a19036e1cd840501b503ae005802f18ce079c0af844d16560eec1808c0281730334017801d0f6202e46338d0d02be047c075844d02e60eec1e3802703ce03cc59541738f620e3406440eb86b60e3465f40b9803a033405c835b19460e346218b00817300743d880cd01722c043438259073616b406dc1eb0ae6084420840b9823e16ac05c4019819a047c68680db01d602e400c811f019a343406d8c0501d7033408f8d0d0236159c621835b0bee328c0b9832e81b7033408f84a11a1a110c20e80b980620e6c5b08541113102ce2f685eb0e2501d64f887f4809b16cc1568402803b1a3c34680b30d161a1434180b901b6084c3e0848301d632fc53a80cd009a01d4108820f040a0b7400e8acb0092331c0aa401d8f8200741198a7b1a5d0136347868d016602e43e080db01d632fc2418213009a072400e80b08393039c565832302e60122075c0b90d1a03ac0dfc1bf03c503ae075868f0d1a02cc3e080db1a9e2c1c00b827680830b2402040b98d1e1a2c05c87ed0fc21f7c1648a3b0f9227a40e540b98d1a072434780b301720b046ba868f0d1a02cc24381bb004a11142248cbf06a629d40248ba503ae05c40f841c98d1e1a3405980b9058216c424381bb0d160a740e489310f920bb46a084a9054e1112176c5b10d1e1a3405984870d161a1434180330836338c0d1885716020bb41d28353198a075c60a8a7a85db106c1b8840f198a19cc1078a7a853b1a3c34680b301720b046d5848705390b263f084150fbd)))) (q (q (ReplayFast.packedGroup 6 0x3bc48e41d78d2a075a11ac23d089108ce1198145898a05142fc86c2828b131412a83970d821b0c1228449089a178c32f865106a60e1c646828702ae32fc67381450b1208d212bc25d042d0956262807d048b233c361423d9422363c222423b8782345211ac9af0ab61f8a09ec13d004d08ce181830500ad08be36381e505921b3a116c22d026e129425083db194d08b6224844d0a2e0f6c24f415986a60562115c0c7043a234c6624195832a1c8c14b872f012508761e3854b0bb10856343854b1ac1084e01384cb0d850716668803509ea127a010c3c500420712108c5450c822852107cc870bb1006e178801a840f17641fd8c8683ff0dac4e2883c83f715642af853103f233920e9c53d11ed07164f08d4e83870efc24f41c184aa2d9a08bc1ff047a045a0ddc31d0e3d062619f81888373137425041b585060a1c0bd809e836714f42c881b50ad9069626580268323165c29e8639033608fc2c48673070a15b201bcd95006d062e24c8cc50d8615041408300806f16a40c28037018e33142a0825f0ada03f41f3849e806f16a425084a70996132412f83c90ef6009c1ff8241006d06162a189b882e716a40bd876d038215d20b5c24700cd007634a88e704b2075c34484cb0992151c0138cc5024a00741158d190855059e2cd827882c31224465414d8a923592017c02f0941043e0a6810f11c602fa0a6c191029a183408e40198a7a006202cc27d06f2005421183310482070c107816b0ce6016405a82ca8197066c06541538256130428f40418cf60102039c4e100e5053e33e83ee806711bc019400d807e0032057c685015d00860108534808319f4020413988fa12aa086c29f021904ce356857a806704e401940578902015a07ec5a901f903c61f180f0824b00944e341198b3608b2088c637080d043e244839c8203165419240f78b2a059a079c2ab020103be26b8ae681cb14f407240e7817e0d842448a2911c500260048d1e81a3002466d40cf8012095a058c00918f5027e00482b8813700243f4409980120ada04ac0090dfd01fe004882e80d700243fc406780121f0a032c0090d2d013e0048822809b002440d404b8fa6236c3e8400b801632ca020c52f0a62034201dc009190a1fa2006c5db001a176200ec2f903a60d62005cb5907ce07145f48ac1174a0492004c04f0fd6002c00487c900521ed2005c00b0fca002c09980090f920074007804b12e2046414c81e5123500ce64689d706e603dc44740198d0e03ba005c04f00fd00260058009012a0062005c0330016091404f87dd009a1ed2019c0b10017002c00480410f69002e00587e30a2a00ec005804f0fd636ac00489af0365002e28a801d0066002c2a0835b00ca081c04d85ab14fd0196238803306b6112c5148541003a27cc5eb4033803a1ec4019804704e900ce0198ca308e2002401d832f00b206ec109860d022100ce019804904e900ce00e87b0801300242f180330a7a145400e8a1b047500ce004803b1b56006602787ea80130064035800900ca145200cc0990b32039c00485150076007400c88a10066019c457814f019e331430a40cf8a2a026400c80e7003a00ec0048599114200cc03388af029e013c3f583ad00d606d44c18aae80cf1454004806b01ce033c02785990076007435080f3036a019c22240f3801201ac15985150032007401d85990132228401980350596331430a84d5147100ce01981730d0e151c66285de819f0c2406740e787c21452035c06b00ff01fc3f540098a2a00ec00e80190012289429e8b8710f621046514099803a166431a899b0de20e7c33080991942270433b840d0372162201dc515003a22f401d8cc501e500ee00e803b117a058201dc03b01e6007451882db01ce2e0c30285e30e0d039e00e8a3104b203cc1a9844d088a039c1ec40f3803a22f4087803b031628c412c81fb0b9a172c1708211109608541ab835b004e0614079887d0c66194432a864f0892069435281530dbd0856226844501e60f620fdc01d117a00ec087818b02c30584428418b9946174c6ae410f8076007419a810f02c307840ed801902c2319c01a8409163220a416d8a30821f00ec19a801d021e1a1c5f08ca2821f28c466282e48077007401d82d7043a28c4662403b801e0064195803b045e0d645d283bf189500ee00e88bd0032003c671832b16a2085425084a5078e35740fd85450076120c0c5403b803a22f401d8019001e053c238810e842b007445e803b0fd612a4633877d12ca0542087c10f056604620fdc48b061d07a65cd811683cf255c21c41ab8bee06aa01fc54d17b90006463824f007e000453641c1838215946d441cd8cf62cca0e2c07b1a4506de1e7834e8057139c01586ca835714fc18a401b83fa1d543b2801b05ed05be0e6816e822316bc08841a9835635ca0cfc1e10a7e272a045c6710a3219ca043c97f0116021c0ca410d848e2cda04ec10d043e13b2006c1e103b6027401a83b9078600320b7c5c30b8a14e41e583f503f60eca0a3c3e505a904f64598d72825f14ac09383a2820305ec10182bc81d70244148810d12c102ee46083a710a902ae1238b370d0207144438293052202ac3c783a708ba2bb44b040ab848e018c1a2843b015606a409e401f8b2a14f446f85f70b2a14f446f860901761a446558c3b090e1a140a388e30466) (q (ReplayFast.packedGroup 6 0x14657b88870462018433d867d0a56082c2a980510f29018657b888708ae1c4c54486810097093458d826b0ab9010604d800f0fba01040b3804b0f6a1f8c57b88870fda016e3ef8425074e0dac0848853021a20f2025c005100e3544002804b0f6a0024419862d0a8a0104052859b091e108c02d801504fa0ebc1ba830b139e0d9202dc005048e20743d78d7b0d020c845938a990e2200440d7818d03fd012e3da80090082030423c804b1b56016c59d80610fa1016e02087b50012030402584790d2a021402d404b800a012c41540858b3a025c11388d08097001440e847900961f64030c4ef0299016e3f38aad0f3d010600780bf00810146028871280831f7400287b50012010440e805b103d01060e787b50012017c4438af70082018c12383450fbe07344a640418f1e0e9c03c8041014d017e00287ea80b71e4c4008425011a02aa028c06316ee2a2421e814f0d020184125824d1635012e296823101de29c2011c9af004501260c48b0a808f093c29583190d02094c2138194808b346401cca131b32128201bc68519460dd448f4005801e001200ec733107a024c0df4005803a001401c80450a7e17e406f87c9126216a40c2880d0ada0d7c0bc835501fa339c5c58036808b169c0a14005800a026a01cc01d0bf200e400e85f904560c041a18045008e23240f082151a09011e18082e103b6084a022c5f904560c0401b84a703b60f1c21b4039899208f201bc11d034a1282002c7ed01be001401b8009007201140f2892f0fba1f843f187b50f921f94295828f14e227dc5f58c6c808b00e400280df006e002400e87dd0fc21f8c3da87e5048e011418e831f0a562fac1188681151620f2022c5f90d9a1b3c30c84dd043a00fc6a384cb0992009c103830103b6085201cc005006e002400e85b90aee00e40f28a490092137404287c8807300742fc862d0a8a17641df821d04562dc401f820719460c0416f88c90996351a01bc01d01be001401b80390fba07943f087e30f921f94295824f17761b3c34084e509c2139c213842918da06541518bf6807317e411582fd11ce0d6426584c90eb900de00e85f901be18b42a28211163a08742ed83bf191a2c4402d84cb092e126c025820703b208040ea8327050e00d465d804701da048200ec7e70fda00e404780370a66007452484dd0fca18242c880c500a61a540e989ad00a100e600e8609007200dc33d8045001214cc02f87e4811f1fb401b85330072007430487e5018a0d1c04781e50cfa19ec30480df0872360c52484a90b7e35c436182e70585023e33d8609008a002402fc7b50cf6182402f80c502ae0d1c0f38afa808b239c25484cb099210ec0228026806f1fb404787e50c36360c00e8609006e26743cf408f80720074304805f0b2214f4062808f015e014c34a81d3029226b402884dd09fa346411c8a490596277c0c581ea80a3017c0a4853d0c12127c25384cb0992014407e81b2815f1f7c05387b4811f182406283470b22039404780df059229243ef8bb111cd023e0578052807300143ee401d81361fb401c87ab0fc600e43f3852d01be1f8400287dd0d96088c52489f90c42023c41e87df003a00243da82470d0208c45454039800a040c27284e7007226bc3ee87e70fca186c67e8d31022b31b40c740398262040c27384e509c2137400287dd0fce1f8c09b80090f6a0454366852d063a091c38c870d107a1a0439b8763084e2a2c1e6815d16ee04fc1a280390525045608a87b4826f00743e4808514b20a3401d4085810a25fa098c0df059100760eb801d05fa233c0638a80823b13240e1411589ba1b2404285c88207037c3f040ef925617a454e892c81bf037c37d84bf09de220a06fcbc701bd012649780091b06231c3ee80490fbd037e06f84d3000a040c3fe8809105a209c29980ee8207037c26981e51a61037e06f86090df6164429e8237018903be4a787da81d7362425040df800a2a7c060c7dd0fce1f8c3ef81970f6902fe23a837b0d2a13bc232408f884a023a05bcce709410246081807989d602444b0404b8c0a083a024c0eb13f61dfa022c17d016d001600780490f9205443f681450f6a00240028249008a131430485a9003e1b0c173826f02ae2034519404982a21f843f68145008a182402487e5062a02fc08e86870a7e012c3f385110fbd012e13a80ef03e21d341064049803e011600787ed009201146c0404980f21314408835308de1124022823501de05144cb84a11a2e04dc024858d01820454098854d03b20914233868518ae098c1b3861902aa061c422804a80f30544022822e80d30f1c0ac40458fda0514262825500f201a4237804480d3095412f8069046501e6244816108920c0403c824480d30514004842f04461b2c16887e70fc614b431087df048e27143408269107a1c8c21687250ebe1c141b78b7702ba117c03480df04dd0956262825484bf13140a284dd0942031c12282ff06020d74130414d8d2a2b54234837f029a30a212ac5f90d860c0411ec3bf094a08ae11580cd18e9054600784cf02a2121437d84230a4e04ac46786bc846705143da422d8c32360a0a8c2330902133c0a2844515ae0d4c09b84a509420f1426e84f5006a355c1168150846712040a284cf088a31ac56b422d899e0c041168873161e2a3c2524145801e051417e8b110466) (ReplayFast.packedGroup 6 0x1e340548089007e19fc22a81d1058e04fc46d403f8a561a041698141107e086c2bc86c908b1004e0048481035100063f187ed0fca00043e4845103ea00dc01f400188a2004c02780010a0a00fe18b824f14762cdc463803e80b314ac44e86b10d662f64178808306961c4c18381c0807f2d14276402d801205dc0b684cd027900060338013009e00fc02c807f0a56093c5dd86cd118e2b6c4fb8bf712fe00b438c8001010e1d4439f833301aa07bc2ae406384ca0022010c4bd0a7e18041df80210389016e0ed89e080930cf46a78034807b13ac18d86ce801b130c1b183bf028e0fb2004c009001900de56489f7025d0036007800c8063238c01e40298d621ad4178831906d10036006805b005200dc0318049019a13d4018800d08460cf425e84c113c2238c2538069002e006c07b83c880d316441208179043226b42ba404980c60b2c2c8853d084601d421182cb0b2214f4024801701ee0d7c049811f004e031c585806909410126165808d006a064403785f711c6182c024408d98d213c411d81991a8d018e0318129019a13d401885910846123c08081530a3e328c47184bd13c201cc10c894a80eb047c4f040738412045a031c2cb0b2214f4211848f0202018c1af811f012627840138153161601a627883c880c7123c211859104fa00541bc83af006a066c0c8823f0ad6033a02dc09b0fda1ed43f2805f00b6018c3ee87ab110e1f9c6988247021a0ad441d89bf15da0264389405b8052003401b806900c6017c3ee88870bee008429f8a0b006a13d402884a113c207b402d40698bee014429f84ef0942129c26089e1078e081c0ed8ca30c32266417240378f6a00dc02f40638052043c0064029813600a43f0404d80e61f7a014c05f0fda0034014804d012601a43da404d8fda00a4046805f001a164429e8551128a01343da89ff0fba12b436a805a809b1a5447b8b871a3200d406684a1094e12a403a83dd009a034c3da86b10d6a07f403187dc812705a43a68aa0811b00a400f800c80531fb43f0809300521f7402f800d0aa224cc3da84ad0d6a0b9c0fe888700e61f7c031c06300d302343f340638b7217cc02883d107aa0d0c284843f09ba015403184a70f1a0f1c65184208053025c3da80291136017a014c06900521f2a04cca89032615fa04bc7bb00b200a43e7408d93fe0232049c7ed0fc200340d5805f0f561f9c04b80930f7d025e0d185330c362b6c2bc87b519fa27fc41d821f15d902562638026812727fc410808d9076068c046400d801a026a046c08d0e25023e5a38a0d0e3d02364fc87150d961b3427281ba800b00141334085800a036203fc0051af901d60028a1880d7001404a4069800a1fea033c005104901660028812809f0014419404d800a136a025c0050c2d00fe002881c802700143ec400d8fc6003c00687e500261fb43da80050fd600fc4ff87e0807f14ac44e808e8057130c2fd823c8027003c02f80130fda141421784bb0f6a00a407a87c90fce0cf402884a1094a137427883c70d9e00d465181a0801b003c0e787e3000a00ac3da801300be012c04a800c806f00a43e4400d885e010c014804f009a15143168037001a178c50386b3098e2c2c06382e71a410036034862d0a8a0444103800d007e131c2508c1303060cba026caf71b56350435987df0fce013451e404f9ae22922025c04f002612ec19e82cb0b3a012c2408423003a13c401a819b047e01bc4838099038e0e2c653404f8026012c240842303ca22ac00ec4bb003900ae3f1800500261ed42bb842f009e025402f806100b21ac435984b109660bcc3cf871302c62ab40d68aab0ef22c9c015812307e501862f18dab0a8a18b42cd805d8bb604d433882250485013e28287b5002610bc02f804f00b31ac457b86b30f3e2a6c041404f802612ec282842f0bc636ac2f885ef009e341c49786b505ea12e200dc5450c5a176c2cd8423003619cc0898c1a809f18b4108821d16e200fc63f8d468087167410b899706f6224c02180cb1a31013607183d301061c5c270875b020e06da025c4810846167400a8059075e0d746bc404181c6156c38e81f90971006e211859b0cdd004e00487dd000a004c00d8041103a335c40588870d6a350435882f30b72003c2f9881f074e0f545e883a11572200421f810500c6205c5dd82a48083004c00d805f15ee012c0208060809719f433f804a808319ec298852f041601740e68272803700143e287bb126600143e284ad001e1f1c55c86b50f7a17c46d583a100e61ee408287bf17b60e8c38f801a80270024009804100d6013c026816b000a019c03f8af7000a01fc0338887000a14ac03f8a670852109c22b871704621c22025c2310d022bdc443804a8027004c3db804100ea354c3f987f5072a00143fd8af7024e25ac33f82f50109004e007801280a3031c503822a8027004c3f1401d81d6147a009c0410f6a004c028801d053e02340208af7110e1f94047c52b024e02161fc83a2803b001441988250a56114414f80a50462049c123868108522a2c1fc801c80a31ed414f8041010a0142046c8270a5601861188060810b08c43f2852b00c101460028041104a14ac6a8896b0f69004e3da8041001201440028797104a018c29582470d0210d41188253084e0944544816302ca1c243888013015a1c5c1da871d087d))) (q (q (ReplayFast.packedGroup 6 0x1a2031c06303f500260b9800880ef06d400440758e1e0022039c1e3001101c61ac800880df0394004406d825a0022034c06319c9019e4f9800880bb018c3ab405b895e002202ccd4d0011015e5288008809f02c4004404d974a0022025cba70011012603e8008808f0964004404385f20022020c2fb001100fe0be8008807b05ec0044011801e0042019c06500350046008805e8063002403582590a7e0144505805903d234642ea84a6805f002412c853f01861a7c1be401b93260022008c0110fd900664f0801c8023002401980f30002006c211848f0b4e096400886cd0d9e186426e815311c619cc0398243045202840138031033e09ec1af80191a610046004803301e6039c000801b14b21f7401787df06da01e41b584250f3e029418e871f01761c443a981ed002227840d8801d051600f42948390805f0024211848f0b4e13bc0a981390d060d7c5fd8026803700cc000800900d603cc12c802f0bee14fc00580510036016465d81c918e900be004806b0b4e03cc12c803d0a82150c06d8cc5024a0cbc1678c1d18522e942ef80f1005d00f600485a706be2fec5d28027018e01dc12d82ce8067017c0198009000200fc01e86b4807f0004254801d1b561acc014cdab0fc600a43f3403d9a820b9c028803d003b002412c8051003900f602d835880671fb40008033006d00a6031852d0d62038c00082bb0e3a00a201bc7dd002a06f201ac04d0fc100ce004807b09120cdc22584c709860d4c6b18026805b002412c84af00a2278400ec4a500920efc05c40158002001c005c06d0011001e004800100a2096400383590f32231418888c906561b34253811b0c32175c1e385cf0016081a003c00900020b9c5d286b5026617ec254823c8003003c0008007003a296401d80090b3a2ea40168a07002900763f680070002296401d828d045d002e0388008800f0024000829914b200ec0f287ed000e2474005803302fd002e004805f0fda00ec52c81f302be01ec2428c8d1b0e325422581cb068e056c36687e712821e9a003c009000200ec52c8299001611e400e85a902f6080c57e8bfb02960a2444080850256001c367401d801200040058a590076017c00e84790f921f943f187dd0a56093c340827d0b6a028c1838d3111a2178c3418066803b002423c81f316b21a14646833911561192005c45100be002c00e8009000200ec52c8299006716a4387817b040620dc5fd814b11020a240748085197d00763ee800105461f243f287e30fc212b436783a109ca011a005c009000200ec52c800b08e62d643428c8d06723604232400b8016002200dc5a713b10006000805e802f00242cb898d02f6078c1ad807d191a2742009c5050081001e26e86628003003c00b85e30d62000401a87e68003002400b85e30002004c00386b109521acc173801d013e07942cd810503ba1fb40c382d9058a137401b8382800f0024003842300260074000859b0702005c0b3848f0036178c01988e3020204ac03b84c10d660b9c07c825b19cd006e0048a0700ee04ac2fb85e3064e00040a984c109ea13c42938665033a06044e8401780120004009803d003a027c00b80070036108c2cd80bf00661fb429e835f007e03dc4f38a49004e278467381b8807b0004003801d0036004c2cd8167007a00cc01fc0090a7a2fea01ec009000e123c0008167003a006c0098423006614f41af80c515460404013817513c2339c65f40339b561f9c01986b0803b00742f1803d0fce00d435840158012108c24780f30556005459283af07d2012a01ec009003a004c0f28007000215dc2dc8105039e281c5d48d8303ba088463c89c501221fba00ec0090002039400e8dab0fce350401ac0010026001c05f803380661fb2016c0090846166c24782ab002a09f460c811906ea00d465d80b4803b001c21180010b36073c10c8241149213744f08219048218b42a282110bb200d41df8c35004d004e0008007005a0024211859b09020cc464684bb0626004c6c3844500ae05c404f801d06ba02c45d084f50412102a016c001005a001a01ac2cb192200d2016c0090846166c2408331191a07cc25d801d08920c4c00984f504ba00b402b8199059605541208205011500ce35980e30f920bbc3ef87dd007a109405d82230c4605ba003c00f123a001c000859b0d2a0dec08284530a7a2a342c58619030e360c0fb87da800f24740048001003e1a5412b81670066001c02180d08003003c0004029913a1d5a000c05f0fda1f94027802900ca0004116803f001100a6014850508a2017401481e5000214fc2fb806789de11442828d831492231c30c8627043a176c2ec84ed077e0f1407d803503be07544f080b7004d013e0148505009e01743f387ab1586186c299893715b613ac3ee846d043e1c3415a836d0ec60da41d985c080bb1eac3f38533126e2b6c093809c80531fb4000804f00d61f946c18619199e178c0f28adb0b4e00a43f3853f00b900a600487e500021c3c01440598b4e0172014c7c90fc21f9c3ee84ad0051013e3f687e503ca000456d81ab0fcd00fe29f85f7043a32da01bc0810941000602f87ed0fc61f94000852b113a00dc3e487df007a04bc08587dc806f0024295812717b622741fb80010f9200dc02c85e50fbe00f441e812f0e4e0bc435a84a901c2035c06e87e11b0e) (ReplayFast.packedGroup 4 0x180c03980270b020032009c0170bc601ba005c001008e014a004c0090026002c00c800280170024001800b0027004c3f6401d80aa01da009c7e50fce34c42998937024e0c7c08a400b800217dc29f8a0b00ea01440058031008a346425383dd0099002600980090fb90056012803f0095002600180010c2600f42d480090192238c02480568027000c0008075002a000400987dc803300cc000401580ca00ba001c00300bd002e00c8043008e014405e80188007003c0014007808e1e6467484a0800b00e425288c9077e01b2001c0031b561acc0148003802a000c00e80010a8a18b41fd800b003201ac03086b1000e001200ac01d039e00040168014803b000402d802a8007003c00e8003004626bc6d5800105761ac4359889d0e3a038c02e401d8002014401b801d13c2010c0ed8070806f1fb401b8001000600ae023802b00a201340388773009d004e023802b00a201343cc8071008a076c04a4003801e004c4d78dab0006069c35886b30fc61f740718307041622742ad807b0d01004e0008003005a002c00387ec800701f40d3805b135e10bc35886b30fc6004c35889af0fc212c43f186b10d66038c217889d00c6156c38b80690eb6000c1a7407d9b56016e0008011008e00b402d802b00a2013401382df0092131c4d0407b8276)) (q (ReplayFast.packedGroup 2 0x11c3ee87e70f1a1f7c1b5836d00f2023c05987410d6603fc173801d16e900163f680030012002c0088001001a001404f8015002600844f0804d004e031c0034013806a1f72002c047007a01bc3008603009a031c02c801b0f320012006c0010a7a004402380670026027c00a800d0082012403b400d8a7a) (ReplayFast.packedGroup 1 0x4d800f00be0004008803a80031fb400480030002011c0298005003e004c28280110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h100 h105 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R u71 Z1991 71),Z2785⟩,⟨(R Z469 u66 66),(R Z1317 u122 122),(R u100 Z2260 100),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u7 Z695 7),Z1517,(R u109 Z2424 109),Z3317⟩,⟨(R Z894 u66 66),Z1789,Z2625,Z3854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4153,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u120 Z2051 120),Z2820⟩,⟨(R (R Z525 u67 67) u91 91),(R u27 Z1384 27),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3097⟩,⟨Z735,Z1575,Z2484,Z3384⟩,⟨(R (R Z948 u67 67) u91 91),(R u100 Z1842 100),Z2682,Z4037⟩⟩,⟨⟨(R u1 Z382 1),(R u120 Z1202 120),Z2158,Z2844⟩,⟨(R u109 Z610 109),(R Z1449 u157 157),(R u109 Z2359 109),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z809 1),(R u65 Z1682 65),(R u121 Z2522 121),Z3469⟩,⟨Z999,(R u109 Z1889 109),(R (R Z2721 u61 61) u181 181),Z4058⟩⟩,⟨⟨Z434,(R u121 Z1261 121),Z2201,(R u120 Z2897 120)⟩,⟨(R u6 Z651 6),(R Z1478 u125 125),Z2388,(R Z3258 u125 125)⟩,⟨Z858,(R u100 Z1733 100),Z2570,Z3661⟩,⟨Z1045,(R u70 Z1944 70),(R Z2752 u125 125),(R (R Z4094 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R u71 Z1999 71),(R u120 Z2790 120)⟩,⟨Z478,(R Z1321 u122 122),(R u100 Z2264 100),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R u7 Z703 7),(R Z1529 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3321⟩,⟨(R u27 Z900 27),(R u100 Z1828 100),Z2643,Z4016⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4159,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u57 Z2074 57),(R Z2829 u56 56)⟩,⟨(R (R Z550 u44 44) u140 140),Z1391,Z2329,(R Z3102 u122 122)⟩,⟨Z772,(R (R Z1583 u91 91) u96 96),Z2488,Z3390⟩,⟨Z954,(R u100 Z1848 100),(R u120 Z2686 120),Z4042⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1223 57),(R (R Z2166 u105 105) u122 122),Z2849⟩,⟨Z618,(R (R Z1454 u61 61) u157 157),(R u109 Z2363 109),Z3231⟩,⟨(R u65 Z826 65),Z1698,(R u121 Z2529 121),Z3495⟩,⟨Z1003,(R Z1901 u69 69),(R (R Z2726 u61 61) u181 181),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),Z1275,(R Z2219 u105 105),(R u120 Z2903 120)⟩,⟨(R u70 Z667 70),Z1486,Z2399,(R Z3263 u125 125)⟩,⟨(R Z868 u2 2),Z1760,Z2583,Z3746⟩,⟨(R Z1055 u69 69),(R u70 Z1950 70),Z2760,(R (R Z4099 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4144,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1103 70),(R u71 Z2004 71),(R u120 Z2794 120)⟩,⟨(R u27 Z493 27),(R (R (R u27 Z1345 27) u59 59) u155 155),Z2268,(R u121 Z3036 121)⟩,⟨(R u71 Z720 71),Z1534,Z2463,Z3351⟩,⟨(R u27 Z907 27),(R u100 Z1833 100),(R u120 Z2674 120),Z4024⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z2122,(R u120 Z2835 120)⟩,⟨Z567,Z1421,Z2343,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z790 u72 72) u96 96),(R u1 Z1647 1),(R u57 Z2497 57),Z3417⟩,⟨(R (R Z976 u52 52) u148 148),Z1852,(R u120 (R u100 Z2690 100) 120),Z4047⟩⟩,⟨⟨(R u65 Z411 65),(R u57 (R u27 Z1231 27) 57),Z2170,(R u120 Z2887 120)⟩,⟨(R Z627 u69 69),Z1460,Z2368,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u65 Z835 65),(R u100 Z1720 100),Z2541,Z3524⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),Z2738,Z4083⟩⟩,⟨⟨Z453,(R (R Z1292 u58 58) u154 154),Z2252,(R u120 Z2907 120)⟩,⟨(R u70 Z674 70),Z1491,(R u109 Z2410 109),(R u120 Z3295 120)⟩,⟨Z876,(R u100 Z1773 100),(R Z2591 u122 122),Z3773⟩,⟨(R u6 Z1065 6),(R u7 Z1967 7),Z2771,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4148,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R u120 Z2040 120),Z2806⟩,⟨Z507,Z1375,(R u109 Z2306 109),Z3052⟩,⟨(R u71 Z727 71),Z1549,Z2469,Z3376⟩,⟨Z928,(R u100 Z1838 100),(R u120 Z2678 120),Z4031⟩⟩,⟨⟨(R u1 Z370 1),Z1158,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2839 120)⟩,⟨Z579,(R (R Z1426 u91 91) u96 96),(R Z2351 u45 45),Z3199⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),(R u57 Z2505 57),Z3441⟩,⟨Z982,Z1881,Z2700,Z4053⟩⟩,⟨⟨Z425,(R u121 Z1249 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2892 120)⟩,⟨(R u6 Z644 6),Z1468,Z2374,Z3254⟩,⟨Z847,Z1725,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩,⟨Z1037,(R u70 Z1935 70),(R Z2747 u125 125),Z4088⟩⟩,⟨⟨Z460,Z1297,Z2256,(R u120 Z2911 120)⟩,⟨Z682,Z1512,(R u109 Z2419 109),Z3302⟩,⟨Z884,(R u100 Z1778 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),(R u120 Z2781 120),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4126,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1091 70),(R u71 Z1993 71),Z2786⟩,⟨(R Z473 u66 66),(R Z1318 u122 122),Z2261,(R u121 Z2936 121)⟩,⟨(R u7 Z697 7),Z1525,Z2433,Z3318⟩,⟨(R Z895 u66 66),(R Z1798 u67 67),Z2639,Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4155,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u120 (R u100 Z2054 100) 120),Z2821⟩,⟨(R (R Z526 u67 67) u91 91),(R u27 Z1385 27),(R (R u109 Z2326 109) u125 125),(R Z3099 u122 122)⟩,⟨Z746,Z1576,Z2485,Z3385⟩,⟨(R (R Z949 u67 67) u91 91),(R u100 Z1843 100),(R u100 Z2683 100),Z4038⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1210 u72 72) u96 96),Z2161,Z2845⟩,⟨Z612,(R (R Z1450 u61 61) u157 157),(R u109 Z2360 109),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z811 1),(R u65 Z1685 65),(R u121 Z2523 121),Z3470⟩,⟨Z1000,Z1890,(R (R Z2722 u61 61) u181 181),Z4060⟩⟩,⟨⟨Z437,(R Z1263 u91 91),Z2214,(R u120 Z2899 120)⟩,⟨(R u6 Z653 6),(R Z1479 u125 125),Z2389,(R Z3259 u125 125)⟩,⟨Z860,Z1736,Z2571,Z3670⟩,⟨Z1048,(R u70 Z1946 70),Z2753,(R (R Z4095 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4140,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u71 Z2000 71),(R u120 Z2791 120)⟩,⟨(R u27 Z480 27),(R u27 Z1333 27),Z2265,(R u121 Z3026 121)⟩,⟨(R u7 Z704 7),(R Z1530 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨Z902,(R u100 Z1829 100),Z2644,Z4018⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4160,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R u57 Z2078 57),(R Z2830 u56 56)⟩,⟨(R (R Z551 u44 44) u140 140),Z1415,Z2340,(R Z3104 u122 122)⟩,⟨Z778,(R (R Z1585 u91 91) u96 96),(R u57 Z2490 57),Z3412⟩,⟨(R Z972 u148 148),(R u100 Z1849 100),(R u100 Z2687 100),Z4043⟩⟩,⟨⟨(R u65 Z402 65),(R u57 Z1225 57),(R (R Z2167 u105 105) u122 122),Z2850⟩,⟨(R u109 Z619 109),Z1455,(R u109 Z2365 109),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z828 65),Z1701,(R u121 Z2531 121),Z3517⟩,⟨Z1004,(R u6 Z1914 6),Z2729,Z4079⟩⟩,⟨⟨Z448,Z1277,(R Z2220 u105 105),(R u120 Z2904 120)⟩,⟨(R u70 Z668 70),Z1487,Z2401,Z3291⟩,⟨Z872,Z1763,Z2586,Z3749⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),Z2761,(R (R Z4100 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4145,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1105,Z2005,Z2796⟩,⟨(R Z496 u3 3),(R (R (R u27 Z1346 27) u59 59) u155 155),(R u100 Z2269 100),(R u121 Z3037 121)⟩,⟨(R u71 Z721 71),(R u27 Z1545 27),Z2464,Z3372⟩,⟨(R u27 Z913 27),(R u100 Z1834 100),Z2675,Z4025⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z2124,(R u120 Z2836 120)⟩,⟨Z570,(R (R Z1422 u91 91) u96 96),Z2345,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z791 u72 72) u96 96),(R u1 Z1649 1),(R u57 Z2499 57),Z3424⟩,⟨(R (R Z977 u52 52) u148 148),(R (R Z1874 u5 5) u45 45),(R u120 Z2691 120),Z4049⟩⟩,⟨⟨(R Z417 u105 105),(R u57 (R u27 Z1232 27) 57),Z2183,(R u120 Z2888 120)⟩,⟨Z633,Z1462,Z2369,Z3243⟩,⟨(R u65 Z837 65),(R u100 Z1721 100),Z2547,Z3545⟩,⟨Z1032,(R u6 Z1923 6),Z2739,Z4084⟩⟩,⟨⟨Z454,(R (R Z1293 u58 58) u154 154),Z2253,(R u120 Z2908 120)⟩,⟨(R u70 Z676 70),Z1499,(R u109 Z2411 109),Z3296⟩,⟨Z878,(R u100 Z1774 100),(R Z2592 u122 122),Z3810⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),(R Z2776 u56 56),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4150,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),(R u120 (R u100 Z2043 100) 120),Z2817⟩,⟨Z513,(R u27 Z1377 27),(R u109 Z2311 109),Z3085⟩,⟨(R u71 Z729 71),Z1550,Z2472,Z3378⟩,⟨Z931,(R u100 Z1839 100),(R u120 (R u100 Z2679 100) 120),Z4032⟩⟩,⟨⟨(R u1 Z373 1),(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2840 120)⟩,⟨Z580,Z1428,(R u109 Z2356 109),Z3200⟩,⟨(R u1 Z800 1),(R u65 Z1673 65),Z2511,Z3443⟩,⟨Z985,(R u109 Z1883 109),Z2704,Z4055⟩⟩,⟨⟨Z428,(R u121 Z1251 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2893 120)⟩,⟨(R u6 Z647 6),Z1471,Z2381,Z3255⟩,⟨Z849,Z1727,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3635⟩,⟨Z1039,(R u70 Z1938 70),(R Z2748 u125 125),Z4089⟩⟩,⟨⟨Z463,Z1306,(R u100 Z2257 100),(R u57 Z2926 57)⟩,⟨Z686,Z1513,(R u109 Z2420 109),(R u120 Z3304 120)⟩,⟨Z886,(R u100 Z1780 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),(R u120 Z2782 120),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4127,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1093 70),(R u71 Z1994 71),Z2787⟩,⟨Z474,(R Z1319 u122 122),Z2262,(R u121 Z2938 121)⟩,⟨(R u7 Z700 7),Z1526,Z2435,Z3319⟩,⟨(R Z896 u66 66),(R u100 Z1826 100),Z2641,Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4156,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z2823⟩,⟨Z527,Z1389,(R (R u109 (R Z2327 u105 105) 109) u125 125),(R Z3100 u122 122)⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1581 u91 91) u96 96),Z2486,Z3386⟩,⟨(R (R Z950 u67 67) u91 91),(R u100 Z1846 100),(R u120 Z2684 120),Z4040⟩⟩,⟨⟨(R u1 Z386 1),Z1216,(R (R Z2164 u105 105) u122 122),Z2846⟩,⟨(R u109 Z613 109),(R (R Z1451 u61 61) u157 157),(R u109 Z2361 109),(R Z3210 u122 122)⟩,⟨(R u65 Z821 65),(R Z1687 u105 105),(R u121 Z2525 121),Z3472⟩,⟨Z1001,(R u109 Z1892 109),(R (R Z2724 u61 61) u181 181),Z4061⟩⟩,⟨⟨Z440,Z1269,(R Z2217 u105 105),(R u120 Z2900 120)⟩,⟨(R u70 Z661 70),(R Z1480 u125 125),Z2390,(R Z3260 u125 125)⟩,⟨Z863,(R Z1744 u66 66),Z2577,Z3689⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2758,(R (R Z4096 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4141,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),(R u71 Z2002 71),(R u120 Z2792 120)⟩,⟨(R u27 Z484 27),(R u27 Z1334 27),(R u100 Z2266 100),(R u121 Z3027 121)⟩,⟨(R u7 Z706 7),(R Z1531 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3324⟩,⟨(R u27 Z903 27),(R u100 Z1830 100),Z2645,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4161,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),(R u57 Z2080 57),(R u120 Z2833 120)⟩,⟨(R (R Z553 u44 44) u140 140),Z1416,Z2341,Z3158⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1586 u91 91),(R u57 Z2493 57),Z3413⟩,⟨(R (R Z973 u52 52) u148 148),(R u100 Z1850 100),Z2688,Z4045⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),Z2858⟩,⟨(R u109 Z622 109),Z1456,Z2366,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z832 65),Z1710,(R u121 Z2532 121),Z3519⟩,⟨Z1019,(R u6 Z1915 6),Z2730,Z4080⟩⟩,⟨⟨Z450,Z1286,(R Z2222 u105 105),(R u120 Z2905 120)⟩,⟨(R u70 Z670 70),Z1488,(R Z2404 u45 45),(R u120 Z3292 120)⟩,⟨Z873,(R (R Z1768 u3 3) u36 36),(R Z2588 u122 122),Z3754⟩,⟨Z1057,Z1952,Z2762,(R (R Z4101 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4146,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1110,Z2011,Z2797⟩,⟨Z501,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2272,(R u121 Z3039 121)⟩,⟨(R u71 Z723 71),(R u27 Z1546 27),Z2466,Z3373⟩,⟨(R u27 Z916 27),(R u100 Z1836 100),(R u100 Z2676 100),Z4026⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1155 71),Z2126,(R u120 Z2837 120)⟩,⟨Z575,(R (R Z1423 u91 91) u96 96),Z2346,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z792,(R u1 Z1650 1),(R u57 Z2502 57),Z3425⟩,⟨Z979,(R (R Z1876 u5 5) u45 45),(R u120 (R u100 Z2692 100) 120),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z421,(R u57 Z1234 57),Z2185,(R u120 Z2889 120)⟩,⟨(R u6 Z641 6),Z1465,Z2371,Z3244⟩,⟨Z840,(R u100 Z1722 100),Z2548,Z3598⟩,⟨Z1034,(R u6 Z1924 6),Z2742,Z4085⟩⟩,⟨⟨Z457,(R (R Z1294 u58 58) u154 154),(R u100 Z2254 100),(R u120 Z2909 120)⟩,⟨(R u70 Z677 70),Z1500,(R u109 Z2412 109),(R u120 Z3298 120)⟩,⟨Z880,(R u100 Z1775 100),(R Z2593 u122 122),Z3816⟩,⟨(R u6 Z1069 6),(R u7 Z1973 7),(R Z2777 u56 56),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4151,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),(R u120 Z2045 120),Z2818⟩,⟨(R (R Z521 u67 67) u91 91),(R u27 Z1378 27),(R u109 Z2317 109),Z3087⟩,⟨(R u71 Z730 71),(R u27 Z1552 27),Z2482,Z3380⟩,⟨Z937,(R u100 Z1840 100),(R u120 Z2680 120),Z4034⟩⟩,⟨⟨(R u1 Z377 1),(R u120 Z1193 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2841 120)⟩,⟨(R (R Z602 u5 5) u45 45),Z1430,(R u109 Z2357 109),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z802 1),(R u65 Z1676 65),(R u121 Z2516 121),Z3445⟩,⟨Z989,Z1884,Z2707,Z4056⟩⟩,⟨⟨Z431,(R u121 Z1252 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2894 120)⟩,⟨(R u6 Z648 6),(R Z1476 u125 125),Z2382,Z3256⟩,⟨Z854,(R u100 Z1730 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨Z1041,(R u70 Z1940 70),(R Z2750 u125 125),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z466,Z1307,(R u100 Z2258 100),(R u57 Z2927 57)⟩,⟨(R u7 Z691 7),Z1514,(R u109 Z2421 109),(R u120 Z3307 120)⟩,⟨Z889,Z1784,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3823⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),(R u120 Z2783 120),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u71 Z1997 71),Z2788⟩,⟨(R u27 Z477 27),(R Z1320 u122 122),(R u100 Z2263 100),(R u121 Z2943 121)⟩,⟨(R u7 Z701 7),(R Z1528 u96 96),Z2439,Z3320⟩,⟨Z898,(R u100 Z1827 100),Z2642,Z4015⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4157,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1142 71),(R u57 Z2072 57),Z2824⟩,⟨Z528,Z1390,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R Z3101 u122 122)⟩,⟨(R (R Z763 u8 8) u32 32),(R (R Z1582 u91 91) u96 96),Z2487,Z3388⟩,⟨Z951,(R u100 Z1847 100),(R u120 (R u100 Z2685 100) 120),Z4041⟩⟩,⟨⟨(R u65 Z396 65),(R u57 (R u27 Z1220 27) 57),(R Z2165 u105 105),Z2847⟩,⟨(R u109 Z616 109),(R (R Z1453 u61 61) u157 157),(R u109 Z2362 109),Z3211⟩,⟨(R u65 Z824 65),Z1693,(R u121 Z2528 121),Z3491⟩,⟨Z1002,(R u109 Z1895 109),(R (R Z2725 u61 61) u181 181),Z4062⟩⟩,⟨⟨(R Z442 u2 2),Z1274,(R Z2218 u105 105),(R u120 Z2902 120)⟩,⟨(R u70 Z664 70),Z1481,Z2392,(R Z3261 u125 125)⟩,⟨(R Z866 u2 2),Z1746,Z2579,Z3696⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2759,(R (R Z4097 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u70 Z1102 70),(R u71 Z2003 71),(R u120 Z2793 120)⟩,⟨(R u27 Z490 27),(R (R (R u27 Z1344 27) u59 59) u155 155),(R u100 Z2267 100),(R u121 Z3028 121)⟩,⟨(R u71 Z714 71),(R Z1533 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3328⟩,⟨Z905,(R u100 Z1832 100),Z2646,Z4022⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z2117,(R u120 Z2834 120)⟩,⟨Z554,Z1417,Z2342,Z3178⟩,⟨(R (R Z789 u72 72) u96 96),(R u1 Z1644 1),(R u57 Z2496 57),Z3415⟩,⟨(R (R Z975 u52 52) u148 148),(R u100 Z1851 100),(R u100 Z2689 100),Z4046⟩⟩,⟨⟨(R u65 Z408 65),(R u57 (R u27 Z1229 27) 57),(R Z2169 u122 122),(R u120 Z2886 120)⟩,⟨(R u109 Z625 109),Z1457,Z2367,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z834 65),(R (R Z1715 u2 2) u36 36),Z2537,Z3521⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),Z2736,Z4082⟩⟩,⟨⟨Z451,(R (R Z1291 u58 58) u154 154),(R u100 Z2251 100),(R u120 Z2906 120)⟩,⟨(R u70 Z673 70),Z1490,(R u109 Z2409 109),Z3293⟩,⟨Z875,(R (R Z1769 u3 3) u36 36),(R Z2589 u122 122),Z3756⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),Z2770,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4147,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),(R (R (R Z2034 u8 8) u36 36) u56 56),Z2804⟩,⟨Z504,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u109 Z2304 109),(R Z3050 u91 91)⟩,⟨(R u71 Z726 71),(R u27 Z1547 27),Z2467,Z3375⟩,⟨Z925,(R u100 Z1837 100),Z2677,Z4030⟩⟩,⟨⟨Z368,(R u71 Z1156 71),Z2135,(R u120 Z2838 120)⟩,⟨Z578,(R (R Z1424 u91 91) u96 96),Z2348,Z3198⟩,⟨(R u1 Z795 1),(R Z1661 u161 161),(R u57 Z2503 57),Z3427⟩,⟨Z980,(R u109 Z1880 109),(R u100 Z2693 100),Z4052⟩⟩,⟨⟨Z424,(R u57 Z1235 57),Z2188,(R u120 Z2890 120)⟩,⟨(R u6 Z642 6),Z1466,Z2372,Z3247⟩,⟨Z845,Z1724,Z2551,Z3602⟩,⟨Z1035,(R u6 Z1925 6),Z2745,Z4087⟩⟩,⟨⟨Z459,(R (R Z1295 u58 58) u154 154),Z2255,(R u120 Z2910 120)⟩,⟨(R u70 Z679 70),(R Z1502 u32 32),Z2414,(R u120 Z3301 120)⟩,⟨Z882,(R u100 Z1777 100),Z2594,Z3817⟩,⟨(R u6 Z1073 6),(R u7 Z1974 7),(R u120 Z2780 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4152,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),(R u120 (R u100 Z2049 100) 120),Z2819⟩,⟨(R (R Z524 u67 67) u91 91),(R u27 Z1379 27),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3096⟩,⟨(R u71 Z732 71),(R u27 Z1553 27),Z2483,Z3382⟩,⟨(R (R Z945 u67 67) u91 91),(R u100 Z1841 100),(R u100 Z2681 100),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z379 1),(R u120 Z1196 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩,⟨Z609,Z1433,(R u109 Z2358 109),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),(R u121 Z2519 121),Z3446⟩,⟨Z994,(R u109 Z1886 109),Z2713,Z4057⟩⟩,⟨⟨Z433,(R u121 Z1260 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2896 120)⟩,⟨(R u6 Z650 6),(R Z1477 u125 125),Z2387,Z3257⟩,⟨Z856,(R u100 Z1731 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩,⟨Z1043,(R u70 Z1941 70),(R Z2751 u125 125),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨(R Z468 u66 66),Z1312,Z2259,(R u57 Z2928 57)⟩,⟨(R u7 Z694 7),Z1516,(R u109 Z2422 109),(R Z3313 u96 96)⟩,⟨(R Z892 u66 66),Z1786,(R (R Z2620 u59 59) u179 179),Z3824⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z2784,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
