import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (lf 32438747504683) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 810733705035423890) (lf 3309935) (lf 810733705035423890) (lf 810733705035423890)) (lf 1369155862660497452) (lf 5839167571) (lf 69826438291503)) (node (node (lf 6241394717) (lf 116560312827956) (lf 6241394717) (lf 6241394717)) (lf 8120639513) (lf 68725718556749) (lf 140754200363224)) (node (lf 29139809902627) (lf 11732696719070832476190) (lf 130307766132963) (lf 3195149))) (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 7315529805) (lf 68726792478797)) (node (node (lf 118208171548823) (lf 3424633) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 121510599237781) (lf 140203773452495)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 8523603999) (lf 140754468831420)) (node (lf 125905692598437) (lf 13624729795) (lf 61029808365639) (lf 3277077))) (node (node (node (lf 1812127763) (lf 3342685) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 5436465227) (lf 130307900350669)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 132507192107185)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 193520355377184) (lf 1153061708313116862)) (node (lf 96218610196643) (lf 125907840311491) (lf 1044962122311188646) (lf 3227941))) (node (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 87421711769747) (lf 138548666662936) (lf 87421711769747) (lf 87421711769747)) (lf 4228325415) (lf 136354006204568) (lf 811091)) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 15369789603) (lf 3260675)) (node (lf 101716168335525) (lf 12027736550504854511682) (lf 1117024664621465768) (lf 3424565)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 15772262603) (lf 1071986469458690218)) (node (node (lf 954862087519273109) (lf 3457393) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849705) (lf 5839151123) (lf 132507192090831)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 16980353237) (lf 1153058409375531192)) (node (lf 55528357437477) (lf 139650796044462) (lf 130307497681061) (lf 3326221))) (node (node (node (lf 385055) (lf 3375445) (lf 385055) (lf 385055)) (lf 7315234859) (lf 14027432139) (lf 62129722662957)) (node (node (lf 117658348617879) (lf 3539321) (lf 117658348617879) (lf 117658348617879)) (lf 12148170915) (lf 990910679573102740) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 1753174) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 17114587351) (lf 69826438225983)) (node (lf 1026915284316102818) (lf 1613893) (lf 1612345298024710182) (lf 3277079))) (node (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 5302214727) (lf 139104396091621)) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 122060287959238) (lf 132507191877809)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 7181475939) (lf 141304358969585)) (node (lf 95668787273890) (lf 125358017388738) (lf 136904835916005) (lf 3457321))) (node (node (node (lf 10182836931263069331474) (lf 3539303) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040468655) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 12550643867) (lf 1376296) (lf 12550643867) (lf 12550643867)) (lf 3422871575) (lf 14966939803) (lf 1859763)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 15772442819) (lf 3350935)) (node (lf 128104984289445) (lf 127008023109831) (lf 59930565173291) (lf 3359031)))) (node (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 47830836387863) (lf 3391859) (lf 47830836387863) (lf 47830836387863)) (lf 131953275027624) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 139103053717709) (lf 208915598770236)) (node (lf 10773348923201055662114) (lf 4765294659) (lf 128108474179749) (lf 3260687))) (node (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 14027432133) (lf 68726792429613)) (node (node (lf 13745439023113) (lf 3391869) (lf 13745439023113) (lf 13745439023113)) (lf 837768498751226002) (lf 990910679573102740) (lf 62129856946257)) (node (node (lf 6375596055) (lf 1966192) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 140202699579599) (lf 1720444884026638398)) (node (lf 1368103) (lf 55530505150531) (lf 128108608643271) (lf 3195163))) (node (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 7449731143) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 1245208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 122060220711062) (lf 141303419314353)) (node (node (lf 1297054836638056472) (lf 136353804124246) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570810925) (lf 6913024067) (lf 141304291885296)) (node (lf 1384489) (lf 1630279) (lf 136904835915945) (lf 3244331))) (node (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 663629) (lf 69826572574799)) (node (node (lf 12550627475) (lf 126455112319016) (lf 12550627475) (lf 12550627475)) (lf 1396149973103722518) (lf 14765605018) (lf 25233924152)) (node (node (lf 11476983971) (lf 138554169589866) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 59930162520133) (lf 3514795)) (node (lf 128105521160329) (lf 126458200178887) (lf 13355938164705535279146) (lf 3506487)))) (node (node (node (node (lf 1376393) (lf 3162443) (lf 1376393) (lf 1376393)) (lf 129205167022243) (lf 6241755211) (lf 62129722712109)) (node (node (lf 5838725143) (lf 3539315) (lf 5838725143) (lf 5838725143)) (lf 3557187619) (lf 1531274456545771540) (lf 131407411994831)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 136351858360472) (lf 6376054863) (lf 141304224653533)) (node (lf 99517413499043) (lf 5033746499) (lf 1044961022799544484) (lf 3522835))) (node (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 15906480325) (lf 139104396091627)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661720085) (lf 47834326425623) (lf 1657386792661942320)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 6241787937) (lf 140203773386943)) (node (lf 6912548903) (lf 6778691653) (lf 131407143526599) (lf 3211553))) (node (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 126454038577176) (lf 32437673631771) (lf 32437673631771)) (lf 828761849185206420) (lf 136903762026649) (lf 8892402629997261095088)) (node (node (lf 1335331) (lf 128658162139236) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 10920724719606218145828) (lf 6912860231) (lf 136905372803241) (lf 3211569))) (node (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 132505178595533) (lf 61030076833839)) (node (node (lf 4093878299) (lf 138549740404776) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 8389369941) (lf 141303956185305)) (node (node (lf 15235113123) (lf 139654083887216) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 1603340847750594628) (lf 3211529)) (node (lf 8560118005452542083208) (lf 180325276237832) (lf 131407546245323) (lf 3440955))))) (node (node (node (node (node (lf 548883) (lf 3277119) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 13893214411) (lf 131407411765419)) (node (node (lf 954848893111279762) (lf 3375473) (lf 954848893111279762) (lf 954848893111279762)) (lf 1369155862660481064) (lf 5704933443) (lf 110620845065368920025317422)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 68725718556701) (lf 140754200363192)) (node (lf 55528088969251) (lf 140200551866543) (lf 128108474425541) (lf 3244301))) (node (node (node (lf 1679517) (lf 3195219) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 6241755205) (lf 68726792478765)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 69825364418639) (lf 140754468700348)) (node (lf 125906229469349) (lf 15235342531) (lf 61029808365607) (lf 3326229))) (node (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 5436465223) (lf 130307900350637)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608667668) (lf 122610110881991) (lf 141303419363561)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 193520221159456) (lf 140203706269886)) (node (lf 127004935774371) (lf 125908377182403) (lf 1071984270166769830) (lf 3309861))) (node (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 14966972615) (lf 1957999)) (node (node (lf 10671595675) (lf 139648178307096) (lf 10671595675) (lf 10671595675)) (lf 3825524759) (lf 14967087307) (lf 811059)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 15772475619) (lf 3285391)) (node (lf 128104447402149) (lf 118211393151171) (lf 1117024664621449384) (lf 3473717)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 13893198019) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 12470386349580669698066) (lf 132507192090799)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 14832803997) (lf 2072701)) (node (lf 55528894308389) (lf 139650796044446) (lf 125909316706469) (lf 3162383))) (node (node (node (lf 647199) (lf 3391829) (lf 647199) (lf 647199)) (lf 3288703013) (lf 13758980293) (lf 68727060930637)) (node (node (lf 117658348609682) (lf 3187075) (lf 117658348609682) (lf 117658348609682)) (lf 12148170899) (lf 120960776315028) (lf 9372026984762365821102)) (node (node (lf 4228112411) (lf 1867876) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 14967038111) (lf 210015244632158)) (node (lf 1026919682362613922) (lf 5704818755) (lf 1612349146650951718) (lf 3424537))) (node (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 6375989323) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 6778806339) (lf 141304224751857)) (node (lf 126455112851618) (lf 125358554259650) (lf 128108608659625) (lf 3522857))) (node (node (node (lf 10182981046451145187346) (lf 3359083) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11745452199) (lf 1712209) (lf 69826572574823)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103820838) (lf 14899970250) (lf 1851570)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 15772442787) (lf 3416479)) (node (lf 128105521160357) (lf 117661570228418) (lf 61030076801067) (lf 3408183)))) (node (node (node (node (lf 2751668233) (lf 3424585) (lf 2751668233) (lf 2751668233)) (lf 102816082649251) (lf 1679437) (lf 62129722712165)) (node (node (lf 5838675991) (lf 3424627) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 46734814781461) (lf 140203907735759)) (node (node (lf 12684894365) (lf 1523770) (lf 12684894365) (lf 12684894365)) (lf 101716906541208) (lf 139103053717661) (lf 208915598639164)) (node (lf 95119098552483) (lf 5033730115) (lf 130307497435301) (lf 3293455))) (node (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 14832771277) (lf 110016382146554406048989228)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (lf 1482805) (lf 1761367) (lf 1657386792662171728)) (node (node (lf 6375858207) (lf 2031736) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 140202699579551) (lf 141304358887647)) (node (lf 56627600613411) (lf 55531042021443) (lf 128108608643239) (lf 3244315))) (node (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 7449862223) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 136903762043093) (lf 132506789224625)) (node (node (lf 10805821596) (lf 138552827412566) (lf 10805821596) (lf 10805821596)) (lf 68723570810909) (lf 6913024035) (lf 141304291852528)) (node (lf 26940786663461) (lf 5839052867) (lf 136905372803301) (lf 3260715))) (node (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 7583965261) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149972701069334) (lf 14899822746) (lf 25233924152)) (node (node (lf 12013854883) (lf 139653681234026) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 59930162520101) (lf 3547567)) (node (lf 6789194545579406164104) (lf 5436399685) (lf 13355929156955920744490) (lf 3522871)))) (node (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 7315497035) (lf 68726792478821)) (node (node (lf 10256777031044749778962) (lf 3252619) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187603) (lf 1531270608053633044) (lf 131407411994799)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 8523604055) (lf 141304224653501)) (node (lf 125905692565667) (lf 13356277955) (lf 1062975421309026468) (lf 3178773))) (node (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 15906611405) (lf 132507057873101)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782372) (lf 1540282755446358086) (lf 1657386792527724592)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 193520355475536) (lf 140754603065566)) (node (lf 6912532515) (lf 55531042086981) (lf 131407143526567) (lf 3277089))) (node (node (node (lf 46730922074131) (lf 3506533) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 32437539397651) (lf 128653061865496) (lf 32437539397651) (lf 32437539397651)) (lf 846776247694688404) (lf 136354006221012) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 15504023779) (lf 3195139)) (node (lf 10920724715757726105608) (lf 6912925767) (lf 1117024664621465828) (lf 3309873))) (node (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 14027440332) (lf 69826438324303)) (node (node (lf 6241361947) (lf 139649252048936) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 6241820701) (lf 141303956185273)) (node (node (lf 8338730055520019054755) (lf 138555109113976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 1603340847750594596) (lf 3227913)) (node (lf 8560118009301034123400) (lf 180325276221448) (lf 131407546245291) (lf 3522875))))) (node (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 13758980291) (lf 129207851638955)) (node (node (lf 954862087250813074) (lf 3408241) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526761) (lf 5704933395) (lf 132507192090855)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 12839492372788570325020) (lf 140754200232120)) (node (lf 55528894275619) (lf 140200551866527) (lf 128108474425509) (lf 3260685))) (node (node (node (lf 1679533) (lf 3227987) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 7315497029) (lf 68727060930661)) (node (node (lf 86871620378770) (lf 3473785) (lf 86871620378770) (lf 86871620378770)) (lf 3959840787) (lf 121510330671253) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 69825364418591) (lf 139104060407996)) (node (lf 125906229502117) (lf 15235375299) (lf 1612349146651181126) (lf 3211543))) (node (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 6376005711) (lf 139104127639757)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447603) (lf 122610110881943) (lf 132507192074417)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1859683) (lf 141304359002361)) (node (lf 127005338443943) (lf 125908377247941) (lf 1071983720075411622) (lf 3309863))) (node (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 16040714439) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 14967087259) (lf 679987)) (node (node (lf 6644129827) (lf 131956831289446) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 15504007363) (lf 3293443)) (node (lf 101716705222823) (lf 127007486173379) (lf 1925227) (lf 3506485)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 15772278987) (lf 1062978719843958954)) (node (node (lf 1677910035) (lf 3506545) (lf 1677910035) (lf 1677910035)) (lf 97318457409704) (lf 1744981) (lf 140203907735783)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 16980353229) (lf 68726792364093)) (node (lf 55528894341157) (lf 139650795946142) (lf 130307766132933) (lf 3211535))) (node (node (node (lf 148439304618014) (lf 3424597) (lf 148439304618014) (lf 148439304618014)) (lf 4094042157) (lf 14832738507) (lf 68727060930605)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 118761551593620) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 1884262) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 17114587343) (lf 210015244632126)) (node (lf 1026919682631049378) (lf 6778560579) (lf 13208364209366475784230) (lf 3490073))) (node (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 7449731147) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 122060287959190) (lf 132507057856721)) (node (node (lf 2214846489) (lf 128657222615126) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 6778806307) (lf 1157564759124410608)) (node (lf 126455515512999) (lf 1026937276964839618) (lf 136905372803303) (lf 3162411))) (node (node (node (lf 86321931657363) (lf 3391851) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 663631) (lf 62129856897103)) (node (node (lf 10671579283) (lf 117659019165736) (lf 10671579283) (lf 10671579283)) (lf 1396149973103820822) (lf 14899970202) (lf 2039929)) (node (node (lf 12013838499) (lf 131957099724906) (lf 12013838499) (lf 12013838499)) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 3449251)) (node (lf 128104447385737) (lf 126457663250626) (lf 13355938164705535475786) (lf 3424567)))) (node (node (node (node (lf 145138219417609) (lf 3457353) (lf 145138219417609) (lf 145138219417609)) (lf 129204361715875) (lf 5436448843) (lf 68727060930667)) (node (node (lf 2080563219) (lf 3473779) (lf 2080563219) (lf 2080563219)) (lf 434227) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 14832378013) (lf 116560715481146) (lf 14832378013) (lf 14832378013)) (lf 136351858458792) (lf 1135028616360984732) (lf 1711436585126035516)) (node (lf 99517145063587) (lf 5570601027) (lf 1062977070778040516) (lf 3326223))) (node (node (node (lf 13825851550) (lf 3408215) (lf 13825851550) (lf 13825851550)) (lf 7315365933) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834773) (lf 52232641470535) (lf 1657386792662171696)) (node (node (lf 10805829787) (lf 2064508) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 1144036915261587614) (lf 141304358887615)) (node (lf 3154452519) (lf 5704884293) (lf 131407277777095) (lf 3277083))) (node (node (node (lf 801725406134829203) (lf 3391845) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449485359) (lf 14027448523) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 119311441764505) (lf 9445818464107210014928)) (node (node (lf 10805821592) (lf 139652339056726) (lf 10805821592) (lf 10805821592)) (lf 11658617006051033448476) (lf 7181459523) (lf 141304157634800)) (node (lf 22542605918217) (lf 6912794691) (lf 132506789388457) (lf 3309867))) (node (node (node (lf 117108525670547) (lf 3195245) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 7583965261) (lf 69826438324327)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 1810525) (lf 25233924152)) (node (node (lf 15235080355) (lf 136355548954736) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 55531981545509) (lf 3383707)) (node (lf 8560118009301034123428) (lf 180325276237892) (lf 13355938164155175485482) (lf 3359035)))) (node (node (node (node (lf 630813) (lf 3244363) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 5436448837) (lf 59930565189709)) (node (node (lf 87421443301523) (lf 3375481) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 1531274456545656852) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 6376054815) (lf 141304224522429)) (node (lf 125906229436579) (lf 13624713411) (lf 1062977070777794724) (lf 3195157))) (node (node (node (lf 3422724115) (lf 3539287) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782356) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 193520355475488) (lf 140754603065534)) (node (lf 6912598055) (lf 11953940565911115702338) (lf 1071984270166999238) (lf 3359011))) (node (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 32437673615379) (lf 131951596797976) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163456660) (lf 119311374647448) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 15772459235) (lf 3219847)) (node (lf 10920724719606218145800) (lf 56630687883331) (lf 1080992019110461608) (lf 3375413))) (node (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 16107839694) (lf 69826438324271)) (node (node (lf 2214830101) (lf 102266661453876) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 8389369933) (lf 141303956054201)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 1603336999258325028) (lf 3260681)) (node (lf 8560118009301034107016) (lf 1663051) (lf 130307900137643) (lf 3178813))))) (node (node (node (node (node (lf 141841429446674) (lf 3547567) (lf 141841429446674) (lf 141841429446674)) (lf 10994736874783114616866) (lf 129206375243971) (lf 1071986469458690250)) (node (node (lf 954862087519248530) (lf 3441009) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 5839151171) (lf 140203907735787)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 14832804045) (lf 136904768684216)) (node (lf 29140078370853) (lf 105015844126878) (lf 130307497681093) (lf 3293453))) (node (node (node (lf 13691617436) (lf 3277139) (lf 13691617436) (lf 13691617436)) (lf 4094009387) (lf 7315628109) (lf 62129722662989)) (node (node (lf 117657945956498) (lf 3506553) (lf 117657945956498) (lf 117657945956498)) (lf 12550840499) (lf 120960776315076) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 1736788) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 14967038159) (lf 2089087)) (node (lf 810742502202319010) (lf 1017924579749298371) (lf 1612349146651181094) (lf 3227927))) (node (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 7449747535) (lf 139104127639725)) (node (node (lf 119307280490633) (lf 3506559) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740197) (lf 122609976533143) (lf 141303419363505)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 6913040483) (lf 141304359002353)) (node (lf 127005338427555) (lf 116561924366530) (lf 132506789404901) (lf 3408169))) (node (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 16040845519) (lf 69826572574827)) (node (node (lf 10537361555) (lf 102265856147496) (lf 10537361555) (lf 10537361555)) (lf 4228276247) (lf 14832722075) (lf 203416228479026)) (node (node (lf 87650737709102135901454371) (lf 136354877866086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 851282596235411612) (lf 15504007331) (lf 3326211)) (node (lf 101716705222821) (lf 127008023044291) (lf 61030211084331) (lf 3522869)))) (node (node (node (node (lf 13020446866) (lf 3375433) (lf 13020446866) (lf 13020446866)) (lf 129204227498147) (lf 15772246211) (lf 1071985919098699946)) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (lf 131953275027628) (lf 51132995625029) (lf 132507192058063)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 16980353181) (lf 208915598770268)) (node (lf 10773132750418941878306) (lf 1144019321196232862) (lf 130307766132901) (lf 3244303))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 15906480331) (lf 68726792429645)) (node (node (lf 18143619768341) (lf 3375485) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 120960574849172) (lf 1974385)) (node (node (lf 4228112407) (lf 1917034) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 17114587295) (lf 210015244501054)) (node (lf 1026919682631073957) (lf 46734412128323) (lf 131407277777123) (lf 3162395))) (node (node (node (lf 10403111059) (lf 3195235) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 6375989319) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 118761685827734) (lf 141303419314385)) (node (node (lf 2214830105) (lf 131955757547606) (lf 2214830105) (lf 2214830105)) (lf 68723570860061) (lf 7181492323) (lf 141304291885304)) (node (lf 126455515504802) (lf 125358554316997) (lf 132506789404841) (lf 3195179))) (node (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 7583965263) (lf 62129856897071)) (node (node (lf 12550660251) (lf 125355600674856) (lf 12550660251) (lf 12550660251)) (lf 1396146674166186006) (lf 122060556288154) (lf 3080313)) (node (node (lf 15235063971) (lf 136355146301546) (lf 15235063971) (lf 15235063971)) (lf 1135011022027194524) (lf 1876069) (lf 3482023)) (node (lf 128105521225897) (lf 126458200121538) (lf 13355938164705535475754) (lf 3473719)))) (node (node (node (node (lf 1245321) (lf 3490121) (lf 1245321) (lf 1245321)) (lf 129205167055019) (lf 5167996997) (lf 62129722712141)) (node (node (lf 5838659603) (lf 3506547) (lf 5838659603) (lf 5838659603)) (lf 3959857203) (lf 1531274456545771588) (lf 140203773485287)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 136351858458776) (lf 1826911) (lf 1711436585126035516)) (node (lf 125905424130211) (lf 6644342851) (lf 1062977070778040484) (lf 3490067))) (node (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 14832738501) (lf 132507057873125)) (node (node (lf 31338296188937) (lf 3473789) (lf 31338296188937) (lf 31338296188937)) (lf 29140480991253) (lf 52232641470487) (lf 13577312605488510795824)) (node (node (lf 10805829783) (lf 2080894) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 6376104017) (lf 141304358756543)) (node (lf 56628003282983) (lf 6778626117) (lf 128108608413863) (lf 3178785))) (node (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 136903762043033) (lf 9445818464107210014896)) (node (node (lf 10805805208) (lf 126459138850916) (lf 10805805208) (lf 10805805208)) (lf 11658900734477227884572) (lf 7181459491) (lf 3162371)) (node (lf 26940786647049) (lf 5839118407) (lf 136904835899561) (lf 3178801))) (node (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 925777) (lf 61030076833871)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 6241820749) (lf 25233924152)) (node (node (lf 12013887651) (lf 138554572243056) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 59930162274341) (lf 3178761)) (node (lf 8560081976655523119240) (lf 180324605132808) (lf 131407546245347) (lf 3391803)))) (node (node (node (node (lf 147339658756124) (lf 3293515) (lf 147339658756124) (lf 147339658756124)) (lf 1053944578930204834) (lf 6241787981) (lf 59930565189677)) (node (node (lf 118207768879251) (lf 3408249) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 121510599237829) (lf 140203773485231)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 8523604047) (lf 140754468831452)) (node (lf 99517413531813) (lf 15235326147) (lf 1892455) (lf 3227925))) (node (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 1695823) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 1585318752055590944) (lf 140754602934462)) (node (lf 10847144907794660253730) (lf 117111747289283) (lf 1071984270166999206) (lf 3178789))) (node (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 1270031589472165906) (lf 136349643374616) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825623063) (lf 136354006220952) (lf 9445818463007429755056)) (node (node (lf 3422855203) (lf 138553766936676) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 15369789635) (lf 3227907)) (node (lf 10920724719606218129416) (lf 56630687948871) (lf 1117020816129425576) (lf 3391797))) (node (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 1369121227842879528) (lf 16107839692) (lf 69826438291535)) (node (node (lf 4093911069) (lf 1474612) (lf 4093911069) (lf 4093911069)) (lf 8120639529) (lf 8389369885) (lf 136904835801273)) (node (node (lf 24741763391523) (lf 139654889193596) (lf 24741763391523) (lf 24741763391523)) (lf 8523341855) (lf 1603340847750348836) (lf 3178765)) (node (lf 1400875) (lf 1486230763086635074) (lf 131407411962059) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264442b4b8988ee1aca5c3c4770d752e161ed85a8970719d42d34b8189ea12ba5bfc3b70af120fe24387568ec7007c3c28763107e14125bec51709d52dee27c870e96f318443924b77837216a25bac4fb16e7120c24289b096e3152430e83bb0af12dbe2e6874b0e052db630d871096d70e943754b698e961c7a5b3c29d0dcd28861758a210fd92d962a48b638c2615e23adc8ad0eb526fe4df802c96c3024c25f4b5f81260bba5aecad307e9268e1ed84770d66220c45f89a296b70a54176441b8bea17bc20d83fe96b3018415e49a7934e217a5abc51709d91dfe3bf801e96ab00342084b45968a1c4a4c9c99311412d4e2408b5180ca12625a7c3b90af11d6618386f28eaf1d643ab4b4d87b612ea5a5c99310592d263778065168f229c52a8498968b2a5445a4b4380ca0af25a0c5791326215a59fc615167b1c3c58acb1511612cee1dc857910b2125a59cc02d0d061e4c4218880903322ac40c436b873a10ac1e6436986d600841b44b378e461c842898a9a966b1c4c599c8af16631dd445e899a965f01440524b2d886a10c42ca4b2b8d22071c2df4b0987d22c22594c437078d2c9e00683e7164b16f4591c5c10d220722590c43707992c7e34886dc963b156c2cc4b1b8606004c05e4aef89e613ac268804f0a1e03ca4e4c50f13911f7e57787de963313542674b1793d61bba415c49b10562c563b58b13913e1bba588c72f161f230c586ca970ddd2c2e44588149487290c3774b098d1e16f2583c6110b292c161e885c496070ddc5594b01949a227a57fc245004d2bf62a281b10b7d2bee187870495f30c3c3814af78e1e2bd651f88ae95e7135c3834af18d0e27f2577c8b30f8d2bb628d8ab315d7288c25d4837914620da574c8bf10652b9e50d885290071e4443f880295cb068c2ea859695c7153c570c3db0b492b7e2ae86ea95bb01dc078805495b7068c2ea855d0c6e165a552c44515491e5615389ce8ed300b43b4879495b30d2c1904ad788ee150256acac30e552b4e42f88bf101d2b463748608959f1b9424d4acd8a720fea565c39b07d92b261ae8724958f03c41a147cb8c96009a3b9c7730f952b1633f872a958728fc4294ac194a6285a54dc64f15352afe4c887e0957b26444164abb8cd62ae62a385a4956f151c2d44ab58a8e19ac2d34ab38a361cba558c531155f1a8439d4aad947e2112555c271006920c63b688488ee320c4389877111712aa62e68700954f147c2a08aa5888e1caa551c7fd06ad2a8645987de953f28b43954a9d902221564598854953719440134a99914e1eb642687ac944328843964a978eda22823d7c8ab0f5d2a563b688a10de12a4e0a3838c95231cbc229872c951f0a9c19e47b1915a1ec2546c62514292a2e20784f0951312ec228872a950f19c43954a858eea22f43974a8386ba0cf2540c2d30b3529fe45288650b4d29f61e280268f931f8c0ed876f8ede1f2253dc527081a13ca53cc655004d29de346873c94eb227c539c8b3116129c63b588b10e2529be269870694db134c3824a6b8b921c1a534c5170e5d299e1758a658fd21f72531c517099928a651481da94c314ac2684a5f8cc616fa52eca1f0575296e20784f294b30afc3f3c7730fcd295e415876b113e1bca52ac7711061294e24d885990b2222c4174a51906221343f24a4f90222936459882a94970c343834a4993aa1f8a523c1a303e9291633586f714871cb4520c89d147f22fc45e4a3d88ee0fea51dc5a51473286c44e4a379142228c4434a358dd20b52519c52909a128c62a3857c945b28b445e4a2f863e1fd63ba87f4945328a43e44a2d8eea227437a475d805a1d743c64a2b8b921c0240bc771102d28a63b788a50ded289e31f8720944b0f7c25d84530b491d763ae87b101bd288e41b8a219146230a405c89b1015287e37a89e993d21f7a3e9c7b510fe1f4a50ec29706960aea50dc8bf10bd286621b8026942f0ee42be4a158a8e15ea4fbc42d13ed284e26984cc942316642cb84390c9a009a507c5990b2e10e41e34a0d88ca27fa505c6a308ca00d2504c2190c1d281e2a486130bdd28160e185d10b81280e342860e9403152430d85ec90d722fc43549ff84ea00d24fec7490e7527ee217823d004d27e621784f093ef10bc38f49f5865e13b24f9c209067d27c62b386ea93df158437549ed8d261d1c39d49eb90aa27a6459889e93cf026404b89e293cb1fbc432c88b10c9278e0dd81bd132f265c00349e180ae12624efc17d0b3527761c285330e85276e19e89d9828e13b24ebc0f109d927563b7885893a7024c17649d183720baa4e6c9cd1065273e2b186ea939b1dd441449cb8b3616542eb81a6935f001c0c689ae9393143401349c786c226824e2c6090c1e09244e1c42f004d27063a2873e937f1e344dec01f13771d743c049b9838a09da4dbc6650b4d1d5e3ab8006936b15a4207860c9367019c4d8c007135f007c3ab88ab0efd26b637a82eb113a1fa645f87e893571d1439d49a99066269e3ba89a5913a1bba4d1c85f0b4926863238645004d267e206899d8a5a13aa4cdc3770e59266620583a6932f00b43ad88ad0f1926563c6802c93271c3c4c8c76d1169263e44788bf113926361cf839d0c0d262e0e185c0931301f42564987834616624c2c983130a0bfc0d188e8930b0bd416a898385f623fa4c0c10b004d) (q (ReplayFast.packedGroup 6 0x13aa69ac40d0ac61a643034d33881a11a2445c2f913a521c64458870916322c43794d3186fa1cb2697ca2d172934b644e8a3f178534ae2fe84f08fc3228c3f04d198342165a436c2af06791e36459886c8f03346c33d802d0f1a22b43c08d190c46188400f4d298c82181c2158594916322c444f4d2782820cf2692c63b0c7a009a691c9a10e413486108833a8f171e2c0164d1f847a0872668c3db19a1347621b859a877b0fe41fd83910779346e27f83530e253466388870f06a60d4427e801e9a2f098412f82ea9a2b0dfc689c5210e5d34462b185c480c301841a982bc9a1f041415e4787803e210c3c34d0d8dc215e2685cb0d110d342630a87109a0f138426648bd88ee22f45ca4d05852a024c17c82ef17aa1302681ca731069204e451881307f1340615386ea999b33343594cff95ea30a267ec08b05dd33ee2eb870699f31514375475b8eb6001a67bc27f1377007c4dd87d895a32b4419d4cf58cd62e52679c057057933c615786ea99df184c49f4ced8096042c0434ceb82e605c419d4ce994462ef2673caf50e2122c645988b10e21339611c833a99c71a5c3a14ce1867e0ab410e48038376154c2d343818cda19bc01688030701337e33a872a99bb086419d4cdb854e0cea62cc2af18b13366294874299af06c40f94cd199a2169266ac5d70e05334e1a2871098171acc42fcc0b10bd334637084be999f230c3954ccd8e22332e53988848f970d0c19d810d1389196632687ca8caf195c012865899930a741bb8320998f008c010865a998b14243918cc389da13ac124810d13ee009a1c5c143028e284a1c4c38b005e0e22660c3db0dde2f342604c6d916a212427f8c6d0e2532fe1bf85250e5d32f645e899a99770fac22b84650db132e62898511004d32de011802506cd32d623b86650c2a1aca659c6f1147216a2658c2d905aa045c0414435886a11ea59dc547167532be2ec8bb4912322443734cad87e614ea653c1970b2d329665387490a521cfc39d8af10d2a00d409f814309da13cc268850d194932ae34a8ca987061cf2653c53113d932961d084109947174c2ce4ca184820d9a64fc4d30955327617b8a49831629245f84c9b801632660068c50992f151c2a4896296cf043427849cd96ce27345de478b91561e2a524ca49057532561ce841095cf169457385789927045c54d4c918dce273425d4c8f8eaa1cea43ec8ab10f9323614b82ba90b3125c42c857c991727941754c8987720fd45278496990f1d243804c8595ee2e52641c61b0e1d32061c3874298f7189463d4c7f957a125a416c8a3105931f619c86ea98f70ee45a5cb4b092d31e6359876b110931de57b8bc28edb1db438748579146215a63acc670b311eae45187aa98d331a44624c7386261c1a638c60509e51dd63128775157531be451881298db03fc29e4c6b8a9e19d45c647f3900e1fca51dc547147531a643285a49753002c0278ba898cf0b1c3754c658c0a0d0a631c05301e5318633285a498bf002c1f380a509a13176331860898b70ee424e4c59809e0cf262bc7470d1a1cea62ac4bb0b4a314e432883898a30ac43754c4f97ba1caa626c1c30b7d2056445881507ed312e1538ade989317242df4c47979a1bda622c16d0b35310e33388bd1785310646286b91113222c4444c3f87b630f623b83f496031bbc580849698770aac3754c398ab6068c2e5859895730f6c55c4c378c262eb261ac66b07b62bae575872a98670bb44f382ea8f1f1e3c0164c3187b612fa617ca3b0ddd30b62e385949857198c36d484b909a212a614c6150e1d309e00580f11751309627a8992984729d438b4c21881e26d419c84f2983f0f0c2ca85b5074d307627a8b44983705f42bd4c198c22165a60bc34b0e251dae3b588b10e1d1dd642f8775115e1c3a60ac1b905dd304e538889e98231bc43128992981f151c5bb4c0d943622ba45ec6b3117a302e45f888298131ab43034c0795ea1c4a602c70f18072bd43954c0193261bc25ffcb0f0e552ff6539884697f719942a785a4978f0f445e34bf380ae2fca5fcc07705b52fde0d185e097eb0c5403e831897e70ea42564bf183162852300c60106852fbe26b8afa97db18442bc4beb943620a25f4cbe310621bba5f3c065057d2f962a38b8c97c711dc29d4be185d62f7e46187ed91461fb25eec8c310c7228c4314b47968e1bd25edc5630c0d2f6606584dc97af0f6c419c477097620cc3ba88450a752f5641d884d0fe1223e3ba888f0dcd2f4e004800b0ad9273641a88b31121228624083db077212ec4e68496906320c44504bd1868a1c4a5dfc48100ca2efc5d94bcf861e03525e6cae911392efe5df8828978b2f1415e4bcb82f21baa5e4c481092d2f1e33185a4978b2ba43ee4bc38cce1caa5e0c50909d52b563338ad50af52efe3ba8833177b024c25e4bbb8cc61cea5dccb17142d2ede1a28724976b0c343814bb3890212625d8cb170af52ebe37b89eb0af5263e24086e7131e1bd25d6c5490af52eae20884ea975310442794ba7809213425d2c7470e412e8e3a3871e9743287c1614b9f8012002c2b686ea973b10442784b9b917a1dd4429857a973319d42d24b978cce2e523b6c8b50eda215c2bd4b958a361caa38ac48109f2126455e871497271dd44478b66972326445b64b8f853a0bb25c6c1b90b4d2e2e0e986b49323) (ReplayFast.packedGroup 6 0x1ebc3db8151118e212c3b384f70a793916474872b1186215c721c7231c7e1c82720c6b50d6609ec6c94e3f8c22143c4e489a10caa24bc4958549031615ea71ec4830aaa1ef271dc9a11c4f15ac10786089c07120425e48bf8126232a30ec2970692019c15e40b191f225ec30e851f0a420c14378889f1542385444e87e9114a2c2c3fb8297117e1ca4058834903ab0af407b83208163198c55088f912f60c140ea82bf05da0bac68b8039036206e44ca89690f3a26f42ad85c500d60f440588e028f271e4c40341d58cc623e44bd830505d6345c0d881b903aa26544b489bd0ab617141e88e0388e20fe26fbc01303b922fe47c897b060a37da30ec51f0a4223e44bd83050de2227c5508e15113a1fa442a829712be062c71383491662198c394861d1c0625c44b4856305d6345c0d8802d117e220435786829c731ec43e78207064a38de01d80de9c5f156c31b8e2e9c6b1574321859a9c67004c1fd4e318ab638be2e385969c5b189c23a86b29c07062c2a38bf10d02380a30ec5490cfa1872715c1510a7d38a631f8c949c4f062c50f8c8c9c4b062c2bf4e2391862a544994e1d9c3a24d2710c9770cd625a270ece1d124d1d7612d875c99871c8c661871e9ba300ec6e84e1d8636331628487230e3e09246628e1d0c7e194c013810d022e13c42578e1f88be325270ec5090e461c7c1248cc51c3a045c01389f709e2012c6b84e1d8492142425784390792009c1ce8b669c372f8c4854e198d0a16f2464c7fb1191385e27d84f7137938561828de7852e379a709c2bf1c231b84249857c9c1f06040c38b729c1b120c24287569c1713dc6f64e099bb6381e49585c91259381628b808b1425380e2be8995084a26f2700c635003e21ea621c61308ee310a6ffc6131bfb11dc33386b29bf7134c3804df983162fce42a8aa10afa2fcc15f4df78de22cc6598889c9beb19d44cd4df382a2150a6f8c1b70366265a404c14d0f1620226f7c4d5094d37b6238853a9bd716642ca8247034d37a6596847a9bcf0d1c0c382ba9bcb2194462899a9bc711dc4b64de190321dfa6dac4811186231c41688371b69377e0068169141d37762408c349bb7359c1bb82f7037237665ef8d989baf153c6eac3db18a9374e2e985969ba3037c035879f0f65373e1bb82ec9b9b153c33a880711821caa6e5c46507d537262ad85c90b79371e1e183a69b8b1bcc6e1c89d147e359a6e0c55b0b2936fe13d86b88c3b15ec4ca861d137936f61bd8379137d36ee18286f0937726ec1404db98b9a1c0a6dbc29d1b5d36d642584bb0a7636ce1f984969b631e9c3c74daf900e23026d6c1511b571d9c3dd4da99182359a6d3c297149a2a8440382bf191a152c2a6806700be0d1c3ab877f1b4b13dc6d1c3bb092d36863af881c954f14f455384f7137d367e54b8d9d8de2366e17f82fb11c9366614e82ea9b2f082c3054d95895a0e6c26747cb84321f2a6c9c47508de26fa6c8c4bd0126236a6c7c0930981363618082ff1195362e32c8027078a166a6c4c1c70b89361e10c8d250c11361669286069b0700cc22f8d818c1e213c10d4d7f91ba32d446c4d7d828a02a26bdc45908f92e0e2a78b829af3359c4894d6f9ade35de4b9861b12c135d64b9897912d635ce33285ec9ae305040794d6f92e635a44b04d6d992e35ae30d85789ad315242bc4d4f9a9e25b430d895a9a97157444a8d4a9acf0ddc3974d6588ee004c1fc4c0f92c223ec607896a9ac7119c3568d61805e14d26afc56b1abb0aa43754d5b8d861b2c3034d598ad21baa6abc145015535562b285bc9aa70aa4375816f05a9354616b82dd055206a26a7c6150c4a25626a6c0f309e1352e2ae83c3081e12bc303884f09e219044c04d45895a046425348958a0e2252593c07d019d224e00482ab112522fe2f185be91670d2c3128897115b2afc38848ab804603ca25cc4b905dd228e303884f0cc1226e30488998b3621360b5884c912f062c50e489589c6142c4278026912701dc448c2d905ae09140d4487f881e102427183c9094d21d62ae83c310a3103c1d3484f8c0e08f4307484d8472069a421c189142920ee2b28b26900b098c6a2401f900a007a003c805000d1e8e40287a2805b210c016476590861d9240fc843103d1e1643f87848ecf21fc3b3476190fe1d823bec87f0ef91e4644d87908ebf226c3af47c191361f023d3c89b0f4d1e7e44d879e8ef7226c3bd4559915a15623c9c8ad0f25209e4568874903722b440d47cf915a1f3a3cec8ad0f391f3645587cc8f7b228c3de4807916622423fbc8b30fed059e45f8166808f201c02347fb900e1fea3c4c84d0f112096426883a8dcf22643734823912e1b9a3dec8930dcd1e6644a86e68ab3213c2ac479790a21562245c82709151e4e411848a8f23209424541678f7a059a023c799008d1e263cb8046805b1e4c01647858f2200b200fc789003d1e0e3c1801e8ecf1e1400f40078ece001a3b2c765000d1d863b080068ebf1d7c0034a098ad628221c0c66b07011db6312876c983f159460f4ae78a8e2b9a5cfc053173d32ce2a38cb29a5315746944d498cca2b8a541c2a715052cae2b38b2a9407158c5014a058ace281264ac42b1929351e0ca819f0439351611b828e9a87046c28a8d41804a0dba69fc40d0c1934f61b88a429a771b5c22d86de9a730fcc3594d37881a))) (q (q (ReplayFast.packedGroup 6 0xc8418f872d00761d7274cc51b11da147c290851703aa0a5c1a58c170e2213d427e85371bb61bcc47b84d3193e129c264805707520f44744c2bd0fc62c2c1fa4ddb852e227c44e8aa10fee28fc646831f0e5a08cc6ed4a2f85ee075444b47ab8f56075614b834b03a9225e14b834b0f5622d445787e10fea28fc15e83210e5e00ec29080df0f661e7c74b806a8f570a5c1a58c170e2213f451788970e5e230c46087ab0fc21fdc15e83210ece00ec74487a10252048403580130175075668d88b5115e1f843fa81d480c3346c55f80609d2f147c29082970696225c45a88af0fc21fd451f82bd06420c7c39680590eb9225e28f8521052e0d2c60b871109fa28bc4de8787132a21e444b872d118623043f087f71d120c8244bc297069619f412d8673063e18cc3fc87e1112d28be14b8a2e9bdb13f46f64e958072122425e4e8f937a3a3c4ca4e938aba166a3dcc7b9132a0544748c46d0a81235626984d911a93a3e28f8e4d154a13f46d685409d1b17a41034e8b991a379c0c089b09d130a5c6f382bd0ece00ec743c7b501bd122e000800509153a1650f8e149cff39fc49b4e83824a14f273fc53f06ee39fa00dc297116a22bc3f087bd0fea0c8418f81650bd6081c00d818701be017c1604a2f9bce08a451787dc9d0317ac1034e7f89f2305c4578a3f0e5e147c290872d06960a5c3fa831f04b60c8445a87e1105a39e43c289950f6a037c03382c1093205747324e7d80ce0b021d7c181075d39ee28f852109f2305c45a8a971cf6367447b4e7b89f2305c45a87e1105a0a5c1a589950f6239e406f8067058212640c08e649cf3121402f84989513148c54443af875e393628f8e4c875f1e2c1d789948a7f14fc47f4e778a92242273ac90b0cd6241a739c9090cce242a738c7230e4239be32a89c89cdb151c50b405b8f16265470b805b1cca2d1a02dc06300b60ebe3bf83af0eb539ae2a6854b0eb539a628d8e028a7f14fc49a4e679c2e2d44732c483090a1d6a566c7e50f5a29543f18b0b13aa019400983b91c8e2b3458d4e6387521662730c55d0b2d388e2ad8dc907ce283a6ecc1b91bb21cb270ec1710435298e3f588c105da1cbc0458a62954f1bcc44f8aa11bce1874453884b113a28fc0c083971c460dec1bc8729154d14fe70e853f126d394e24089549b4f037c190453f8a7e369c7298d9b11ed394e17b8da6954f394c0a88aa69cbf0a5c379889f15420afc0328de70c3a229c425889d147e22943b7872d0e5e148428f82550f1626543db877f1c2e39760a884710a85391e1dc84970dc2285a12ac25504be07626edc25b137d1e5e379889f149a376a1cbc6f3113a28fc397851f0a421cb444f8aa10c3a1fdc5268181052e391c3fb8a4d030e06040c5829709ee385c7078787132a201c33e868104b61e5c1cb831f0572126a723ce551c8e120c24b8e59872e201a723c7610ebe1ed43c780df04b60c9a711c6f3113e2a8430e889d147e2934395872d0a42147c1bc8ddb8f161e3c4ca877f1c2e0ebc72a875e9b4f14fc4748e231bb6145c290851f12661bcc44f899b0e52369c7238e589b4f2a8442a82970316384c6d34e598de6227c550861d0fee0a5c390871f068a13d4190831f0eba3956242805f168d0ebe24183af092d38fe54b87f89b630bb468b8db10135376e71182970e5e0dec1bc89330de6227c45388551542212c30e8de7154e394c0a880651bb638fc15e4e538f6e1ee43c58e171c9b2a9429d4ddb80ca0afc0c08dda8a7f23a417b853e9c7b211c5f1453f91d238f429f82971c9a145c3948e531caa1fe472c8723068a0c8472dc0d709d939662878e569ca70c6c33182970e421c7c1a28cb70a1e32341b387dd048208ec3fa832101ae394c33189310cce19ac497892d0ac61822729c6db08f611542794e4d91d214fc7298e551186395c2878e591c9a24aa72cc723068a32343f189d50c220ee42bf4e57953626847214e5590ae1f846468e3f868a38fc3914e5386361c841a28c8d0fba393e51f8d788a7f14fc0c58d670a2e393c723ce470caa27246614e479986143c54d8e469c9f062c0be866306361c8438f850f06ce09044958e491c9e165c498855b1ca319ac4964e4f8ba61b5a726c63f0c92392e4978bc31261376e390871f068a13d46ed4e499256381c2e9866b1261376e03282bd0fca29544258b51093a14f429d8e0d029e10743bf453f9bb60dec290853e9c8f268471cc95b0cce25626edcddb0a2e147c28d8e389bb7062c4958ddb0c7e1924721c92f1c13199c4984ddb831624ac0be8e091bb6165c2ad892c9c7b23a471e8e43133539160328c5a9c87230c42b87e11c8538f64cd88e91c8a146c28f85210a2e38e646187e10c3a23043fb8857030e060414b8e4706f21e3c4ca8cc31c7e1c841a282bd00be38e471e875e9c8f230c42b8e471c7e330a723c8c30fc2187446087f70fda0a5c3908345057a0c8402f806501be1ecc3d3809b05d93916474872b1186215c3f08de71c8a391c721cc8d068a390a723c37b0e5614fe0c0818b11861f846f3861d052e231c42588c10fee215c4958e471c7e18fc3248723125e24c41a28e3d057a0c8402f81210ebe1e0c27b84750a7d391e46087f711861fb414b8721068a0c8409482ec9c8b0ddc39588c311821fdc3f0861d052e39141a282bd0642017c03280df0f6a) (ReplayFast.packedGroup 6 0x9ec30887b90e4a04841a28320872f19c4339839708ee3a942a04397932a1e1470b87bb072d0ebe4988d670a2e148428f851b052e249c468892909ae0ddc4cd84cd0ce60bdc045878b132a298c17687b715421fc46f3861d1096385c6f941df852e0c0c49881df11862314463882d0fc222244258de70f62249c03282bf0302399c1d785210a3e2654339827b07c311dc35c43af80ca0c0c3f0882d057e3a8c1d4818b125605f415e83451c1e1ef45a8854509ea16646cf8e071b9a24ba0efc30303be1cbc559872d1522148433986670cd60ebc3f08c6f1bce1ec4493878b0efe364c5bc43af8ff2249c3b48995002611dc40683af0fc62c2c71983f907560f821d7c06506060a5c30e8de70ab20afa0efc37b06f2249c23b81df0a3e1ca474f88d508ee01941818849110e1ae413e8e170a86053c1d789bd10222de20efc47700260c0c39586711d3e077c46ac7e118de23545bcc3b51c65077e23b8849110e2f8c70b827d03be1aea46ac3030f62379c4de48978cc6199c2df8563125d22060a689be8ec724d41bb8003052e14fc3a58509112e1cb446188c5118e1f843f68889109624c43b188d109b212ac02b82f705d60afc15e81d3068a2de435a4763891a0a5c18d83030f62379c44084d31252146c23b8be30ec61aca440c303015a142425584a71102015c00282bf057a13c40c5834508be24ac7148724912f142400182970636198c44b88d511861f8446884d905ee12ac02b807b057a395c5db48d58a121cbc559851711aa13ac27684ab094e10ac1ce800500f601c44c080f30062003c71d8c94960b35c427848978cc6142429f80030e960a5c05683031262199c335892f125a158c0098477112e230c3f68c6f05d62c141fc48978e5e2acc28b8929193e0014276441f883e13aa001c0031bb623dc17b88969cf718dc2ca489786960a5c44b8377128613e460b88af0fea28fc190831f0e5a39ec3974897912e23da73dc25b1cf5376e17d8a2d00060ddc3978a910a421bc40ea834b113e29cc60b871109fa376a44bc37703aa12341bb88969d5321343064ea789f6019c5d94e0f9c1e123c23a853a9d4b048c1764ea3893a126c27b8e0e9d33171c2ad86490b2d3a1629e853b0246054423a8daa820311dc5f181010a811d8e21387628007000c72ecb0f126538ae23986170d6536ee2b586ea8007000c6b34b0583622c12553c01307ed202e0a080548f270014278441f828213c21cbcd931c550e460a887850f7502c62a0841f0a790016085804b0101000e4998397091a02c44748003060e1bcc44f88a516161dbc1cb8e8506ee1cb41838aa10f621fdc28b82970a1213b406b832704b6146c28f8521091a0e4433389950f9e081c000800502ca1e4a1c8c013060e146c28f8521132a1e3c01689bd10161f6c238828107f20fec0ee839103720f82440c509094e12ac27684eb00ae042c02580f3073a10ac15e8031068a10443a6c9a10e49000e28d851f0a420e5c14b853f000623e43a683051b761abc44f889d0fee1fa41bb899b1a2e36c417682eb005a010c02081b91102201c19385eb0d05000e55384f50006145c27680d709d6146c18d8d9b11da232c37984d5113e129c25587f719920e74215807b00e20d140798725006226842084003860a36ec44f8aa11a1e22743f488a516161fdc742851709ea13b406b85370a36147c290829706ee1cb4193825b132a1e3c4de880b084636646d883f50372000c1f04d0f852e343a553c51b0a2e0a5c55388f911c2254c1828dbb09aa22743f483771d312a9e28b850909da13ac06b851b0a3e148414b8aa71b3623b446586f309aa227c44e88a70956129c3fb87e91096266c68b8cc900f610ac3c2834506920d1c01387bb0e4a19446f988f4954f36ec44f88a710961fdc742851f0a420a5c1bb872d06420c9c1a4825b132a1e144de87bb1cb91d7614b82bd06420c7c02f812d0eb90e5e55383971acd367e31f87249a1f0d24687439789ea0a5c28b839711ee23ac27680d70a3e14841bb872d1d46367c3fc4ea3864e0c84113825b1cbf385c4ca4aa79ace0a5c290851f0a360e5c47b88eb1b361bcc1bb899b1caa227c44e8a4d15421fa46d88d991a2e01945a88995057e056c7324397954e249c499851f0a42397c1bc8396954f249c4998377154d2d6631f859a8f630a5c1a48b588ab31f3c3d88297031606041038e651cce0c9c41480df111e000c2ac439780ca0c0c14b8759113e2a841cb82be875f0a5c5268aa11cf2379c1d782be9cbf019418182970eb23a1444f8a4d15420afc0c0805a954f0c145538e5e9d0b0c147424df39b2637ca750c34d0e2208a418f4dbf8ce636fa74fc37b06f2265274ec6311085373e14e8dce8a7f14fc47f4e9b8e5e0de41bd87130e1e14ec726834d084226fa74cc2ed0116133273fc1b913591f7e214847a825304a402080de8a7f14fc49b40bb825e049405d41df830e379c11787df03bd28be0828a1f943e0af229fce7f0a7e0ddc51788eb1d320bd474d872f11862a5c37788f71d3a0be44654e9d89b21c1274dc2f50a3623b46cd8a6d11ed3a6614b834b03aa3a6439788c311821f8453987f7191a0af460b8321063e08940ae803b09fa1e0c3c387670f821f543da819101be2db401482069d33075414b834b0a42147c74c88b5115e1f843fa8a3f057a)) (q (ReplayFast.packedGroup 6 0x1d245544fb386ba0b6a7d8c74b15513ebe1c1833a9f5b13e460b4fab8d0e1d527d4c4d509593e9e2e785be9f4b1d141b74fa38f8206427d0c44f0b493e7e10b860e9f3b09d41c64f9b842e0e0c1a14137826e02aa7ccc5d10e0d3e5e30885f29d2314647484acd80ca2b323b6c18b0ed93e560dc83db1a093e4e73289949f23199c5034f8f839217127c6c67b0f153e2e1bf82ed02621cba7c4c4230e1d3a961a88ea4811f0dfc04782ec979b2f3425f4e11857238421abc3570ece1ffa7c3c5010e1d1136226839387260ffa7c2c7f305dd3e0e28e8e829f03026425e4f7f8fd20bba7bec7670ffe0d527bdc3ed09a13de629784ea9eef223c44e4f75868a22c253fc1b905fe29fc37849a5911e2692689c37b1a253dce18389e89ee3041c0818bb29edf19c428f872a9edb06147324f6b865a086a575c52315d53da61a588b09ecf11dc2a14f65962a1c427b1c37d1a2e1cb27b0c2170c113d7e28484ae8ae329cc2b8870e9ebb125415f4571949a201c2b884969eb70c140c58549175d3d660c58bae9eaf051c0a0833e9eab022c0a580ca9ea70ee423b899b197a230c314885710c61ef42be8803185738343df818e88d7151c0dc8d990fd61fbc42a876f161621942bc81dd07f6169c308827908d630aa7a8c54b0a9a1d5a566c18b159a0afa7a7c1f903fa09941474a5183160ee450b82bf0dc229427a6c3110e093d2e370849a915b22b415e4bc5890201945e28bbc97af12045eb4f498c72181a7a3caad17c53d161dc818b10b13d0e7518be29e8316a40488df09e7f04fc2794f3d9cf206340c280671e770eec1d989b09e73223c4574f3782a604d409d84ec9e6b1a646c04f3388be13c2798c13f070d04ee09d8152975b06345d64f2f8c8619040134f2d812e1d7a795c07d05ad3ca601180210cbd0ebe1ed801316c20ebc1fc4f2787ba0f7c4cb4f2586c60d940134a198e421c7c1b1836514312bfe390871f0b2e046c57f4f2186be0d847904f238fe61b9a790ccb9004e10e438f4f1f998a1424391871f06be0d8478ec439004d3c6e07484f09e3322d442b85789e2f14646c74f15867a08ec1a14381852a151c5f881b910a6286c3f485a705de0bac09783809e271acc51b86f084af095c0b182049e232a3c1a0826d1a3d3c3e0d185969ddf151477785789e1b21544424ecb8a923b2c61b4f0990ae1f842bd8f058dc60aea70ccecb0af126be0c289ae9a73158c70c4b8b86a218c438848018a9a0a6440347758c4a151c3358b8b0e5a3c1469c85a515ce1dd44308863084621545398887142a1c4435a810704621e1c3ed880104fe2fc41bb8354971719ac2a3862511862304462885710c629cc4448a150af22ad45c5870f0e221ad4118842304a2041c67b4d398cd6151c3128f090e56230c4628857111234e42bc4f0b89a61322784c66b0c4a2e2433585470c4a221c442888310ae29cc51f8a150af21c3c388872d04620edc0838f051e0f26f477d4f058cd6189412e8253156a217c35a4f038a621a843a14f01827a029277fc5651dfb159c0074efb889e04cc4ca4ef985da09741774ef7890e0f4c25f4ef580b20a6c15e4ef3895612b408d8a7c936f153c4db4d818dd23602778c4cf08c62b2a777c3a9094d3bb61e28c2c9dd7015c50f49e980ca1d644f482bc9dd30574112820695d719c41eb8aea9dcf3b2445b4ee582c20642623c481188e12f260cc17d1831179e3fc88c30bcd3b8e31286b28bcf0c7c2f3872c9dc31fec45d4edf94aa208a76ec48111d53b6e12483669db30e6c1e44ed7932a39ac4474ed590c620dc75d4ed389022ef261bc18b186d2946528849a9da31cac5e1866b12c53b3e5b28ecd95862f0a765c9d50f313b2644486b29d8f0de4762c6730e5929e63298a789d870ee45b24ec1910a1aca75fc6670e593af62a788069c9f393c44e4ebb87b63ae62d286e109753ade2e687069d6b3aac758877f1d6713f4315870e9d6313fc757c34f0e25220623b8be31bda150427f88809d5b21246368ded0efd3aae1a68ea58c5a1c425c5cab50c4a2e2c50a4ea397fa1c3a74bc34d0e213a363118710976f13d45db4e7d83723662733c5530366169a5a1cb4311fd395e2538e3b873a38a621583c89c1f0d146644df389da376e00284ae9a3b0ebc1fa4c698aba34746344dd188ea10943594c698aba166c2cb86c3131a0f1a5bcc0d706492d0e00189368fc70f4c3f14abf8072026a0b2c4d50955018628484aa80370594746400391d2000c1a5829700c20ddc49384f9182e22bc3fa8a3f06421cbc548872d025a0a5c45787f5063e096c19088b50fc200b43c289950faa1ed400d84851cca037c0c08e7c91ab0f1c2cd47ab957e305a2acc3031685075655f82bc80c3000c1a58297091a1564290837700c20bdc0ea87ab116a22bc3f087f5057a37441904061852e0c0c0308e96901b19fc1ec8c6915891f8e24384ba8f7309f431686b48f6318ac3594763982e2ff429d45599ace2304539848d06ee0bdc3d5453f80ae0bdc15e43af95d2203a090c3910a81000e47480030a7e1d8c0908934872f06c455a41df890212ea090c74b03be0ebc49888c30fda0a5c49388d10242145c28d892909ae13341bb808b05ee0bb2090c37705ee231c42588c5111223043fb88c30fda1f8414b8de70c3a0e5c23b8be30a821ae435984f51c2e) (ReplayFast.packedGroup 6 0x2b9a8a1c29d2271450614e88fca27f10b4208513d925a24c449589271252151c27c86252277120489ccf390e1d0e0648f891911ce0e0448d51379232062c473513582860e1a899c4f309d6043c079513180421452897c91f0c4a2462896c04f01e5445639f91150e7530f61dc8c3ca257151c2bc5129890606144d951278a3a37c2892c36b09e613ac08784370a29448e08b836ea24314c434e873a9a3b12041ed83b908ee34745a6511f84ea1aa288ed05312b1446e30886071a9d44668618964a22f099c0fd511582862832889c2730069444630d8625129a1a1c4a74db38dc236ca711c1d120692b361818acc80070acc00144018ad210025e2c295178935b62e48e22975b17946b646a78c3e2eb2352c6a500661a9a824c547209140d63938b4298d318dc63440038e4e000a200c40120693d661828f58978b0be45e250338a9240ca776c64b1dd9360e2338d829733153c5cc500b8d22402a6c4c5671b1140be2b5902e9a231a5c688401b8452006a6e3c55f1b8d38761358e1ca13b117484e50438b0e410a7b5c1771ed53f9e0b58fe69e03013c780510f89f22d12886c29d1d79442e1bb8d98a21300240ce8cb0a20f146c1ed83f51d72203a882c2ad0dd5440e389853d046a44067de9006a1ff29345e44f1388ee3c4a87ec2fb057943ee02c82bea1333b1484c50f9992a13aa685cd0b0d6543de1f585c0981711dc3328c0b1a9143d625782cf0dd543ce37f80cca1e3002404047c980261f245f34e5f8cde397a877c4f9180122b61a588aca1db019417c82bca1d70be45f350e98a3e2b12873c07d21cb0c2c16c50e380fa137a4c5c3eb131543861a58710a1bf146c6c750dd82e6072286dd0c9039112e625c8bbc9f0b3e14434504b8a8e412a86cc48118f5435e0b581a8a1ab364c35d50d380ae0b72868c2190c11433e1a28f64a19b01f416d4d0d949a215468643818c4a0e02865c3df1e2d43260b986eaa18f1894387476b89f21daa862c29505dd430e1dc90c189f22d0285fc54d02b615ea567c549159d42f634090bb8e5a097485350b9868a42de58a8712a16b227c2a390b390aa15e2445c295111542c60058080a15f2f743984d0d9a1a125a856cc070e5942ae26c8eb69a07146c24084f90976340c38750a9884e10842a150a78a8e169a852c17d05a9428e0b481a8a14318a43bf509f918620dc701509d87420fb284dc6390e3d426633986b897ab146c4e98bd51b1d425e00480f299a7184466950958e5e04bc25e50938a061c4a848c501076a125a847c481160142364f185a8a1170ee458050898b921c0a843c3db1e82203a698c6731a6142163168711045a1ad2544cae9147e2a22841c19d05b542063128b3ca0ff230c460882d14e640f424b507d87522c1a222c44508a61aca83dc40f09d541e610d860e959f184c5d849e9860e27a40328acea0ef053429e507587460fb2839c295057941c6332861315cd41be37789eb0af941b60788340a0d7186c2bd50698c5e1c3a4c9c6ef09f2264a833c4a720cb12bc831c07109bd2d063128b40a0c313e482fc6151695417643288c5172937562408dd4a0b71bf40fd505989f230a282bc0f109e141564318b8ca0a732d427c888520a329cc614504f88ee0ee4359904d9e1a15e2825c4f920930ee45a0504790962f8a822c39f0791410e1cf8c60a08333ac0e44a87947e2a1a81fc3a90b2940f61d48b070e1d40ee06980d5009202aa81cc07d095540de1d08606a06b19041e0860708ca0e9a800c5cb2001336e1ae8cdaa067184c2f644b98dca12e2714c98d1c5140c64928c6b123940be10c860ca04f0b6416a8117204d40b615382d520570d641ad8026a0530aa42b082d905aa165c2cc81170872409e1248026a04b0e0c34f8742a047085c19d82750c113b161298ec4a0431744525501f8e1e1c4c315834f0efd3d0650d8ae91d7212ec260867f0dc2121c2448f409d73286c5748eb8a03b03a408e501b8a5603b4276501989a6129a80bc43b0236009a80ac2a71e55404e1af8720a0231c8c38f83611535403e4d083650e45403642b87e11e0a15f2805c5cf201307142df4b7f8c5e2dfa803cded0a7614f423680ff137d401615482ab001d400e15585630552003c1538d81085e0e741d085bd0b8a072461c90018b9e198200fc01f10f618ca7ffc6f113d62d92799cf3309d93ff623a84f71fbd3fee27d853c9ff3045c0404ff79fea0bac17681b9012623627fac94b1cfa245a7f9c11b021e0cfa1c0c2f707013cf679e8bb2934f269c6a44c6188720f225aec54f07b62d746304ff18cca2e227f7c42f08213dae11d8f6a9fdb09041474feb821a03ca7f4c22104953f9e11c821a9fcb0bec14a8a5c9fc719ac7f0c47719793f7e28d853a935f0eec1d989ae9fb712fc22784bc908728544218fda9fbb06dc12a85a6831306247edc18313613f660c28299057d294e0328a528f571eac50e4fd78ac61a6c7b04fd58d2e1cf27e9c7470e79294e1dc8a5314a13f4629584cc87ef004c1fb4fcf8a462b12528c18b14a21b8c50b4fcd8cea1cb27e5c3ad0a9615f27e4c77700290fde1ea83f69f8f1d1c39f4fc589f22f227e1c4eb1f83119c3034fbf8d3a14b43a14fbd824a049c3974fbb8e861b0c39f4fb989ea1c3a5acc55d16b13ede1508485100d3dd67ba82da9e970ee47a58b4e9f6b)))) (q (q (ReplayFast.packedGroup 6 0x25948fe896c9aff35fc46d52dd87b6259264bcc9712b2153c4ab52db839a05ea94ed29d25b31584882506192ea25bc8308942a58b13e4580529d801a4a7496252d192f2253c28d92d0a5af184c7ad52d58a362542969c96d11ea256c4ba8f5b12154b16799832b0e4a0cdc95082ad06e20ea481784eb0a4e4b12968c97912da256c2a4872f25932b0c2bc52c58bb6178c2b381c302f605f496292c9258a4b3c6a78d6f257e15fc4ac866711794b3e42989d5147e2294377896f1d7e25f2966c00d07954b2e3a9871ea59325ec4b88acf12bd4b1e16a82db0616020a962c96d12b625d4961c54920dd4b064bb897f12e23b3c4af52bf9292253c5b2894ca57b24e44a7906112994aee4f885daa5430ab44f792a0a57325dc4bd895312d2269c4b852b7925224c449692b5934e24ba959c29505d54ac6487890d1216242448092af89f22cfa956c2951cfd4aae6a792a6a5531fac44f86ef11be222c4a852a794e64a9638792a389f2249a94dd29b12194a86296929f89d6003494ec40307914a6e4858909120a260c7ff529986c2009a94bc431078d4a561538004a52703a408b8340a52308d44df528f804e10246c2528d854e182431d8d2522f340ac8bc528b84e20e32944c13d009e02aa943c50b193d4a1630992838a923862940c75b24f549fe06a8cfb0031498e93190a6a4fb0abc1a1527b86e60dd44ca52798ab6133c266846320e949de0db86790b4d49d63128bb0a4e70ee442a8a4d16e244a650b8e79093a44a424b527186c619443904fb3854e3eca25cc8350fd612e2937cf33192a13c2936d00505b53bae77584aea4d71424738871f0c7e29e4934c10d022e499e79984f1192a12ba932c6db0daa098c11b85d5051945460ca9150a4c728e437a52618baa46ca92fc2a5111d497680286ea9dcf11dc773525b80ae035292cc6e905b148b62ad81c32459495e2ad85bd0b8a172c0e452558ab6172c929c197141d41f64448b0b0d6641f41fa525189aa40e2927c4d5248e01f4255843719723c94926c19f05b9492e3bc8014a49303f41c8524780fa3ea2922c5c50b86156c2f15243813e1342920c55b0b9616fa91ec533247948fe04f8054a47b14c401a523b8696438477083209fa71a547e952398696342291bc4ad1a8a020291ac4f5094d3e9e3468fa6a467103c303523187ce003a917d1130b8148b62e585c0a457159c2e292298d1e1a4401a522787ce1712912c2670db5488e233814713fd488634d86990069487e36e86d504860a3290ec7c10f05486e2079194a4331d5439f521789ea396a147c1fb03f208fc1474a998aca003a05cc30900261bdc54c80b894530c240098a28a42b115c1f552138032136c0685211819604240a9520f82e605b40fb520d8552003a905c48119213e3633e8f8c9baf19d46eb4bcd89022f3437752098da21b2c1254f1d993e406408b8f1ca40f13b427580e9240b10240134c338fda1ef42a88c32a407177457c4d2186be3482900c30111a147fe390871f0a223c92151c32706460a8c152834f069a26c28fec675189e2e0a8fdc19505a947e6391871f23ef193c7924dcb8b7e372c2e04215842a00d28fac36305b547ce1f585c4a3e31a8c39e51ef8e4a47b61b091eb86be009a8f4c7230e3e479e1b08a78a3cb1d1c80851e385aa2fd416d51e18e5a2a4459c51df8fee33228eec20d0675476e39e873f04de47662338034a3af0cdc8c751d58d12474e3458034a39b47348e8c569239f15ac00751cd8c0e183413786890069472e11a8f7ca393120c24289e2a38f063450a82350575471631c860aa387142c283802681b31e0c06c878ea0d7152483551c18abe46fe2b0800ea37b091c16d51bb8a5a46e62978034a36f186c82451b5887210ec25751b383463c3c2cc8439204d46c650d87e916ee1b8c17751af848a46b608d836ca357092412382dc96931bbc453884b113a28fc44f8a730a36120427c8b951a3614f45a48e4d0e5e3ef41308390a35313e464151a793421822773c6151dce30a28d2c461234713cc51984eb2343043c8964fdd899a349e02480a49013051c69343bd877a20242a04aa387b211b41fc477385ee06e42a3818b0afa214c42e8a1b0fd21dcc3f390a70b520bac1778fdd03b20aec15f8451025e08b4081878b1545467e37485c11aaa467613981c8a3371cc48cccbdd214d42be33590af1569465e28384f0a32b1834303826f0435464630391910c15464e3438d850c161cf48c8c56b231f09b410d518d8a1a143c7928d22a01f403c38f4cf590ca231467a518b8a3630d2629c3db1a92314c260480b8dd20514405518981c613b206dc5d10b7d011e4de875b00ba036c0235187855e4616156800ea3071a8c3a1512d827a44b28c0c14722e545fe2e385bea2fb0ee41fa517b8a922db430d8c830cfa15ec5bf8107046226f42908994a2f303a41a0517794e62db28bac675121145ce09f84eca2e306e40dd818ea2df153c2f6447388e60edc1fa516d84ae1f343bf516b80ea01528b4c6930e75459e14386daa2cb06c48534f77853a3dda8b1c0a3001d45860a18054a2bf13e48aec51b1141456e22a87dea2b30ddc14e82f2a2af2d0c47e51558eea242a8a9c237051945460e181f8a29f300c641514d8efe1f34102514b87b6452633a8ae69ad715246b55147881e0faa8a2c3b907b6) (q (ReplayFast.packedGroup 6 0x176a984c3a926114d661ce800e915722ac38f8e3b26b213aa786c97f1e1a25e289bd13711f94e464ac8dfd12b52a7654e8e32a71f215c431857926194e369c484eea2eb45d4483514b92ba25bc4bd895112ce186c8a5538b85f62442984d3030e5e230c42b8a97261122ae4558388a7134d6c255538787360faa9c2c8a5268d4e0e5a1891d1232248c49088e711fa186c7ad538192e219d44b4537da6f21b6c37c874e915722ac522926f027e4ddc28b852d0e721cdc2948aab26f200d409f935b06e20ea413386db26fa0e6c1cf85c50bb612ac26c8d4fa652353c64b936992624dfc2bc8853125224bc9b4892ca6ff25644ab894918a6235a9bec0d7001e014c9be84ab173e1bfc2e8889111fe0a5449a937f12254df602980d707524df461d84ab173e16c426f9245079235349bd537da5360a549b6937d126a4dfe6a7923aa6fb247448c89211ffe247a9bdc30b05ad4de6218847aa6ef38ec2754dd58cea37529bac5d11f1d22ae455836b07960e7c2789373866a1baa9b8c6ef13d727ac5d6536f837226da9b5d36b001d4db64c18932a6d70e7c375536994363522455c8ab06d64cd41c7836b133a00d29b3c961128e25cc4bf897926cb1524861536387b6482a9b0cfeb0e494d7e4be8b1726bb25844b98b6512f122ae017836b115613c2765c4811d954d6e0259332a0c3250c4bd8951090241829acc73707114c6664b92f70e5e230c460885714e62d8c6a7931896c7257c4b88b6312ed4d5e6a78710a5ef25844a3897f12d635dc82552c98eea25d294ecb0f267d35be6b7897e91570f2c1e7800b11553e5621886da9a9b008c012836c948b4a748c08035148a3e549ad8d4c9f2b15842c893569a9b291494e9181006a0e0c937832b0e4a32542758517055a0c6c133827506e20ea46a689f11f2a446e64b911b0bb24bdc4af897f12e225dc397861325914bde6a789370e5e230c966c8570af224aa88dc773126e1cbc9a288c310ae4c3a7cac9f1001a3e5488d91fb0bb9446e36d843107913e5637d8d529a9b2914937832b0e4a4a7464a84eb230200d41c183711a9a24d41d4851725ee24da6a6ca45253a460401a856726ae0e0c937832b0e4a3254275851704ea00341b883a9079210c49ae817d126e4d7c397911b1186215c2bf892a948b4a749669181006a09b413a8aab001a0dc49ac85610b220f14304817b26c2325414982a924de13ac6a680d7021a145c39292b91b1229142e985d709b2134c7ca932992e225a44a9897718a623827cac8ff1c7e24bc30a923b122538fe4b288f511ba3e544a74a45955600d4136856102f609d400692b91b120aa4149860904ce0dc471f8a450a69314e0498c52948b145c26a9329002e17540f982f526c625ec4bf8969148a25da9b1d36312ea259c490897d12de11dc30a867519794d8e377889f113a1fdc51f872f124a2b644885329a6761cbc5209340a573130c1f54e3f84ce09d400683710e6e14a423d83eb0db6362495c9329123e25d448586ef1c7e2b629b0c00909564ccc937534f9a9e4d3c4af535f92be25c47678976a6bb099c13a929ea6b34d649adc56b26794d66017800d001249bc079933780460f22966d29d001a4cdc96685610b224d5c01a80ef028e13bc64a8409078d4d5e156827126ab084c0bd535387064d461c28034a69f25c43098976a69b24cc9a5d2010de14d265888936a68f1bbc499534591de255c4ac8fcd26872f74635534196863674490533f8e5e1cb4973866b25d14cf613a826d0c114cee47d897d12220c1447d896b1cfe25f2982d30512f94ce63098e19853a386299bc00d078e008c2158d4d9a9a4cd60a3813f09dd35360048d4ca667042c0795327920e240c488890b19ea4c9a998cb4312454cbe5a18920970b25545c2896aa53b4a74996c03300620e1a995c29715b12d7623b8b5ca6534ca4377896712de254442fcd4910be32d2994c89f114a1fdc432932715b2245c48d8d4912394c9e48389031a922422864d0c90b894c9606880d30222021a991c54f0b4d4c864a08481129d4c7e49f854f12794c7648b848112294c6e4bf897123fa25a298cc5790e1e4b6e27c893aa53b00cc156929d1e660cdc98c85610b2217542e392daa63300341e4842b133a4c4a98bc8fb12e625fc4b0895512d6238c1ed8bad0372024c17e91b110a54c5642b8863261e4c32989c033262300c41c6530f992e4c2a986c9591292255c1ed8b98a61715f45d68909031623ca984c6ef12de25746b5897aa60f159c882530592de25744b3897b1f9a2b0c5d6530392fa25fc37789eb1add4c0639692ff92b219d44ab52fd92fa25fc9628946a5f71bbc4b34b49969225a297bc72f1186215c54b86ef12de2eb44ae529f8e9e1b6a5a4c967127a241c5a4894aa53b0ab4019929d1e660cdc4f8929f0ac21644950c5d725b54a7e15689f11e660cac39292a107524a7c28b852708be40bc97b52f9837247f297bd2f525c547ee18691faa5c74b8c4bb52f5992e353c8a48f0d1da2230c42b88630af22564979c9491a92255a978c30d05a93c364b9896b1ade3c3465a51499a9e25e44b2896d12b6253c96e91488ee7257c4b488f9121e0a543b952ef92fe146c4a952eda5d21dd4975c51b12914ba628d894aa5cf25e428d894ea5cb0f6c4a652e392fe254c4b8896925c333d46a452df92f2) (ReplayFast.packedGroup 6 0x7c61c49415282e160c99e8591071e10dc27a942b27d607c42e985d711aa14248e186eb052650bc1b883690522092c0ff88ff122624d4a148ee0a857138c39c86069a7f0b5416e82ab010507c61c7941527d634fca0b8583267a13d4a1b84a5093e1424a2b945906e20e1c89a942b027203340f880cea8b35054a0b8583267a0e3c27a8371003250ac18a913501a1515e1c7941527d6505ca2ac583285d514e17f8e7e9a7f5054a0b8583267a0e3c37593eb1652127c8e184cd0286014469f800ea7d7002c20793eaa8a32f8c4a0543ba87625f44ba8f470e5d50ee377889d147e1cbc5f48978a82b50541c4541f828e149c555803504ea1712a0ad417283e0f0c1cd800d001650540a3838f0a2e16442c1843709ea0ea429487370e7214b43758aab006a4de415885c5244a286428a811902360b74a1d85d7061e4ecc994944f09022f24414882f105a2ba458588b509762a9c387861525b9513e4a6894b20a6253aa1dc2f520c2178418593b314ae24a2a0fc389071e50dc284849f094a142ca0b9415028e160c27a85290e6e1ce429686eb270e2aac9bc85c52876175c3828019028e04eca0f543b8e6e50eca268ccb0dde227c4528a7310ca50fc9dad44b276a1c3aa26cc3b241950ee0a39225070d50561c794152875511649f9445128d512e60b890b18522422a24c943124225bc4a88967121a12045e4854f052e3b7aa23c945211e254aa22cfcd1279510e08c811b05b5332e4b7897b12ce25d491c8ccb1969510648b8093119d50fe4b8895312d235244bb543d84ea1ceaa1dc38f282e160ca1b8591238614242859407070e00cc1368267192a092c2798369187603caa1ccc6309e550de594838ea86b4cbc5a18915263a2c02a19cd9d126550c60bd800ea84324544a380031201295e52b8bc8a82f0e3ca109417028e138c9ca941323b2263269fc20f006a15ac69f4ee1982e3b8418f542f987650b66af800ea85724d448994290e26502c53992a9121950a61a588fea84f015400754259b3624ca73ec7ed152e1bc449088f71cfa259a9fcc43727f15086a108388a8474d3c960870f116a22bc42b8a3f0e5e35ba912c27524494fe671d93f90791488e91192e2a8430e3ca01850909ea505c0a387370e7214a4296938715564de401a941904ce1b6c1d48935259b4d3c38792cd1169507e375941f18760144a0e541f801e02ac154941d819a0c4aa0dcb171ad150662a285c5192d505e1c79413282b002c1ce93eaa8270e3ca08c4370791503ea028b13148b4d3c522540da1923e3aa05c6ef113e29cca04c7131269501e018813f192a13caa02c95d12f62d044ba5403871e500621b83cea7ff3c9462853fd9276423c4ae4a5590b6275452a88a527f71bbc4a18bc912a14fe600593eb915613ca911cc9724454c064a28953211e25ea911c70f116a22bc42b8a3f1ade15e49804e1989023862522c85514e61c3c5b148ab821e04fc079438f948a22ac1c792230b064cf49f583c323024fe49ee800ea7f313b419a8adea7d74f1c0a3838f1156488c2c1933d278a4faa9fbc66b14854fd64eb800ea7e740ac16d5223871e4ddc4558e3b24464fa29f8c52d00694fbe312892aa7db275c83d800ea7d747649f4c60b066e13c21c7d18111560e3c2c1933d148a4fa499e93e4a7d3360c01a53e59a6e00d2714d3c527ca0f1a1c7ce2923020e3c45591811c52267c01a4e29915609d47149394a59325744be897b2592259a9f3d3e712ba24342be885525514f9e837892aa7cb00948ca539584ea365c8c848ab91564e542c1937324dd4f8e9b793e197ba3f329efc9d726b213aa9eec03508be415a962c481258948e6490896f12f625d491c890ca7b70aac5fc4aa791e6258c4a68aa711b54f664b8896918d623e29ebc71309f224fc6848940a7ab25cc4bf894712f2414c4b5523b852e48ea9e9c4d10992135c78053c9913e22745398a3f0e5e24949e4897ea773250c4b793b912f54abe957897ea7a312046eb53cf85ba4d6c2784dc39b861bba9e6c9750c2a37f2957c973128e25f49578978a063246c81888e69ce739cc48853cb924225bc4ba890d052e185491d53c992e625e491c8910a78f13ac9e2c42b073a0f1a7facff511d94e569ca8388a7872484486829706414f061258026a77f245c0018902a77b25cc4bc895512d64eee1ed84810a9e199462a53b992ce414c4ba4aa787b62a9a9dbc97d12de25444b38fcd07b62f745cc53b5923a185448f53ad92e618544bc53959156160c5229395078649bc37593a580a6003a9cad3a5115616442c18a45272a145c39b852d0e7214a438f8c9515564e1c2e293ad0ba61bac278805326b635c408682b105ba0c3c99493b1a7624ece49f8939127a234c6298940a76324bc49693afa0a624c29d6d3951156160c39c93a50a5a2aac29493870b8a4de464a87370e3e291437584f100a64d6c6b8810d056216441d4838704ce1b6c16e906105ea4eae37b88a510ca4e9a9d4d31d122e2ef446753a7925e24a44968d4912614e960188c9526694e8e2a7898ea7434cc49ce939f0006245448e891b20a6247a9cfc90b120e24248298900a73b2d0c492539b913a28fc9ccc92f272f3f34496539589da13ac09f8c9500660e1a9b5c6eb09da13ac0299358a613145c98448ab9156291493780f1066a4daa9c9c74f0db6))) (q (q (ReplayFast.packedGroup 6 0x526635181c50b8950463a18cb309d54e0e19181f129825044a6283a907964ddc93793050a2e050425183c90046318c9c19302a927067c16a53c98eea24c29c1d2c1293253249c186ee95872b0ca495383913e4e0c9e454c99a9a531e16b81eb05b55316a0893772376176c35194c38eaa1cf2a60c3230bc552be15489f0a60b4ddc9379305095532ce2308c94919308ec16d45b3a6ee49bc255852f26b50c8e2d98cb328262e8ca57948508565234278841f0e4a145c06b834523aa182c0ff893712260ddc6b388c9064552fe79294bd9686244aa5dce7d118552e671d841ea96f0d2c19254b586ee39faa59c56b042a1822659d41119654df62b5820f0c1932ce65985b3295e5214011802508560f2ca4684f1294a107c6b8800923aa182c10d84ab00660a249be54b181c603b4a5354af97b616caa56cd9b153d52ae49b94a9972a24a2a53d4a3004d5296275930509e12f6e71d85df0d0a2f6a659d4111965528e713800ea93b4d6c16d4cb383e216cca4e86871c760f241e5948d0bbe181c30584f11ef2008c28b85290dd207fc06b8d7126b600dc25584df1a9a4dec49986ef113e227454b885515421fdc5748cb2a943254c5a6896899674504a508983196552861929429126932ce8a08919122e248c47e891b1966471c3f1949f83761d5c7565141852a4502a4ec5631faa38ec6ad549ba4de0184982c14126b516ce982941326ee145c2d98e3b07920f2c27880230e4a035c6b88345196e526c2e78b9ea937224c17a89371af2230c4608a970fee1bdc6648920a93324844ae896f12f6186c6b38ac31ad14e0e42a9492a60b52342d98517075238ec1e483cb2606008c8cb8d710096014c9c185cf260a52643775383801200940d493831a9a0b6aa4cc89f113a215451f949529261cbaa4bc3771245524e1bb9492826f0354449813701a135be4b0897312fe35bc4c88c82a92b248c4b48df512e1524e48c8d6b123952460e5821f04ed523e48c891d226e15242be548d9c760f24a45c43709d54c1649083772609517e0c5890ea827142459054038ada05e401a81750d2a1cf43688276a447257449d894925b6423a8ecd10f127d16ce0f885b31c760f241e58023086e465c7bc8b9f01e532ce4908919122e246c1ed8cb2a237257c4b4897b12a60f6c9008cb28b671a3471d83c907961cf43a18023004a465c368852f0a5a03cc6318009006a087c13b85b30dd51b4e5b6892a871f24ac194cc83125d07c61c7843703e21b4ca09839d073e4764a0383290b220f0c2e985c928fa446c911838ca53b4a74335866712c54a764b2867512d9488ea11902b06be350a88dc4f506e2272401380e909e64f5428b872f118e116e4258be312610ca60f8941323b2501c1cf839b073a0034369838f086e13d41b883a92806129424f850923860ca49a7947d08b600d4a38922326ea1bac233945e88b709d413885c50ea2177422d81eb0e09116e18d837127e6508c88d832b0a2e13ca194c1f10da6504c1cf838f2806470c8ec940707360e7422d838d0bb2099c37593e70651116e1c1929d261227f422d8034a8fb4c24a445471a8fa3c2aa2fc33509e550ee1c1945ea7cf0a9ca3852d18ba60f22369c1f1071e10dca09839d07364764a0386d30b224b444e4835f1ce2508c01a93e708fe1d4c984873508d14f9ea0981f123b2501c3698591071e4b444e4835f28462e941c652d1a8261b4c1e181f123b2501c1ce838f086e4b449f3542384da099c12553fd925e185449853e789ea0dc428a80e909e6145c984943aa5a31b4c1c7843703e2504c1ce839b23b2501c1e193e707064a7401a8459259f13cc08785148da707c4a0991d9280e0e7c1cd839d071e10dc27a837107521b4ca01849f0a124d3c23f85db29165234a11930325a24b3c28d92bea3b30e7c1ce860d267a263419b84f3028e47625b2ca5527fa24ec4a08b65127d4ff652a92bf27fa423c4b78b6512e95236a0f84c8a9170e0c01a852d0d4211a2a02c95d12de1524a0253f18af2275442a88b7110a1ad44bb8c8312d94c261c193f08da7504c1cf839d03e20e3ca0191c3290e504ca01838f2386142424f84a50a160e7c1cd839d03e20dc41d494070da64c24a44d37309e551ce17d8904a7cf1d3ca39838c8da7002c1b8838328ba4a7401a815301561b4c3678459155e13cc2ef8c97066e0cac125817d03da067c06693e6a90f0844306547f88d200d294ec383070a00d4296869308d13036606929d28fd52162ea83c8a907199c30a88bca903146c4a6547f92e625e44be8b3f12fd51f62938034a8f70e34a03c147280d51de6cd8d9d113e229444e8a7310ca28fc9ec872d0e5e2a44387871322ea0d4ca3c852128ed51e64b192ad11e551de31094758cfa26fa99dc911052a4ceaa39c03326f24892a38c2ad035551be374856b284d51b6606946ba8d61bba606c96f12ce25d44a8897b185230346a4546b913e2294539886528d350aca1f54678a525174506873aa827504c0f894658b06518e8c386ea9a6714b434e8d32a8c31a7401a545f85220ca4375545d8a5213229f9c2a727e5516e99e82110c12183420686aca7c725f44b788f712ce4f8c4ba54599392515e1af8e70a86f29cca15c92f066730a4498432986660ca41255417828e00d29dfd3bf12a95056271860708ce1ab2770c49f1651) (ReplayFast.packedGroup 6 0x25a4887893ca3b347644b851d3925e397633a892c9997474c362877d0646397466593c6aa133f7437753cd88c60fb27eed29d114a22744448a3f292a1cb41bb9508999716442c18fdd0b9624dc9e6936b29be332a9e6d29d26d64f34490896f12f625d423b861519794f36928934aa6d74a74a9c4fdd926624dca5e92510632480437b889d147e35e428b936b05b2128c7ee53c7a55e4f1c28b90f91186231454b88890dde25bc9e6897aaa77185435a5539913a28fca9bc99b122552769e782f50de2227451f8d790a2e13bca4e936b85524daaa9acb0f21f3359c87c891caa670d1402b82daaa63145c727ce4f0ddd4f8e490837727c554be37788a5113a219451f899b206154b694e8a9eaa57247c001890aaa5324740018908aa4f013c0075525a5d25382a8fca392061515649184f912294bf672992fca3a71b148e94e5d9cba4b9ca8d94550ddd546e96a897ca8ab227451f9455126d397649b8e5d1af153d609e84d0a9c724841bb93b69ca7394c4a35455925e199ca5553c1a9c61caa8e9c031192a107a87ccbc3123d38a687c906096331e443c746c58d8a0c8c2c18fc30efa2c649bc91d28d8b0c8c2c18e291f860f143be8b190b224de42ea85c7005e073420f874f29d2198c3628603278213b428b852b28a94f0607693c1001e0da4154817aa3a7474c3a794e9a4ca1822a2ad4ab118620dc4318a970dde259c75d89509c530c8c58c8583278a38a4303860d0d12107c10a4b198646160c2c8877d28aa2c642e58d3529ea52f4a68d00523c54f06a5880e30c064f0258cc77d28aa0c8c2c8858307521784a7483c51f862c62883c10918c52c6688383ed29a214d437590052a3e013402880352a362c640aa551f856200d40bb8173296609a41259511004e135403d84aaa9a30fb488384ed26b612aca68951389aa53e678084d0a9a31bac80289332a3e544a883c03129f25344276942f0a2e441ca89c9832a253f0e2068fc2a96b0a7417f94b4aa470854a185521842a05ea7e0c40d1f81547e377889d147e24dc97492e70cd652aaa8ec51b122d441e4b3897d12ea254423b866b220d39467288930aa37539c274811d004e082c142824aa9eb4f1420f94f4a9d34f141e38e290c0e1834a738023001253a401886acaa33043463155138dee227451f9512a8ab0da4a2a8322aa2735e449b54f98062534429584eca86318248899430a1f31bbc44f8a4d1d17249ca7c89348efb0c8c2c18e8b0e4a1df487c87bf25cb0434a5c4a3d92c6378c97283f48f7f13b4278852d19291df61918e8b0e4a0d1438f8ba30b22160c0f883a9133e1efc29785290e664e1c37594b30c0e18241e682930856201411d8f25004e387400780f5006e0f1c2f0848d03a2544405689311266260c37b88a516161df40358a1f2a26240a3bec8a516161e843be80151479545e18f95158256037a3dfc99f0bca0c8c7458725068a2e8c2c1856f03e20ea42768ce309d6035c086842b225a009c7928223299600d4076800f0dd6056414985e107da07445198933130624c437b8929114a2c2c3df8c3f12351efe44f88a515421fdc58589832a260aec0c887bf0f9a081aa89cc3f120d544600b831703e5543e4a58bbd11b136466c8894c845f1ae411786b2840f0c941908259040d3de623b83db1f8a293c1fa4e8b9d1614bc0f88f79243143e6297803121f13de629780311ef213b42158c950d0e52c2a86c03501ce532c013550ba852244aa60d2b712de259c4a8897529823522a7fc615125d3a2e74594ff03e21d54a83c73f0e7a53b634f91ba9d1753fc19185830d0e53b44cf94b30baa16440f886eb1f76336428b800f006e0aac01a94cb126a362c07a89331b3a227c44e8a7315422ba449489131b3650a44588713084e23fc47487e31d1553fe19181f124de53fc2c186eb2822014c29487550e7a541400782a919961bbc44f88a514e62224432943f2a0e542648e891b196a247aa83c9312852342449755058a5a1a8c01a54ff864653b4937935b0956160c0f894110a5253fc26f5503914a21945bb5501862a032aa7fc5d500324d6c3758c6300a6042494480cb241b483418a54fd87b62dda4cbc321064a0dcc1ba8203132d305649e8c1511d553ee073800ea9f33f1449454f789f224e2a7ad3c529e7539c01a54f18b061baaa77cc95196614b43a054ed8646160c9e283c709e2008ca5ccc630dd5063e90e818ea82720ac0828b00a673152499c5383853a201a1b5c0351b12003a191d383282652e4191836b0bb54aee024800e86d70dac95d54eb8632224295dc3230bb64e0ca09832325964e0ca099377064607c42968529192a13c4a5283cb0e4a018438f810d09be1ccc63180350792178c95d86eb038a009465b821f061609dc0f49258a9d303cc10a846709dd539e303826f0c1953964cd8918a9c753843358d67123d53866b3891aa9bf260c37854dd8c1600cc10d54db8d3e365aa6cc1c102f543f687e8904a9af064c0bd54d59246266c4bf54d3947e2c0aa68c02f0d5a52c2a67c02f0d594e0e191938306d6176aa66c91f182e242aa65c69f04161822a64c0ed001d531631290e0a98321949c2436b9a6a158c1b58e3b0792523430391970d36050401a43cd99c6158c69a8fd50a5e1ccc688860904d600d21b5c5631a6a2c841e6836b004a183420f82152329)) (q (ReplayFast.packedGroup 6 0x3ffc4974d8baade12ac03b800f064655bc1d481f1159240e4255807f00ee362cac1842b09d6145c00b85df083e10c4ac382a7032a5604817899d0a4e119c981958905aa07bc9c9558994720d144999201153e22c497f95858c3624baac1c2a72b09362eac382a70b0616441e28d8b2056560aac3c5db054e0f14ac2d02b004e560e19d820d001d56061538195006a084c0e0828906760b440f94a3992f625fc4b4895312e21bbc2a78a38aadf55bc1e5557f89f224faabeca7326ad55ee44f8a4d23b155e627c908097232e445d65223a446257aabbd0bd137d55d6a68905ea6ab4d5401a557390ca31aaab8c687251d55be191956d8b063402ab5d02f001d552630394e70d594bd668488b510c626dc4964323aaaa2c84191954925ea1744a5e8e3b0792008c21b86c50ba2558c25186ff2ad327c44484dfd9bfa2562ab2c51b12514bd619195492aaa2c8497a92d11c76008c01284372ac6134c27584f1083e35c429a8009173e00cc34495649ac300cc6b04e89853a3a22ab3d2ff29c9557eaaf94ab125e35e433a92e8a5eb0c8caa49555164238ec1e48023004a10dcab352ed9e1a4b8c8a492ed25e9559eab184d309d613c420f8d631ae214d400494dd173d559610d860aaac7529425555618eea2462aafd4751186215c4319031125e2eb49a2555b918635e29a2c377268943064b0897f12d625e44a38547218128f66378863147a2e64aad8b82aabb4b744a7555b83720f6c47653bda77a251aaaac3230b062c8492e955497c34504491896912ee23e44879497037219ac4cd82f717c155665f0899aaaaf4e749df8b4311ce246c48f83db19ea06e433585aaaaab175ca5e5553a5c624dc94e94ab286f50dc4605551971a2392aa7d47512fd53bea5294eda4de3254770c03126b53a2617e8bd49813539c7e18c089c7f1204a274b21864607c45908e3f0b9238ec1e483cb004610dc36294a50dd612ac2d78e8896430c8c3a28cc50e3e1c8421b8b21139209142c188d49c7f07c419195491c7e3b821c0c38111f951360c587aa9dc338ec1e4948d004610dc8cb852f0a5a52946b8803509562e7c34f8e898df21cf2629c91b18a6247a71fc3232a92160c37585d70ba616440f8944d06d238fc770850b094a470c74489312a7a0da400c94ed0562014c02884f30a2e14bc296813b006a0334a6594eea9db0064004817726fa092c148802f04d202ac0a98743019a145ca774e8989c61d0c659869f0c060a441254e3f864655242c185d30bae1bac0f8944d07523a2437c84d909a653b439f86c509e2145c07382b102ee23fc71f860d29dd314e48b88cf18a62472a77c92d12522344629892e9d1354f42558913126a24c4744892ca9db1be439f873d29da53baaa6c69f00693a26a148057052623fc49488e907b611dc17b8e88aa9355241e5554b89f224d2aa4c5830b22235459493c500461b143754f799246246c48a891f1ef2245aaa3d4d112795516a7b8952aa7f13e44bb54d189f225a27eec2db05aa0c3c04146c589e2107c63143238d8a0c8c2848b28864724ccaa283231fba1b1459485910b9613d4a9f85cb09ea24d4377889f14e62f44a68554586463f742e381f10eaa1cfca82c73d241b14bca824fdd8d8a0c8c2c88fdd0baa2ca4252893309ea4832a97ca731be13f76499952f0d8a13d419185910b062ca42f084a523863f74aa1c6ef113e550653994d59be224d27eec937200a0b6c872823b26962a5c7ee88b5118618245e8866329a954fe6cd86f1113e29cc6f89330aa5f24cc36283231652129427a85912a5e1754906c9350dde227c5398bd11be20b6c16e82ab241954be0f886c51dc254bca9ed45d19b211941f6552f8eaa13d4377889f114a29cc432950728d14b964b48953187e25da6f8d50b0e251df6493908f12511b16191877d0d8a1c7c6f885c70ea537c6499877d1be20c8c362871f0e4a4b941e28f250ea61754a8f52e58b064f149725525925e375ca71c929297f12044934dd79252375c49652e589e2107c9724df19be20c8c2e3877d25961b12a4ac1770dd540d6331899a9be30c8c3be86c51be217549654e339ca21caa6f8c71f0e4a160c2f08d5b085652fa665cdf10b512df681a89128d8b1df419183a90d8a332c2e385d516fa538ca928e331bc951d69ec8bdd292938ce1d494e32a4a547c928952f1b1a246c4b4896311e223643778377053a227c452889d14e61fdc5858a3f0fd23ac47508e3313363e2c548847128e9547e5a1951f1b3954be1d494e32a4a52d433a952eaa4b24944be897f12d623ec5a1925105fe06e414e86ef11c639fc44f88a5002628a41ba837314e61dbc5858aa303ba0fec4ca8eb1045611c44de54e3aa66538c37788a5113a219451f90312a4a37d4a5a5539a96a1bbc44e8a3f1be954ce4be897312d623ec4aa95038a9e0bfc1ed950296fb0c8c66585d50b8e1b143be85912a662df46f2c92112de23dc4b386751bca31aa5bed533278a2df4a5dd539123623c4a70837705fe52eaa9cd4b50cea2ffaa5ac91d296a23caa99c3a912fa4e748029532aa07540c37a553392fe251c27c86ef113e2934539849d2a661c4a6ebc51b1bad28e633a8a3915c14f1e9e392fb0dde25bc4a193d112a14f1e44f889d149a28fc39591d90cea25a44a58fc5127947664b8894d1f8a24fa887d1d90cea) (ReplayFast.packedGroup 6 0xe7c66e84f101d2107c0f892a1295a173caae82a71f2a0d14499958b2b8f0bfc474558bab1624d2a79c035051a548a7cac39f067653cc1318f94a9e70034a79821caabb52b44fa839d083e13c4074839f19ba4a842e781f12aba56c619786eaaabb00340d5839f0736557401384312b621a44adcc6db2b6f09942e255b1801a00d40e49592aabb0e7ca7982871f2a092aa79c0352a4608dc19d90dd2b2552b64fa839d09e2107c1cf8cdd254203a4a5682a70a2e07c41d485df29e600d41448f9506760d1481595b12b6e10c4aae54ad93ea0e74278841f073e337495080e90a2e0ea42ef9303295a0d14ad894f3006a4de4144955dab721b6aa79c3a9278e548c1df828b004d52b61d492a12606177c074851703e253cc0138431077e4f1c01a8289295a1b6aa79c5170516548c01a820929e6092aa91c45908ce1b6a8e9d1d3153d3e56104826f1f2a009aa79c1e304ee52b6331893313062a7a950c0e9075216441e185c70782009c9e380350412473e143824b065e53c2838d4ad0e5625bc4b38951209b230c2a78fc390c62b8266ec41f1f8653ca52cc90b129e25049628bbf11b927d68e7832319ba296482684eb09da4f7cad789f5192a0cc44f88245006652342c192a0a09b296466e91cf064607c41d485171c3e415c278841f065e0cc4a91871f0e8a1d2c37594f10a8a003c4f881750d4a41c4293803504ee09e4620955d12d625844bc84770c26199482686b8aabb4a7439588c511120f844984c4192e6378c4b6929d18821caa838c3a92b3a41c4496530d9292256c4b08cf5261941c6aae895512c225e41ed9070aabb4a7439588c310ae218c9868b991ad2184caae559d92c625cc4a6896d253a33d457055238646296466e8e1f09e20cbc074817929e2548aac6cb8d11dd548e6a083c8a3bb1d246554b63992e56dc94e872b1186230442b8a7326ae2d8a52cccdd064607c452c93df2b5e0ab48ee4a599c3e568c1568bcb0675217642e829505ee296266ec32319ba56344eb84eb09da481c4fa80ef048a1034007856b2a4556360f883232b9a568c71d81f106465734ace4cdd864607c466e958d27e9569e35685c91c7556360f8832319ba572cac655a586721832ac6c1f106463374ac695a498fb31f4306558dab1a07c41918cdd239e160c2e495cf181156360f8832319ba473c2e995a6a39f563419181f1239e5734ae895c718ca568aae8c1f1064656348e795cd2b4656340f88323239e5734ae7c4e92b360cf2ae6d02f09d207ba632c6e909d2319266ec2ad19b9571eae3842b2b57571c27481ef2b360d0c1088217004e045c00795ab27b9572ea18800eab93552427491870679473682b841f2399571e27883310c1907be15681eeab57051402a54318a5e0abc0788f9b27b9473eac6832303e213ac2769207081a08448e791870675473e10880ef13ae27d412291cf2861565e3438742ab1b565cad5958d2b8b145c49b89332b871bbc44e95c1947e56fe8e9872aab7b19d449755bb838209daadcc66317fd56de4b08973172225faadac92b2b6a25bc5c8897aab1b5634a4655b59b3a227c42a8c9712564c2ca2f857cab674a7439555abab56563419181f10f7e03bcad995b51c76267401a8695042607041448276ab6b5634acb85deab675634acb85daab6325bc4bd8b9112b94f1e28b8527278e4bf2887d10f153d56be27584ed085656b60748026ab1f0ab4106958f067606c41a292f51c13260c37888a510ca382494e95ac9c1325ac4b98e09264556b64969323125d4bd64b7897525ea25eaad5c32327be387cad1559f81e2003aacbc32303e2565c69a8fd72b3e0ab410c95a9806a03bc1a14bdb8b9e2f6aacfd59f2b4f0c8cad2ce3b2b47415c00755a185f62a7aacfd5970646567c1568adeab3f565c191959d95be566e157800eab334b0c6b4861b28bd55be4b78959121255bc4795597864649bc0789595a60e003aac9c46308ce17129aac2ad0ace4d540e38034ab1b0c8c2c1958d24dd56461af8724ab1f08340bd558d81e2462e8c286ea98074a746014aa7a31625b2527caa7149e4762ac3d2e515a650fa9d7c5d30ade381c9d78926aaeb4c7c2a789652aea25a2ac0c1e304ed517ea2f88f8aadf062c7f24e099c1224da962d53f12814af63c685ee99cb4ee4377889f114a293458591d925ca4af4962893d134e25020f7c219068505e619181f1054e55bc0bc8437094a470c8158ce527e505e6ab78323054e07bcab6817909461bfc71d82d90dd6415c0b7800e82f30c8cab782a7095601dc0bc937f93e2003a0bcd56f095601dc81c83232ada38ec1e4948d232e4dfc0bc800ea6ff149c1f68f01099d05e60f783a9064655bc564956d207207c4a4685171c764dfc81795810bb20a9c98b8d0102f20cec1a2892b1252421c5c888f925f225a2843c96311b623cc8438aa6ab03177418694038ea21c129bfc517083e12ac03b9039054e54f429686eb001e2b24153902f02f2500c19d9329269e0d146c58eef13aa22dc9ab4d8ba6fe256a0f7c323159255bc1d48d8b0946561c71d83c9291a415c2189581054e177cab581ef032a003a0f7c5df0a2e0b6487282f503de137c29493932606198c54f8932ab1722c4ac4d5851255561e2c89583878a4fca6c5d56f09560c8c6c580772b03003c15389f09fff24c417a89331256))))) (q (q (q (ReplayFast.packedGroup 6 0x1be48f88d4e988314bc3df800b1fd60e742948517001a0ea42c883c30b9253c4ac382b1279e0c3c9d84ac396c60ca428b89f5073a0e7c66e89eb001a002c620939f07520f3c01186c52b1617449b391eb26322b0cad9558b804a008c0d48d4d1fba52f28f5d34f23d625da9cfc5c90bae4f54a3a90f9118a22244978931196a24b29c7cc97271d4da629392f38a5600d2620c39d00160f0c62052ab8a5651c2745c4670d5531061d484f1083e52949828d711fd64a1c37f80212b8a3544a5e4b6393ea0e7427880e9083e0ca428b839f19ba27ac0f883a902762d8c2968529006a31049b48e8b0ba2561c9558d01273d4aae14a95872556218464b934f2b624a9445a8857105a15e497991d89d174da41cf83a9269e177400c91f10df21bec375903b05260a9c47f8e8b2aeb251447c895f159a2382745d2a5116a20b47455369875216442e485d7078253c400c802705260a9c19783392b0e092c134873d0df21bec81d93b3149e2964a27861509024a9463bd5751e71310628b839f07360ea41e183bf269e1bac013832f06724c2c14285d12542092c64b873303d61c1426c936896c727d41ce84f101d20ca428b839f19ba27ac0f8958b16c63104adb85d126ce4d3c498892d23d61dd463b55b78a2e0e7c1d493670dd60a9c9d7d57b1c95310600685c90bae53c435293d503960ce413b8e4b04f2230c6208863275e4f62ac5c39d083e145c1d4803508ce149cadb95d12b8a145c1ce841f006a119c29395b72ba20e7c1d4958aaba3175cadc55b7873e0e6c00683a9078656da8f5c971128a47ac4af4c7792b24b6c63b55c58ba24bb2adcc39f073600349ba93d52b66230c463884b075228f44b2893d29a22f8aadbd37525d956c64b693212506256aac5c5170dd60a9cabd8e4b126d55ee9a788c310ae24ac5b4cb691ad22422a47c92d12564f2449a4b63873e0e6c1d483c3077e009c98585d1050a1a94950834516c54c2e10485dd0dd60cbc9f3824b04d256da5b4cd691c4a23ca194c9eb16d227d41ce839f19ba0ca44f585d90b9a174c28b800d00160ea498583cf004600946a686c51ae206a43df92f71fba56fc5a188c310ae523a985c1f113ea0e744f5839f19ba0ca42e685d90ba60ea498584d30df25274aafc52d0a5e1cf4a79c69500695276aaf8936a61727ac4fa839d073e337419485d326092c160118b04865327ac5b489eb0ba652744fa839d073e33742e685d907520c6c4938d011256325c3b9930b13aa13e445b8328a93b27d41ce84f101d20efc013839f13d6107cabd8cdd0bb2174c1cd83a929e6527449b557b8a5a55768ee8034a9e751c4375828704120cbc9f3824aa93b0c6c2e685d90ba6145c68093158ee64c5446195bea6c356f439549eb93ea0e744f584eaa68315244b84d2d91e628a446d49eb93ea0e7400589eb1a5a13c420f93609c5328fc57495bf12aa25ac7298b4c9a5b27d41cf839d03e2107c66e8d2d0a5a14a401a93410eaa47c42ed83a9078638a25afcb5f11a54d06696852d13ea0e7420f8035001a0e7c66e89eb001613c46b88021043e07c49a09385875252744bd896f12ba186c9c289d51ad152761d486ef113e215449a892b2b0a4d7e6b4892ea6831a5400685c70baa1cf436895d09a5b27d41ce89eb073e337469693410752145caae534193ea27ac1ce841f073e3374278800b1ae200841cd95c50b9e1d3ca7980330d224de4adc4d2d80160e74278841f1fd6145c1cf859107864d7cabd85cb126e107c696949d126534b69a0952b1a5a54a2abdc5172adb4f54ae193b8a6bf145c2e385d525eb24dca5d8932a447184c8f5c5490cce413a4f5c9f5073a13c44f5839f2b621c92766c96f12ba25d43098ecc9f2b1c941df91ea99cb397454f49eb93ea0e741cf8cdd09e203a420f839b1f2a14b4294803519ca27ac2ed910fa932178a4f5c9f5073a13c4074839f19ba3e54294841f0a5a00d4672839b001607c41d48695027627ac2e785c5036209ac944910f0dd6136c00c82a7010e0334a1289330dde488cabd510f8b9e29dc1ce84f101d20e7c1df80272b62443a911c6ef113e227442a87e92b32252446b890501264312887d35f241127ae67285170752443c4f5897b12a625143778481113a2ba4a5049eba44627ac4b789672b16250a4f5c6ef13d626a2887cce50d2a0e7c1df85df004e0a14ad892a099cb0e7c1cd83a90b220f0c1e080270412443c67286eb0d46172c1979245239f09941254ce5a0c21bbc44f8a4d23b229cc67285e12b0e4c841428d09068a092a887c2090b22473a7cac9f5073a0e7c66e851707523e5488792f52abb4d3c49b8e4b161e3b329e3d02b06754d7e9f3833a9d9b25bc4ae89751d9a35a297ac3c30b9655b4957851725ea25ec4b7894312ea1854333955ca5eb145c6ce889d147e392a964c941258a423c4a7510f9f2a27d41ce839f19ba145c1d4910f25922c3446195b326bd443e4fa839d073e33747ca86a509e203a420f851703e20ea41e183c10bc24f1c0138035050a4a841048277068a40ac0d892f51306443c9ea4f958e9e3e52aecc26b0b89575e18a903b2bab24a44938ed39da62342ae9c0352ba3072c13b55cfa5fe2ffa4d4c9a92b9b24fc4b1894d2b9712045a6558b8c36412aaaec4f9180952b6482890f17222422950c2092b02092a7cac9f5073a) (q (ReplayFast.packedGroup 6 0xc8a59fd1c30c1a2c9e2739318955b17241e749d5847618321e6c9d5079a149c2948aad167e0ca42718517086e13d41e785830b92175caa48937149e3d1c7254a4f91ea25940dc92de93ab0ca4284849f155a0f342958529167e138c28b843709ea0ea45e78ed90792411495584cf0016539c4ea85d10ea21c14052830f275e35ba4eacf0d192e145c76643cd955a0ca421b8bbf079a27243a2872106be2c84005800d073e4ffa42dc96317ae24fa1e6c329086e0f341e78329086e07c45568bbf079a145408d81190a5e14b459f84e30a2e13d41d485830b2217242eb94f111aa002c006803529ce216cac3829305620b7418793b3289e50ac527848118ed216eac38019022a046428b84f51fe60a9c1378d570e7a1be40668a4f2766296471f905e879b2efc296938703e22cfc194851709ea0ea45e78b27079a4d3c495935f10b6275442588b70e1e473a593cb3f177e2f3c19491c3094a142c24f8aad0a5e14b40f884e509c6145c27a83a91b162c84005800d073e00d437585dd29b60ac4186819f05ba355c09d8345164e358a6c5cf150dd2521c78a82af1aae145c1d485dd006a082419f83450276358c18880ce9ac74d3c64b93291b163c6438b4bbf865210dc6b18509079e0ca46b18509167e2ab42e4851713922efc1cf8d61282a4ef42eb83a9125a28f446195b29ac70ca421b8e29079e358419484371c523b6459f8aad23862efc006839f1ac64bd47459374a5eb0ca48e18bbf1c522cfc28b84f5131a198c970d4ab1182231c539884b201a473e5f18976a01b24ac38786251261358e19491c31c522cfc28b84f50752358c8068c9725c63c34ace929d229e411e9868956977f0ca427281f1177d403619484e3131a182c10883229d9b56cc52288c09c532cfc556832909c6145c21b85830b92175c6b18d610c0e2f3cadc83c6979f0ca427281f10786470c5dfd31906452e4611d8276967f2ab419484e509c610dc27a81f10752174c2ec85cd25a23b6482283cf0032002c006849f0a1612948e18509177e2cfc29594711b2a1baca738b910562029409d8bce97230c6c10482a70ee60cfc1a2892b0e262e44a5688b511e60bdc0c5900c977f1d24aaf4b3f86522ab42e98437079e14248e185d90b9a13940f883a9167e527428b84f506363c5415393151add2cfe1948aad086e4b442e68517131a198ca5588c3106e218c4948ebb12592ab68238bbf0a5207c419484e5167e27249b489f31c52145c27a83a9155a3b3428b86ef113e227442a8a3f21f24d72766cecd12f92ab655685cb255e473c99752af8ea6286294fc26f2bb1473e9ce8be92a552ab68b3897512fa2f8c55695b2a2cf2fa49648978977f0ca49818e29208e13d41d48b651c520ca459f89c92606411c9cf839f0736145c27a81f1075216445df852d0a5e00d48b386a323e2171438e826b239d459e8b3894312a2259c5eb8974a2cf459c8478be9129d459e4a0893f12722d7449e4bbfa73e0ca459f93031c52411c1cd800d0a2e13d40f883a922ce1d4c50c94350b962efa8b3c9c909ca145c1af8a8f13e63a2c92b93bd253a4c9cad0896f12a2259c97089749c530ca498184371c520f3a830d5c70de138a649985c7167e175482381f1065213944e48e2926d227cc28b94bb20c224da4f9c35f13e538a683083292606411c21b8e28a0c30ca459f89c90a5a14bc3a39379006a1a548b34e29879e145c2e38bbf9c5222749a34b3fa606411c9cf832909ca145c21b84f503e20ea428a811902362efc830852926d24b041cf839b0b224abc94f956d0b962cfc16e90f905ea230c4608a9714e61bc44bd896f185225d259fd52b265e4cc459f9528a5932c3cad9529f867e2a3c135826f0b8a4db4a9693b8a0c34184a2392c90dde227c5268a73185247625dfc329086e4c0c1e78bbf0a4e4de4823852926d20ca421b93030a2a046c272851703e217542e392f50a520cfc131826f253d51260929006977f0ca421b93030a2a046c08a8119208e4e7c27a83cf00160ea42c885d50b8e136c00c9301177e512416e8d572b8b033418c5449a89256de58a8df0977f006426d851727e6355c18a80d10efa24344a18951177e237a981d04706521424981939eab6324ccac5c6ef2aeb227c9fdca73279f0e3c49a530387864e1297ed49923754b069a7930325822cf47665047a73e0e7c006832909c610dc1d4898d136a3f04a73866326d200d4297904725fa4654010823b0a2a4f3c1e78753144d4f3e6ad8720a5fb14bc28b84f50422272497e872b118620b454b93faa08f4e7c19484e3073e539c7e080350a5e263433189b50a2e13d425291c30a12084411d8239279e4ec416e893705ea35e454f88c7208e25d29e7d39f0652138c1cf94e71f8200d42978509136a470c11c823b04224da4252898d0cc6145c27a868527620b7417a8ed5926e35e454f88c312ce3b544a853b1926a37c445a88af152e28fc377872b12f94e7e19481f1064610dc1e384e523864c666a7959b1e29353e156820d068527d68c294f0865327d4005839d073e16cc19484ea9883414c48a4b63924625a44a9894507b6146c14e920a958755d448749eb89b240e22d9c72509e2107c375832f1fd50ca619489f5073a0e7c66e89eb001607c45b18ac30a5a14bc01a8c410f7e35c401185290a2e0ea41e785b309b2) (ReplayFast.packedGroup 6 0x510c28a80252b3e4522003c007126d2b4e9cd8d9c800f001c4b388f712de2b4c63540079a8613d46cd8d9d113e229444e8a7310ca28fc9ec939923a624bc3878371125a1ca42a7898d0c422e0c1e883d907aa29142688c592382001c15691870b36069c1d384052261001e62c878d067a0cec27381ff074e17d400783ff02b220847db8006a29313cc216902b211f2a3c1a0826d04393fa68e086ea9adf4e6449b4bdb848a0dba590d02b054e069481682db0b360bd402b855f0ac22c841b893b70de2227c44e8a4d147e51145d9895512963f344a64b21ab3e2a3a4c6cb9912590f36122833e86534edc6ce892f113a28fc9cb89368647259c5cc896e83e30ca421b80cf064617241e68aad0a12173427a81f1075226346718935259a24bc2a4892a931b033c1918329086e2ab428585c91c760f342798b210792002c079802f006241140068ed91e1614242e684f517b6263433192e125ce4bbca5588c114e631a69f7870e97b717345b4c6ab26e92c860678323065210dc55685c9208a1bac71d83cd09e60f2400685092386129476c85d10b9a13d40f883a918fa4c2c71f93e7065e0ce49a793751382092c33186a104f235bc590870f12e2257c2a493f0964322d445b885711122da49c84323865210dc5908509079e0c8c1e681f1019e1cfc59083290e3a14244e48ce30e8632cc3508fbb230616442e58b29052200344e08fe8964307c41e683230e7e3eec3aa49f581de00d24e0c03501de13ca191c3291382142421b83cf0652270428480cf13ea0c8c1cd850f079a0e74279912d001603cc53084f50752171c2e592af286927d619489c10a1210dc1e78329138227241af80cf0b8e3b324e0c0cf079a0ca421b84f513823b644fa832300160e74279810f225a03cc5309385131a2f6c33194ab1186231c54b884b0dde25d4a8d8be293eb270471d8b21019e0f34194843713823b6424f84c9238613d41d484f301e227d4634839f1df931a6a43940f0dc61b84a028d6f25824b9c9759285210225c24facb21019e0ca421b89c103e2470c2528e3f07522f6c2e789f4977f215c42449f592661bbc44f88551256566449749c1879a0ca40f88b2123860f0c19189c109ce2f3a4e0cb2107860c8c1e689f509e5235649e908f1295033e06788d528020ca246ac3cd03e223545df89c118d1417e08784f2947b14644f348d598d22354aaa832909ea0f34067839d0736468c51e4c6991aa55540058329177e143c1ce83cd09e603cc0188583019e417c63495492a4a24da634c0cf06522efc46a95550b2200341ce89c90016143c1e684f301e600bc8a48c69136a08ec39051498b22160c110843718a24ffc9048a18a0bf0ca446a9555073a2efc28783cd09e644b41cd84d0a08f0ddc49b4d63803254025dfc8d52aaa0e7406783cd065210dc9674a3d875228f259fc8ed129625340dc932291ab033c1e68329086e07c446a8b3f0e7e4f143a292ce967f2cfc19489c906be23545df85910b06033c1e681f1278a13cc37583390e86092c3318279126224cc37788a511120f8251ec77d126505e60bc894c91ab2efc2c88583019e0f3419484370752358c2eb88d5278a0e6c279810f004e521c9e9892d125224dc51e851b1186392a7a3d02b054e3f7278cc8b51e1b218c9d34d63977e0ca46b18ed593920d7c766c7531ce1358e1e68329086e07c46b1802701d2046c19e82ad055e4d642794e29881e003a6b1c0cf065210dc8984bbf8b22033c1e68329086e4f141e3839b09e6043c0778027167e0d7c73886cf0d86358c9044b3f819e2c861948437278a0f349674ad390ca2294a194a45837223aa0bcc96f211e24fa067c3cd065210dc27a81f10752127c28584a5238614240bc8b3f0e7e3eec3a186fb0cc62efc76c8f0b148a2c84005839d09e6177489680f3006200bc09a86a9019e26d400b823b046e08e416e81f3036238a44a9896912be2ae456992e49c5324ac49690a72a5e2182522c179079a0ca421b8bbf1db23c2c59f81f11f76142427a83a91c7641142798c7d192e29146c5c861274d2d060cf82d8967f05e41e68329086e2efc76c8f0b1b16142428584f507522cfc191800b073a0e7c27980f30062552464b92e322922d048234b3f82f20f341948437177e3b647858d8b0a1207c41d492ed23862cfc10889b493eb03c44fa4d8b82f20f3419484370ba63b6478585d91c7614248e184a50a16127c0f883a909e6362ca4e8019063603bc9448153019a38fc71493169c7f4fcc1538239278d38a6494851b2629362e0bc85d3079a0ca421b8ed91e164b444c686632956230c4318929125a2ae4495420d8d0e26320bcc17906520f340f8820d0a124862106c1f102f20f347dd4179841a176c10683290a12470c1e681f10b0616441e1832302f22c9cac7959f179d2c9e5939486841b0ca424f83cd086e08345df8ed90991358e104947e98ef4274264420d865214245df91c3094a13d41d4820d0bbe31dc6b78a3922961bbc6a7c89f14e60e3a63bc39f073a26344da94870cc608ec11c8d4f05ba0bd41858ed52a3631dc9a54d4fa762546c3778c77913a28fca55420d865214245df91c3079a10dc0f883a9064605e4a428b3f179e03c400782ad041a0cec1a295b4979f13cc6a78f15055e4d6259fd1c304222cfc374856b2b3e3c525dfc3c328ca))) (q (q (ReplayFast.packedGroup 6 0x29cc3c686ef12ce25d44bd896f0a9e18546148ccb0bd928a628b95b31186231454b88890dde259c4ba897b196a25ba21fc5172591078e514800703e21bac15682af0b3606840f481e3087e003c6f68e82887f10fc27684f3085a009c7f981ff186224d221fc2af055a1a9407480ef0672009c13b800f080a00d427583a7087e0f8c27a91c3181a2d248b381331c1224bc6eb91c9124d3a0e27684eb01d210140134deda3864ee2665c4f5189f0ff42754c31a53a260c378889f0f1a24c4497892d0a9e18542f74b1b81e2275c78a833d09e6470c08d842d0a2928a600385e0879b21341e681a6800f28a4003855d0baa07c4680855d0f2202e444c89b50c1a13a401a814703de566c1a14a29800e17540f88c4b145126ee0a189ba9453157405c8791006a166c077855d109a26d43068a290812481c4268a29034e009c156811b068128a6122819b2b360d024ddc11900a91eb62408c308f231a2c7b0453986fa1e2a1fbc371067d0ef62688309814213820d9cd43067d02f684e84d0817310343448606800f02e42ea8973000e07c405e9533091a25ac2a7897f11f625f428b86af0966149c2958035049a1bbc44f88a5113a229c54b876f10ca1fa44258c6d1bda0bfc0dc8b77264611441ea83f7248e238c0098a2903ba08ac4dd418789ea470c389853d0446512205ec96b11f6153c4a3897d0dde22944329277114e212c44f8a73152e25fc28b831b18da37b427c87130e1e14f43119007024a472c159933a817302e400385170baa02f44b3896f12a219d46278ae2817b145c49686ef114a22744328a3f15d21cac3978ac50cea253447987e307b633046658b4c81770d4474640b9800e145c2ea81f10a4e14ac05c82a7030e06cc923848d0a2e15bc377889f114a22744538a9714e62c2c51f87ad10961cac3978261163619ec33a896911e223646368ded0612004c3c880bb077a12bc4df80570c4602f429c870e9637145c4b88791095e01dc7f4418783e2175400385170a4e14ac05c82b3063606cc377889f113a229c54b8a73147e212c39581870cea25a449e8c6d29a22dec7058b19a3961c4a05cc0b90367259c47b92f912dd02e60d98b1912d223c44b18907006a0c1412686f5153e227c44e88a714e628fc42587810e5e1e4409784a7095e135402b80b911b12c660d9856f091a1bbc44f88a5113a229c54b8a73161628fc3d6884b0e561cbc562826122ea19d44b888f318da37b43c884a7095e135402b88db0172004c58d812f077a265429c89bd13630d4438947918e5e1cac13084f523861c4c29e8223220106ce3c88967128623dc4bd896f121a13e433a91fd0e5606cc46188c1118e20b44318a73109639e41918b7b1a36382c1ea862313611e46377889f113a229c5398a3f10961cac397826122ea061c33a8969127a1e04a688e82830f1cbc395826112e224fc27c910316f5001e2ea81f1000e061ca99896b11f625cc2a7897d0dde22944329277113a1fa444f848d096606e45bb83d907aa0fdc923881711c647044ef8a2887ef25ac47d81b912fa0bfc488933b052a431475e812f00862c620c3c0070baa07c40c38791102e0fdc51cc4a721c612ba3c8c79112ce25bc4a88675209a2e523c8ca39125a1bbc44e8ae9147e2294432913109d60ff43c8894d11e62acc28d83db1f9e33045a687e3199704bc370848919951e46377889f0f1a153c33a85ed0c461e42898c6ef114e212c44e8a3f113e29cc54b84f523861c3c1118791129a2acc28d8b951f063f3c756898d8d021e2a3c8c6ef113a28fc4528865113e29cc33a8b9917063f343108b950e5609744818d1b1e0d061e00381f1030e1e4440bc2a7001203c44eb80772292141c0d293f28f230fdc27684eb226212ba1fbd1c3034a4aba194c50727e5061e00384b3091a17540c3896711ee25bc486854f05ee0a540dc8c6b23fa218443388690a3e148440388170fe64314175804306fa1e3c3d3879101360e541fb4187800e175435781f11b36367444f8aa1030e258c4838295065213b44eb914b13190ca66ce889d147e3454452886527b2227c53989071a36258c453884b09ea470c3878e4d044618841949476a2973ea402b82bf02fa4aba4c6cd9d114a2194a7c83d11319061e377889d147e061c7e6914b06e20abc07889d71a5b3c548e141878dde22946cd889d0fd228fc585876f11e62424a3c8295037234541be82ef0116061c26a84cc830f23cc46d8d2d0026061c55181dd25571e2c3eb8280a297227451f88a510ca2e647e683d106e247042cd884d229653e426a84c8a29713b419f8245238544c68e0859b034a06748a58980a0e3102c0074b21881600d2569c02522610ca61be89be800f17540039533000e0ca44b3894312de2544a8d93d0865317540038329054e2b4c4eb8fe895a7175400386ef113e29cc19482a7147207c427a8713068a3fa427a82a7001203c4279908f085a2c82194c93706522d24569896f2a3619d48384ad39692367444e8a3f12522e5439486751351001e2ea81f1000e275c27584ed07fa03a456992ab255f47042cd52ab834a0674013914b880a003a569c31b0ecb24dc4998d9b1b3a2b4c44f88a5125a1e3443291d30e5224bc2a78b99170617d42f683d5148a09740b18229040a1f547db8764800f17540f88007054e1bac2af85610b0a) (ReplayFast.packedGroup 6 0x41340bf437586960a5c18f428186ee3fd20bfcd9d113a28fc140817f12350a062ae8281133505fe8a08d9b1b3a227c550889d0fd22294432855d11ce23f40dc8e7f05de0df40bf82818cc6226a0bfca9f0b4e399c2d58efb0aa21d6c01c89df057d059e1cc85d50d5e179c492896b12e6153c47d897d2a6612cc14e82ff037239fc378837506e6227c452889d1d7a1dbc43287e926462ddc177867707aa010c93d802d0f1e1d6c3ed87a70406059c0bf809b050237da2f3c3990baa51d41cc85d51bca1bbc44f88a5113a2a5c5398865147e40c46fa906d12c60a741bb8ce50bce1c42672c963113a28fc4cd829d1bea0bfc3f48f8b1f1a227c3fb8a7306ee3a841a78fcf0efe13f4672506d98d652d2826c58d019d37d64788df511e53f3e4b18621053a3e2c7e0c99b1f1a1dfa645d14112ce25bc47b890d12420bdc63581b906ee322a3b2c34b16690e66003858f07321904797876501d20a9c81594431e1b34ac1a04765800e0e6432187651e1a24ca7b0c70f1e2722dc764c4771d913c3649b861113063c34378889d147e38cc28b92069e1b13d449b86f1113e29cc387896912ee19ac789439987320a9c00385810dd53b5611e833a996b222465a4e9385f63c4a20acf0d11850e6600387650c220c6c1cc85171266260c378889d147e392c4bf841512210e6649a89331d2650ac27a84eb07fa260c378889f0f1a0e6494e892f22de24b2749c8b5152e537c4994765800e163c31b85d50c961d9432c4ce5913e229453988650e1e4f623b2c76519ca4fcc81680790631339628b893319ca24da3b2c0e90eca0a9ca2184ec9b43470c276476581d213b4074831b0a1613cc1fe876494e33eec47285610abe1ba42a285d514e12c9e6608e03127929c62948517001e03c478a833d068a368451c8b2712ce25ec47b894312a20f6c5bb84f914e22182593c6ef164e229444e954510ca2ba4aa38dd787b62d342d484811489368627a91c3164e259c4bd88f712a21c4c1ed88b510c62dda593c9a90dde227c5938a730e263682472c5610abe15142ea8ed506e24d4c296800f01e213cc84e8f611266366c37a8dd7114a241c472890310ca3a4c73f4f619466022ca1289330dea375c44e890711ca1fa40dc82f09dab3eec296855f0dd247040788f15067a0dbc011811b1c13104482b4479a7ba275a0f1cd0103e2166c0f185d51c1211e2749c29529fa2392704c5d5109a001c11f824503362fdc0e58e8d26a60f347dd8e0902821ccc13b80349d1b41c44ce4e09879a3eec0a095231bdb32ac01a4dd7925a4ab447444578a5a45a20f1c00703e2166c22b8d0103c536864b483db12a52c9e4528865113e29cc389896911f2153c5bb41e38baa078c23cd105034d078e2ea884d048a066c0f18bf70e6e0e0c1c2800f0dd600d419a840b09e5115e0f8859b1a021754003884d08ae069c8e18d43055a0d0419d80e907064d4c013828d0d2611e436d44578baa2134003823f048a066c5698bf703c60e0c1c2800f006a1a4c20586db08ae371a0f1c3cd09ca3eea003c1f1000e078c2ae859b0f7234f46ba8441164e27246cf8361004e102482b956a964f1574122945b164e367a6bac55d0baa1b0c42686089a7b516438f41e383c6001c76a92ca986306844e492ca83c724dc49981e30b0a1ba400385d518620d747d982d50ac2157c007806f063130c60f180070baa30c428b8ce59b36474a618c5610abe1ba461893f50a1a309c8e04c31806200cc00780f113ae27241c68f1483c724dc49992d903c52a1651f8a8525d23f34a4041e38baa001c0f8859b0f72366c42681a7048a1c945fb81e30a2e13941e6837119ca26ea5fbc2af20d91ee656481a51391078e0f880070b3617540d382451ce21b3c361800f1b3a22944328d9b03c61ee46ce889d147e0dc49cc49bba8f224223dcc1a7047e21341e680ef2ba5078e205846907a20f8c0f1896325d233920f1cb99125d001e0f1855d000e1ee47e089bb267a505a4ddcfc12a92103c27184092b5657223dcc1f1000e078c749855d088226ecab587b90812103410c819b0c12481c01386ad267a3fca4ddc2af01e22c6c4eb84f328b64cf4204840d004e26ec01a47b983e2003c220c40f074e181c232954883c7001c0f1897d12fe11042af8561001e2c4c4b589730a9e4eb44bc8a730f1a30a46ba84f507fa415a220c31b12fa105448881f10b36068c47d86ef12e625ac4bc86650a9e4eb444f88a514e61e344448865185234246ba85ef0f72169c21fc107083245b220ac97312d625e4332854f275a2c4c539878d185234247528d750bde041c20c87870faa1f6c12b89b710ca218c45288870de21ad4182824f04fd0e664b589730a9e4eb44bc8a730f1a30a46658d7483c7001c94e81e317ee151461885172b66230c46088c510c61e34444843f12ce25d44bd896f23820c8c8fe8615006e17b42f786b3088210541cc83ff02c63682618c2a7253a34f46184af795ee1cb269ec5850ac2157c1538d3d05ea40b40128a29001d34f694e86f1113a28fc8e0872d06e22c6a5fbc1e303e2166c0038bf6981b470c2574a29854e03c48a489d683c7001c0f18a290dd24a746068c3192ea25ec4b791c11636275c1b884f519fe1cb2606c6e9253a470469e8b1a9693157c00741e3800e4a7451481e306e21cb446188c1152e)) (q (ReplayFast.packedGroup 6 0x472a3bec77d0772249a6c2c00f178f00d434594b28997001c49584cb126928ee2b4840f074e2f1c6c244cb8a2e2c6c26581f1224e28ec27691792532012c2575299a0f60a2c007836925bd48ce7fc84aea2f313ac145802521ae067c51c86630c0612bc92386ef04960b4400b88a503e621949194a3b9636132c111912709ea28ec377889f114a22745398865147e40d6389870f0c5e147c2909035182e0d3cabb8906a06b23f48bc891a947713d40cf86ef113e29cc5e893db09ea0a2c01081f125ea15a420783a7017236141e883f10cc6491c4968a3b2695132e01082231636145c89381d115a61bbc44f889d0fee28fc3f4903512d2251497789230a8e2ee428d851f0a4213b427580d7225a427426584e1292e02b414e899b1f6e0c9c6d8888f02ba0bec61550358dde227451f889f14e62b4c83d912705160094003903509da13ac076840d23aa4a6281ad2f528aa003c81a8e26a5eb2f44976d2df001d4b867068872a5bf064c107824aa46706c4853892c90ef25a44a2890f0a8e0ee45dc86ef1602061444f88a5090a120c3af8e0d149a343458588770eee127431a806524654b4600a83faa59f15a4207884ea0d30aac8344b1b8a2e001c58d86110c7a440c377889f10aa29cc93d92cda4c6257a93dc6110e1e13d4903526392d225141dc912a9637001c58d892a9c2310248174b1ba24e3844496851722063c341088b1b0ad60ab4713926329ad2c6e28b91031e1a0a2c1088025255e003c07882af16362fdc2798245081a1d3c23d922522c201c40e79510a2f3346cabb4e11a24e145c377889f10aa293453988a510ca38449038517255e49ec10c8217259a45e428a52cd823203a4279840d001e45861578b1b22c200d293dc517255e4b3493d8514a59b03a408d92c986824b065fb9184a55f15a420780b90f2227028bcc40922f14ab607484f2a53311ec9c9527b881249de8179179ab3e13ca8b2c2a722f2009a708cad31e1a41ec4eb9165127a25a4a6889070772125c3898e1109394596108800f0ad60ab471394d70cc64592931c6630362260c9315233802a10841fd4f0d86b20a2c108819f04952df6153902b1e190c8e4b3896f0cea2df43958bdd0645474e2b49232a2df03c41578b1b14f60d0c8b6c52b042e00d23e5c56b055a1f2a8b3c2af1635452e74e8631226145263178c31226326445bd5127800e177a881d1c3240d44066068026a1c713d48e1871304220d1456850d789da41ec1fb84af29624cca849cb431231348612a8d21253141c67928724a0db3ac46de506980960b6a757cdbd0a063aba7e7d02b054e095619e833b01d23b32129c2550e5a094c12e81d890a315a442841b7836e1a048534f89884e15e2766c211004d3a4e53988550c5e3e248954e7f9392481a73ec409087939d6212870e9ccf0d4c8494e2189fa41a26f0cfbd0a81332e1d48bed019d322e11c90d696332dec27c8c6d1d362c62618c3bb0c5e15e23ffc7670ffe1cac397867b1b7a0d52225c44b07252df639588c10f1a29cc4618857229e41ac5d68b6d1402108c1188107089237841c9481d831641aa3ecc78d14e6320c6658a008faf246c33a891c800f001c49b43f780ee12ba0b3c3f70fb103661d59126800f41340b380d90c7e15742cd8c8b186241340b380d90c7e15742cd8c8b000e1f5a3ecc1a51392367a3ebcecd16fa0fde122863f0aba0674792840923290d2644f88a50f1a222406e85ed0a9e2e244b240dd92da378c35940d999164a740038167209a0fdc4b3897512424f8c4b7829d06ee07442a7899b1186230446288630fee1e3444483230b4e200c71583d507b206f406e80d90c223f8206cc1a312ea166c8e080370ebe20741ff85ed0c32036419083451d9903760de8921121a11dc35c822f04fe1f5c3ec878b0eae26f406e834927850fde645800707ed37de17a8b311b192d5e4cd891e87ef4dac377400782ce001c53c83610a1e03a4645863f0c224a745ab896712ea25bc2a784770d662214441878d147e17bc39681ff07ed2d5e5878b572b6535d643888c49917059c8268649000e322c6ba855d0b3606940ce89c9232a367c2048f249aeb35d44994df5aaca56fa6bac1670c92001c2ea89132a7224b2645c1670c92001c2ea904d191619242ae859b1aea1c7c73882451391322ea8f8c8a82cf059c49b4b0d961a21ba6f2c5030a021dfa6edc55d081e110483d8ce589e6043c797416782ce24ca598c07905b90e662a885a482ff1114227888710c62e620b3c17f0732059c82685e1034654242ae8e350b3618447978c0d16621bbc44e8a3f1ca2266a598c923132624522f3caa114e6438450e861113bd05fe0b3817f07322cc48a0855d0dde0ddc44e8a3f0e5a39d4710889f14e62a5c1a590e10c22179a62ec981095d2cc61cc891282ff0e640b3817e94bb36848e18dda82ff05fc377929d166105fe94e8923123e247447e86151d25059e1cc904d02ce157431b817f18ba25fc49285d50c6e15748268911052e0d2c2cd897d11f62444182817d14b931762cd81a518b905fe826817f02ce18dc2ae859b034a0e6462ec19d232a103c3fc4c0d80fe303244dc0e709d91fe661d800e82ff0e640b386370baa05fc4bd890d12420a5c1a5855d06ee179c47b82f71cf9179e3fc88c3063e1cb40ff8c5c82ff0e640b386370baa) (ReplayFast.packedGroup 6 0x2b1434086ef113e2a5c5398b7d147718c45d882310e2121de9c08bfe88a30f6c27a91c30446359c46188c1118e20dc4318a7310963aec26087130a7a1a040919006819f033c499418789be129a067c007019e24aa097c9e70b51033e58780cf099635e2067cb0f10ee114426580cf12d2151c377889f114a21544328ccb025e1cac397866306e21f2c00780f1055e459c8b78f15067a35848e18479028a45ac1b7412f881e28ec074850b09e1033e43b84510996001c395872f0cc60dc4377889f114a229c54b8a7310ca212c58b80cf1b7a24b439586630e5e0dc45398b170f9609842a38ac5030e2e2c756878b025e3304494418786e2061c48180f1055e415c6608f150812022c8b580269b7b1cac331872f06e229cc58b87cb22de003c2b4840f20f63e7c9b44b7d9ff63ab258bd1c30c7a438a0c3c00f030e103c78d8a3a90ef114489382a71e1a21dc8e1863b081240bc82b88d59ab2003a43cc3db1b1d033e0678e3b1e36349243bcf0d23863f3c8b28027066e30345be80ce88a324cc2f284cb000e449c0e886af11aa114443c88771b86246243bc5e508a2151c6de8945162e248c4878bb904660a5c377818510ee227c213880725c218d26dec5470bca2034757891512021bbc14b834b113e22745398aa10fee3a4c51f8c171c021cbc74f8dbd0f9e041407d82c1030a081a757c547101a0ee45dc86ef113e227442a8a4d14e63a4c51f8b4f0e5e18c48948eaf11f911464ab893d12d2241c377889f114a227442a8a4d14e62c2c51f8b8b1cce1cac397826116321dfc43e868308a2111c8be4b1996fe1b84848487990f2257c49d86ef113e22745398a3f15d21cac397866306e21f2cae5894922de003c2b4840f109e181c307821726d249ea43cc5e503a21abc2a38b19128a2c5c48783b9177206340c28877084e18d443988791c1a4b7a58cc6ef113e22744538a971096249c51f8e9314e6293442a854707722ee45a78233163244a673381850efe383444782b709353fee1bf878a91ab179426580070d5e23547fd896912be251458b89230a8e20345dc86ef046622744538a3f10961cbc74f88271c1618d27fdc8d50996001c8948ffb127a246c377889f113a229c5398a3f10963804395872f04c20deca68923fa00e1c4a894c2b312761bbc44f889d114e2a5c5398a3f1096382c58c4ffb91aa0acc2658547101a1bbc44f889d114e2a5c5398e93147e212c3978ffb122a41b6700906c9ff73a4c5398b1891ab001c46a89450dde229c425889d147e257c58b89690a8e2ee411985e509961abc406872b0d02382c31a887310f21e2c3c38fbd1ff523568938f0d0996001c91f9129127a0ee4377889d147e1cac397866306e21f2c7e78023251e15a400794d122de235291fc2b312761bbc44f889d114e2a5c5398a3f10961cbc1b88fcf08262c62894c4cb124e0acc377889f113a229c54b8a731d2628fc4258b188997132c49942a380e248fa096c3b90a8e452427c904b0c620a8c4c688b5115e215c41688630fea04b2151c3b90a8e230c4608857105a218c3fb812d942e125c615848302b60574853872908a60a8c0968e86a1770ee42a3851f0a42452427c904b217618c445a8857105a44a285dc5471716399c3bf878b0d02498c43088c12175498e1dc8855149a44a25b9c49d092e019c5b9517b852a298a786c63d1e19263628f85211d6241b43bf898d0e592c6e1088bf725d9132e00384cb192e2c6c4ab92ff12b2257c377889f114a22743c68865147e2e0c5cc8fcd04ba113c77d83d50f9e206c20d837705c2095c311822711612c6e2658007192e2c6c4b4897127021bbc74bc89f114a227442a878d10ca28fc5c18b991f9a09742278efb07aa1f3c40d841b06ee095c30f82250af52c6e2658b1b0ddd38063188e969637227c4978a7310aa145c3ec867b22f52c5e58b92628997145c00384cb0c2218f46928b1b2532257c4c9893a9637132c692863d0c222c6c28b8007224e07447009299a3863684275810b22f338ec2574e0181ea1bbc44f885514e6380493190358e1e4384a2a4e018dde227c44e8a3f114a21945398e0122f21c44387834d0a3e148427c84fd2aee24f2265c4cb000e24aa265c4cb03e22c6c2f28517224e07443578c5d206a25a44a289230a8e2ee4377889f113a215493182331c020acc14b818510ee223c706842710e618d2700c94512d2151c5dc86ef113e21549318233114a21943fb8a4d0772248c2f286af0a3e14847438da528263802743c6e5090a30ac0ad815d214e1ca43408327063e1e1407c8e8698bb470c6d084eb0812317281ac6ef1636132c90d8517113e229444e8a7310ca28fc94c903509ea515497a889d147e2294432889f14e6003c5e3811f0a3e3ac427c84fd127a240485e878b258f2e2c3bf50358e261c3c11a9034a533132c58d8517224e4b1c94c92f589da13ac0739204a533145c951889f14e6486c3898345001e4a648c48bc78ad602e45e352dfa8261e1a8bcc89f14e62454a2a891b209645e438952c7a24e2c6c265889f14e6486c28b84f5258e1c4c155834525be102401381eb823207aca2152df855613cc02594c683d707ac16b50d382fa434a90dc00d0ad2486a963c89f14e613d43899127068a003c0ca82a928864a661548195258d45e6317889f149a24541dc849d0206)))) (q (q (ReplayFast.packedGroup 6 0x2e43048607299608ec11c9069881e003c83480350a5e13b2981c1e9000e1a1c1539303004600840748fcf22ca3e6c1c293e9043211e4714530383d2001c3be8f0d0bbd1df60f88687004e102473e93e90d9e1cf20f4c00703d207ae3a38e9683d3249c56980070bbe07a4981921b0efa046c98c82a903d54c6608d800f055607aa98bc11b0dd207aa3becad324361bbc44f8a4d09ea1a1cab885150dd215ac20491911f763364272800f1afa015402b8bb30efa2522981c2a72606046c0f5530395a61a1cab885150ad61024305821726060e148eb931588ae00d2981cfbf23723eea0f4cad3061607a490d93030232046c08a82dd032a07b406a80cb09b64c2e04f800ea6072b4c90d957106da1ba42b592ed26f507a615381e90232046c9bd41e9854e0c2c56986872ae214542b58569081210cc30581e925da43920f4c1e903da1b6c8eb8fbb19b214bc09d84db20754bd62049192a5db01bc00751d78e6e475c27952e1890224a296fc865111219bc85382510d694b46313877f1fb20afc706857709353a167428e02935f017c4d752998c4e2dca93dc5090e461c7c1ae8f25087210bc933d4a5095d0b961728806a2d7151c8b5525f9342143c8c6c9c70e4545ae50a89af0af144a625584a7000a49ba893cb531251438e1088bf6a12314348f687209ff7279c55a4f6d8c2624ba77dc50d0e3d3aee122824103e53abe20491ec9a5703a469591649a7f067c69f4e9f947e37d274bd18d201d3a1e4279102854703c415782a29c9f46ac8e14069856e15f2003c069000e176a5adc2fb16b5384e10c817a9c2328fc7194e0f92821dd44a24dc3929e1dd44a94dbd90aa285c0c684ca9b4f1b6c3ef860a9a4349bc1fb4bff8cee279a5bec77f1c1a497c3ab4b758cf2453259bc63b1c212c6e39186cb0e4901a60348936962f0ab41a04a3b84c61b6a43dc26d067921de14b888e904f015c5d947ff8fe60bc23bcc209067518d62848b3721361c7c54d8c93021a499a1ffcd250d16365a196c8551542384c40342578012020a067cbd319e101a6499832d00d2145cae14069865a033c893800700d20ffc12b92ff0dde227451f94e484af0c6c377895925fe255c64b889f114a22743c68865147e2e0c5cc8cdf1f9a097422783d51df61f3c40d84eb08360ff412b82290bd90ffe1ff892c89970a5c0c2926316ea201a1ffc32d000e325c1ff86ef0cea227451f8e9719bd0ffe19683ff000e449c0678069123a13b466180d70dde1b2c44f87250fee383a1ffc0cf000e449c196806913ae13b42758cc301de1b2c36186d10e4a0d7c8f6833106563a0c201800f2b7600d2034cc9703a213d428689c90a12088c377889d147e18d4ab3889d147e1c2c0e886af125a0ffc66f872f158a24fc48e80691d3d0ffe3bc88a510ca2c2c44f83b917722c0426586e50fee24741ff851f0a420acc74346358dde227451f88a510ca227c3c68c97063618d44ab92ff12b21cb499185a519be147c12e83d51df61f3c40d8257083518d6453884b113a28fc44f8a4d104e18d466f893f1c160ee45dc9263093a05f43ff8908904f293442a8963127a2dc41dc8bb924c612740be89070fff015c9f946358c6a1de6265893e8c6b229444f8b0b149a0ee45dc849d160205f402b86e51f660ffc265c6751d2d0ffe52683b9093a242493180650c6a11c43bc92d0865b24cc26580cf000e0ffc196892a8ec3272427184e50ffd0cb672787610dde227451f863903e21cac397866306e20cb46908409087a1b3c38f432d8dd2182419687248ec318e44e4850909c61394377889d147e1ffc3b0892c8fff0d7c10894870dd20d021ffc4cb019e0ffc893479d856e20aa1ffc3ff1c9d1d864e4822309ea179438586af0e5e2b144898e9f124e01a63ce882700d1132e26589328573151c39688c31182215c41688630fee15f424e8497214e00fc37284831d0e056c3b082b900ce1ed46d3463590aa201c7b6857c8997001c06791271256145c265863903e2142427684eb0e4a41ec38f84af08121b0c4c094b106be4d6a265c63903e221ec97484cb0dde151c44e8a3f114a219428b86390bca1c2c35783ff09d621dc204872d0b4a429c55c90710c6a09744818bb91df606343ce88270ffd21ee28b863910f6142427684eb094e12bc20484d520e2001243dc92d0a2e151c1ff86ef114a219444f8855113a28fc43b872d0b4a429c099825d0c6a113c1dc8bb9169e056c11989951cca385c58048778dde151c44f88550bca1c2c35784530d0214844938bb9169e08cc3c28769132a385c3d0887b00d11ffe70b806889971bbc28b854707fe2294432889d147e13d4265872d0b4a429c099825d089e18d41dc8bb91602056c7c9463593362452265c5e508a61a0429089c9044613d438586af0f0a1da44ca87a110f6249c034c5470dde229444f8855114e212c5858a4d07722ee45a78b01093a18d42428e65003a11c4854818507f602d403443ff8c724abc73f835f05162c6a191cbf7001d033e00384cb019e0ffc4ae832312f50ffe26580cf07fe1bbc44e8a3f0e561cbc1bb87d687ff033c26580072b9e001c43b831b192e2c5c4b1861b17621bbc44f889d152e2154539878d147e31b45bf8bad14762db439587ff075a3ab433e867b030a1f3440c820507fe17ca58bc00710ee325c587872b0e5e) (q (ReplayFast.packedGroup 6 0x6148a65273990625141dc93008c3f325c495892f14e621546418945259a243c30f92729f5b227c5398c83126936f64c195750de12c6e0038fad26ee18d4377889d15d2016c64b85df27264ebc28b852d0a5e53cc3be93b11636382c6de89832282263c4934e0b92ae24ecae5894896372e8c8fb8b1a9b7b1bbc453884b113e24e44818e0b1b794ec648d8917263a2d323bec9c90ca21df29d7c0071f5a4e4c2ef93770c6a1bbc452886500b6325c66184f51392088c3289271130645049cd877d0cc64ebc4ab8ae112914ebe377889f114a21949cf898f129a49cc481539f927a2ae449c539b806200cc34983870e814e5e005800d074a31429bbc05b26d624d40038fad2726016c64b86ef113e2154539838f26ee13d451c8ccb12554e4e294906908ae3eec9c8c695006a4e162949379828604fc05e84f29f5b016c003874726d6001c3a386ef113e29cc49a80071f5a14a402d86cb03e20e3c27a8a3926ef1bbcac49192972712045c9425f92d225142408a2512be2dc496694a107b62b841dc861f0a3a16a412f9413137d3eb602d80070e8e3eb49b5c6ef26bf227c9aeca73126a4cee1c792db2afe4c9e8d489269f5b4c9c7d686cb03e22c9c27684eb095e129c896807d017a137a993c4f500b6001c3a3958a9f5b001c3a386cb03e2016c377889f14e62a84993933b126a0e3ca2a92db1f9e186c4848fad127d4cee49a838f095e015c8c8914126671c3487ed58521f94c9e53981ed89ea4f3a02dc00703da1b2c02d8cab0d0e46ec39d531787061f2c007405b83da18e4308805b0dde24d48c9c89f14e646464898fcfa8521c426c2d377181b3f3c27641ed981a001c0f68d850a5e14b40f486870bbe11ec36d918f851200d26c2c007182607b60f681f100b6001c34387470d9e36141b485df231e14b42978737178e464c5688e7d006a003c8c88027240f01d425751918da246441059580a32714bc29691c309c6536c01a518f9b0a1b3c0f681f1000e1a1c8c9907b09da39f48c7519389ea361402d80070dde227c3a39540a323082c904518fa9623f3e9ad84ae9b0b001c0f68687231e14b429787371f9e50c45688d849f9f470c27282111f9d463e3439103204a08443059597081a4d42606c1ed000e30348e1920728622b444cf852f1b093376609852d08f507a6011802503d11df64e4850d051611ec36d41ed800e1a1c0f6877d0bbe304c296852f006a0a2436d8da708f6082c01181e898271a1c39d41ed8efa016c00387470dde227c44e8a7315d207b47dd85170a5224a45af8b8fa54637c25afc9692b962512568c569081e33720f6c05b000e1df43a386cf03e21a1c39b8ad11cfa41ec0f68b5f178d07b6003873700b6177c3be87470da22b4483d86cf03e239f41b886ef113a1fa41b493271826003c019826d07da13b44c1914119da039c896802702a628cc125892909b607b40668b8ea1af287447f4b8f93a62342568c3710dde22743f4868715a6435c9f5800f2322463c20484e70c12009c374811900aa022c4c1914105d91df600386870efa1d1c56887410ec22e8a568c74715a11df602d80070d0e1df439e8ad18706464a3bec687171e4c5c568877d01d23f3c10b91bb240d2b463438d4315a2085c8dd86870f964abc98cd167001d4c5e1c183850e6e2f1c957931708f2003a98bcd43001e0abc3758c7181e231c45fb52f5948a24f286bc56b292a18227e7c6090dd20d0a609cfbb22e64f92606c007171f1a1c10886090c1610349a981eb98ca3eea02dc0070d0e016c0f586cb1a4a18f431d850b164e34ac8218e3b0792183c006918f0e7907ae02d81f10bbe1bbc0f58b27804230320f5c1f1000e07ac01284090a0e1df493341eb8d0e009c78681eb147214a486b41eb8516067c78686871c4e22743f481eb09ea2c9c1a2823b136a2714305800f0dd2138c273807700aa565c872808b06e248046098b8f12452c9e0cf8e270496082c0e78b2705b60aac7148d80964f01f403b8017001e07cc366c2c91ab1016e00381eb0d0e016c36590690dde2274574889f14e6215431d863d1a4a1b3430885df09b63f3c98b92cd0e220d14593800d055206542b583ef1a661cf439d852f15565482593d31920d224a439e873b231e145c2978b2701164bd40aa811d09d2039c3078569001d4bd618592f501a14c660398e2929494c5e31e8d250d961a1c98b873d0e76115c29784e30c1e08548c753038616035497ac1ed05b93f3e15380e91f9e3e6c8c9c385262941a6294873a83d34bd4013405b83d2001c343930300b6008c010921b0dde227457490692237003c03994fb001e0aac27680550a2e14a404589291c0613041ed893ca0d32f1c2978b5fa96213b202dd30303d207c4003805b004e102473e86cf2325016e00381eb20d21bbc44e8ae90fd2227c539930303d21a1c98c85450bbe267c0cf828b20ea1384a2e805b1f76145c2978035041609dc12581b124024ea41a2911b0e26551427c829d16bd016e1119327006a0934a118345124e1bbc900889d15d22294432889f149a502ca68954507b61eb457095cb09f216a4098845311c206ec02d53198d0e389c98c53278a5e45ca834d30303d2001c0f585df20d255c4013836d0dd21024a52937aa0d31a1c713819f264e02e43048607299608ec8345327861615a49769258a633) (ReplayFast.packedGroup 6 0x409628591c31e5e38d411c86089e7f10344274ded80b6176a654c1390286034a5c9c629176208ac35a4a7182061262472c96512ae551c8634817a6424e0a110c78d125e17b4332893083d7248c4a28b9312a5078e3a3863480b724cc02d80070442239440b852d0a5e07ac0f149a9995200d20f5c1eb0069078e0f18ded000d078e00388e5209a1b2c39b8a7103c5239632489a8902f016c1108007204a205c4728f3f03c61af439d4f3f91ca001c2af856119563cfa472c007209a1b2c0f1855f0ac229c466e83830069205e003805b0442409422b8817000e1b2c0f1855f0ac223949d7800ea04b15743438637204a4abc30480b904323cfe01a8cdd870a4c625fcc9dd0069205e0038899102e26a63a38d3c902f226440b81e29133193432c80e91b41205e00388990abe15844728817001d22662ae86870c6e182410891028173157405c422180b6001c110852d0a5e2264324874717462e944e4850d048211eca7986da9133001c110805b0a52145c2ea904d11322fe44d481e98aba1a1c31b81e919ba53a25fcc5291e7e2fe44b4897111f2540c4a94bf98a521bbc44f8a730a5a0fc49398a39164e42e427a84e30cb2166c3898dc70dd215841a28bf9001d49ce93986ee9e7f14a42ae86870c6e182444a8f3e9133001c110805b0a52145c2ea904d0d961b0c44c8935254226a637789a9114a22744328ae9125224b42a78dd6a543016c003904d0baa088436585290dde227c5399273147242e427a859b0e261ba41a291e2a4e7227c5398d9b1be2464c8a084f50e1a446e77588fe913314a4297852d0aba182430394b3081e138c79f86ef113a00d4574820b2ae2446c44c4f3f94722262110c05b209a001c11086490e8e304c5d18ba5273627242868241048a11ec2cd86db0abe1a547dd803508223cfa110c00704423eea8b9c1350069179e2f388fea17306948e18a3895c7153c4974221800e0884571805a9feb10b42794e5b922a29146cc4bbb9fea0bfc4764ae3a09a22ac9c989290dde2294432892d125e2eec57148ab8d0e18dc8a64221926a016c82685d50d961b0c110914d0dde22743f483711cb622ac85c8033049a45cca2a95c7053a0bac27c92f4a2e71bbc44f8a73113a2ba44528865149a24b4389870f046a24bc310854f24e60d14377889d0fd213ac95080bd0dd6022c14995c705d942e64559173070d22ae1b8822100b641342ea86cb0d86453472d86ef113e29cc44e8ae9114a219452684f5125a1c4c3878235125e18842a790b900660934455927392520f6c5708dd70b5219dc28e9273148922ae1a286ef113a1fa41b892a10dd60a4c15588ab2b8e0bb4279808b01794a86374855f0ac2161483a800f174e0b6a85cc05b04421bbc45288650a9e227c52685d5217224a41ed8ae10b5219e433b8387148a047c939cf71137d42e60039385070d396e377889f2b6e13d4a2a8e5b09f2240272dc7f71cb64caa110c93500b641348be91c309ea1b2c11095b7034a42e4a11422180b641348be86cb0d86453458a8220a2fb13b4257813f26b5088636584f5238637c438981a5068a166c9048561044145362ae933d0c123f9c2cd50139392194480941eb83d61b2c65541eb842e1a541c1879103d6182a82fc2af1a59113642a8a730f1a1132743c40d0efa417c4cf4c9d881a3a1a609c74718252df634a873c96370a741a58c9c8f5b122428e89e28efb349405c405b80b624ca12fc54709f21c4c45a8857186222bc3fa882d0772285c8258497093a18c4372848306420c7c07b815d16f9096e33b85a9025f0a7440384870912279c4f1851d1981016e8a68007025e1bbc44e88a510ca4e4c02d8c970f5a016c003812f2726453437788a516162274574825f10ca227c539885504b60acc58d8c9724e6479493889c884b7001c097914d04b614bc296851727262c6c02d85df1f5a53cc3be91e484b7001c58d825b0c3f47944e4865106be2e9212fc95912c624fc4a695cd07b60ee48be853702f1096e8a686ef113a2ba44528865113e2154003812f2726016c64b892f0c3e551412d825ea29b001c0978b1b229a14bc2968deca29b04bc31a86ef00b624bc49a825b9636016c64b892b04b6227a097cb1b00b6325c0038747229a1cdc09782a70dde227c42a8a730f1a24bc49a892b089b320c5d68b6d0c3641ac2118345020e08c419d877f03fe20642f7844d0be534b62728d2c9f5b1bbc44e8ae9113e29cc4d4861f2a8a382c9938b5e825f001c8a687370a5214bc29685170e8e1b2c36886c30d9e2c6c02d86ef113a2ba44528865192e4edc4968fad12922b841ed87e3198219dc0974fad926a260c44f8a7303e20c6c7d692cd09ea0ff421e84f12b5a177c5b68345254200d29dbc89d15d22294432889f14e62a5c64b895912c625c4484894d07b62e2c3f18b4d0b521224a4f53b3801610428a6cb1b00b6325c377892f1256001c44f8747126a096e5398855175a320c2118a73190613d45b6885520d608c4083861b0f1a0c6c3ec84eb07fa17cc0ae825b22994ebe4eb937795a628a2939d2732a8a097c5d68b6d20d62dfc1dc8107046224f43c183db0f8245c42d447ad95d2255c49d894907b612043d685a905d2223a980d57f12e14b3647f86f11f5a227c3c68a7310aa24d4353892d175a2db430d8a0120d6108c1a985f30cf2))) (q (q (ReplayFast.packedGroup 6 0x11ac46848678772219c149888f10a620a450b90d30935219e1dc82d705aa015c0be8ac08f7705a4007479987b62bb2140c3490f3228d41408917122a51548ae42818a8e17643dd8867131a22d43f6883724c623b417e8280931b17642a3898d106a44c24c6c5d90a8e3ac4700885527062dfc76e8f41131a41b446185212a8a20dc6eb48678a8e2184433886510aa29cc412884b118a2dfc607954507b6437a3ddc5470bb21eec45a88af1172215c41b8863147e212c5bf8d1324c623b449c81b71d3a0ddc747834f04bd1eee2a385d90f7620d44309131918244c4aa292638a36375a898ceb11c021c3c3178f408f77151c2ec885527062dfc76e87bb2a8a0f6c843cb0317bb2f745bb47bb9d6238043dd906c9dbb3b74476506d9e82231c42588c30fda2634290853d024606e48ac4f419a26263458188ec931b151c0db8b7707b226fa3ddceb110ce219442588c51a261d9c3dd8151131a14f251ac3490ba6024457885d9101a1bfca5e836d9abe3d0484e84f309d6043c5698d2506da06a451a9194901b513c2664125a296151c8a483b92176498c50b8859101a211c43088c110ae1b9429e81b70e5e31b4566812507213d066af912509a24f4c42891a109da4aec2048ad30a2a046c6a84c0f9d62380459dc98d1d351e661a485d312550246496834916761764048954e876f24bc33a94aa81234bdc59d83490ba6325c2ec9131012225cc6bb89eb12aa24941ed88fb181e519414e886110ca0edc1d6879910aa29cc2448eb110852b9e57087d910c127ae50994491e1502461a485d30bb22cec97b9131192e2b9c9a2891d129a146c4068451168627ac4a6851b07b623cc46d90871e820edc42988af1d3a41b47588ab30efe230c41b8863098206dc048878aa68b0d242e985d916764bdc8988ae70cea1f644308ab9167d417682e8ae095cf3c2c1e8892f0c3619d45cc8ae710c20ea45398fb9203126468d489911ad14bde1a485d31676176497b94750692174c5d6c92712562eb4497513192c24d1448c446b80260ddc17e846a975b0ee430d9131175951a6495892f0772519630d8bad15ce214c33a8a1b181d517600580a4a8b30ddc48a544f8992512684e91a0a5ff4bfc4b05447927e19d44a34b3b869217642e987490e7e4e4c22b873b0cc61a5435e81f1167645f427a8035027e13cc1fe892d2892254ca238b3ea893325c49a8fc3116a0e3aa23c8610f1a24bc70cca0112552cee1a487490e764e4c2ec85d30cc62cecaa294489677386464b94470dca0a7448e891512462464a2a861b1675386664b891b12c638644b454498cc6254c49c8949167e44441dc8d0d10c1511ea5f94458f32219457054358a12330aa18c73b28621cfa77dc6531df538664ab893d1296186c1dc8e18a863431c88f51a189d6468427953f18c2e1dfa9e3c17d05ee1eaa9d5c55d285d4c6683d94c909d926be03389ae91074cb466c486b90d6220a1a4c349126544ee27c913aa5eb19540cd859aa3eb272438c8ded834a166a1a4c05b069217822c7c54f12590eae49388ff17ce23421a4c3ab00b64bd46f6904d278e4e6c9f3866323ea13b4275935b07fa1184354911304d2163c26d93f103464c643749519220e166c981861124020d2437b5319a1ca48049d5458f800e13ac84e84ed017a517489684e1018a030c08681f30b1e1c928fac00700b60eac97a8ded209a4f1c9cd89c90a1a19540d0859b0dd2157c98c941709e64d6c8fa93f0a82f11842085319a18e4c62a09c4af164e29e4540ca810e49503e00694911641502e53c87250b3609141b35405804610429f8c98327554f1e02d83ab25ea37b49e392b6a7d323a49b7892ea7bb00342af8c50a78f001c66c93c727ba13b4275935b017a44b4027932d1e02008c08691c108221c94375909d001a163ca2e82b1018a0b729eec0070bc21cec38e89c903424f729f3c50918194f9688f873ea7c724c4567892aa7bb272439d8cd9278e1c6490b53d9931e24a29e8ccc70e494f1e9c28cd8a78700c4005840b01e613ca9dec2bb11fd4ee66cf84ed276f09140868026a5eb016c2f083ab1bda413431f855d25ea166c4e481a31b3e0d9c08684ec8fa71f4c06f4f8988463e2290bd423070d2b6614b8a730fee4ed490b8ad8a75f119423083a7001d4e6e018802f0d514df612482daa55f13cc9be94c8a34b464c37750c788ca46925afc4f5258a551c98084eb0c2a2d7a5d4c04f175213cc21684ec87570eac863805b000e4abc88f9218a633157c83a841123454abe1d590c700b6001c232846123464c64377889f114a29cc43292aea633431c232800708c2468c0188ded0756413402d8c0d09ea51aa62ed07b15a633921dec23913690eae0038ded209a016c2f08c5d03a2431c34f869d25ea0ef41d5904d000e1a7434f805b0bc2317497a83bd07e22144377889f14e6157401a93190b36068c0cb800f01da13b4993c4f51be14c663088f2f0bf21c3c07184f509dd0ef60038035270a33941f683bd2a793396207907b19ca486a62ecc5d25eb068471a4b5f87fa35ca1d5c96912a60f6c4bb8477128a1bbc5e688a5113a026404980971616219457492e507f22d7c1d580150a32278c3bb85a90aa61d5a966c6e90b0a0b52957d46925434b14aa295471a924c02939d4b32a1a003a863c00700b6323a6b9c54f1ae5) (ReplayFast.packedGroup 6 0x3b02171c04d01050366496893501b20b8c826834f012211442ac853f122515661a482e308a20364826834f0bae157437588ff131a1be439f89130ab223a24c6c4a7095a470c0268e3503360ac22acd17d09ea470c9e38e348a7f23fc1a48c0f0a7e0dc439f86f9094e13d478c8df08a7f2b646c5434f926a02441a482e308a203648a085d7126223fc489834b181e0d2449384f9182e22d445c87e1106e218c42584770a86052c474855911a200641a786fb0df214fc06a434f8e76198c1a74451869211444f5834905c6175c06c933101b245041a4845105c6175c826809127424e745a19157196a50842ae866b11ce515440682f7037211dc26b8c79119e18444ef87c888a30d2417185d701b20244aab42e3869228d44f58935125611441a482e30122177406c8929122618947e788b510c62ae4331873b0df622d442b8a8d02fa22dc444886318de18942a38477170e0f6c1fc82790b52004466b4451812224c2171c09105c625dc4af897f12a60f6c67a8aba85c703648a08091131a28d4228895b12c225245a0837719ea0b8c3708ae088a345042a384510c4a1dd4488895521c20f6c45a883710c61ef45708b85090e122433689e713c61474260445192f2242c97384510696359c27688c101ae477a228c94f12f24b9c2284a3581222c6c51a8c0f981e0d22433c86727aa4b148f5877525b50b8e1ed94e511862bac1714e9d89da13ac84e93d291670bdc4594cb5aa5625e2433d34f27aa47ac3878867116e256c65a89589cbf09c40e74b4192b619ac4b04b3f8062533a58dc09115cf24d44988b63125521be2b591a109a241d423294dc84f710ec33042218c4a2c6a06cc34901b20884826827b168209ec110904d01b20d2404891c3034a38d443786fb188121be06c91c3044241341a481a51c6a27ac6198b270bae02445738077001e157c9e1859b07e218446e383fd126224bc2a78d730cca21bc560c8631f862cfa13dc34901b208848268b27012227ac560827b0dfe48d4aa9427b8122088406c904d164e0d244f58ac10bae09ec5278c331cbe0fdc25784eb07fa003c2af86eb059e166ca55892f0c2223043c68d729cbf0d2406c8221012241348e18ae70942500a619c5611ab92b9e0d292592356166a560d04d1e5e33fa110c0d906920244560830d15ce3a741108b41894e45f437c873e8443024406c8ac115ce0d241868e9d1cbe4d3c5a08b271866470c62086f91312005c744800f27860fc476e86e9074e0ff464b82211b153b7674486eb29260e9475d84f3039e00bc0794e898552354c37581751d75397e1a48d5f061a30cc5938b411cbe003a573c349158203640488e8913d6325c986959d25c63b7494e8ae71b853b764bc8955149e2b9a744c349061a02447448e9d9c7652340f884eb077e198425291aa9d130d244f5830d164e397ca168b4187ee0aac03b8b412385397e42893c307e1310639f873b265a447a59ad4e512c1293e94e866512e509ee9738a4e81b3036449a425f821e318a06cc27b04be024459a80d90692203437c943081b30d242eb809101b10a96152893e8fff0f6c24081b90ffd2cd612f885f8aba3174a17434f92520f6c2408bd7288a14642a884bf13ce16aa06cc0d9125e414c152c85f1271036648f894f12da250499088f5258a4b742a7942b116a20b441b88630f7a3f145a68a250b520a9406c427b8692097c2eb8e5f2a9e397c1a4825f0bae0244098d3d5253a2d5c0988c410c2a4a747f0413196ae24744799301166a378c1bb829d133606e41a788c3118a231c3f688631112212c1798d990b561ae45f1854302620bf41ec827b07212d5e4b688f526862d5a742d59d129a1b845534e5f84be41340488ddb8aba376c92e4dd78552442267fc55d0b3611040ce87f884bf28d412f8945158207444af8547012225dc619897f0cd6248c159829d1ea5097e51a8c3304be24aa619c3490122303e40686f913ff1cfca18873b270a44844ff4867a7aa412c707425f86922b0418681d10122263451a880d09ae097c3ba90c10772251a12fc547056625e44a092c511ba0ee48248377053a4524096825f0c621cbc1a2834f1186231c433877f105a1fb44258e0d093a14f40dd80af05e52f7611f824105b50b8e41b8863186612fc17185aa96c71dd449b498d931a249251ac091146a257c4a28aed92a612042a3897707720f6c23b8d1d25ca322428c851d1022203c42a8a1b142e15e455c82331cbd28d60488a35122a24641dc8f78958302442ee4a35853a44f24c6d561123d04de09b895b12764b6c9758bd7129123c64ad895925b6252467f8b9685032ef474241379b86457c70740918692174c2ec801901222bc4140891b11e225ac4c689eb25d22d0c09b94e106ee0a7446c88c305fa1fb47fb498d85020d240488af1131a246c1a485d916852636140896901220d242ec85d3131a24f41a48af112d6174c4ab83b925d2252c7e28829147e5382140c34901222bc449b83490bb2174c1408923146a27ac4a983db12be151c84388f8946b0a041a485d312be151c491809115e217645a18b63131b203437f836c850302441a48af10ba60a044f5892b0bb2174c2a3898d122e239c1ed851b17ba35e24c6c019168604dc49488e907b60ddc74488d0826f01f418784d9026d1ffe5b0809305fa1ffc41e446b8772)) (q (ReplayFast.packedGroup 6 0x396a3fdc92706923b043fd50c1833a283a852d3c5210f539c7f3860ca0ff0c44381506d89f224a449b848120fe2c0a4e6c8d11252120449789370a9e146c4e64ae3853a2b8a63fd1411ea62b8e45a88af147e0edc72989730a9e1ef23e9c92709f22b8c3e9855d0c6e1b842ca83a918fd2b8e27c8ae30fa5398e0be8e6298ff31fc6f84fe1a65a1d0a437cc3300223f0c836886f0dd20aac63180230042043c32e8fe109d541b627684f315a610b428a91ad0cba046416b86e905563f869ac85949f8700c49cd8743027e501c27684f315a610b432e84110abe16525afc11d0272055245dcae30f791feea1487fb06e21d0c45d8fc311a22d7c7df954c96bf4f5c45a88b7105a21c447f8b5f224d3f0e008939b01c603b42ae8c5d1e5e3de60078f558dd62d4e0b6859691770dc43a184ed09e610b428a8461022a396c2ae869f0dd600d40a48051014d1fee3fd914128520c8406b8b528ff71fec45d8f5389f237c25a9c4ed09ea37c445a882d11fe24a45a988d09e8b157427684f309ea17e46f88597116a05f43f090d69d831d2439f834913fa1a4c34a8af1070e04fc72d8c758e921cfc008870313fa1a4c578813f280e13b4279842d0822157c63a4e5b89da13cc21684111dba4f72722c48114a70c0c5294e0f85f223421a4c34912692bb64b484d715d90d26495892d0a8e249c1a490c31261239e89d8928869324d41a487490e7e115c4fe86950022391438182f506e2198c5788e0f061a325c473891b127a255caa389631296186c240914291cf325c99d88b5115e1fb443189291cb61204447829d171a239a707c3490e921cfc22b89fd0d2a39143318af1192e383c99d4e45a6f200d2707d141070e383c09f83fd09e5383e45a88b70f7a21c46a88481129228044a64d519276280449f434986922b9e573892c98f7430c3708c7a981f0a5c17c88ac9677383c49d436d86ee13e449588e90a8e452c0dc91491b321fac3f887ed14e6212c4618eb116750d26496836d1d3a0d225d3d1b7125d21be23582d705b235349db446b8096042c041436d925a0d24406834915a611ac8d684f50dfa135c1b68915124624648db904b123a18444378c0f11f921be90d8d5f001e0aac16b86eb257602f4437436d8692135c27a836d1256303c47f436d926e24ac49a846b15a646b41a486fd124e13d41b681d10259278614986e513c20b5a096c547056646dc825812d125e18446b38d5f2436230c00788570556429450b436d88d62b4c8d686fd09ae0db46a894690232020c1e88ba68fa723fc14b87d31269303e49389351be222d44168beb9c8a23423e9cdf1116a4b843de446b802224b427a870317d61c0426b891305ea11ac186892b0a8e249c49b893506ee45046f89429116a22bc3f087bd147e1fd42428fcd1a261cb418f832111fe435c3408ee90c3a1f4a235c927126e24ac23588e897d724b41a4c927126a24dc494915f1255036621d84330dbd00461a480d90022331428486f9095613b4253810b03e22684a77401181b20d240088beb0e8a330a5f5c34917d6174c00880d90e8a39c482689c9048a38d46204beb81b20d2400889ab0e8a1cfc13a86631d8217646078c41070e04fc76f84f5125a2fac49589271e833d044944beb929e25044ad83b915722fac5e44f41890232261ed847719113b0676085dc9dbf1d144d5871f0bf213ba484c9050c2624225cfcb9f1db93b0676080d9069200444d587450e7e09d46528c130032330c286850f070e44d409c813f1dba021c5ec86ff28392f665ec87049dbb002ca0b84f29d8303641a480110e8a14fc74b8c409d0b14344e48f25048e1c82008c0d9069200442eb8e85101a1be43eb94bc9d0b175ca5e85d30bae413460b8937125a34fe94e8e850a9e2b044618e4b1336547260bc63f19fd21663eb91f50e3a4b323ebce711df63c92008c01101b20d243eb88590bb23a7440684f513921bfc37c84d7126224ac49689371a7e249a42cc3490fae004474e880d09ea135c42c8d1c96af244447d8acd11c51f5e00883490fae17644969141182e362c48c8961127625241bb8b569b172b6449b4c1792ca25044ad8547182d1f5e3eb892c9a7f005c33585470772413c30887211d7606c455a8861149a127447f806511a133d649c8cf5273d34765a1891a982f253c97392dd2415216642c909293bf3b7c24b48598a8e2d0c8ab891511ce44dc46783b9159a1b9442c47d7869203642ee874b0022424c2a3939d13be2d0c27a8917263a426c1ed851b0fae31525c2c91111f6394c7a249dfa73a2d0c48b915d1229004606c8349170a277c1868c1719ae246c49e896b12ae252c9748377077211dc2408ab31186231c4168c6f106e212c24d83fb2a1e39a42a0805700223d5266bc1d114692e161a480d90a7e247c4b2895b13be151c60b8b84946b335c1598a3512c24bac49d8ddd129128d649b866b1a3a28d448b4d1d8cd6151c4cd88c310c64e7c2d388570772285c2bc823302b60a7461587bc99af14fc48f895b0a8e2e1260bc349061a036474e880d0a1a143c4e484d71e4a34fa5c2c53f1282205c4a7883525ce572a5abc4810f312d0628d8d1c963739f48384ad98cd624a451accf51571277e1a480d90a7e1772171c24723560b8c16a4559a53a2d5a29fc74b24e227248fc4451a3ee1c8a1a7c4770fb2) (ReplayFast.packedGroup 6 0x11dc50b8be307b20fec35c852103ae0ae2437c86f1261056e0ad8912899719ac2a3904f0c4e18a439688c31182215c2658a1682b721bc09888bb00221fec51a88db1262409c4958e9d168613d44e481d1044624b48a0866b0a8e266c4618857105a218c3de8ab5124e0ee450b857902b6189c5b98c2a968305b41584a35925a21bc09888bb0ff6236c00890271b9a24c45a0866b1336230c4318a3517ca24aa5a0c915122e2d0448c4ad99ef62b6449d92eb1bb9409e2ae863f0b2a42942cb4dcd925645044899047124e4cfc49488c309021ef42a3892c9a7f157467ac63f02ce165a46dc7fb126d22ee3fd801111b622ec5798311061e52f2674c957127a335e4b28f4112c522ee4968cd7002204c43fd886f11b622ec49b830f19ea33a40d18d3e99d313ac9e285990b3a1ba4329902699af04c443787fb19ae22ee3fd9141126e373449689290ff621bc49b929d1336230c8a08927090222ea46dccf51d3a21bc3fd88db19d2249246dc9290ff621bc8238937267e230c41b892709020a7489388db11b1449e0498e6899d3245c98e891f119e247428d8ce9172d373648d8917263a373276fcd8b0e4a04341b34d8b885e196a66bc93719ae34fa67accf51dbe04c438c89c90a1a004489381a51b15449e43787fb21bf244c49b929d1262249c4cd88c310ae435e4958ec3125d3dee4a58ad9129132264a38c8912f1376e7a0892e99eb04c44e48edf0e32143443787fb0022376c67a94bd0342362e2cb859d0abe0f1a67ad4bd06222bcc49b8913253a325c8a0899b118623043de88171b1633d26edc7fb1dbe04c438c89c90022376c7bd81a129793dee7bd85969dbf04c466181310022143428789c91dbe39c453c824515fe3dee2ce855f16513b7e3fd80111dbe2be483f94bc9b1712044a58d8b129132264b0895512d6394c6444cf5927a251ca238cf512753b7e098850d10de1fec0088ddb176a3c943908611192e249c4958559126e4a74827455992f215644b24ddb89ea376a5abcb5712c1376e64b87fb10de24c44958ddb126e4a7476f8915123a3d06309904e9dbf21bc94e89311336230c46088630f1a24b455d83d127a613cc1fe9033125d376e8a08913124e411c4948481100e223c4608829267e12644718065122134ee3a58c5d2135217e3a58e710c92217c38f855f139209141208ca3252e1b7a437c1310e9600444378c5d8a1a143c4e48a9b0e422e961208b9f8dbe34ec23d49ff89ba1c02437c74b19851fee09880110e8a1fec4ff89ab0e7e09d44378387027e3b7c27a850d0a1e27249f589a1255e17fc57f8931124e24b47a0892a90df04c43a28c410ff704c429f874513561cfc13a8387027e1fea42fcefb0c922bfa3fdc4571826330c2798e5b0a1a143c5cf8411153600341d293ff17490ede49b929d12260d244cd413190be0edc62e813086932f7c6e7413190be1fec18683b71bb627fc1a4954f0ff60edc6ed89ff0692217c186813112590d261db886f0691376e00883490ff6217c1db8ae32212244c187892d20aa24da3fdc85f076e24d43fd8c5d8dfa20323fdc7fb076e0d24008881b0aba31743758a0f1ef6376a3fdc3b706921fec86b94308ff70d2400887fb224e1d2486f512780220d243fd83b721be442639d873f08ae4e4286fc81b126940a6266855d0c6e1bac2cb80511bb705b4007481b9036249a437cc5d1d3a2ca46ed485f922624b40088349076e1c1c26b87032052217c3a88ae310de415600b89cd125e0ddc2a786751f9a230c82a88e890df24dc42fd029076e0d24008870709ae1c0c3a4885f10dd3dee029805114f63dea814c34900221c0c49390290ea21fec49a881b925a24dc27c8df1116e22bc45c8871147e212c72695bf125e14842a7867511fe244c51f872d10ee0de4241899510363994101841aa05324d41db834900221c0c3a489270e0e135c74e84f521ae244c8a094291be222d445b87e1111240a447f50d78022157462e86eb141e05b4158805300a229ec869c3ed146540a670782bd00ca35fa41fc489107d3c660ce90289d8310dc2ca4dab88ee1d8a46dcdab11b5373648e8dab8a36373263fc7eb11151fee6d587fa8fff24b4493892911a21ffc47449cd83460c3481481fd03f20a240e747fb8aba18dc2ca8597278a3aa21dbc935125a1fec1db89cd122a515448b8925123e146c5eb43b798fe1fec1a4801115c6273448b89250a360edc51193b0939b00441a48c7f0ff627344934ae38aba18dc2ca8597278a06940ce9194939b41b427c86e90aba157c2b08ae3139a1c4c007830f068a01bc16b4c7f8ff631fc76083490022249c78c855d20d931fe3fd8349002231fa760d455122e24946f8851b116a20dc9d84c7f92262d0c4938c7f1b57157431b85950b2e4f140d0819723291fee48989271d821fec056892909f224c41ed8bd708ee0a7428c851d21a6212445a85430e1e3ac475581510c5636aa869c481105a20dc43187bd176612fc2a885530072279c3ad85ab0cde26523fdc0110ff613745258ec1124e24c449488d111d2120423b83aea187414c49747fb9226249c1a480110ff602b48618f190aba24a427c8df1116a20b445c884b116e3f141d485951e5e03d44988be307b611dc28c851d0a8641f433783909e3350a478c93d6a1872bc44fe87490d2a1a4c39f8387027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24dc493851b1c96230c41b82a50a363b4a152c30f25c64f5442d893d054a250242dc481253a2e5442d84f9118225944b6854f13c1216e5ca851b09f22304828885aa73f0f0421b95a2a5d70ccc3768c4b0f3149de18789d89c931574320840929ce55246049415080249da56cc5d7061a46ca4ecc2a7205640b416b81a500f2009a3dcc2a70fae0d747348ad913b21c64286850f13921ee47ee902d01e22fdc37d8a83041251ec2ce49d986ba2b2453c86530caa03a48b28a831e22084c4ec838c95b3157431f87b9151b166c0f8859686670ccc4944a3d93920844a43945b0b43139c19f4333925a1bb43cc8a8d066628f4493893511fe16849708f3f1262199449745a18cc612042b789370a361a0433a8e511c9224bc2ae863701724e143c886070c1240f401a83a9106a047c9758fc5097600dc41485a11e4e0a644474a3d8cc6217c7348ad912f24a742ae863f14792b6673486630ade19943358a4f15b2157451ec6070c124f14108821913950cce4938a8d0dda1e6451e88b511864e7c49a84f9172a24dc79f892f25c20cca8ebd35318ab315401a4f3f8aba4e849a9852d0d3a3cfc206873b1412475c30753a19f363efc9b18034a73f39a45ca8936a7233c5410e4cd198ba404251ec927106e218c1cc83db2b96334451e85aa87330f741cc4d6587b635929c2c5d315c5457e29783850e7d39a63a28ccf9ce23bec8f64c558a5e1cfa546c92b125224b48af8931124e2a3449b8e510a36151c2408c5507ba0f7c7348cce9ff713ec0a7853c9cd320dc4318ffb1cd14de61ed8c3c951b24ac54686ed0f321d14848925f0c22457c4938929125a24c4497866522894246848871e951b23fc5468934a02f0e149b14a8d951a24aa7cdd017055e03c47cd536381de07bc79e4a8da2be249c49689310c4a2a3445a92a49e7b00bc297934519b92a36312854710ae20b45468579125213e479e5345881e270280bc69f042e405c2b4933f881e183a98bc52d1f7e103434e899d09e62b4c13d930f866e182a986cad304f5457e376879922be404e3a5901320214c2620686891ab228240075305855e202478a912300a9457e49a8929124e4c1449b892b22be24b2982c6ed0f324b868ee874908ae46e497052ad881a4ab43be52f7928e394c4bf8d7709f20a5489c52f5805e03bc27684f3085a350c5698515068204648b092eb0822003410e52eb881e086400752e18e924774938d3510e7d370e6e1894896772cec4a35255a78a5522927d3c9125540f627c8a4d14e640f47e2506d83463c645e84e7b8c7e059c69f904d0b351e663cc893297af27242764bd183fa07e413281ce9747138c4e4871929b511463a39271139211445d14ae38aba39ea3e9c5d315c51e66496891317a21f4c5eb86e11252411c3cc893697af41b447f8bd70e8a3a5c3eb8c9697af04c428b8929124e24d449884f917ad41b692788ff0a7e249c2a3892b0ba615148368934a49f04c4296852f0a9e4b342a2892f24aa00d25e8c92d17a2244a6dbd36f11d12f465e889269a77279c4db4bd18262145c69d49e1949a29cc4038bd113c12ff65fe8be29b6736dc6b34d3b92520a749b147d38fa624ca56cc9610c7e25ca437d38f11851f4e437924f125a244c3e98928954f18fc45d8fe70c111f4e97082b30fa62d0c370854f0a8e34ec56c85d7204e2a9c4b94ad992c22b644ad4d3b924e145c6d947d3a5c2151c15987d310be325c84985d91a751f4e1598b430bb20acc49587d312694b86297852d25c21d142a785470a8a00d4497892b0c7e1a7c99e873ca5c3249c28b8913125236ce49a86e1056613e46f88763116a20b441b8db309754b4636e8435886a1b5a966c5471255495692a8b7ca49f493c49652b992820a944a252af977a238a5bec74916f93d063328f40a52f0c4466a52638cca24fa927d24f1225495631b933ca49f21bc4948517052e4d8c493485f8ba6217a83fc74b0bb241fa91ac00b001a0ac2243c48707ba324224cc06709f61262908c629031a28523c0c67d0f01407e755901ea4171c9c99f51fba292504a8abc50922ad44f61f3913ca3ef15a4a3751f58616493a527c6af149d398646d8e60a3bf1a5c83451b78c524b423aec4530eb9011e7328046932f0a744cb51b1a6b648428d5d305094d468e8f693fe9a5734ac013516181e245828cfc38528f92a1e2b7930e8f930c0c3e445238a462a1a8aec4612b4d423e153908ea2af526c22550c98ace43228a5c1b923613c461538f109c470acc71150258aba4092743c52d1d0d45268fa87d69bef37dc6cd4e3f804a38fa8a1c4a529dd44f62b2941ea263003492a5127801a467a883c529234522b614b88ac87ff00841ff50178d3e4c5a527c59f149d3dee14b94b69e734fac83d4f1d828e4c22776c2a923f539861248f1c9b0f15ac6c34ddd8ac24bd2225c509094d105e20b844a9b9b0acc9b64be588c64ae21c9c41707252dce2ad8eec956b0cbca8c4a35826a441a46dc249202d05462408b510a76150c28e8150917718fc730486f826224ca3fdc547134919e633c81bd26450ae628d8cde817318dc05c403b8076081a0ebcf391be1056e9ec89328263244c09887fb117600440ad8d3f146a3a744e4886f11b6411c4938e9d09ea24b4495866b1336231c42588c51112230c4318c6f10ae088c2a38abb0772) (q (ReplayFast.packedGroup 6 0xab467d8701001e0c4404289f90a56055405284cf0736165453c871b0e3240724fcc4c9099a0e84417cf0109e5027601e809d054e357c56f86eb1ab220bc007916f01e2278453d852b006a3e7410b8bf720560d6420489f90c15027604e89268fff091c0d745a189924274275409d8b421c2c01e809d0dd215a42b5800f01e229ec83a87ff09ae2e6c29584c5006a015410b929301112e6e01e8e9d1a8631c23ffc0f114f613e426485170a5600d410b8bf7068a24dc6038e32813b168404e87ff28c52cde13481fa90b733c400747ff8e16216c308930d20f6145c3ff8936947b09241b74843849227e23ffcb7b1c2222ba2d0c03d126a16843b086e923a203c438a8a7b068245b463845a18ec216843754761a4be424238ac71d23da102482b45a1855a0abc007840f0b42268438c8f1a8b432b443b08c20813b249c38a803d15be0abc1568937125a13e42d0855d1c9224c4335800f081e11dc04e8c790a2a18440748a7b2a911c562d08934813b1574604809d09e11686724855d0c7e47b451e872487671684a434333878216520eac1d50e250ae628d95b2854b10342784137a13e337a04ec0e91e5d00f64948927026e1bb43cc92e10ffe0a9419981370a7e02743768799054e24b449a8481192e1c54187892b09f2561489d870f116a22bc42b882d147e3f146d28bb3076600f415c88fb11c6018c42142b9857224ba3ffc333026e22843ff892691431d2465747ff866604dc29f809d061a0a943768799054e1c5664b87150ffe24d427c870f116a215c4168bb300ae306c16c47ff8e2a1cc6ac289348e2b120464b896112be4bfc27c905117291a264978c29116a218c6db41998e2a257a09bc137124d05ae0cc895a826f1bb43cc8333013a0a9409b816b269e24acaa5892d174e3cfa0ccc957223a257a0b5c2a706ba1d143908723198e2724742823d17ee3f7209bc09d054a1cc409b86ed0f320ccc153835d033205ac49b41998012143c4e481991fb905ae152813706661bb43cc835d013a24ac0048c97054e2b243088cc71fba05f40b58cdb06e22e6c3444137813a0a9409b8731a69e2cec49a84f90e1e22bc51f87308ee30b4c1a04731926e146c7194137813a0a94376879906660a9c1ae92b917a61cc409b80e91fba322c0d48cdb048e0dc456484f5124e1dc44488057176620a451f8a1b0d1225ac4bc897326de23ea344c51b0d111dc618787fe8e63027415292b90ada1bb43cc833306ba325c15392f102fa067c4e48ac91d06184428b8d611a8e24dc66d929d06e21cc454288c310a620dc2bd8e0a8d134a743984137854e423c1a080250042322c7a3409d8dda1e64199813708f24b8404e4479854e15ac10c8c89251a1a2401a80ef06822cdc815409d86661bb43cc82a7257223544f08d61026e1bb43cc8333054e0a9429f92b9013a235463291d513c2145c078838d006a11e478a833d08b213d446d828d068a1b6c36c89270df6228444880570ee22eca632c9e1054e20240a3880b068a319402b911893c303c46388d2b09e5027619981370dda1e641538f0d11aa03c404e8d61042e13cc2049164813b1bb43cc8333054e0a9409b853f25722354078830d013a0e3423c9167067a13d428b8345124e278492c805721c527862a282d300aa022c2408e03106a2784450c9691142257a04ec6ed0f320ccc153813711aa03c418685d90e0e027426e5119a0ae13d449390e3976620b445a9408813b01bc04e805499131a2c10b928c826f0a943768799066604dc64493171afd375679e80349aff3e6c80b803499131d1474b4137854a1bb43cc8333054e4ae42a285690ad620bc3a8800f167603c409b9203126a2bb427c8c891afe31c45478d6110120e326bfc0f1054e40ac168840900aa35f42794c8989024964816805708122ecc27988290a2e28fc5748e33255d2bb664581a9048a2fda09bcb3b061a1c1426e8aed09f2322409b911912ad20be1ae882f21c6003a59dcb3b12792bb6576895e9a57102481549f98cc209ec4fc485b881e302422094e7282a4492417c9c91592191469542a58dda1e6415292e1054a1bb43cc83330f72216c95c855f0ac24a846ea91c125d647042b082a724b20b5402b806f06b228a428b9329090213e45d98829105e2ba44448bbd1afd4a869508926a5d70c3c99a802515a6415c4eb845f08214a8695c85610dda1e6419982a510b61ee48e081a50dda1e6415380f11452423c28b834505a601540458e03106a20e45398865287e4a8438952b98dda1e6468083329c27008c7094f3f92ee302c4b84e13804219726ead2b91279216e3dc8f3e88571574153819d1c250a96376879906661ee415392eb054a174c2158dd510b615848e080f1266a3c5432681a515a60d648c0942308f14cd61538a2901e235f484782d100a9216e15393b110b600340ce8a110046510c1ad80e922ca2a3c109838d0062104499a485ba762216c9cf53b180420694508539fa056009c074908e9bab10ac15285d309ba1c1a42dc64b10b510ae49382a50dda1e6419992770c96174c1878f1925d61ee42408dd512d625fc4b984f90a9e2784430842b0b3a068ca7e88fa9bab0a943768799066649dc32585d3061e3c64975885b0a8a3754496505193c223026eac51b1baa24ba42dc595085710ac9cf42a5a5d61bb43cc83330f72) (ReplayFast.packedGroup 6 0xa9c6ac8d5f0dd6278400746a581aa1a9404246b9925e46a449546a5925a249c01e85d9013a0fcc49a84f90d4a230c416892b17d623fa352c92b11fe34548248beb217618c4416872f158a14e475645ad855a36ea2bec1ad17a10fce3a58cd081ab24dc496803d010a176404e885f002e27340e980d5017a230c46088c7105a1f84539884b0afa145c431882d07e515f617a885f1d3a13d4493893511a223fc387829500ca18445f3849d02fa0ea465140bd810a00f40e980bc89971324266909d105d074e2ae93850c6e4f143c88c7d26d213ca06ac08510be00f406a85d9013a005c4e680bd1186231c41688631096074c74e851707e711b4ade83f288db552c49341d3ab7a13d41f985210a3e249c468892f03a623fa1f9c53d0a76249c468892f11fe11b45a8814d0a9e01948e4849d07e616b205ec0bd26c1074e5a891c9264502f628b808510be00f474e8ad31a86074c1b891672382338437584d1017a0ab400784f3073603a4117c6590b29074e7e6892e81ab33542ec809d002e15749c2863715be4f143c882ad0c0e073c044c6c703f5021649b808901aa021409885171af2230c46288c710ae22244258931125a19ac265891306ee24ac8578e2d0a8e11dc1f08be3142e08bc12884fb03a633da06ac9371262021409885171af2230c04488c5111252f4431892d0cd603542be904d0d72249c5c4861119fe206a06ac085011204c428b8d79125a0354335803d118a2224a5e852709861bf43eb892717121844352881ba18651d2352cd5f0aba495440d457d8afa1c0206ac0d5007a021404481310a2e35e446194bd1bae218c352904d0d721d4438284c3103651d44979053124d206e2ae88510ff11ae68268c1727d11a96381857d8ea234fc9f444cba8b224ec52290ae81ab24dc04480850262145c01e80d50bba132c2acc30f15e5132e6bc88c310ae249c84983b91686347489b8a3081ab021404481310a2e35e44628889003235ec01e84d7071214ac2658afb061e1d44383904d1866305c42c85590d4a4a7423b86b30d72184413c872520e20d941b1843d02a6503c06a92bb01a5132e04280890262145c6bc88c3118e212c4318019007a149c65a892717c615f426584f917c1132e5f184f509ae132c31f90270df61c7a2becb432061132e23b8be309ea15040a580d501a6529404f91c1010e1bac01181170562367c5aa43979b9e244a04ec31115e5022604281310a2e00f404484cb002e206c2be8089007a021409885170996005c40d886716761d4471988c31182215c416886314e624ac04e8d5f061a1c1438184c3072e23944b443978772151c50b8ccb02fa214400782ab05aa0b646a6811700ae009c24e8ebb072e54fa40dc7510bae392466a893705ea24d4719881b118623042ae87e114e637c447f9455143a306495244cb8ea2135c94b8afb099615f64b5897912fe2d8c4b04089810a04c428b857d163630ac6a3808896372c6c6ed4e498bae0c348364ddb83a224c449b892721f2231c42588c511124a7449688d11ff624bc23b8e2b07c247f4117825119ed30ae0428b1b0262074428b8ddb126e249c4968931056619ac49585471226359c1bb8db3209e230c857862910ae06ec6158a16813b24ac498892d013a244a58dc5d7204d15f604281311af6145c01e84d706222bcc7a68cfb21be07446ed82b31abe15f44b5894712f225842a38b1b1092215c6378ccb187a0f44267885126152c6e23b8be30a8213d40a58b1b13421c6c03c9302963707c458d457d9226249c49689311ca224ac6b38377077211dc8cd8cbd0a8e230c0dd86291b66215c615857c9bb724dc265c913124e24b4498892b013b23fc1bb84ca810b02740428dda9c2300f49bb8e9c9bb7249c4968931218624d2670cf0123820294375802f028633826dbc21d067d335e279913f09d9219e59d8c9726ce05ac433929d19ad33a664b8ce8811302244a34d47992e4a7449589271bb624c2234c4eb08d2143423f4c89a7c22e62042c085124d319628b8c1a810b02740428c9701124a743e44c299392139438e820906812426392843d23d91f264988ddb12551ee6484890a8113325c4b5896112f23d044b940858f9202142b0855f0dd21ee404e803d09ae003c044850d0a1e272459491ed14f239c45fb86f904721672044c0f113ae415c29384c508220154011808893f306842ce47c9810a15842af809d007a003c07887c90a2e30a401e809d010a157c2b0800f01e21f24293852b006a145c3dc85d719f61c0417a831118ca415c7f789f898cb272438e820917ed27e682b8c950b3a05f449b95bf118627e45cdc29511fd27e63f083aa8f9313242668ba906c311742794085924e00f437582af055a0a4c3dc809d173627e426b808518ca14ac0aa87c914f2143c1b047c98a2e34f437c859702fa1f22632ce9d0a1a468c73886f91bd64d641e384f307364f4a3e4cc1b122225ac47d88e303721f224fcc03d013a2e6c3dc86eb055a0abc4fc8517185324dc60dc92d11d24be449745b38b661c94604c40523d927e600784c9099a27e41cd83a1014237ac27584f30a1a143c8d18ced02a639c437d927e973700f437582af0f72175c5cd84d7010a461c5d38e9d0a5605546038a7906c30d8480e4c078b2a1c941e091ec974f143c4e48a791a312e6e2eb86eb055e))) (q (q (ReplayFast.packedGroup 6 0x31ec4934d1d807a05ae0b58cff9fae00d2665c5c10b7a09cc3554bd997b20fac1d084ea97b303443b88751007a518c74186eb09da00841538f3701de4a24676803519fa00648938ccb21e62f6267ec5d1038a1702675d22f06d5034601e80d119cf158c63e850d19a3309c77f4c7d807a275c77f4a4593920ecc1d384e713e62da2068c0d107661bac3b88c7d052614348f68a4519a13386333893e970b25842a48b8499a3249c49488e911fe24ac4988ecb125d31762df81c702e256a2068cc7d0ee200644eb803d0dd6330c2768c5d054e1be407492890df6021c0688ccb8746249a1d9c50d23da272428789a104220eca5e2c927125224dc47f88d10a362f1262ec6eb09d613b462e918698fb00f463e85631dfe309c28689d698fb00f42e8877118fa143c37582ad055e003c6108ccb13920e8427385bd13e61aaa665c03d0ba227040e285bf0cc632d649387c9925624bc2a487c8984326846104c7d8ba2275c50284eb09da31761d080ef180f170488985bc940b0fac502800e8ee300f42ad85c9180e4b6437582af001e48c42e085bd0ee2449c0e28461081e1aaa603c03d0b92156c603875118ba00cc60c8c65007a17243818a2b09ba13ac18792971a86410262ecc070ea2459c615c03d0b921c0c515855b09ba0c3c94b8c2b001a37ac37583c1186530ae2ad83eb1856283a603c03d0b92156c6038c1918ca00cc60b8c5d09d53196230845d0b79317628691ed208130662df84650b81294e52991e70b29301e01e85c91832301c01e85c90ab614344e486eb03a630ce1e39387224d301e2ad89d709da03a453c85970b2a301c9c38c2b8f76170260cc03d0b92305e2ad9131174e275c0078e830caa301a601c4f301e20cd47f447758eea23825f3c23d17ed2f86153902b1daa19725d6cf2d0f0517be2a785ee96c7101421e4b57a58203525aac7ed111623fa59dc8371675105620a893696a3230c41b95d496773b4c4944b1b958e003a579ce1314792b1e1578ac694a716646f5884d14a52b3614781cf032e33ac7f681fc958725244ab94fd11dd294e156833a948b0a9c547833b01d203c46458fdc9463339c39749e192a625144af890f11f2391447049cd924e24b449491451255272e12381ac938700346f5494b93ae084c1048e83001d23960e989c30b2923666e1894a90f70a54876477591b223743ba88d6882b493c49643ffa53a105439641d38b32091c2ca416b826203bc8b381ef001d04c60178031268902f61888cfa807b00f40428529017a1d2488440bd807a0214294813107fe02f40e99317192e05ac9a78927125a412c4bb8f4112e102f601e80850a5204c41ff885f1d3a074c01a83831f3633649a78c9702d6198c1378ce91fe61454216877107a216944308863110e03743ec80bd1289217e01889dd070a4d8c9cd485980624bd20b5c16b12750ffe294874513561d8439f915f223e2834230877083a700f40428529026239a496c8e9d15a6216442f81d310ce37520e9c03d010a14a40988e691d3a2b4c42f836d043a0ffc8e081d31a862fda433cadf1f7e0cd453d485f9cd214a41c18f9b22ce0db48e083fe90b300f4042852902624b6473485d7013a132c00b885910be00cc0e7828f0dfa41a423084650ee1217e29480350706336439f911304d2416a42cd2d900623cf47e1481b920e2444487915512091f5e01180210cc11f4e601870e8ee725a447c81b926351a9614a8b5687ff4b6437582a7034e165c82689ca86db10ec32e412d921e0a5448790eb11c102f64af89770a8e413a042c0bd0262145c042803d07fe14fc096836d0ba61f4c2ac86a512591b7e5ef8d788d4b244c49b85d320a90db600c8937125a0db426b830f1af2231c42588c3105a24d449384f9125614f41dc814b24b612721b6c927126a244c46888e905fa0db2096c08507fe14fc01e80bd0262145c2ec86c7061a005c83689371af204b49ae88c0825b249c00b906d1af2230c42b8d5f17a2067c0be86a5125a35e44608a7303a213e4489892b0e260d1409646a592d239b44af43ff807a02f409885270a2e0214352874b07fe1b7c62e85d929791b7e391871f196e2a6c08684f1272e1042363c5d901391a9649b89351af22304262ca73171d0ffe01e80bd026214ac29380850e96426c4e484e307fe00d206ac87b0681033e2b4840f26d21a2c7cf40bd926e021480980d5019e02f415386eb126a13145d6456d8dbe1b54134828c898b31940e9c5610abe384400740d5807a02f415380852026074c2d68d590d8e149c2958935124e24b4495800f006a412c8ea82170c222fdc695860a817b24dc06a84c5124e033c042892d11d224bc1d185d3268602f2262c0d5019e00f426b892d11d224bc47f86750a9e0a5417b81b9171a306c43485170fe633f426643f38a1e2a6a1d1c8d111d224ac47f8295159904964a288e11586243c4af88f90dca294a06ac08501aa00f40e980cf06360e8c49384f9125a23a449588ff031604921d1c94512be0ee43b940d58e961d82067c937010a17641f980d5007a1a941538a4b061a027437584c5019e32c40cf8195273e15b401183a50746020c16b8345126a1dc428b87912b8222ba3c8c7130e224c0430d92da8ee34f4c27944c5802e0a9c6af8d5917a21b1c293852b098a0a9c007803501e2015410b87708d8f) (ReplayFast.packedGroup 6 0x3c58dc26b158d210e745826f163520260178ed28d732cac01a45b381a200f42d985cd202620cc35c800d055a2cac01a80ef028e20240f78d011a86309c5ce46b9807a03442d985cd1066404c68086b90d0a34e445183d1251e03a4421852b1e5a003c20786070c2224dc49389351a0624a2421ce111d3a00d235cc03d0b66340480980d1108600bc0778f2d001e1ae41d0841f15a6350c10e8f568d7300f406885b3108600bc07781470a56404c2e68d011066145c2de85c11a56198c0e484f107fa387c62c8ddb0e562304539878d126a1ae46a848438b9a20cc7088843001e00d47228ac690871734419800b1da920ce23184670b7916ce01e9307007a210c6788e3901a2145c68085b3005e14ac0778147001e3aec355883326ea17442e483d10742107c27a850d23da3d5c0ff8d41128e2e144b94ebb87662a2a419c84301a238e42d9852b007a33c4007802f0a2e1aac66585bf07a20e840e4841f174e13d428691ed1eae07fc6a089551ca620cc4bc4d419c9624ac46188c118de20dc3c68c2b1f223346668893e9857253c99084ba8b6700f40688cf11daa003c01a8535246244f494f85b313e60cfc4e48c2b23d916ce01e8cf109ca13a42d983a7155b10e45564c2b880a13c2421c03d260e00f46808e3901a230ac2e48d41108600d40778f2d001e103c20f930d0c0e07c42da885090873f5c34d82170c1e13a4207884316ad3506068803d185617242e88d010a2e24ac49389371a82392a736c9351cda1c42615ce3901a200f43a88ebb0dd60abc76a852b18553b5629a9231180d3aee71c80d1007a3aec76a8535180e38448b792309dab3aec68080d101de3cb4007840f083e13d42958517124e3b541e88929090212ec4958835149a0ee424b4f2d828a051c9824ed5881e2144a00841e9d7738e4068803d19963aec0178d611c8a384456392309d77340471c80d10a2e00d429580ef028e376c72588c114e63aec769d1871d974e441a14ebba69e0e848f58fb9083d3a7634d82170c1e2b1c7144e8584d209942df4e6d916a22bc42b8a3f1c96251c4bc89731d862582722c26b04de16fa71cc0d1007a00ccac9846308ce16f42e890da9c5b2554488888b11c535061dc957a99c333844a04b6981de335a451c2110c7a182242cce3912c105ae007840f1145034601e816b202603442b385631dfe03c44eb81af09e62b4c019840310b106be07881af13ad034601e816b0b9a03445b48b2b262200f40b585cd16d20ab48098e2d01a131f66a184ec984f008c6a04b69807a05ac2e68b690d1e31942de84f307ca567a5b4c16b2026034401e85cd1c22050c0778c2706e234045b4940709e613b414982af09ea003c1d085bd224e17045308663124e316463e8ddb922225cc4b0854925ed31f639689291256230c46084810f7a15c49a04c598b9a2c742ca81e10d7e1c0a613d013007a1734956803d1bb638425d5cad310b3145410e811b17ed05ae0b5803300620e3406847ff8c2623d20b5c03d02d6158c62c8c7d01e206be7fa8c2682d705ac01e8e450b92174442c87ff055a003401e8d0116d24d540d7802515a62eaa3ffc03d1c8a17242e8885902d60ab401e8d0116d200d49aa87ff1fad39160688859055a05ac01e8e2d96d238426ebcebf126d2da668092f490b303449b9803d01a221647168d7509e613b421684110742375c5b44e2d807a17240b580d11c5a03c419b800f20f64c344da4e2d807a17240b580d109e613b4216840f261a145499e811922c2003a42cc16b01a200f47088ddb199603bc680885909e60e848c34ddb81de376a708cc07155628342df4ddb9a0213b42798d43085a103c28a800f02320abc673c0d522c105ae01e8ce701a200f4983816a9aeb09d43554c218a9217b46ba872c82d733c40b586eb066a13b4279850f1842003c1d08b6904ea375e13885c498433084007416b801e1bac6a383350a1e13cc61083a11995034601e80d10b9a404c8b38dd71dfe2c24983816a9baf03448099167007a173477f8dd70d1e16f41f2918a833306644a44dd7807a17340b5800d055a2cac01a80ef068605c487b4dd5823613b26e1c0a702ae05220b5d01322ce00f42e6816b001e351c69583a1138213cc34880e90b7e1454132843b08661b626a3c4eb09da03bc60383a1001d05ae8b3816b1a4a003c0748a5a9a57404c569803d0b9a17042de8691222608740778d01036533464b68c3d12b132161f2899898b33bfc01e4bcf855a29164f8803c8ee325344b893011909034601e877101a2370c5229167261a449477f8c591a6a2f3a62cc03d01a229148b38eff0ee244946e1930d02d62f3e8828ad3001e48c41d3842d0a2a3fcc94f821c948b00f40688dc30ee214348f68a4507d2134462c8eff1a5529162868a450ac63342522c9c90a1a0ecc3758c27055a461c6a39231179e29146654dc393ae13b477f8d478dd60ab491893d281a300f406886e90aca159c00780f122ce275c78a89c89a3b24ac4978613126103460688771007a347469591671a8e0f94aca4dbba30e27c26a3c7711a5600cc0189463164244941d34d2b807a00cc018850d079e1bac15682af230e4ebc1f28b2108d13476068946317b300cc0188b2109d5034601e80d122ce3bfc3b880d117b24c3427a8d1d269e4d9c8f5870f11e222bc51f8e4b25ce)) (q (ReplayFast.packedGroup 6 0x1306543887501220c345da870519aa0044296852f07e21304620d54d0e7921d604888750ec24e8457dcafb1e3a1cea57dc69d26a521d6048950710ea2fc400881e901221ce457d4bf18e021c0c5e9c4d906252bee57d84d90e0217748269025094d2bee66288ff126a0c4c38185dd209a4094257914d00ae184448988d111d20bf44564875950e024443a9506950f14a44f54875a65a02446af83f1150e157443a87f8950f07a404885dd0e02130439d8f390d3e52341c3913522fa50bc09f84a123ed13066af852f0e720e1c13684c1150e2bc671d83ad0c152a1e42888cb87ee003a260d1c309c62254250860b0dd2091c9be41e98122115c3438af10a5e07a42ec918f25a107a6970809103d21a1c39e8a8708ae130413682671b4e18f469291c3075a2c9c25384d9228224b49668676875b38ec821860e8123024401880330a5a115c39f873b141a1184a3883ad1806232a560c4d91e99232ea1a934f1e590eb6048852d08ae3102048c3ad01221aa439d873d0a5e4d4c1c34091a5c22a1c46584d9190e18d41d691b901212a1e9c98dfa91974b841d684c11196228462a88ed870e1ce409f84f3272e335a465c3ad0982232c2e98703062631541c3873918e9232e1d684c10cc618d464b8935006a14bc39f940722fa13d4543838e898327f439e852f070d0eb61268dc70c6a32ac34a8b7d13fa41a4133851725a2174c2ec89350982136457d91ab09ea141c23d92250c2224b464b8df1116a22e442b883710c63cfc4258929075a2b0a260cdc719561a548348b7d04ce4b442ec85d3192e27f428b84c10dd60a4c33bc92d11a224a473688e8898318d42ec85d3126a09345e98f3d119623b427a850708f648943088c97071e22d445c8857106e218c425892915862a1c49683ad8af20eb41ed892f156e2d3433b90bf0912130429e875f02461e3a543cac1116923b625384af294a1bfc1d2800f082235346a948cb97a618d449a8f4109ea141c23d92250c22325c6f888b51172215c41b886310962b0c47f892d150e2fc465688ed1b1e232a7a0c4af294a02041d294049e7f325c560cac112593cf682181f09b8f371c39d873d20d20e0c6628f3d09b21c1457d8f3f05ea450447f8057228624d425384f52a16075279ec383198a3d02796c9311e5a24ba6e3c2750e7e14a479e84d91b8e3e7e78f844a9b8f136479f80710e0a015c17a8afb0e023d347cf86eb07e2177482684a709c6371c00782ad02da23fc2cd8913126a18444564f9fa382177279fc70100c212b479f8e9c9f0b175c724920f05613cf613a826f1e7a3e147c8c50924f61c8c78f92329e7b1cfc2948517158e3cf23dfc7bf095d3cf66628f3c9f0b1cfc7a3c5291e83145c79e4f3f8e0241342564f3da6523cde498892f0c2a3cb64968c0b12513b4e2968aae9d770f6c4d18d8f0cde19b441a883714e6212475588809d3b195c0f84e6d87b606e417e80931f0a2dda71cc69b201138261f58c069b6f283c6f581a7004a0f1a6c4c66721b225326bacc650742301a556c03d155a07c263ec40f22652eae5d58914984324bc4958e4318412eae98e8919123a0ee49414b3b8c2216549a749e18d36183a0d9c4f309d6043c9e1406f807a1a94037852f070a457c6718745260e066607783850a5e00bc76582a709da31f45698db680df1a94037874923ba4c52037c6a5007a2eac28b85290a5a06cc2e885c914b2278400582af01e200d457680d507063e6c8f883450e8a1bec42182d900ae01bc493934f033224d459d892e94b3003401a83eb0d4636224f0c6a5175614a4055803d0366174400c85c90a5a145c01a83831f36003c8f885650e8a1be437d8d01264a29644f0892f124e35469b2892a83671a945d5852d0a5200f462e81b3001600d4351838319db2b1c1358c7387d6170a59dcb6d167622d262ec567055a00d49a986a318b906ce3528bab0a5a00f40d98745179f00d41c191f083671a945d58529015614b401e80350d460e0c0078d550e7a15941d085bf1c8a34040e2801903662f3c63941b3836613c25e7c0e919da033409d8d50975700f45d58bcf260e00f42e48bab1dfe2eac01e86a51a8200d4352803d0d42003c64289ab22492eae01e86a51a82002407889d7006a13cc350840d080626ac5d54d418706460a5e7cbcf1a81354637e80ca819b03a46768153019931ce26e8c729a831a9401e8eff1a07003c65a8e11230600d265ac6a107ca16f2352c03d01a216cc2b285670ac61a94077814710112c6e46d86d88d4b1a94809803d0b9a16cc2b185670aca1ba40688eff01e22e1401986911ac203544218cb50b862aac58d4cb5898e130c02a82d10e0d210e6138d431c111a9601e88430b663bfc07885630ace1ba40688b851ac203541a2803d0b66156c77f85b10ba2158c06885171a060d748f6835f1a56415c4fb86f9099e027c65a89470d4a244265ace43196934ae4e48d429a074d3c7364c2993ee415a421c03d0b66156c2b185670aca1ba42a280d10a2e210c1e88463001e00d429a80f1098e130c06a80550e021c1c1a2805705a21d4461482f520ae0ff449b8e4b118634ac6818e729a57392c4618c6f19a223043c685ed0f72340e3f09072908700f42d985630ace159437480d1108600cc62cc00f01e22e161c68eca9087210c5558d750b85210e42180350b86) (ReplayFast.packedGroup 6 0x257c487945f17c615245f988468b7722d445c87e110960af470d434f894e13948e184ad00720d3c2e8830d0e0248dc39b905e869f0c4c164835901aa46ea167c52f0a5a00e437e82a3a41a26a20d5c2a727e60d6411c8340816f00e405b81ab0ab6172453583c30dd6127c9378053001e05cc60c93870b8106ae05b8039131a38ec15184d9093e128c20f81ab09d614b49c382cf0e06331474e42cf931a210452c85170e8a1be4399934f180e170c37481b1112221220d5c0b71c7600e44c682a3093e4c1c9ef899d270e06aa151c7050e0e1d1474e41ab80724c1c71d849f20ae46ec3518383001e541437c8d54816f00e44c682a3016e156c2e481d30b2a1c0c8e18745095e197421794a4816f0a8c01c898d016e005c0d58a1b069e17447cc870313d61d14017934f12620a3c57d86630b761bac49a8b3709ea12bc2768005059e07f413c892b0d6a22143ec892e966f3c4c1c74afb8e8604fc66b84f310eb0e846aa4813805e1d0c09f8cd709e600342b283a126e90d3e01c898d03560a8c409917d0e7e1d0c3a28663269e24c449a892b069e24ba409c2a30072263405b84f50a124d3c4988875122624a449a892b125e2344474838f053a152423b8013227222d425a8812950f0fac2de49eb807227ac50dc6a11fc127ae01a86a323061cec13886f90b8638444d1c56507d526363a48db88357145c0d5844b094e13d44c4c93110eb24d45fe838e835700e405b852d0a5e210452c8517054606ac59388931ae246ec00788750e8a49ea43ac0390aca1a8c9a789890df247c413885c5074221d24c4d34f0aca35d443ac4f109ea24c47a18934835700e4296852f14b2145c0d5880f001600d41f58875198a47c41b4934f0cae485c49a91c3095e015c48988d1181e23fa43ac0390d461d1437c934f0b8606c4424c913125224d446888ff1f9e0be425c480f8562116e00785650dd50a8e01c93070546156c2e48a6b0dd634040e9870309b20abc6f591c314ba1ccc9208e8d0a5e071401a42a3854614b4297955d016e0a8c42480390a5a14bc4209307101e35f4297852d0072116c15780f1006a015406a86a3070601d439e8f151f49116e01c9307035614bc28b91bb070647c400787450df215946ba8e451d0a116c3c984ae88b7195c9a784f52386092c1a289350e2e116c45c48498e0a129c39b8d2d055e0a9c91b48418ba23e643818733006a071406d87a38b8615945f242a380720a8c3b6c68d13f90a8e05b801705461e8c01c93070eda203e680889315311db601c930714ba21043a2880f0e8a195c01081ab0eda2a64a1d476d9a821d0c350876d0069210601c88399a82204676991d68f4700e46a085d10e061d143a4828f0386203c00787a30aca32d42858d46901f002c15780f119ba02a44eb84a100a91e8e00785651a060e143b6c0ef1b850a8e05b80391d6e3e6438382a31a021cd64498efe8547129c27a844b0072167c91b82af0dd624c449a85451c0e23fc3b688e8816f00e42cf84d902aa3adc7cc87070896129c27a89351262381c048c92f11fe23a42a4876c807302443a28935007202dc29480910e8a1d2442f87a31e16134c26585a1213a0a8c27a87352382467c66c866312623b9c49747a39f361ce62d6818100691cd69a7892d126224bc23b866518f10ebe1cd948c8703136405e422190aa29cc77784f5190502de01c80910e921d1479b85ad27421cdc39a80b726a50606296869d016f103464e84f30ad2567a01cc0b713d60ebc05b801109b21c1c18880910e921d140aa88ff126a0bd48a08221125a24c4489892911d250a41ed84771e6e1574375898d07520fd4408880f14e62a8450d914b1d6a0aec15e8b77007206042a8875684430e04498892d1256088447443af816e27ac0488745126a02dc00880910e92005c4988913053a11dc39c892b075e392441c88ff28521d0c7078663199a1854497855d1f7e1a7c7a286eb0f4600d21d7c92911a224b447486770dc20eba39cc0910e9224c44968913053a24a44688017016e151c31286771d76268c28e85190cc619bc3c587431d6a0dc439c8b55116920e69968839027e36840d088410aba190c2cb4841827e501c66b855f03a520e699683871556179c13386fd03ee06846d091c327111e8e2ae80e301da3cbc5a982b08ec700d48898b368e73004418685e7005e04fc1478da11d12073a2f3d32d070e2aac88b40b781221d243a285170a5a14bc39980b709b2055449a893111fe244c23b876309ea129c2559563073a01c403d91431c76003c79794b282ab136481c807d061e393c26c830f131207c438340b7812214a428b87490e8a055439c855d002e24b4498891311a224a449a847707b6363c41a8839106e2c2c4248d6507ea0fe42a088e9075202dc72485e68e7324b4498891311a224a462a893489831e8c42044b9916a29cc41b84b91b1d07a671d84f082ab02443a287491e8d02460aa80910ec24e8457d809082ab07a40488cc50982055439f873b0022198c34f8701070e04fc27984ed126a17fc285849f11ca24c4489892b285211dc3128ccc82ab0244296852f188221d4560852f02aa33142608369002e024439c8387150e09b4133855d0dd62254304860f1f0a3cbc274804d02392a1e66289350a2e2a1c0f4892d1262244c468892918ab24ac2a386251d75)))) (q (q (ReplayFast.packedGroup 6 0x1b441b547bb816e1eec01c852d0bc6195ca4c81f107d60e849334b55a79625ea59bc9352476244a3ddc52d0a5e296405b803922ae1bac15194990bc61b3c00786d1809a014c3df46cf80160f0c51c82b085472f941cd83a1294a3d7a05bc0b700720a8c59b868d0b8e173c3688d411f76315c39d83850d9607c43dd84f52386141c53b8b550ace1b3c273800f179e0eb6ac583ac979f01dc0d546cf8b621b3ca3f4b55966e1a3436882a31f760e146a085cf006a2d5422e940c96ab2cdc36882a329123eea53bc565190a00d23ddc4eb09da275c074832b066e2c8401a800f08ba100c91580270f764822368c2a3166e14b42978a590da2470c2718a7723760e0c82f800e94ef1a342b28f1d237629dc10482870d9609dc0f885b7074d1b46297852d14b20a8c59b86d12376479401c8cab001e1b2c15780f120ae07c406a84111472309a368cb3723ca0a8c2e785c70d1a00e478e91bb14ee1b4436581f114721594375829316a613a41d085c504d6210419f8849068a366c377956f1dd6227c487917712092d4e2b283a709e216dc19c8276966f00e459b8d4116a6156c96c8b550a12323c3508811807220425e0c75522bd2d5637582af1a8213b474689f496a72cdc1518b5303e238ec5e0865696a700e459b8d4116a62d542848c8f0d4227d466b4b55966e275caca4b53966e350401c8565190a00d48af80ef0b7613b259bd1bb166e156c37582af007214bc2968a591af60e0c8f8800f0b760f0c25784a709be01ec3aa890994f21c946048908966f14b415180390bc62cdc9c38f3d25f92cde8dd80390a5e14b452c838323e216ec59b800f01e21efc83184a6966f00e41c191f10b760a8c2f181c50d4635ec2b29499074213c43aa86eb12120ce43088277153309e449986ef114a22245c389308b7714243aa42a38546262471d880f0a5a14bc2dd86b9270e1a346038d55208a003c07891969313156c42dc3c325b2216a407cd41291a38ec40745bb854614b42978e1f18ba4e1c60385650ab616ecad142a3854635044c4868d0e860e1401a8a0515322c6e27589d713d52a6601a91c3260e29aa1d6c96f12ba25ec47b88490a92320c1d688b494d7003c07884f308aa11742e181c905161b641248be6940b159465a4989854635044c4850909da13ac4eb80ef006a27ae63285671d192626151898893834d3c4d4c9751ec225ea4c4c039191e1a846a088118eaa475a151c0390a5a14bc62e87a305461a344d480350e8e1cdc4088730916711ec36c4731947212bc25384df00e2003c2b2900b10821cc4495484992de257430d897a908324cc495892f11fe3d6c4744811a386141c2728209050e11ec58d833e8f4714bc29680390ab6074c2cc8c072172069c8dd8a0b0593071492042a385920a8c22542c980720b22151c03909be0b242848a390a1214b42978c5d007212bc03882a31af61ccc01a800f0aca35d42df8909038a18449698933125624bc47492d711fd0ebe5f4895c875b215c54b857b1b3a062c48642c98a5a14bc3aa8bce812349bc25340398072167c048852914263c2c1f483e7222a1d143a482c90702158c34b89cf19c640141c58aab1c22036c49a89311226381c47488b311fd0e068d0841119ae008c89642c9807214a478583e707d24c1c16482cf835e003a048c0390122158c34b82c9070214b429782cf006a4e1c94f8dc9075a18221c0c6970ac6338c50d8f3907d634442de90c904e24dd2167c091059200e44e786970ac614b4297889514b212bca52804d1c510b2601c80b7939e16b47cd82af0302003c8dd9344812300e405b80910ab6172437582c9059e0f0c1a78a1b19ae4e1c70480530b8200bc50290dc869f14b42978e08859f074c2cc91c3058e05b4257804d05610b2601c855b0dd617249838e691a020abc00783c303a616642ca8deb238607841c084af1f4e384c040409180720b3c16482cf012202dc01c87d9069e0ebca46800b001a15943759127061a0ac21a7c0b701221f641678e3b007214b429793870b76558c37e80350d460d3a167c039059e3ed40488e3b016e00e43ec87a31a825234407c565196a27023d1c0b701221f6401c93071c7614b429793870b76415c3d147d98df607c478f86568f472a6460345bb8a0e1424822865703e2301a167c039016e1bf4148ced322be2f3a048c03901220a44164c7490b9a1a341a78c868523024405b8039059e112c25384ad0cae470c1648155062201c41b4880f13e205dc0b6824b052200cc0178a5885930b3c2568091016e00e42dd8a1b059248dc002800b19ad0b26164871780ee197637589f1153116ee16784a709ea112c28b898888af07142e142cf812202dc01c86fd0dfe3b4c662934f12620d3c33186a3059e13d401a852f22fa1cfa1a7ced30e761cf4297838704e21e8c70842cf966e24d2048c039012208863a484570d1a457c4d44091816e0b3c1a7844b094e13d41108155062224d4498809112550886167834f095a112c9a780b7007216ec1869237055e459c3758371126a24a4495892f11a223fc1108c7e8b774c1c1898d0100ee2a621a7c0391a8202dc37e8810859f00e405b82cf0896129c2568057069e055418885bb1e3a54122ddc4e509ea4d3c297852d0a2e02dc17a80390df61cdc69680350dd20a4c722833f068a16ec38b897712e2) (q (ReplayFast.packedGroup 6 0x14a41d686a10d46032c2d891c30a121e8c65a81d32342127c26647a3816e09941d686a10d46032c29485b10a1200e48e184f50cc6156c2c685b5220e139c72d81a50b3618444d445bb90d61aca2d8c55b0dd613ac2768cb318ea014c606923129e9032e065850910210eb613280b7007241a41d685bb19b2156c375852909d613b43df917d027e014c01a858d13d50eb62948039191e14240654265816e14a4132868d19b20eb40178c550b9e1cc21d6c0b70a521e8c132868d19b2203c9fc8507238613d40f18039138200d4555847b112a16c413385651dfe1b6466b804b048e09247d493db2a220eb24e0c529143516c628388950aca16c42089106912b3364555850b0a5217141f394b919ad203e13287a3016e1a3466c852909d638ec8be47a384ca02dc346803903c614a46a089dd006a0fa426884c909aa317c7808d27014a13b46d0800909ea141c53581ab0b9e0eb2368c0ed19ad0996132850900721b42132c2650f4602dc29484eb09da38ec606901b027a3bfc53084cd07ce003c26a9417004a1bac1548a5c84cb1e8c05b82650a5231544078a05291a4f9c628480f8a52315401c80350da614243df47a3816e099429480391a82203c3d186a1035e3bfc44a850917821a8453b8a0b19d522562768d4701de31723d1c5291a8200e44ee8c8f006a142458d42658072099428486d1816e14a49a784f5191e198c4d44265816e14a427584ed1c76032c13285b529ea3612132c5290da1032e29484ed09d635044eb80ef1642565205bc2650d2e158c06587a3016e142c812816b0efa4e1c44a40b784ca02dc3d18ce31e721a5c2b1899f22fa0fac44ac58d0b791e8e13289cf0d2e158c296852f112a1e8c6a583eb06d6163402684ae8197099434b8563016e032c671873b1e7252342f68e8707d634442de8aab04e2173c365813f0c12368410781c88bdb338c8be816b8d2e1cec01c85ba8197099434b8563016e00e4296852f237622540b5900b0546032c1a742a38d2e158c151840f07d63444555826b1faa1b2c30442a38ac627846ad826d1fa905ae296852f14b209942b18697112a46ec05b803906c20fac151800b081e2c140b54361a21e301a151c3eb07360a8c2254265816e09941b085ed0d1a31fa2f6c9c10bda156c375836104ca02dc01c86d3196a13ac279850b2386014c63181d300620f0c9c3898b21ba170265ac55b18ca32542ca8e1311c927062f6855b06c2099405b80390a1213ac4e08c651929326639f868d0ea917b62f6850909ea3264331868d00724d3c4d44c9986c2099405b8c7f98aa31ce3a18a1b18e615947084c738e860e1c50d827118e531560188afa98a31cec01c87548bdb00e413280b709d60ff471d8a3918a245f43a186630d1a17b24c5ceff1316003a628c4eb1c7613b462b8f5f27ce3b7c0258031004a1044006856518a12f9e96994330b5f3b24452436184ca02dc01c85af0ab6171c2e586eb0b1a31fc285850906c21a8462a49a997ce1bbc4d44c55a3861bac62a86110b3642e40cd8e5b00a60ac262ac6630a1213d44d486630a1213d462a436180721b4c3a1873121ba00d46318361248931fe2d7858d0ab61bac13280b7007213ac276805322fa1d0c63a86cf001d31d6006816d282e10bc2cd458d8b1a07c24e0c4ed14723034071940a8f7f13ac019802f192a30322d7c265016e00e42d7868d03c63eec39d86cb03e21efc8be4731806204fc66b84f3001a15941d08f8e8b5f00e42d784f50a124d3c3988663138231563778be7913e229453988890e1e2e244bb4731807209942d78509191d1b4e3518c8e8b5f09942758e3b07fa00e405b8a390b5e17b433186d1a2fa1d0a2f6d34f0bda1bbc4ba897b1242243423b834b199917b644f88a50f1a222406e85ed0a922e244ad45af807209942758e3b147213b405b8f5f1b0a45f40258edf00621d0c01285af19321042132c6d104ca171c3d142658da2078c01c87bf0da214bc296868d0da600d401c81e317e6296405b80cb07d6170c13287310792318421886d88197006400585651aea3554a5284f1073612a4079928914720c5426f810901951b4e36881e300721b4c3dfc4f52b611b4e36987bf18c207c23dfc52d0a5e2964369800f007202dc83291aa8da700e436881e30a5e02dc00587bf0da624ca3dfc1f124de3ca407946d380721b44377889f14e602dc51c85cf0072078c49a838f23221c34369956e8da300e428b86d10f461efc27a850917cd2fce35181c50b7e268e4d185c28f4714b42978a590ab61e8c1e1834e8f7f1b4401c852d0a5e2fcc2b283eb23761a8c3df85c31556530a3dfc039016e455c26f852d17e615941f586d10a5e2964351800f0b8601c40e28f5f0f7e006494483a901ce04ec7ff80ca97e71b44297852d016e0d3c6038d750736499a368c0390a2e1b4427a8509016e2f9c2ad85cb0a5a14bc52c86eb17e6003c1558c41981225d44bd89211b562432604cd9d113e229c539884b276a473a5f9cbe707862fcc4b7897512f62f8c30a8ea297e72f9c5e786ef113e29cc38793b50c2242e42cd4be7a69e2f9c4ba8f4312f52f9e377889f14e61c3c5e7cbe912ed1b46296852f0da200d23ddc6131a151b46296852f14b202dc01c86d10aca156c79e91ab20ca003a368c6a30a5a14bc52c80b700721eec37586cf07d6) (ReplayFast.packedGroup 6 0x157c1e181d28b0f260c2becd4f0de5096e08585091269084e01c8755191e217c39f911f141a519c23084d109aa20ba0bac213016e032c0ba8011021614241b4825b075b2c541d6444d8516067c0fe43ada38613d41c78713276206942b0855f068a0cae9ed800e84b702dc085850902ea25a44b8854f12a60f6c49186ef113e2294432825b15c1084e085850902ea070627a954282eb042c28391c30a1600e40ba849f094a0704153902b1c7e06ac9f982d7070a4a240cf8153003257120e0c10b02ea00e42848507238613d406580b7101e016c6de889907860564007819b81e206bc76e84f308aa1b6411b824117ed05d601c810b0a12141c8e1850b09ea032c05b880f00b605d4815819b113242e42ce419baaea1bcc9a582f52029064e00b81f682eb02dc01c805b019636f444c81d30b3a157c5ed823917ee46fa085c0cb016e13ac276909d0382042c0ba80cb09d63254996941082eb00e410981e3147202dc02d810b089a12bc02b893513064504379889f14e62a841c793332321042e05b80390426016c06584ed09d603a40858e3b27be56bc32c81598ac2066c2cb410b819613ac08584ed01de2c8407489d7016e00e4109805b02b246fc47241598072084c0f18a39019613ac08584ed01de03a44eb831b016e016c1fe83ad06560dc419a803508063a340138159044615f41458193095e129c375800502ea031c0fb457d93061bcc4528865113e1e345398855192e2b0c49a958b1f1224b44dd8b6d0c3628042f9810716e90eb634994f28657032c3a14213816e032c275909d09da070405b83690072042c06584eb016e084c0088265089a32cc64a803119010a1e53c80270e4a09142cb42138196042c27684eb016e275c07480ef164246141098287065621aa143c33b23da100c01a4213866227ec39241f599ee2e1a0e0d5130b41042e08580cb09d600cc64a802f181a1a541c18742821700cc06580b70072042c3aa93e50e75042e01980cb09d6325401784ed016e3d7c2258c0d0216012c1c1894b19b6020426a92b6819700e449980cb016e00e402d852d0382141c23d91c30a1613d40f191bb0d2a0a1c36c86592b15070601c8933019602dc01c805b0426078c29483ad089a450c93783c3078a14bc29680350a5a11ec2be86110cb2164c073800f0382043415482da838324d48c986f305ea366c0e0828903e915f634a86d9050e009c07391c11ef1113625784a7294a137c03d8071238223921d6c2130196078c01c85290a2e02dc1d683a9089a24ac9b8892e895342d4377444d8dde229444e886515d2161a1d6c9351472325c246914113061bcc44f919314e62a844038df1084e1c3487e8057020a00fc25484df015a01ac3d087670c62188c4ac4213807224cc2be8e1f24de415c10983c325b2003a109c0cb016e00e402d81e30a52145c10982a70dd646ec82290430d2a0e0c21886d905121bbc452889d15d2219444f8c971586161c22683ac842703a41d480cb016e00e402d81e30a5e14b44c186f3113e2154a79821308f6009c8dd82870db21844496912b1255084e1df8c270426003a2bec0cb016e00e402d85290afa4b6425784a709be01ec0388659169216522c3cc9712d2254c4b8895f07b6330457087e317fe2ada2bec529007228e406580b700b6078c297852d095e129c26f807b0192031c49a857d004e15f423d89830de622944328c9729e6161c14581fd048e1b622bec9830de622944328c97004a309c109857d0b0f2b0c1d6861b10810eb64b1894d29fa23ca109c2ad006a084c9a9833a819700e429480b7019613d4284946c86d33cdc49a41f3920e0d2c4b440cb816e14a41d681f30f7e00e4367904d078649bc2c39143078a032c297852d0eaa0da22c3cd71001e384c2b08f5486d3014c07380350dd6009c2c5858710220da4a114811806a1cf48ed826904960da61a2836905b20bd449a893129fe22c2367c1f3075a12bca52852d0d9e00342b084110dd610bc62246cf875a12bc2948039094e137c03881f3001e157c36786ea8f7f07cc1d680390a5202dc8ab84df0f7e0ea4408895112de25d45ae896690d71c943088f2c902314a4407c0b7256d1efe51c84af00f601c48e0940a83e70eb4297852d016e1efc0f9904d1c3e0f0c1e2926f20ae03a4013800f055a066c01a821326a615842cb833b17c228f2065c96f12ea25ec30a80ca83e70eb43df91bb25b212bc2948039094e137c03880c700f6032405b852d07e214bc1c1800f23820e9c20288e50eaa009c2f0873d03420a1488981f28f7f0eb46bd852900724b643df8e1f0786568a3dfc4af094e137c03d80711212003a3d1c71f0e4649ec2f6ccc71db516c6abe889e875b00e405b852904cb4adc4b7897512ba184c065416b9e421c8a065c95112de25d46058966816f02dc29480cb19c6099479c816b075a16c42e388ab093e40a21d6c0b7019605ac2b18e870a52304c67182651e721a5c01c948d075a13d428591c30a0e349423d86091c4e08dc00786d91876173ca12954312ba25ec47b8921289a24321d6d17d19c505ae05b80cb04ca14a41d6816b0b63338c2b1899f09da45f409f858d1c210eb606580b70a52338c1328f39291a17b2132c6970ac614a46a08c9d17f1032e05b852904ca156c065868d0b8e33645848c551c21032e132855b016e))) (q (q (ReplayFast.packedGroup 6 0x24c21ecc7b9079f0a5450f427987061cf438d827901e221b213cc3830e7a1c6c01c800f07b229e413c85db004a27cc12181c1079e13a45a943d98c220e0c2948cc701d21604278833f074209ac2e28f2c84f3184429480390706145c53c80270bb6362c21c8eff0cba0e9c5a983d104f224cc37788a5113a22245748b8718550eb6468809312510cae017803319c6158c708425583c613ca11bd3fb113e4d32106c8db237907ce026800e83c711741d08cd683830e0c3bc41bb92963eba0d9c1f3123505d62a48ac720ae0abc07881ff07fa0cf42f9834510e222dc5b6414f854e34b2097c423083a14ea085c9710a92257a065ccb70e4902de44f8aa120e623fa01cc0391266042c06580b7007204bc343805b02ea06cc0a7855d0c6e02e457193b11a5208349398da0836700c40e0850b2386141c6928e2708f61b6411b8241047e26d4195414f82ea04bc0a780cb0d0e042c0f1850b238634940dd8e27006610340d9800f0c16360403b8fe7119105d6065812f0d0e042c0ba8742838341ec27584ed0812038c69294b082eb032c0978687016e00e402d814f04aa05d40858c13027e070427642558aba18dc05c8de90b2e182436c8fe7051221320bac175019604bc0a786ef113e29cc0dd9327133d06ee097814f016e00e402d803501961a1c08581bb0e85078e83d948d181906ee79c8267291a45f428585071a4a22ca0c0c4f31b421f7c31e828b0db105d6065810b025e304c49a414f8196042c343818126a61d0a09ec1a51c6904be08580cb016e0f842438255002204bc406814f02ea00c409e84f52386127c1f68931210224aa0a7c0cb021602dc0088d5f029e24d20bac0cb021602dc0088d5f029e00e401a87552241053e2849319075904be24380390196042c12a80b700220f841f7814f006a047c1fc85e5025e15740ba83a9217216620bac56f0dde2294585889f14e606ec4a7891f25ba05d475883f50a6e11c4389870f069a007a0ddc6ef114a2c2c44e87e91112227c53981bb08ee3ad41fa83db07b21e2c33783730d662eec3088f0e837730fc48b412f8dde2294585889d15d2219444f81e3129e247c96e895b156e151c14e812f037206ec4038aa31e2e20fc7e441e38dde229c42588a510ca2c2c444889f14e6078c23b8eb508e6252431286b325be19b43c5447388ee0f6c1fa83a9147213d45f185190f1619bc0de85aa83c71bbc45288651616222444f88550566245c0f1912f12320f6c28c8b8725be285455b878f04561f048b843f9816e24b21f6c55d03a5053e01c80cb0216121c12a80b700220fb41f783e112d200d44a98977023e11dc1ed86ef114a229c585886508fe212c97283f90cc619b433783a90f1e1e2c51c877b09ea470c81285430446257c2a3847316ee1dfc0a7801487db142469f907b291a28e212ac48707c2032c085910306b200941538255070a1ce20c0c69d081a28240c0413da0f613b41f6813d1465154683a8acb0b2911fe432895312ee0f6c5708ab908ee151483e895e87df042c06580b7133e10340d9850707de11fc6994487890e154408580cb016e00e43aa85870d3a1684311873f1e72050c1f68a608c4702dc08584870196161c49686ef114a219444f8a730b42198c008862312263f3c6f8861109ea41ec27584ed0812038c0768027001e05644958ab92221188e2438551126916861f080cb28c2161e243855100721d541f0810b0e82260c1c386f3027e227c2768a7309ea53522a8c0b702160044065850909da13ac1d6840901c64c6401389a10ad61c940ac83451c761bac14989832235121e065810b2206121c2a8869d1afd154601c80cb0216440c64784878a12191cac844478f163ad21f0c039016e042c0658f9b00221a7c0178c8f075b14249f3907b291a0f149dc88ba84b7154424341e3922e247c1ed847717d20fd427a83a91471066ea8a8324821700e40858932830f38ec1e4860b0862061a085c3e1019614b40858687016e00e402d825b03c614a42978a39075a066a12dc50b2386141c2718d2508f6182c11b86d883371bbc1f88851126a464c3088bc720ce003a0c3c2630db1042e01c89330a2e042c27a8be91261042e29480390216066c51c410b84b6145c065810b0dde227c53983e1030e13d45e78be929990f86294819b816e24b428b819a830f00e42948187019602dc294852d0a5e096c08592670812553437783f110a212bc49a807100f6464c013861129450eb67cd803484b7032c284825b24d60c6638f87231342043408b84f11c763d7a12dc0cb021614242948517016e00e412d84090632137c225806110fe15746cf858d022e0a1a18cc0cb016e145c29487330216096c204840f125a0c640cdc3a903350c667af807100f62684a53425b8a1252947af83a9125a066e49481758dde227457488a510ca2c2c1ed8cc10fc62d341fa8eb90086026437084472119042e7cd91ba8197032c01c8932819705d405b80cb0336042c008825b0a1200e410983ad1269084e3aa9430833705d412d82a70dd6042c283902b0a12470c06580b70072084c02d819b208a491c26584a127e60b5c0cf8318824f11dc3328be91c560f845fd89b70a8626f412883d9024e265212dc10b0a1213d4aa18039021614240ba8507238613d406580b70426016c12d85870337226496c819b001e) (ReplayFast.packedGroup 6 0x212c44e8ae9113e2a842b1869f1f360934297852d0a2e380c0ef83d11a22526413591a70c12183c07a80210c7e1c6c20784e921461bac1b58df7009a0aac08e814b0a82244c47488ff0132379c6c9405589f23d0a01bc52d007200dc34a8055007a2df43a485cd04ce4b42057c123015e0e4202ac529125200e428b852900aa03343cc892709021bbc44e8ae9169a24b2066c9330a5224a409d80cd054e0e0c18d8039006e1144159852900aa016c297852d0a2e1204084812f0de60bd478c8263158e0cec1a191c1001e40ac2728de90c960f045b14263870609ac131934b148e0a12097c481113e22744538a97149a29cc574884b294213e47e28c6d0e261c3c09791ca82131bbc44f889d14e62ba4ae694a12352382a066c52900aa00e40668799124e042449a84f92a85042601b805500b61a54296874725a2099c7e940cd926614a449494df0a5a00dc084834f0072033402a892700b6227c44e8ae9058d0d3e1e591c0858f14a428b8481207a5282084c933007200dc06680550a2e14a47d640cd87060e7c8f240558a5200dc02a85c70ab600e4296852f180e0f448058517270e03343758b1d058e042449380ab2699033629685290a5e00dc02a85c70ab6301c9c38b2b201637aa055c89d15d202aa02ac037075e114401c852900aa03344ae895f03d71bbc53a933a819b249c06681838dde05e644f889d14e64cec08581ea819b25ec42483b9132225ba02ac92b0072145c29483af0a5a00dc1a783831fa6060c02a9301077205e202ac529125200e428b8529075e14b401b834f07063f4c0c1852f14b21a541ec80cd00aa25ec1dc91a9157a3f12066d387019a301a1ecc0390a2e14a41d7852d006e0d3c1c18fd3030632ac2978a590d2a1b2c0f8805512f621241dc84f914aa35a202ac481054e145c377889d15d2380c0ef808b07a20f64078805500ae0ee441543d99dfe003c2e283a704d613a41a14183928624e449f893b11d62514ae386f30a92186c44f889d114e2a5c4588bb110aa2ba463683450462060c5bf87e3151e3ab40c480d7107e3a5404b82a10f110f2e0058039070603c41578fd3108603521d7c0390a5200dc297852d069e0ebc01c89270a524504497892b284a15240ad4109803214a401c84db0a5e14b481d8153021204440118115242613c49d98d56875f0e0c493831507460a1600c84db2076054c08481110226484c142833c869f173c5f94037806e0d3c498892f006e00e4294806f0276244c494848112560ee499c434f807200f4351806f0a5e14b429485c90ab63724708834f270e47c46ba859503a61d143758e1306da1b1213cc5d117e500de01b82790a2e259c01c852912a2250c4ba93bb12dd09e62948929125e24c401b858f006e04ec28b86ef113a2ba40ef8481097a2294432827912590da640b891e84f328941ee8d3a806f24cc4978529125200dc13c813b0a2e1bbc44e8ae9113e093424081df1c06244c14e8099012e201c2aa85570eb60f5c4ca43618dde227c2a49382850b01446ab42798d460e0c153873d0eaa2a0c078865c827700e449340f387a202ae0ef8928806f00e4294803701564adc3cc40ab806e00e429485170d4602ac27a80f302761d5439e82712482310209dc55b0a5a14a42978a590072143c286813b0dd60a1413c8932850b156c5f98c331bd509e601c85290a5e136c28b85cb0dde006444e8ae92bad03ce07986ef16ca22744538ae9109614ec6f1826506c20ebc142854904f10d866568c2a850b184c1d742798dde227c42a8be9169e256a132c477128103ce4b7897512ba250c5f18bbf1d8502ae29685290a5e1a8c01b80390a2e09943aa873d06e209c49588dcd04f2156c92085c507d60e8400584f1294a02ac06b80f30212358c49a8b55255230245398b370e1a4f5a13cd2b122824d3c5d5827919f20a144a88f6912a50a16142897b2276250a142cf69131e251213cca590dd20ac41b0800b07d5099629685290a5e1a8c01b827904ca1cdc13882850b96156c73892450dd62ad41f583a109e10a1639185ed0e3d09e6351852d0a5214bc52c8bf304f2156c2de93871bd509e6294852d17e614bc01c85170032136c18a8285207609e2142c15302264f42132c52d0a5214bc52c803704ca16342ad940b0dd6008c158800b00a62e72132c52d0a5214bc52c86a3006e178c0e2826506d207143758eff0aca1c9465b841109e2039c1b3828517210da62f181c50d46184454c8277047a087a132c6e90b8a0fac1d0800b09e21b147f593d0806f14a41c180370e661a8c1b4839f23d2099201bc3830a521cf43aa839f006e53021cfc9c909ca27ca066c39f079500de01b83830a5a14a4066800b19d9033629685290a5e296401b8bf3003200e426d8517001e3bfc6ba84f10156033413cc9330dde227457495d4806f0e0ca61852f0a5a14a401b8a59055a27bc2ed403787061c2c6bd80390a5214b428b827903e247bc0128413087a2d8c1fe84e907d6003c93e82af03fe201413580d5068a1baca6085450ab649140d68933055e00da1e7cec3129100de377889f10aa227457480372a22260c05683e1079e015c02a808b07b2125470192be87b3041403584c10a090f3e377889f149a21541f783d9079e3d2c48243ef879e24021f0c6ef114e212c44f878d0a76378c2f985f50d62)) (q (ReplayFast.packedGroup 6 0x4be2f8861312550496350803481e700dc3a186a10cc61cfc62b809501e64b642ad803501de202427684f3019a0e7438c871d0b3608e419f40f3806e025401c803501de13b427a8b6501e625041dc895a81e71f24055c943127e11dc3dd893a812b00dc01c8095007a01bc8c186a304da27f44d5873b015603cc2b1832b267a183c2e486f9261a10bc33084cd09da008489640f3812a00dc0558039007a00bc351806f230609c40a5873b135627f41b880330702335c51984cd01ae4d6c1e886f909ae1bf470880170dd2156c2b385e711220494498933b116a22bc63787f504de4cac47f40ab806e00bc01c8095007a1a8c037918304e2052c01980f3006600e404a803d0d4600dc8c18271005e01bc0a583810156335a084c935053a239a055c02f26b600cc351918304e2042439d89ab13fa296413c8c73001e006437d8053236222444988927024a3544497409592661bbc44f8a73006e06ec04a812f0d3e084c055892919b204ec39d82630022099c019893516f618449ca87df0db1098e2b1832b0d964cf2109c037025e1a7c04a8c8e825f1bbc09781bb006e084c0088695007202ac04a892919b200cc1b88927125a244c44f8a7304d224d45bd8611053a514c47484f91be23c3c13191c084d31bbc01c935e842700e40558095125204bc34a8cd904e24dac0e0c55b22fd04be0dd8095006e1b4c05582131251025601b81c1126200dc01981bb038209a41b582b5027602541c1812f04c700e483a880d09c2027c5194095806e1a7c66c826d06e20044131802f006615aca5991a70c2203d43758d5f052624b44c186f1113e22743f488a511122154126892b11fe0bb4a29912b242245ac1dd8cf7012a4352097c69f0e861cec136812f26790e0e0178c7d001d0dae01b81c104d21a7c01c91830ac609c413685c50c120f4431f89310dde22945858927050b30f4495426f922a30f448c41c198ae0702134c931125e1bbc0dd82b504d22294432889f0f1a00dc0198011005e09bc4968bfb07a22bbc51983fd192a2ea48e08b071ae509be4528865113e1e3401b802f125a19945fd83d115de0ff4819892a84d30ad40dd802f006600dc01c91830d4609c40a5838119ae28cc266935b07a213841378931124e1bbc4528b0b04d23342137c55b24821bac92e8a351ac509a6377889f10aa3b0c49541bb81560e0c0dd869519b224a20ddc1bb006e0e0c90c41bb850a04ec01b81bb1a8207041c18f9b0066260c379889f114a229c526888910ca212c15a8cd9035e198c137826906d6470496c800f019a088c012835f0caa47bc12584f50342178452983a9160212743708127aaa2019c5c688f3024e23d21b5c38319b2198c7cd87c8856b02ac4944285806e350449640cd93923a0a055c933015600e41428037056a00441ec892709020334496893512261bbc44f8a4d06d63f1431b855d207d0dae886892e819b00dc14283cb01990a0681e8b12819b00e401b828501560ad400883d90966249c1b5824d191e198c1ee82810dde227c526889d15d222944448a73090212cc1f091d9123a3ac41638dd11d560ebc06643e194e641621eec971134e25da1b5c96906d6157481e889f25f50dae1b588b5152e4bea1ecc2b5050a04ec49a84810dde227c27c892b12260a742b843cb8d3e323a15ac03707060ad434a8742856b00e414280ab1f3604ec12686ef113e293453982b5260225c44b6870f0e2602bc315862d1ee214741d7c519137d0ad6377889f14e60dac52684810636269c4bb953f1d7a1c4c5d9870f1ee20ad41cfc62123950dae4b2896920b2258a1a7ca110342009a174c2e90b510b1e28e8f80850b00e42598037015604ec240828500221e641638263125a244c49786ef0a9e3dda163c0ab006e07044988039096602ac09d82850f321bbc4528b0b054724b49bc892a850b00dc05581c11f3624b449992b51261070634a805b03810a0648f86ef12da25942a78039102e227a131c02f00661a7c2ae863f1a52532c90d927317ad06ee153835d037507063a3826304ce1b5c1f98cc282df05bc0d641bb837607044e442638d2a1d1c3a040ab896609340178033006e460c6a086a304e204ec240814b021224ac4898933053a1bbc44f889d15d202ac1e884bb179a147428c8097132a39ac403414b8016159409185c4825f469c38c889a82470e8489941098ab647ca055cd112832201a01bd1bb0a5224a409180390a2e00dc7cd869f015600f42b1810916fa04ec489859f090224c427c829d025e0f440ef88350ae2381c81e892a825f372486c892a824700dc0558039007a04247ea8745126904762b185d11c71042601c803d0ac61a7c296852904e209b468891470c1d02be27c889f113a229c54b8a4d15d2212c6368bb303be380c29d853d088602ba079c3eb1a21033627c8481113e22744538a9714e62ba44258c6d1d560a02055c13b019a00e428b80371f3614a43cc86ef113a2ba41268913015624a449684811c060a7404b80991e4e154c44740ab8072145c29480371f3602ac3cc40cd819a24cc01b80f307a214a428b813b015702ac37740f38a5e14b429482a31a71033601b80390a52145c06687551faa09c468883d1268e02ac49340cd92661bbc09d8931113a2ba401b85290a2e033413880f31a21033601b85291faa24a401b8ba3114e) (ReplayFast.packedGroup 6 0x2947808b2f1a4e4d2c4eb84f3113e22744e4850d0e3a0ff43c687e903560d0467c892f03fe2d6c3dc85f280b70fa45198031013e052c0dd40118212016c01b8095008e00d4008901701e60ad2084c05b006e025402380350022405c01c8ce30d2e158c1b88f39028604e409f8c8f099a13cc27684e10812145408c942f0546358c0d88fa68023016c01b8095008e00d41488109002203ce79c814321a5004601b809500b60a4408480110072409c01b8039008e025401a80f30212011c66c866307a224b49668c2e821300dc04a804700b60a4460980350072338c34b856323be3ce40a191811466143438c83d1078e50bc8a689830de622945858927010f0a14498405b808e00dc04a8035007203cc01b8047012a00d4097873f19b2021c354805b0d7e004433183d10aa224b464b8c2e810f00dc0238095006a04bc0438108825f050c09f82551465021e04a804719b200dc7e386a90cc6016c01a8039027604bc1c08cd7146613348b980ed01c616e491884e11aba021c6b1836b0f9104be04a804719b200dc7e386a9006a00e41f380f394c20c24264405b812a00dc01c935100b600d40778199001a335a02dc037012a011c66c8fc70d5200d4077873f09da1c640d78eff09e632cc66b80cd0e3a0cfc11c859b03fe078c53080a107fa198c9a5889f0f1a24bc0978930808f24cc023805b01e64cb47df41719d56379480f404780b60ab42ae8039008e03cc01b8929124e05c4008828112690ad63a18fab0e7d0ab601c80f302e224a44968927090224ac489829d0ff505c602380f300b6025401b8ce30d2e1cec79c875502e20fac69c42a3a282260c4d641718ac61a5c2e786cb07d6182468880fd82e20722023c03700b603cc023869d1fc1011e494805b006e03cc01c82a30d2e0044023855d0c7e39ec45d85952282260c0be83a90de6227c5268aa1124e2f2427a8d9f068a4ef2023c05b006e304c151869701e604ec33186ef113e2934240889d15d22294432888911520b1c489829d126224b449580fd10060e6485381bd13ce151c6d289951726011a151c0f300b6025401b813b055a0044151855d154d0a8e02d803718261bbc4528b0b054624c2156c05b006e0ab40798f3906e2158c48986ef113a1fa415a942f13050ad66cc81b123e50ab601b874281e703cc02d8037055a1a742068c8f1d0e13cc37480f126110ab69a980f32742016a14fc69d053e1cea079c0f300b50a7e206829e8543025401a429f933a39fc38c82110c1503ce04a803701e61a74148d353006a04c407781ef0ec2003c4eb871518e20eca079c037012a03cc3a1873b006a10344ce84f30e324c3a13ec29d123909b62a489a483af0bec48141b5984a1bca0c1c2fb04d905e63c1877f0ebe0eec04b8ef882b7037c192405b80b624ca084cc990e8501762b3889080b700e402e829102f224c402d81b5125e24a44938481030624b449a854f122613e4084829d0c22056c4ef81d72b8e0ea40d1859c836b24a401c805d052205e4498805b027609f418d8095006e24b449a892f0a9e13e414f82f51306480478c82a7033200d44ec840303690a7e379815b113e0a545268a730e261c3c7b8839e84fb24d4497892b162a46a20bcc2910072017413e89291262249c49a86ef113e05e42e3855b207909f6494805d04fa24bc09d86ef113e293444e87e914e600dc346874306e20c6c49a84f923521c4c5d9870f1256040c31081c1239606c46e692b28523017401c89270d5e1bbc44f8a7305224c04a15897085231bbc44f8a7320b224d213ec05d0eaa0a420dac6eb036a13ca02ec05d126506d607891c081ef068c18582d480bb24bc49480f700ba06d409d892d04fa153c01c86f3113e0da42289141131d06d607b81b504fb260c2288930836b017407b81b502761bcc45288650cf21204379889d15d20b1c45288650a9e4e8c150829f1e4e0ba425f41b58c3e259207bc0f7125d03f61ef82b481ef017449489a7125903ce1c2874280bb00dc62b8931126600dc04a80f314360ab401a805d13060d84ae3405d827600dc04a80f314360ab401a811f0de6229444e88a711121fa44258383125224bc240829d111e15542ab805d1b320bb40d8809706561d7c3ab866301ee0d8447481b504fa1e3c1e5846f0a3213ec29d40f786d60ebc0da88e880bb24bc14e86f3113a120444785570aaa229c4258ae9114a222444f87f7149a047c1b883730e86198c1d7836111d20eec13e83cb09f63dc45d980f700ba03f4748899684fb186413e86b487974fc472043bb8f161d5c04b8fda875f24bc14e86f3113a120444785570aaa2ba44528889113e2a84526811f06d623fc4748ea71c2a1e5c7208fdb0c2e2eb21c1c0f312250d862ad85cb174e3c3c1b084ec86d7156c2e58ba709da038c53c80cb050d0d860718a788657025401b874324821cc2156c2ad12650ad628c81de855b00e40798927125e24a4495891309020d82109d29b07722412079c037007203cc1b883850426156c1568d011266367444e87e9062a006426d892911fe222c5ad88d10116484c81d932500da054a156c5cb182d052e156814b001d09e602b8fb284df159c0e18c1884db0a544c742138072025401b8c5701e6249c10984ed09ea2d94131c3b91255084e1c280f1066a00d40ddd37f029700e45ec940114ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2741b4874509a6028c52582e90732156c1e283c30656327c1378a1306c206840cb8027073f01d400743619176387c1b5432b99721c6468c426fa576349c0cb826f038600bc45d86ab2481028e26983310e0e0bd404e83690e8a0ba41b0839907860cdc0518c9f0656349a051cf01011632e438e8719034205642cb88bb001e1ba405183b701aa2e121ccc33106d2406465c871913f10d86198809d09a6292c1b043879af2230c1c1c7ed072d0d86269836086630da417485d70ba20cc41c18cb92032327c03d8027087207c21c1c74509a60e0c264851707320e1c94e95bf118a2224498892b1eda2e221c3c97912c20e1c4b54399804226840f8844a870f151c23b8973149e184c3598887111a215c431884b1ad216941d48cad070b13d480c4383804a134c76c844a8703184c359433189a6112c2e885d706620cda1b5c0610a121e4a19bc4d3066d0da62698dfb0e0a2b042eb85d1061a0d8616a8331066f3bc4509433189a60c24195c031028a2b2c78543099a4e0294255800b0a220f22174c5d90e9637ea16ac4ad246e012400582b594264f3426742ad8c4e4282151c8db23fd0a862e88702853f0e84148cc6508210a1637483a68503004429a40078022001a134c6ef12f5097e46c895484470c1c14d90fa84272c9c03f80231e3e3c9437e82d683c702142ad85c9163a45240ce86eb1876401489383a1190a06ee275841f1da906be15382d7205a01fc1238026833335e457a8df082f7134c80c8e3b2ac5052e0b986e9183216fc34d85f9083e00d209dc55d1e5e166c0d2819d232a10b4013412f877a486a093c55b0dd503ce00885270986332a060c9330182145cae18124818324d409380c100221d4c66740c1926224d406080f3024f24cc28b9535024b004449b40f380221d4c28b90910c220494391835d0ea61c8c1a280f3125e049c4ae896110b251cc54f41278a92049c4a1897d121a2f0c14a8dcd1186230440387e109260af2093c54913061bc45d7889f113a2a8451f8bc3128e24444d79072824b004427289c911b608f41a08f57067e461c1c6913d1ac104264a383b912c10306060893500221d4c28487a281e724dc49780cd9d9e24aa060c931126a00443a985170a1249ec0b592cb0e46112c7af8611068a47b44fb841f09e2415c1978331000a13546b08a77001e159c060817d02f6070c5f38e7311d2062c42c40c1819a030449740cd92ba3f9448240c1959e152456a897c80b724ac468829d00b502e62e58f0e8157068450840958c563e1a01cc80715fa0baa01bc55b24b9004601c8037012a004401e806f015602e467186970ac63ce40668f31226a03046b6925d09da13340be84f509ae24d448988ff1c1e1eaa069cb4b124d030601c8011007a02e434b80cd1b9201bc01b8ce31e7203041f540cd802200dc01c803d01721a5c39d856319c61db4055806f012a3cc489a80cd09da133406986f90b7d034e569930d1c3a1822066c039002200dc01e80b90d2e1cec0378ce31e72158c04a80c1226a0e1c1f581391a2216f42e886f90df64dd486e801901a600240b4892719620e8a05cc037002200e401e876d015601bc05c85c90ab632d437584eb09e6097c01c8011007a02ac05c85c9196a156c01b84eb09e62b4c1b680e31d82009a060c03900de286c01e40b9815600e4008803d006e0304066868d269e198c05c8039002200f401b80c1019a1a34055934f0cc603ca05cc4f5083e0ff405c40f38f9225144a0826518f103360188039007a204c57d40c18182004401c806f012a0e1a060c011007200f404a8037024a1d0a055c039002200f401b87450e7e02ac09f80c10b92156c7388efb09da236c57f40c1806e00443a2873f015604fc01c803d13561a5c3318aaf18ae01bc04a8cc311da13cc4e483fd06c61c8430880b98f9224fc4a0893b04ca16ec81940ab8072004401e80370e8a2abc150405b925224bc4e985491e4500460088932808f193436c4011806e011c008805b0155021e4a28941210224ea02dc05b002200dc06080870d3a02e46474087808e00dc060805b0022021c66c873f0d261d52043c03718064b6420580868187156c2e385bc8183016c00880470072030434e840d14f63efc98b8a0901d203c419b800f1a4a26d2060c05b04d1021e04a80370072003c4eb8ad3043a28a46958bf680b7016c0088047006e02ac43380868157431c4414087808e00dc008805b01821324519808b012a4b6404389ed007202ac06180c5013e47040078e8d0dd6340420580cd133213d4149898308d2300c11183a90b1a1bcc3318acd113e227452687e9182a127458086e113061bcc453884b114a2194444812712590306232845d18063362043c3e90d42495a02dc011008e00dc04a805b14f63efc14f8f3080b7004402380370062025402d90c7070e336202dc05b008e00dc04380ab807213842654087806e004402389ed00b600e437788a5113a2c2c3f480ab01e60dc40438a330992022c06280c116b6084c1ae82a705ad021e01b89ed07a2021a079c011008e00dc4f6805b00721bbc45288650bb6325c04a8cd90cc611842328ce90b4e13ac51984c9171a06c44e480c3018a030471f828f17ce23cc3ff88ee815724fc49e89410cca02aa02dc047006e00441f48a3301163b4c781837113da00c404a8a1b00b6) (q (ReplayFast.packedGroup 6 0x1c9c178892909a6298a044cb6f126a03fc0c4805d0112030c493838f116a215c495892f077235aa0c4c5cd048d03fe4c680ff0112249c4c6893700ba2dbc49a82b3031220a4526882d147e211c45a8c6d0a761c3c3898421046a3a6c7be4189831224a42e680c300ba2dbc044893504c6127411f8057118229cc389834505ae0aa4155838f246234e211fc06f1af106265b78935131a24dc02e8089031202b411f88b5115e22e44168a3f109639345ca8ab304c2249c7c1853d24922eca11fc5cd01860174044838f1a720f44495892703be0ee487f8834831302244c684b3126e575441b806f2ab5022675b84d3131a022407fc9290a3624da044cb6f131a24d449b85cd00ba263475b87032156134c00b8189089a0acc11f853d0a760a344608a730e261c3c07f842101120c6c8e5428d9af2470c68081a90ac603c4690423f80ba030c423884514e628fc6bc892b054e320c389892f068a356417441899d6e17345b7898d00ba030c0c4823f0cc61a1414685650dd60a9c17889370e5a4fec460428d91260a3211fc893047e0a36a57800e847f134c00685651aaa16fc1cd83e5164e08fc14086eb054e50e211fc02f0391062606188931d6e134c2e6818910ea3bf46328a868313030c1fe8eb716de26343318685126e134ca5488c10f1a24bc70c893480bb173402e8a4b0312134c951823e848f34e41f38122847f01741868b6f1269062602e830d16de24d402e85cd1496062426c92a28313062411f84f513ae06a211fc05d0b9a32bc18688a1002e022646889371252244c28d80931606230c3f68837011245620c4c5cd00ba22841868b6f195e145c6be893511a224dc49484f90126249c00b915103120bc46bc891311860a743f6883705e602266c781b107a202242e14189854e1bac2b28add001d017600884f5031201742e684ab094e52bc03b800f02d315941cb405d831201740b4893727b6134c26c88d111d224a417e80930a360e1c0d4c2a70cb905a60c484d30b9a13d40618169001a1594592839b21e905a627a81690ace06a401283c9119505a66e590a302d208fc1238cbb164901760c484d30186173414686fd058a0b4c165824511220174851800d1b950b160c480c3051a1bf44498eff0b9a13d40c4828d0dfa030c44982c5059a1baa162c2d924b20aa42578b250736003a146c0c30b9a1c0c16882c506560a346309043001a0e5e1cd8b24851b0a340128bdd173d0cae5c08188851b15b42188b9f208a3a14146418989ea0044031874b23f1042e29f80638b9a030c0858559107601bc236812300c622d49e74063926a018c48941238ac650ba031c9270fda20b442b82f111a224ac474829d05fa0bb404683b918b6391c58c849700c6120c0c4410b80de538c06185cd02460c3c5b7893712520bc428d8ab31186230441b8a7309760f4469c933b021636cc49141238186173426e8fb11d6e0bd449482f112560e5c1e88d390656146c55988c3106e4ea46c8854902450e5e49382f1126e146c5598a2303bd0da60088e5286630dc419d82f082470bc414e86e70f7a1fcc46181230362170c3319536865704247298973124a2584069829d25050bc6823891282473664a2082f081a735dc4bf40d18772257a061c12301861a342e680d11e32156c006819d1c621afc19887010c9218dc331864b05222844308830f0552510c2cc832b01a60da423583970a2e13ba1cbcb510e550da69f989272a6e23045398b7b12690cc66fd8a0e8657128c49b82db27e654dc1a2832a8247048c2ad85cd01a206741548ad9165600345078dfb242a0fac347921e824703440ce85cd1e32156c50882a9001a1bf4a21812300fe12aa195c8c114e61c4449a41238ab6283a069c3a912fe251c72984f901a50346198832b07ce0cc4195839b18720e642ad85cd0b2a1afc0e081c9036218443a5874907a20e8c0918eb705ea0c3c6b080d1126a249c5bd839711690cae2ad85cd01860cac1b441238732173419883a309ba1d24005855b187216541b4864b0d7e49dc0e081c9005e358409143a38662156c2e693b116e60f0c88043998662156c2e68bb50e060da41cd8c6716390e5e3f688370706233c48b931d16c10e0e8238d9886d73a1458f43698ab62c8c061436180660a32198c55b0ff10cae65786bf1e1d0c262ec8a4a85d30c3477682d7030301dc0074153866e2b2c0188d26829b22b448941359e2a448c19e4113822604d40a940cf819e145c509808b029a37c427a8c9f00ae0e5c53282e8829b0e0c45a40cf89a60c2402b84ab09ea0662024c4d3009212ac25684370792002c1cd8d95014a0514264404989a6033c28b8f0b1426012491b808107364cda067c0a3126a033c3f088b50fca212c3ee87e9147e2a8449b800509a61c1c17a88ff22f60df44958b8b052a3e2c198923e819f028c269870705ea37ec02b832b000a1d4400b893711fe24d44688295057e0af40be823106620534423884514e628fc387872f0e5656241b886630b5a29ec0c0916f019e003a0a6c0a3126a14f40a6836106fa401a1b0c4d30e0e0bd439788c30fda0bb4175808b0362284c26781f708c60a24979433189ea07a480c432b926e0c266bc88c30fc224d4174d14111fe0af41a58912814714240518331013a134c52590191c760daa137c4cf0992051418440a38662) (ReplayFast.packedGroup 6 0x2304721899a8a53198c02d84570992028c07988c1075f00441d74457a47a3a2a1d7c9370d4a54da079c0f300790aae155923102e903ce07988e9124e016c49888550a52004435286eb122614bc1548b4281e7249c02d893110aa14a437585d110aa016c49884d7002e249c07984cb061a454415590d708ae48c400793d314b503ce00886a50ba2249c02d893110aa14a426b801711a223fc0328551075e2e9c81382b101e6014c27643af8ba2249c02d893110aa14a452684d7002e24ac86b83af18b609ec71c86fd09ea00d422b93188aa317445268855124e44c40e1816d125607e437e83ae8a5f0044352891303a2249c42a8b4300b624c429482ab246205d437c85c91d2e435a294c55b0ac6435a1f9cb8f126909be97f958c81b31324267826f028a349c256405b80b617343a586350079016e2a8874b0e021c0c02d852907e647e480886110aae0c4c26b893701b21d2c0d4852f0a66198c34689cc8aaf1d2c1f9872323f214a431c85510e4e2a6c08690110aad154602d874b07e647e45f8405b8e9614a41f98723192647e4808864f01b215442948a9b0e960fcc391901100b618e48fc810d0aaf193c2a9455590163bfa2a9c08509e213b422f84110aca326a02dc74b0e060bd483f83f323f24044294872319260d14327863901b2016c2a8c4af18c2411464d405b8e4e32941b4874b0352450406c852f0a661a3464b86e710461f9c412892700b60dc44688fc710f6145c5de890280b7016c489453f9cee24121f9c3f30a5114ce39e81470e7514be01a82810d2a27f2296c7e1057a23fa294c74b0e3e1c8408d8529174a009a294c74b0236009428884330ada01bc657836681b31d2c2e9864901b21c0c38f87210236090401384370866328c0f3856c87670ecc38f40d98c92174c3a5871f01b22e7a20bc2050faa207c20b45058786166a274c6ef10622b5a0bac1750b791386008896089b7240c28d80111221132e2ad830d034602e40fe824303463d3a263c00d0ac24302261c55b034602e453c871b166113062eb8bb4897f156c61643a3874618fc8078a271432046c09d407380e6003a25ecb2d0ad912ee2ad8deb031236dc1f29386896f1d1439f873d273612d623382808963157431b8dd2892b15740379086892717240379026890f174404e43f58b9223921e9cb5701aa05dcacd4161801a159c6e540b59172212c471897908ee0be44718c6f0fda1f84492834b052e0acc50e82bd1dea015c25783a907f60fd405a83d307ae150425a87bd1c5a0584940447f8aba16b456f8deb055e0f0c0074473931237aa1f7cc190b82372c9c389c285871d6444f8aa1149a01941838629058620ac4f486e507dd0b0e03283071fb215dc11182c3020e3cea0dfc5470a9a06fa1d8c75b076226f2238c2a70681064e188819288db21a43f989d088d31cb457a8fce88cb0fa44198f0a88af149c29584c30ec6115c01a413f86820cec09f838c88a32ac49a98ab10e7e47c42998034889f0a5487544478a42111a10cc219162d113634083790e5909de147802f0ec5071e01a81c7042a1a6c13b4247899e091c26444438b2e16540d28a7c887b20cc603440b8b96102a21cc56300661a6483c44358b7a4ebc66544238b7e3064355441d8ac600d46ba8f348817156c8d94403a2b6181a1fcc0e309e10fbe08391b687c3135c38443dd91fa45041ee888e84f729ec206852709d6043c34c85631a6a213c3be89a104f50f7ea52929509e10f7651f87e91ace12dc6e743d9801648da1c3cc6b13ca0e1a1e5ce1d0c1d0ef68e1926684c31cac130872e8777157431f871f0b2a0ece21b8afe875f0ee462d84f509361c7c3708bec835f498c4a041a9a65a1cf4233873e80ef0ebc03b83bb07662b2432a863f06ba0a9c0d781a908d627bc84743bb854e0ecc5648fb30b121baa0d7c3b315920ebc1ae83bb14f2194c03f81af1f661bf42c984b0877701dc1d743b7894e12ac21c898087670ebc3a28212875f0d7439180110427142435241a986ba0c3c80a806e80ef0d743a5806f054e1424564861104260c3405182d7035e01dc32281a884271d1449b874b00de14245648611054e0ebc494851b07661bf41098893134206a60d48f2c876714245648745126e018403b807f0352268460d43af8a122b2415386eb208640621d1c2a706ba1c843918a2714f219540879443033a423a1ccccef12750e5e310870e870f0bfc0dc910a86d72b1433f844f0b550cae37286e1171a1ca4a294329804a15b2174c0210422469a168c2d10e090226186808885a31c1c2ec8750859712b421b8c9e858b251c27c897e813f028404f86b9001d0a362de92431dfd098e1b58e850d2210d2123c4c7028a301a11fc3b908ee2a7476141898ab637240bad19d0b81054e61186ee829f236c08d85690b3610dc1ce89d5004d048e1e184af11b6166a07fc4d3203212ac19b81531a4e14ac26440638cd6417428d86e11869017609280c300ba0224186870b0e4e018c07f82a71a0227c409188c114e61c4c1a28eff15da4f6a091cd010ac60a9c4f8870b02460dc4ac4892f125606a48b3814f02e9048e2b2872f0a2e523477e807715da0ca41fb40ff81120c34385872700c60bd409180ff1225048e02e80c30b9a1c3c1c786111a72158c3429037024503fe39382f1115e29cc51f8ab3053a))) (q (q (ReplayFast.packedGroup 6 0xa446e54091802206c40dd85170282084c06984f50121084e4578a3f0e56238c25c895481a71c3c49780d3229e24aa0ddc1c30376071610984f326b248da0ddc0ef037503b60768034826b174406581e5026a00cc0e289a301b5079681080f30ba200440244135819617443808f9905ea002481080f3002224d43a881e50dd2159477f80ed071a04d471d83c90a0e415cab14135895a015c0028135125624bc47f861b029903b677f85670dd200240088935204203b41098517028e15547659143094e13d40cc893683cb0bd42df85bd0386079413e803107d60a469c383d884fb004401a928b106631941f2800f1976459c3088c61271a12b427a80571be2053445789110a7e0f7448140f389b20c447cc40cb80221a9401e85d101e60c4406580890012121c6ed82f126ba230411fcab3125106ee01882131dfe326c4c540cd89ae02847e840cb80221a94004875107c24d9c8f588f1269e032c2a4896d260224fc6c48770819706ec06580cd1281032e89d80ca81e703cc004892b126a4cec45a882d11fe249c27c8bea8427002c01886d083c711a448941098ea22ed2079c03d0ba22ed4044800900221d42029c6e9009f0aa415540098012013c02d80110d4a03ca027c04f0a1a143c4e4805b001200f400886a50b92156c32a859502b21bac029883319960e6c59440538022014c1cd93c31995014e148800f00a613ca065c949129a488c4a7404f809e002401e80110d4a032c24381090b92156c0938559246a283c0b68db68213004400486a500b603ce497893101e6435c066c399019a2452079c2f110a628fc6eb40cb80b6002400886a505e2032c079810926424c7404188c310ae084c24081e31299084e1cc80cc83c712041e741098022016c00486a5019603cc497810900b6002406580110d4a03cc49781bb12560bc40f185491b5e020a0ddc27d053a042648a891f24462462079c973124a0da414e81088197013c004803d01e614bc18880110d4a130c2ad82130dd60ac402984f10196154a084c10912f103ce008805b001200f435280f3047e17242ad89131686131c0ba8c3b006e0e841f281ba847f244c4958927047e078e4b692e7264215246d940f380220024352805b12e625e44928369053a03cc084c96102124a12079c0110d4a4e7401e85c90ab6078c26393c502ea13ac231938681073afc497404f801200f402780832042004435280f281070a7c04140f381e61372041c0110012016c4988083124e08fe49786670f91020e4a38973047e25e2027c29f009e13ac28b805b002224dc498892b1c9623144448dff125d013e00880090d4a0a7c041800b00b60ff4065841108be1174276804f09a20bc415783450e4a18446108936855f00240088bc4819710bc065429f8106002401e80110d4a156c61d86eb00a613c427685531c3e008c1fa423f91c6258411f88fa819b25044a3826519c232f2041c009007a020c066829f001a3bfc2e486eb02da283a14fc5c91dfe003c20f84eb087a20cc1f38280842717240068450819b016c04180cd198e2d9c39240cd8106002401e80110d4a1b1422d80830022002435286c51489020e02d8011001200f404180cd080a003c10987250d4a32dc80289f081070044004803d0d4a1744a5e82130e3e1bec004803d0b921744392907106ca101404190052ad1084e02d8009007a004421780cd0ba2172432d8cc704921c8c37d82e30012004435294bc819b033443a8efd052105ce1f38d54819b11843559417005e3bfc6ba4081981625aa026c117048a0b4c1b3400980123314284805b002224c449789371c8601348a1926f00c2327c37c8929172e11dc46188c510c622249d38081070224aa040c50907860f142ad8dcb050e1bac0b994fa809b0024662805b002224dc721892f1262142422590191ebe1be449494a5172e0ff446188c110c61e349d3903312562c742ad91fb0dd601345a040098a12016c0088077042624c44978937055e00244948b971186218c066844b1ebe136437c8005010215449d384f100464b642ad829f08690336284892f00b624c40088937055e24a428d83a924de03a429880cc855f1424497805b126201dc47f80a309a6406464f88e9055e015c03d85311256062c42e8c36855f142489440098a120024157455181023fe49e84531878a29e48f742af802203c415789d71e66358429a91811d95084e008821300de3e7c39184d923da30a47c8452f86220a82294c34101aa087224ad1e928ae32e2249c2710399115e3ba88e282ef000c467413b8a6245a2052c4570b9200f422b85c90c7e016c269926b15be1d14052901905aa351403b813a814b17242ae83c3066e01440078177014a1834304802f22b9115e1d588bb08ae124c2698adf02da07cc03044938aba18fc2ca88bb204e4f1403b8ea888af157431f859511760f0c1ce849488a3158492943af9c1e23fa1d5c3ab014600f21d5c0a30ab60eac67883af2262003a1d7c3ab08a2028c2eb855b013a016c1f38d5519fa124c1d744518e8a11421d7c4570d5600c462f43ab8ab6175c05183ab1b9233f481385288757016c05185d7013a156c1f38a0f02fa068c29783e91892005c13b82f522820eac3ee8a3f0cc60eba297c0a30ab6175c1f38a0f2262003c0f082a119f6124c3a28cf101e7016c07989371226) (ReplayFast.packedGroup 6 0x27840e3840f1b6d0486206869907963062066c931002203349ce9331277e146c5a1942128aa40f471e40bd82ee02d4008863f0c6e015432186410c22157480081b5024225fc4bd8945017a0c44898870725de254c08e86eb02a200d4a4b923504ca1cbc27a8db484cb3cbc07183f909da17e45f28dc882a3103421c41218c7e02b4008863700aa3cbc07a8611206a22d445c882d109604844bc897d124a0b144a380bd12aa39e423b8be302a2150c28e85190f6e0e443d780df06e648ea090c6110c7e015431b90351172212c4578a3f015a3cbc07a82a5128624544a080bd127209946898ec70a36148c09042a58c2218fc02a8637206a22e442588af0fea22dc44480ad1e5e03d415289751242093e27c847717c6150c290851f072219cc1bc86b7049e0dd2152c4f90c2218fc02a8637206a02b405e89311172212c4578a3f00aa3cbc07a847717c63f7c2a185210a3e245c7638390836b242c487890d120202f45bd84f909b62ff20bbc63f0c2205dc4878993120105de008863f016a01540bb93310367248c4bf949705f61bcc44e8a3f0fd21cb46cc8663036249020bbc63f0c22015458a9034816b18fc02a80b5126a18448d240b5802218fc31b80550c2202d44bb897912ea247c485808521c2000c45785d7037628fc97393c0816b004431f80551e5e02d40bb801104fa136426a897d12ce018c4a840b5816a004431f805502ef00f44a1897b12fa24844b3890d0cd613e43b240b5802218fc31b80550c8618448e1817701fe004405a891b12d225ac0d992e906ee28c205ac011036a24944bf89551222438405a88b4836b00447f1892500c6245a0bbc97b12fa24844b3890d0cd62ccc870415382ee233208cc40f07860ef2078c97b121a25f44908377069628c202ac055023201ba02ac63701e2145c30882af0232054c4ba80551285054e08c82af002218fc62580f10a2e3cbc3088927057206d451882c502a506d600885170c2206d49c5872f0ed623020dac0e9068a184416a8147036a0a9401a8a8b07a50b561a28611067e17f40da84f085733cbc62582af01d218441b882b9068a0cfc2fe84f109ea260c60042b9855e18447b241199e5e03a43218118855f18fc49a4119a38613c4207810fa30e2b7a078cf2f01d203c46ea821881e33cbc0748a5b230e190c31f93ed01e2003c46d811919cd03c69f6840d09e6043c07880270802003a155c48115110a86370870f091e15e214fd22d24ad02be44e80af147e0982148c08b218909f603d850b095509ee26c870683b30a542a382f71bf106de0dc87c70fd6218446081d91f1606dc1b592aa848f084c1af89c719721c7a109c7230a26348a015c02900561a0a0fdc4d900121424030807b0e9907e651592970b92156c26c8af90976377c1f741e78b661194a3183e7048d079600683e70311078e0a38e10817b135c05e803d019a020413d811d006906ee05181e6833f1c1c00480110e0a174c3a8410981a63972065c4d30611020606980cb0012195c08481f1002200249a781bb0102097c80c84f50e1e22d445b88af10c6222451f819f12e625e47f8896a833f4d3c94e80dd1712259409accdf026a2e62040d34f192e020494e905d117a2592084c00901a60044084830d1036067c06541098196034c00481090022206c0cfc1e7033d06ee004934f0375067e008800904be4d3c97180810a360ae43e988c31182231c27a87ed106e29cc425935706a2067c26c84a707524e3a0cfc29508ae0be40498ef91b1e4b741eb8880810325cc04089788213042477680110012032c0f380d31496055400b865717a2067c8e181e307ee12bc593800f004e10145b18d7b08fa3a0c77084ee83c7004422b92e30752128c71d82d709d60a9c28b8c530022097c9a78c9703c621bc15c41e3802225e475d896a82130d1400880d30012195c06581e30212079426981e703e20b543a88ac083cf1d446fd41e5a69e0792084c1e3001200440698345269e032c08481e584be1c4445a88af10c628fc15c897312f235244b541e38012034c9a780cb0377257c004801112fe078c0dd92ee83c725dc9c08ed11d9223120ddc00912ee25a4008897f2702145c78583d11576218c4438b88826b145c1e88f0a82130c3400880ed89a60b42069c0090022174406980890211034e06580f30122005c26985d100120044069816101da1bf409a81bb126e04d400b81f705120584145821d2386004449a83af03c618440f38c2703ca1ba409f914103f238ec52e84af0a2e015c6bc819911861c3429641f98aca13ac20f8be52452170a0f3d1c303cd078e00b81f70516470c0f181e7804e079c2df8dcb0b8248a41d0841e83cf3bfc822920683c7005c0fb828b23860a240f1842f236a00148cb41e3984e00440f286e90aca04fc19881e30cc6170c90a86d483cb16fc6e586c9077e2d8a0ddc1e7139606b40128b9e826b00449a78931126e24a472188bc81db174415080ed0ea1034e04880cb01e606c447f80110012134c49a83af01a624dc49788d11252146c04984b9218a1e043f688c3197d03b60fd81f902c20a2c0d640d389a6004447f893711a224a40498b9517be4312048c0cb0ba200240088701026a02443a886910d1e03b2048c1350cc6032c2e887011f320bd481080f30012004449a87510d1e48a40f280910b82)) (q (ReplayFast.packedGroup 6 0x3ba4200c02901bd0fe617d8c8c87ef15cc7724395872a39621fad1c31a5a3c547808a128157470c28580aa87df4f7c70f84f087d74c2ca13429394e6399a13bc41f050213aa0f9c6ef146e1aea0f0c46f0cd21eea0a7c63f144e2d6438f814f1651069e52692991a19065e8c6871e82cf046c08b83f9081e509a097c071095901862ae8a8d025e059c00886eb02da07cc03084ad0ea207c4380416789a6059c2ae8a8d210e103409783eb09b2244c2048011034e065c49b800311fe06940ce81e0832f065c0d081e1804e53ec6d041a78aba2a34843840d025e00446b08fe70c121ab42e490890b8250bc0f0831282cf157426c801712262a348438409081a00443a886fd0df214240b393b90dd60a1c3928d61052605b47b580210c12069c3318277036224dc1d782f12ab10f96acf84f11d5e08f21f0c37715ed0f7605982f111d224b47288dd8819b458c06642d780fa0b5a181c4d31e16133c0a2830287b301c425543d7806600bc1408d40879f156c78743cb903a23d21dec5650ace06021d8ce4302490e16527896a83cb17240f24381877235a21b7c5c91b810da62b186eb200a013c20783e7155a0a1218bc6850c110b660399426847b08f406a84ed09e2117c01a423d81de276a0a6c667206502d647f8295016a24cc2b0855f0ab6151425384ad1a8a015c03892bb00960ebc16c814d0b3a175c93c8676829b1ba430888db087629e40138935047a0d040a642d9816a24cc2af8561095a01c41d7804b094e13d46a288ff0aba1ba40be85850e0e0c4c0d08cb9126a0dbc3d58529122502d637683690ac2157c16c80b5095a4aec93c40b58dda0da44c188ff0ab624b42b0855f0b16160c93c808b2616234418b80170eb22f4444e80b511d10da63748331038e0b5c25684ab05ea162c1b482da85b324a42ae892f0ab624b44c183db0dea22944328b9902490b5e09181a51de612b416b83c32009048e16c812305b90dce28d8124807701ac000803a86d721e44684369926624d41a28c1c82471ba4091900486630cc4196ccb906c60cb2198c33114f201fc1b284af0b260f0c936433186d20cc454081c78ac2071a1b4c4af06630f14838432d8a2632e453c81a5065a0b6c374850520090cb665c81a50a2629e4252859b1bba071a184c1a103ed0c0e693945d079212b2179c68912590b8e11e833e85ab22d44618d150f010b1642a8a730af21c3c1d483848093176406586c70091076614a818b03b206da15cd59f284d0ac626c8aa8855f0c4c6dc42ad856600445a1409f87ce0fa404f42a58a4a4252151c77f055a06342bf4265958a19fc7d0424f8b96001a109c6ef14ea399a0fdc2fb052a3e2a0fac5751eb9075e26c90b0838f157c0c041b5866e12b20d9c2130546403a067c4d300b61b1c18483af019d061e26c827d001207ec284844b00c2558c4d0804d03e222ec71d417782aa00f2090c185024220020b4c6f3113e29cc2808e7514ad054e749957682a314847de853c8297148483b41218dc21b9419641199cd615ec2bc8185076104562b285672575042e0a29220819b0334a1340f18c3a1d72075c00d0839039e02d84b681cb1a2c0c340e380221102070c00d02d1029e053880881130224085400f81ca003a066c0e1001d029e075800e80db01b4007407180e2003a025c04b001d002e00580a6816b0a540dc8f7e8167234417e88e8810b30ec46a40518c86004402a8051016a02cc06680848167190c02a8051016a03342e480b3002218fc31b875103f227fa066c55d019902d61578933002224dc02a80b51225033608c942e816b18dc49886ef06ee227c44e8a73147e3b1c6b38a91088d02ce2ae93ab081e33941f3936900eb4a7c4f04051802218fc02a80b500a202cc4bd93310366243a028c55d016a014432180550232470c0088f2f0b921bac090814b0562039c03a8da109564a1c1328534816718fc0288055002218dc79780f50c2202cc056827d09aa03340e880e301e204549c581d70dde534c44e40f192fa4b5407841158de63da444e891129a6240a071c91f1242249447e891705f61bbc28d88bd116222945f4867306a2222406dc4fd03e903369978b43273a4efc6cd891f0a3622f437884e90ce219cc44e8391147e3ef2059c01100aa18dc79780f50c2202cc9ce932f168654ac6c688fd0de222c444f889d06a229cc51f870f1a2a3dbc69880bd89fa26fa059c64300a2470c05a86410c7e4004059814b024d02ce321805500a204648e180b51e5e15740a8800f01ce01d46d084ab09be2f9480d8c0680a318fc02a861102ee02f4028897b124224344a180cd11bd01462ae86110c7e004402a80bd016a17240289331016624944a388e311f624441818065115902ce5a1942102a6515447e8b7b00ca22d441687e1093a398c22740518c2218fc02a80110c6e02d405e855d0c8617240908f2f01ea047401a80e3036a137489886eb0a560a4c67284f309da283c00785f909ea04540be805101b605240d883710166251448788e1025a0be453340b38e1e22d43f080b3128e238c227891081671c3c45c884b115e1fd445b8889116a1fb417582f30166233446788dd049e234a059c2f901663d9c48541b58ea228aa066c065181d02f605e81770022015499780bd016a18fc31b80550c8615742e480cd0242384401a8e451d0a) (ReplayFast.packedGroup 6 0x29e49a893326da28b449b936d0e5624bc47f86f3113e29cc3c04055818a02fc256400781de029c2768509230e368400881390e9e015410880fb0482236c27980190dd6158c2ff80070dae2b9a09cc0ef014e13b42848da10022461c78a8055042203ec1a2837109ea24dc1c589350e2622bc51f823e814f01548c38147028a34b40ac841e80ab461c0188b69028e03bc1a18bcb014d006609c801900aa07120acc0ef067a3c5420481ef02ce009a02ac15900aa074e4da8ad10422470a0acc3c30abe003409c801901de00bc76582a702b2066c6d0415983a6093c0ac419b801a00bc8e1821d083e12bc7ab840523da448a09cc0ef005e4b6409c91c31b42107c0a3819b095e0714202840f004e087408b8f56838b4b6408780a683370f0c087926e827303bc09c83c3230e043ca038f1482734b6407781391e2a1ba415381d30bae05661e6859b04920b8a09cc011126e03bc1b88147071613b40f885c90ba62cfc81283fe803303bc0a38da1003205640f88007028e03bc6d0801902b207c412784ad09da066c0a18139038a358c26f415981de051c6d081430b1a501c1e18055230e0564a1341c594c2049c1f39186803303bc0a384ed1b42066c25084a503e207141278019062a32a20e2c0ef09da128428590f12162043c0e241f18062074c1f6855f16d1066e28381ab034a40b45fa84a5038e093c2cc4191a2c6509a0b8c0112a35057695e888482b708ac955412bab121c3c49488af147e146cadf412986e624a2085c863106e21e455c88d6808753844b540418fee0a744cd8d6706ee373c7b18f8b08a636c4016804300821f544038cc9064e089c74040f9863e0c9c07c8128820b15842af812e812f2ba47018097147e0aac397826105ce3b5a07dc02f027d03962cc839b141d037e2808da281af071c257406b8c6e0c5a02cc56307ce1714264810b099d0116762827e807f103c20f80ea807708f4207918680530f6c04982f90fd22ba48628b611dee21e486587ac80370acc0088b430076074400d87f714e60d2c14b90e10e2608cc213876703e21ed4403803f005200040ae819a8077004401d80d712fa2a84539834b05661c4c9c58d0e807f006c3fb837502ba00a201dc01b0fee29cc1a5871309fe0ddc1ba815d00760744156403b94e643841a58713084e006c14b81f1100e00a600d8a7321c208cc1a58713084e1e1c3ea87830f821d9c3da87f7052e06445b68207008a037c014812b07ed006e550829706960b0400d87f714e643843898427020a00ec2b7803f00b21d9c00f87b5100e17a40724059852e29cc00880d70fee3a8402c8aa106960fe202cc37712f900fe550829706960b045398713020a438464687f7092200fc02c82291d420c9409580df0f661e7c0354059807e124408284270ece1e84035403b95420a5c1a582c114e61c4c0828c8d0076124401f806b14e60d2c38990e1084e00443fb82970f361e843d78767171608a47508961064a0dec06f403b95420a5c1a582c114e61c4c08290e1084e323406b880700760c1c02c895d1ea24b1a01dc29714e64384ac485e515420d2c1608c8d01ae0acc01d947312b900ee539834b0e26041487084270fee0a5c5c588010ece1e1c3da87a10faa00ec1bc820680370044159801b03a22d0a00dc01b02b629cc870862506961c4c7528d090fee03ea00dc31b05661c2c53980d700221abc87086110c4a0d2c389801b091a109c7528d090fee2a8414b923912ba4cbc2ae824f0b2e05f464682c1020a1d9c3c387a10faa10d200dca7301ae0af4008894302e21f343d78e6712fa0d2c38990e10fee2a8414b8e23060a0b04248805f06f2201c00d8320857b29cc00890e10c4a3a941a58d090e261fdc0ad82bd128e388c07dc30501f63dec1f9815d1f461f42182ca7321c218941a58713084e3a9468487f7052e1d9c3c381f10f6a1f0c3ea880703220fcc0228400857b056c53990e10c4a0d2c38984271d4a34243fb8aa1052e399c0b887870f5e1f343e183f306f20af41828191000210060ae951686f329cc733834b0e2643843fb82970922017c40380df025610020adca730696004438990e1084e3a9468487f715420a5c1598c8d05820c1c08287670f0e1ed43d087d50076124402f880708024e2c00dc37906f6006c0ad440186ea4cac200801a87ef3ba41ba43f386960a5c1908f7b04b23ba210dc625127507c6119921d07ed078e41981e281af035c09240e5863e0c940958e3681af10e43fb8a7306960a5c68d90e10e26184421384f501ae15bc072817d0466328c25887870f86000c0e8819102ba2de493740e594e60d2c38984f507e62a8414b8c8d0582015c15984ab09b20eba06bca7306961c4c87084271a3610e435787f7052e56242f280d7003e0ddc75040d794e64384ac4834b0e2613d4308843907e62a8414b831b15a2035c1608057095e327c0f883c91c760394a468023004a09dc8cb841f08ce425c10d8af081af29cc870834b0e2613d45c585e5084e346c3fb8297030a15cc3c387670faa1ed410380d709da145c1bb8db306ea0114206434985f20d246b3443994e610e4a628930887329cc870861106960fcc18d893112563424030892e886b0be401d442f86de4294546406b85f201aa1f9ca730e160acc18d83f2883b1c1c25582f519e50c5e2b18316881b)))) (q (q (q (ReplayFast.packedGroup 6 0x1040008db0838f071c2c5958281af0cb41e280d6849b1b842ba882a847b01f49bd41f18e4a0d1477541e585361d7a015c52100561caa0ecc01b1b5105e60c2883f02f1073668a8994834f0ee42a386ef08ee2ee4254889f114a062c0c681851616069c1fd82c31c2e492a0e5c4750f61007611a87fd10e60d5400e810318b618ca0bcc2c7180222c427f823102f106de379889f154229cc5c5818b0efe088c7a89274811f40ac1e2859b05a612ba046cdcf011e02344f141a9852a3d8a0ccc54704ca054a04cc09905da04cc623403b848e142401d918707c90626802808481cf06a4073407587be01d201dc50900761c6c5684075881e158c83d84af1b060e6c03a803482af00c492c41518d3e48f209ac2951df1043e03c80311421038e453884b113a28fc0a840ab89fa0e5a014c011126e24b402889270052134c49483db02521364468887911a224b4159883d106e1fcc4618ac50e560ebc14a8f8b1a0a096c2d189e309123242014c011005202aa05ac861118204d2055c92d126e000c48988e901c61abc0288927056602d4087892b036e0d44055410f8ba611fa05ac8e9125a06e417b8937125e306c6358517025221a426687f3052102ae17b81d88053038c0288927125a0acc2ec8c8703e224dc46883af052a02ac27a84fd09fe03fc094892907b600a443c8d0517aa1f7441b81bd06fe10744618351158a26fa055c051124e038c2ec8c87125a0acc0ab810f016a02ac2534157852a014449385d903e2234449b82b3075e24ac0248547025224a482e83db00521a045ea88af108a0dfc5c5923e821f0144493829501c617640f888d1125a24dc15983af0786055c094892903320f6c0148d05021e2f544578845037a24bc1bf87130176401a0abc3c30bb207c400b8937019e03fc19b9187021e02ac8e18f0107ea162c145813104e207da071c12512621c2c0288927125a0acc393948f0ea2018c49484d31bf6175c001891302ae129c05a84f501c60bca0abc70b209a523a09dc60922a61b6a078c1cb039a124c13987ca80a30044028409d8e9232ac09d923d24e10146246806f122600f449b84f900a202245a181991be2542c1bb8129116a22bc85686c70fc21fd41d780f111fd0146246809d00a201bc489803d0ab6172449b84f90e160ec40ab8b3b07c1055e246809d00a20ec40378913126e13e40ab8b332895055e49b81570252145c246809d00a20ec401e85c90e1632d40378913047a131c0f28189078e2ca41f4841309de532401a824d1336148428f84f9118229cc38787131d624a420abc48d013a0144037893709f250dc87c4051807a156c028409d925613e463d8937091a01bc178824f0e5e04a4a9b84f902ae22bc3fa88b50fc2244c01e89310b9a0224a858b4311fe03c404e8e0e849f13e44608a7302af1234389803d00de542c044900c80a301bc028842e822304440ab4145925e24c449688e9053a0512121ce951ea1038e37591870786172402880e281fb09ac07e42418abe0e742ca423f8552420a11ec03d0b9232d42ad806f079e2b6461c8e13200a0f0428a86c4846f18743bf4233a60e156c2e4847284571f3c4ca422980be26ca030c05100c1089e15385c90ba201bc3758f3d077a1cd437f84ac807714243a680e900763c6a10ec4f514ad06de0c5829505ee0aec5248aa10c6206da103c671132907c6188827a83df466439641c5874207120e4c1a30bae0c342658bd0838b0f8caa4419b850a461a017c033005e0a020bfc2fd13a1059e6b38e051b9d058676c830282bb136418782d6828b11b49b740e781ce1d1402d8145223e14ca0acc30b2499051e01986eb21ba30620a2c281006a50f439f41398362225a091c07d0616068c091412b8ada2e7c1b0847a80330f1400c410984860c2207dc1c302c103060d19021061a30e42518122814f01fc0e38ded004d0136026859a812302442a7866b02fe1cac46188c110c61e342d284491ae502465878bc3161a02449fb8133132a19ac6b985ef014e22d44318a9717060b8437840a78e221c3c0838227083226f2048c54f0cd602444628ebf1d8a09640ae953a812319ac44488650d6a09445c140558cd6229444e8889147e3b1435a40318abe158497640198c961672005c26f12ad001e01780ef000e003407d800b054e3b2c0a38b6b09e5002e07d8007001a03bc005870b0a12002420f84ed07de1014060819b23da1944392400b81f6001c006801901de00bc053800b0a2e051c76586e9006201544608a7303da0fbc2534055802224dc49795bf1c961cac08480908063001c00680fb01de00bc00581471d961ba400880a70262145c49b80190062136449a8055083e13d424f838f074e22bc1f88a3f01a6392c39580918392173452f405581f6001c01884e3192a12bc0cd80212161002e01780ef01f6029c0988011126e0064003800d006213b4279825509ea142c64a83a5001624d4ac4838f115e015426c815702920dc457b8a850cc60ec42e68d5480ab0e3c4578a3f0252004449b95bf1c9602442e68174801724dc00584d900aa0b4438287511d6e04ac977877282634da412a8f0a814f03ec00c80ef005e029c9b484ed04aa13d453080a1046d03ee0038131081e15a420f91c30422521c1248f56814f004400c893326da03bc08f80a70a2e4bbc27684f50af9) (ReplayFast.packedGroup 6 0x6c41f380eb11861fb48ac808b14c1016601f8369009f00fc02e80a309a6055403780590ac61bac06c85b7009d01be004805c807f00fc494405d807e24a403785c90ba2017449a8011126e1d445f780b300ea403427a807706d24cea03bc5c9000e05ea03ac007122622d445787ed147e266c0b38369076101be02e8011126a01443a88dfb124d00fe0378011011201d44988937000e244c1b984b31ace2304539803f126a1d4402892a503f2086a01fc373002224dc00389131ace231c42588c3106e20b403780750012158c74b84b300220224a5786eb200a103c03b809d023a00fc27a89c90e3a51444138158813b12cc0ba814707a209dc0ef84f528a101de004840f0ac62ab44288c850b6a09dc42789c880eb004449b8373000e244c6b388c3106e12cc03783732ba901be0378077002224dc003815506e612cc489809d0ac652bc3758d67200a231c425893100ea13d45f14075881e107c03a409d802224dc004934f076252a44628889018101de0088937000e030c0308009126a24c4a41892e80b3134c2b1805924b901be02d805d80ba24d2025c0a301d900fe003803e8077001ca5e401380b624d40288927125a00440094023800e244c14e8ff71b9e22fc4944013800e244c00980230165004e0038913126e004c011c1551685004e07f84f511a21abc003891306ee0a7447481b902fe004c51087ef0fe21a0433f876f1096076c0ee814b02b50086003874501cd001e01080230076001c014403b8076012c02d8935025201440038021125224b447f8927002224dc0aa936111a2230c41b8878809700ec0038021126224bc47f8077126a185479640498456081201dc03b125601bc010803b0092016c49a9589013a24dc0038c97009602d4497404b800e24b2024c0210046004401d8007082900ee0378021007600240ae8049126900ee269803b078612b46a2855f1a0242c2024c007005223fa01dd2d909a6012495d84ab0a16012495d826f004e012498592bb002e134c25584ad04de00ec8c38007004241340cf83f502621bac0d58e5f04ce162c0fb83128093134c00382b48077134c00392d90096549c0da4007800e184401d855b00de216c1b7403b800e0084ac48023801224d2003c0070076008c119806e800f012411085cd004601bc0108007260e034c0548a6f05020b3c03780490442001c01080230b9a4c1c06980a914de0a0402d893504f648a401d856501c216fc6f981b109ea02fc38740a980de008c01d80490152016c49a85cd00421bf406e80e1094e07b449588b511d224bc47f885710390376011803b062601bc05486fd000e00842e68221260e034c01a805b230e567c1e9812f0dd6309c82240d38066051c374856518b102a615882ae809300840048011004602a449a8129004200ec1d889370e56230c462885711120122054c021076202a442a888501832e2449840a980220084004803b126a0ec4011806f0ea201245368dfb110a1f645398931203213d463440499712037448583cb12b500ee03b893500de0554153801100ba1d4400382270dd64c1c6fd83bd0aca02a415c402380de008401180c101a5008e01d8023002201bc2e88dfb09a61d44024855b03cd03ce269826f02c212b2011c02101a601bc079803b126a0ebc07d88ff044224dc094806f01e6008414a8023118624bc16a872a80471fb401181b12482001c91440fb807601bc2e88151025203ec0798021196a064c08489368327156c037802107ae20e44c481e310660a041b7814104d504262ad8017075e1c9c72588c30fda23fc14a8023036249042118dcb183e00bc084836d1d05054601d806f0042004400380d30ea226242ad900b0dd629dc8c340bf916a1fb41d78b9b004500ee004802180de16b4010959f017d00860e9803b017e356419c81511fe62684308802104e6198c49a84f50252301409241518b5a00841398007096a4fb205fc5ad04e600ec1388d59054e02fc2fd85f9067e092446d89c702a20efc1e180270cc206b408b8a030d161afc36086bd0956073c381819317a5054625784a7022e075a05fc5ad007609cc138827f1369008e1d682ee804309cc01d85ad0042008c00782708047134c6a2802307860e6c13e8302804300842d68273007602fc013826f02a2066c138d1870c02518a0cdc5ad004202fc013826f02a2101c8cb4151809635642b484072b4902fe01d80210422054405f8f1482a300ec0108151042216b4197827082a3084419d80bf936a461a010c4d304e600ec2fb85fb0bf239843758d0128c60cfc01089a11a4a3cbc49a80bf02a2066c1f380110052206a0a8c4d30736139426440bf89a6129c64f839b000a133c26480bf02a2500a010c0211fe60eda139c03b0f9609cc13fc2170422001c88191c3006a117c79995a306723562139c03b0f9609c4374933f230d09c66ac959f068500ee01d83350b5a3564acf426f89a60b2a01dc5ad000e00441b89313071a3e7401d84ed09e2103ca31826f0ac6001c07f82808077004449b85ad007624d427a91c3259e518c1e98563068a236c3898d97115e138c51f872f0252134c63b426f89b20f62135cd1f15e60cfa05ac2c50169096e811813e84970a2c12542558f9a206410283930be109465db8496849f18dc2ae86090c0e456c93240418ad64342000ca91053a)) (q (ReplayFast.packedGroup 6 0x18320ddce5709d506e628b8e4a836700148bc4083947e020a0cfc2f1010724dc041893081af0124503404d8022035c792851101120134928835d033e02a20bfd51d2b7d0136008804d01ae3c941ae82f10a22022420484eb0a2e4d22054c6f3113a28fc49b81291af101360cf808901ae0d747928511009a06e4178817f07120d941b181bb295e087c0d984af1c7649bc1df86c509d65324054936924520a244dc41bb8de6227451f82f11add06e603081ad835a12aa0bfc9370dee29040bf41b3859a1c5a097c12f15361c920d8c1b1159106b6a5294ed094d035e284801101ae1c940d986390101035e0088089033e0cc4495892f0e461c942a486110de2227c42a85790752035a0a6c14d0a2e313a06bc4af00fe06b2026cf2506ba194c1e280d7009a12ba0dad1d5238906c639181ad953602020cfc011126e00f40c991f505ea067c04481ab8e4e06a617881291621067e1ae901483371bbc0444193ab8e02220c3c92b1a3a15e20c0c027197212ac08b872482ff1424393808114d2330a0bdc0e923a6361cacf417793c61e3c8ac87a7013505d61be8681037a07ba0b8c567189905561f4815482cf1ba42b4959f06810586013850f0e4902fe69a8409232a13c42758141017d057627d84f706ad056e339820682b334c468a82070e55055622c828c82a3481430340099a6200220a5c6071146481208ac0ff022902fe01a8215017d051e23b81450dde07cc3399081113e13fc27e8a7319ee08b438841458b5e1bba09cc55b161104c620484ea825f0204391411d870a25e208ac10127e903862ad85c701c21652085c50f004d011e2a787271a7a02042ea8101008e145c9b48cdf051223043c681090216143c286871d004e0684104824a82171c9427891ed07fa090421485f5230e1b640ff827506850426272959f0e4a157c19991ec808f1754080804701d2567c2af82410b2a522c06940478baa13b4279850f0a1a09042089417004e1154145804682031584653404984b2012207fc55f0786165207dc5d503462b940e3859c81e70f149f98591034a04aa010cac9054e52bc375850f0a1a1594013959f01960084976811526d20292022c045050503761f380dc815f146c05740ed8dc607d2048c615012103ae164829e801b159400683e702e9039e17d81a881bb15a40e240338066098a06cc70b0f21021e043805c81a717541a740cf8616130a065c0250355030e2b292268183158c71c40bf8ac6278205cc55b017102d63778be909d2227c44e88a709fe13f45398a3f10963a941308fbd1d1d00a69858028800f001c9b640b3800e05c2054c00729d502960038d068147001c6b1409d800e28e2049c00723c5022600389328103001c3a94077800e25ba03ac00712e901be003874e80db001c4bd4061800e137a02ec0071285016e003890c80b3001c2f04051800e2572027c0070bc5012e00385de807f0654a6c4017802e494201ec007240224ca01dc3a9216500a603694268047001c134402186b208242384017a48e10dc11e90e723ea40ac8d74013800e24dc7288a431265002628f8446800f008c494801311a2024c004812911fe001c48983490249004e00980170042249a00bc0231252001c4898011126e2c0c463884b002e24c400488ff118211dc094854102021fdc461883705e202b48a084811ffa0b1c5758dad07220d1c100831e8047008c01e8013004600240038017122617440088029126a0eac2438931075e24ac49388ff11a20ee4032803b10521f745f5849b10f63f6427b8e0d068e08da01dc937000e244c51f87e9133604e41c14029809e008e00b8029125a008c0094029801223fc00389130b3e0044014893501462d0a011c5d1002206ea010c017000e2b0400881870ea1005e0088007122600245a1805b126a01444938937000e016c49a80cf0012001c489812903b223fa009c0110076002601f803d02aa012c0048013002e0202009c013001200fc065803c802f002418680170bae3c640e440138012012c01f8013126a016c010805c802724a4003803f125a012c00480171c9256241ed892f1e5a228449b82f119110026008803f0012004c0114009801224d4028804b007e001c489892700221d4402c8a6d05ea0bc40a24059802200fc01140098012012e01f804b0079013e0288926804704a4011404b809e00fc025805b00b2028c0528d5f0bba03cc53786cd0301016602581b30e8a016c027805900bb001c49b8017007e3924178920b118624c4496866b0252042c4944059800e244c02581b30e8a24dc02d804f007e0f72025c01100b2012c01f893700ba1304657948e80b3012c003803f14da37ec186801300c21772025c04f007e00443a8805900de012c009406f9252004449b803f0252013c03788c3106e0dac496406f800e35e202ec129007e013c011c937000e0bc4059802280b324dc003803f05ea0c3400982f10252008e36f8022809f05dc01fc05d007e013c03b85d100b20554037405980ba00fc027807700b60ec405280750ba2016203bc66300b60ec42b1817324b9013e02e8007009e17242ad8cf5001101d626994af01e603641f3818080b30174037803e809f00fc02e804f00b2121c037c3690011016602e8009007e017402d8017000e244c2b18059061a1744008811d0dd624dc14790051336) (ReplayFast.packedGroup 6 0xe4324892d0cea03844899537070e230c4748a9715ca068c9a586e900624392070c6750072005432482a706ba011c4c288e9018f1bccab988a4811704a4494892d2b7e120409b88c31182201c16f8a94810301dc01c80150c923a642e3855b097e020400386f3113a28fc0458127027205b464a80a50a2e14ac9b481e31af248a416481090799029674c816d0ab6192427584f30a1e14349d280d301c1022e494818311fd020601c8649097e0ea42e380b900a6064c379889d147e04a46bc8929043a2b22029c053024d01de0028926802b022400a89368043215405286a7149a15240908e0d100e0a6c79d849b056e4b0a00ac0152b8624ac00a86ef125e152400289270072227c44e8a3f0e5609846bc8d150cf6025c4ca89290042001c47f8295100e04847324015800a147c2908015192e249c497892d0cea1bbc44f88a5113a219451f9323273201368e482e4802b04a4290851f0a36145c0028927125e24ac00a800711fe1bcc44f889d147e1fa4026872d0f1a2a842a4837d052a1e143b48995100e1ea441084831cca106c0c28fd902c6113c55f82ee809b249c00386f3113a1fa444f88ff125624bc2a485210a3e146c28b87290cfa1e143d48b5b1f6e022c026809a802b24bc01c80050042244c17880151336230c54b819a802b24ac49386631f1a1ddc03b830105fe571c01e80150b9e0a34040819a814b2dc408b408187a222941dc881480ef1bc402ac89f113a28fc3f48dcf0002022c026c0ad01490086a57802106ba2a6c0748f10809314340984039811201240408005007218fc1d18a270e3e046c6678367048a053a01cc039009202040028927126224ac4968e97034e23fa01cc049010200e41d183bb0b962d0c667891280731bbc44e8a3f0092158c04089370072266c489804d00aa1a6c34c803526d203bc06384f30a1a17e4301840f23da461c12d404d8dde227451f94a880730014493893112561bbc44e87e9147e227c0248563010224dc331804d11fe01dc003803880ef359c489805585d2028c287819680730a5433986710cc61484394815b005a04843e28e650071013602480811d2d012604486ef113a28fc026893700924a740408ccf2a6d01363778049192e24dc94e8005113e229444e88550f1a219451f8927125e24c44958d1d125a061c02695b3140e40cc9f180550b4e0c6c0b18225082d01260248b0f033d0136721892f126224ac48981e10dde227c44e878d147e281c6898ec70e5a0c7410189951cca09b2024c081009234f404080491cde47a2024c081000a01240998d1d009901260028611198e01341ae82a7025e10ec013820d295e1bac024856525d9013618d893700ee001c18d86f31256001c49b88ff125e24c49f1818d113a28fc4528889113e1e34026407780ee2502099c35d0e4104be1ae81b0822f1a9c3bf40d79ec6478204cd141000e227451f87e92a6e2a44493809912510136090804c80ef01dc49f40c98cc6474a04bc481012d031e34d8699006a03bc27784090bf247ba051c9a102a100e61758807007206fc0e8804e8133026468b8b3880ef0e6449d89010a92001c3788baf113e229444e818d030a1e344448a3f009901c60d28278809b2f0c75f8667088a04cc06b404984ae11ac7884005811200440248913126e013447f80070de6227451f889f1542000c14b80050a1201dc32485d500e21c941a282bb02fa22ec1bb939880ef0014040926a8093001424a808100ee24b4377889d147e22944328649126e013447f80070a120124392892f273247b48748b8319be2e6412e8133078a1e3c1ea81f100f70a640f24077800a171c32480ff230e049a038c5c70c9203fc74c8b730ab614243928287048a49a40868181062e1a142768be51c3a170a002c01100090126284824702f60202002c9370112013400280770a12028c28b82f11621001649b8077009a1424051852b26d201240028088809314241238217010206d431c840923dd0016026800700ee142405185270a56145c379889d147e00142578e3b02d649bc78d8081025e2a6c1af832f1f2a1bacacf816f26aa56fa002c077009a14240518517000e1bcc44e8a3f11fe00146f7807b025e47b41df80711b7656fa002c057009a14240518517000e1bcc44f8aa1000a49bc27883fd12563f64497804d000e1bcc44e8a3f0e5619ec2a4872f113e1e3442a850906361a9c14a837f03e201247cb40a3837613b427584d5036501de03b81ad126d01de28480a300ee013484d86390e4a32dc08b8367194208ec12281bd095e129ca528061081e031c06480710ad6271436181fd297906b604480a30a1206b40308077009a001c379889d147e06e42578e3b09d6145c6bc41b9809a001c28481ad094601ec54d8d790a12136ca8e829703e1028e2848077014605ee31c872523da044e20491cc816f05ec07791d48147022449b804d000e1bcc44e807701662a6c09780b7095612bc0308e3b24de3e54275811301de567c5f28517096a28fc94480a32b7e173c0dc40b7816604bc1a2804d00ae001c05b41b98386170a05bc0b70de502ce074926f095e129c03d806080ef142403b808106321e8a03bc081126e091c03b8509009a001c379889d147e020412389370372330a03bc07500a201dc0598c42822f045c08681c583d212ba0dece3b208a))) (q (q (ReplayFast.packedGroup 6 0x2c4037805d00ce158c34280690c22349428580310066017a018c6f3113e29cc7108031125101a620186d480cf0c6cac486f31162227c44e8a9706a20d4c42a8a730f1a28fc3f4892f20d63884a0d8099052a3d8c16a818504aa1dfa02ec8ff00b71bcc44f801b1225014ea8e8d78805724ac498800511fe167c03780b100a21bc4600889f114a227445388b109fa13fc42a8aa10ede28fc425835111d21dfc0c5881d04a63d6443e8f510056088c74740518c2256242b186850c12181c8ad8a3b0275011e285805e80631bcc44f8a730e221c3c0838b8b113a2ba43f48aa110aa1dfc3c1851b0fc601ec0bc857b04860afa011c3771f16035a010c0070022008c028805d004201d401887eb110a2304002893700da189402d82951f1634c4033804700a622d442b882d00d226f408c848501bd01a61a8818d1e11014e5c580951379011e4ca815b154a3b8a018c00500460144036802100ea017402d8a73012a18943878e6710aa0a845508a4d00d203b402340238046240417d80050046251449d89010042250460886f109fa13fc44f889d002229cc51f87e9128e2e2c7b789bd01ce0732011c02100462414003800512be4b6c4ad86f3113e29cc1498ea5012a138444e8a3f1ede038c69889be8047001c01180210062014a011c0070022001401080530046227c090889d147e25dc49b8f6f052a345469889951cca03440454053800a243cabc890a8093001457340218112249c00380050d5e00844af92db120a1bcc44f889d114e29345398293147e1fa4425838f0e261c3c2f2801106a2007c4b083b52152038c726849d00ca039c1c840218022038402980e1004200c6379889f149a2a8453980a48043001437988a7109622743f48a3f113e2a8452680e112fe034405181210b9e345408184b30092248c08480ad0042422c72a8e4d090600c2010c0050de6227c27a84fb004225c4060805e8213001414a88e1025a01947b9818d02ba1272081c00512fe28fc68a92ef012e254a070c0050022243c48884f90de643bc1dc908b113e227445380e30c6218bc5a286e5149a28fc3f4884b093a393408189bd1ec62652058c0051269014e00886f3113e29345398aa100a602965c580b101c20292058c6f3113e1b8c372806880a7001437988a71096227451f88a510ca227c550885512fe25a42a38121217a0a540298807238e14847de80e31c1a02c427d877e81c31b842a6854b01be08a412682be80cf0d4c281806703a901a642a8a4d14e604844038b8b1cce0a6c79d8069093503761a98a2f168902de0748d25016d033e2a3826503f6054a052c6f5113e0484377889f14e62e2c42a821318621dfc70689a505363cec3ce906e814700145508a4d10aa257c0688121000a23e4a2f8a511c4a285c7238fcb1e0a109c11a8228813724a457487e9147e12040b482ab054a26f407389948133147c33d8a9e8017325c005408b90aa29344038da50932011a040c29d0a8e11344d28fb7090605da02fd36900bd01de47986670c26051202fcd3713ea13b202ac40f01ba0e9a024c4b3113a28fc6e2899b06ee145c02a404789360a8c02f8f50807305345e1400580220012018c75b0f4a265404d8134802b24f4475931f035e29fa002c0050072005401880470092244c5a185d5204d01c634281c08093157431c83a31a7e356c20493c520e204f4085403180620222023c039002a18e40248015007218e405b91ed0432011c0388a93042e059c99e4071a3da0cfc1088160808f18e405b91ed008e13cc108840f259101262868112808f012408584ec80830d1406a4031926e001401880070de6227451f87e9008e01041789141124e24ac47f8913125a151c17588771a2643a48e44041808e001401880070de6227451f80150072249c49588ff125a0a54020837d06fe014e2a386f3113a28fc44f90e902423e4c4d240418c721cb439786630a2e474c02093f50a1e1434013814b23da08440b34047800a00c400386f3113a28fc01c80150bca1abc2cf804705e254dc6bc80990a2e12cc489852100a9011e00a80390c721a142b186070812474c05b8fd70082052c8c391ed067a2a4c28793f48063005401c80050062011c49382f11256244c49686ef0a8e0a740ba8b11134a227428f851b0a42120c24287e9239205dc180910a808f18e405b835d159211c4287850d1d9900c601c80150c721a142b18d351e92474c3048409200a3c94838850f09c6139c051814b041e08e4105838905b600d497692bb0222052200ac089125e24dc02380810062153c00a803900a6001c379889d147e35e428b892d0c92171c25f81270272325405240538a9e151401c864915ca24b42e38052808f005401c864900ee00c43708047000e1bcc44f8aa1149a153c49680710071020649b80310a9e151403b8039002a192449685c7097e0ea41d9808101161bcc9a58007019e064a045c2f10dc61b8401c8649113e227452687f7147e125ca9b8d7909ea17aca8e8725068a0c7a040c6e10072192402380070de6227c5268aa100e323fc37086491d3212fc0be83a904a23c12023c2a706ba2b244c284f50a1e14345a38071004d00c649b8077007200543248081011600c400386f3113e229444e8865147e56fc47f892d27320a5433a82f1100e011c19588e88063005403b80810116) (ReplayFast.packedGroup 6 0x2274071851f147e1fa404040178006000401e95c7002e13549239005073654c42644017802e000a004c78b0039000605880110046015c01693fd0006002400086110de2227451f89372a6e198c8e98036805b008c02b8003001200042e380450ab6184405c802580de12f40954023804a008c02d40258006002401286111e5e01fc28584af0786164c8028f74804b000c0008009004a00b41e180368047000c00080090b8e01140118b73004e01fc28584af07861bcc44f8a730086067411f8cd31c6100b6001813d014e01a425740238b8e01140358e1d00e10026008806500461bc444f885514e600b444e8a3f008224dc03980091acd01deac48855125e24ac1c0892680eb000c27a8d6907520272011c91300ca5624378889f14e61c4460086af004624da039c0652b123004011c34d0de222743f48a3f020e00042cf802300e62cd468a867b0cfa02f2039c34d0de2227451f889f10aa041c2a48f891a263f02016d589071e1c44083891d123215247c4802c806b000c31e8d250d0a158c2e7900b161205c40b9808b006a01cc066406580020194378889f14e6403403a8005800a13d40018563295e1bac0c4840f0d8901d6378889d147e0004036c0030022158ca57893703120324a9b40658002004403280a880470a74011406580061a142b18d5f0312030c0b9840f0b9e03f4501405b85e21bcc041889c80af43bc49340538c4a028a012c563004a141c05f40458006156c9d84043a9f649ba000c011000101062d886f080634984001402d800e246400fc0211ef9000600082f10025000649b892d05e201bc00086f1113a28fc7e6872d0cc6093c4974001816224dc495800112261bcc44e8a3f003e4ba4021401f803e1bca000c4b3008201d4018806d008a02642a3829d02ea1bc444f889d0fee28fc3f4872d15223f34689910b1b9e00b43c28001011a1f543da839501f23ba48374041925a24ac48989370dde007e44f88a5113a29cc4328a3f1c02007a003c2b30007022447f80b1000e000c378889f126229cc44e87e9147e004449b8d3103f63a9468d8f6f132a3acc4de4003800e000a00fca731d62344c0cc40038022000a00dc8e9018e24ba001c0030111003e0578928800702c449b8003001e006c02b86f3113e22745398a3f11fe0104497401b926e003c00d80b10de6227c00185c70ab615bc262801f11fe1bcc44f8a731a36227449384f91362026a00fcb0920164da401a80ef09da13cc27a807b085a019c07a88ff113e29cc3878713046a007c493401b926e02c4001800f16e6156c069850b00ca1bcc44e8a3f0036016c059401b8de6227451f889f11fe006c029406580062dcc2ad80d30a16171c584900b26d2462401a405780d62134717400f811224dc0078077124e02c437980030ade43bc47f889f14e613e43898345046a0a4c0578929003f007c055892e803f229c425889f149a1abc2f2801f016e108421282190a76127428b805700ca13cc468840f230e0faa03bc6f3113e29cc47f80771ea602c203bc07700362452007c00f011102ae44f889d14e628fc020cd1b0081003e007893680b701bc060400f801e2d0c48980030de201bc44e8a3f018202c444e8a3f113e29ccadf892f0156016c48340ab913e29cc055889d147e2294432854f0cea3f342d288ff2646346c05d825d1e0d030612786630e561cb428b8371016e296c13840698a16009a02dcd1b12c6010605d80ab0181003e001806f001e010448889031a5e198c1279174808324dc058800f0de6227451f889f00de000c00d80411bea175431b8adf01fe461a020d4a902fe198c127400f91fe02c449b800300de016c02083c50786003c06b83c50786003c2ea8b9f05160344013400fa30e17542ae863700d2034c08091d5001e0e7c0c840418baa2b8c067934b113a28fcadf85171132040407f859d230e05f40d0804081af1964068c0e90a1649ba020d59f238612bc08a805726d201045d040cf89aa04146a2822e8007000c04440c18efe34543c0872b0e5a147c29c4005800a1f5a05ac00504bd021e0028086815b00148d640a5800a4c02051c005258902660029496812b00146a6408b800a400a03dc0051a8501be002806e80ef00144a24075800a25a2036c00512fd019e002851480bb001432f4045800a257a018c0051245000e4958011000624b449b88ff000a00c449a40338a0e18ec08940318de22294432889d147e227c2a3885514e600843f4829501ba033a010c6310e2208c42bd4003802224dc01088ff0162000c0e8803100ba1bc444f88a5113a29cc00d8889147e3a9468d89191ede11dc84c806701b63002018c0050d5e4d3c0188859028900c600286af269e074460886f109fa227c452889d09fe29cc4448a3f1d4a1e1c4de87db008a1aec29b8158800702c401088ff00061bc444f88a5113a229c5398889147e212c752803300ba23bc48c8d1b1ede11dc6df80670e1e13f401840678c2218ac4df811f0055017647f802101621bc444f8a731d4a1894710871106a626f40a38145036e056c29080b48067001447f802101621bc444f8a73114a2224357934f071e13f46fe86f1113a28fc7b7889f14e6346c75288a7109622943b780770316094c018c9bf08ee14846f04021926e24ac0108930805734d467f4021800a00ac47f80210b9e)) (q (ReplayFast.packedGroup 6 0x1e00380230249001e00080150019000e0028001008a01d400180830aca567c01640058022001400380091b1a1bd4452886500161bd444f885514e6325cac48001063630047b280211f12041c0374005809224dc00780070009003e0008007001b011401980b700b601e4645805c800f00440078c972b12001c0e88009007a4d2c600889f10aa293453987111256249c08382a101be00845d8800d1349003e0248001000e005c0098936800f00440038025001e002401e8c97125600240308026801f00540244007802201240078006804f300437884f5113e00ec2534007992e12cc012848d03a200249a5803d113e30044958a730e22041c42a857b00423e2400387670916057c403400f801e0002012d3ef2b1224c400ac001001201140368033016e016c013833d00a2142c5af400f808a01b401980b700b6009c06a804680130024058400d82be001a004c001002a0114093800f167a004449b800d25b60024a7b86ef113a04a451f8cbf012e249a004c00d25b6002405184f5002224dc0008015004a571c378889f113a1e3451f8039011a55fa012c00d09ea003c0008015008a07ac2b1805f1eca085c34d8345007e4cfc191400f8012004449b8001001a005402286111a3a00ac2b18fd701de0094007805f0a56500427980550812016c03382190051003e0068009010e003c377402580a64b6a006c04b002a0004006855b005e12bc01283c50b260192017c5070a1601940218026804b012c02284ab095e023c1e180570102031415c400d80120094ae380010de2227c539801100960054022804f001a00b4077802b1eca1c3c1a284f5013e12bc6458e3b027e00bc275402d80e6470c0e2400d809605947d4800d0a0e0f22012c01500120004022802d011602541a2805b004a42dc68e84f50056102407784f0805718440158d1c802b00d400a8011126e00dc830800f124d00de0088037000200b4020809300e900de0048414806b00540048001006a571c379889d002224dc74f801d126224b403180b4806b012c00a800900020114042802500d201dc01a86111a3a016c01b84090a0e39f41df95a2802b01ac02c80092b8e01c400a93fd21dd01c600080a700d603c403895c70012004449b80590de2227c452889d149a22244328a3f1c66145c9f684f5216e300411a8927001242dc000831b1ca223a4496893103960cac538806e80d701640538009000201140168099008201fc1a2809300d63d9485b86110146166c30a93c5078255fc817807c80b3029c0048001010a012c0b28fa92b8e016428584f501363004308807a814f0024008841480071c5c00140a181f6000a01fc03f0005027e8668002813b2b6c001409b838e000a04cc0f70005025611e80028127055c001408f811e000a046c7950005022e2058002810b048c0014083a95e000a040c23f000501fe4ec800280fb4bb4001407b8886000a03cc4710005001e003818e80ef439c00140759a02000a039c0cb000501c6215800280df001c7be406d9e1a000a035d0e5000501a69bd800280cb4fcc001405d8126000a02dd02b0005015e795800280a301fc001404b80fa000a022c2a70005010e0d280028083068c0014035832a000a016c30b000500260088008804b000c00082a7219e08f2004c0b1001224da00ec003054e1574078842b010900260018001054e007401680090ab6171c9d88025000618dc32c835b01d201e411f8f108063312c00140098006002400e80010dde22746258e9e8013000c00082a7003a00b4ae386f1113a28fc357806f006200243968663049e4e62004c92d124e001cae386f1114e212c44e8a3f114a219444f8a4d00020c6c4748c6b21de13e40718e4d06fa00245a2403180060004153802d00fa491c92880f30a161962016c0030616068c0ab8030803b0074058401f803e24ba00ec01d005a001449b402d8006000400e806f054e01f4377889f10aa29ccae3803524a202740168e3b00a213c460080b7125601d44974035800613d42858507071e009c05b80ca805b000c025807d00de494404e8e3b0dd613ac2789045236a050414084590651007e00385490e1e041c000831b1f12007a002d5c7124e008c002401d8162007449b81eb00470004009801788f2000a009c0030dde227451f8001016e0a9c009847101aa2a3c1b88a93071a1cb427981430cc6005a00ec003061600041538f2b068a40ac01995891ec9005e302840f0bfa00b40a5401380061bbc44f8a7300020d1481590b701b218ec27a8112800b5624877400180220004ae38003126e02c40098017000a068c2ad85cb0172039430880eb0cc654dc95388c0800b1bbc058801d0026005c44f889d14e601dc51f900d000a01b200bc9370356005c49b401385e2004c00ec93705e2007403781ab00060004ae385cf016200f417a8035081602e461c81a31e324014308839b021e0b7401184d1068a145c5184035806a198c52140358006173c0b98171200a4bb401a809526f500d62e780410dba1b54145803500b901060aa847a806f000c2198431013900b616c80028047028404f930b2452355200ec2f1126e00740d48936803b12cc0588017003a000c000803d2b8e0bd42ea8adb0346055c4c393b1021e284416e810d015a49ba00ec92700020c04489892d12561bbc27c8b11113e) (ReplayFast.packedGroup 3 0x22400880b10002002401e4001800600140008045024d00160058005000e1bc445288651112227c3c68a7300020c6c4b593ad12e625e408e8c010e2226dc2f78d73210a10fa005c005000e24b449780911261001e0038005126e1bc444e8a3f114a219444f892d125e4e642a78b8304ca0dfc0264007800e249c0018001001624dc00d892c801701042ea80a1003219640288064800f000c000809d0039001600180310001000e0588011000e000c377889f0f1a227451f800514e60e3c27a8937014a028c01c92da800b00040468004800f001cac48f6500124d2c44f8a7310aa001cac4801f1255)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1006,Z1879,Z2739⟩,⟨⟨(R Z468 u66 66),Z3824,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1187 u8 8) u32 32),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u6 Z648 6),Z4052,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1385 27),Z2346,(R (R Z3099 u122 122) u123 123)⟩,⟨Z847,(R Z1558 u32 32),Z2568,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),(R u6 Z1921 6),Z2761⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,(R u57 (R u27 Z1232 27) 57),Z2156,Z2849⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R u48 Z2392 48),(R (R Z3206 u122 122) u125 125)⟩,⟨Z884,(R u65 Z1679 65),Z2606,Z3417⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3749,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1097 70),(R u7 Z1962 7),Z2785⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R Z1294 u58 58),(R (R Z2195 u44 44) u59 59),Z2889⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),(R Z3261 u125 125)⟩,⟨Z925,Z1725,(R Z2644 u123 123),Z3491⟩⟩,⟨⟨⟨Z433,Z3786,Z433,Z433⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2805⟩,⟨⟨Z607,Z4030,Z607,Z607⟩,(R u27 Z1327 27),(R (R Z2275 u100 100) u112 112),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z802 1),Z4152,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R u121 Z2523 121),Z3323⟩,⟨Z979,(R Z1772 u3 3),(R Z2698 u100 100),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u109 Z1886 109),(R Z2748 u125 125)⟩,⟨⟨(R Z473 u66 66),Z3829,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1196,(R u57 Z2080 57),Z2835⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u109 Z2361 109),(R Z3104 u122 122)⟩,⟨Z858,(R (R Z1582 u91 91) u96 96),Z2574,Z3380⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3707,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2766⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3864,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1251 121),(R Z2165 u105 105),Z2855⟩,⟨⟨(R u7 Z697 7),(R (R Z4092 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R u109 Z2420 109),Z3231⟩,⟨(R Z894 u66 66),Z1693,(R (R Z2618 u52 52) u59 59),Z3427⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3760,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u7 Z1971 7),Z2790⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,Z1298,(R (R Z2217 u105 105) u123 123),Z2895⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,Z1487,(R u57 Z2493 57),Z3295⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1742 u66 66) u100 100),Z2675,Z3512⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3792,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1146 71),Z2005,Z2809⟩,⟨⟨(R u109 Z616 109),(R (R Z4035 u32 32) u96 96),(R u109 Z616 109),(R u109 Z616 109)⟩,(R u27 Z1336 27),(R u109 Z2317 109),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z821 65),Z4156,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),(R u121 Z2531 121),Z3328⟩,⟨Z990,Z1789,Z2707,Z3572⟩⟩⟩,⟨⟨⟨⟨Z141,Z3653,Z141,Z141⟩,Z1039,(R Z1901 u69 69),Z2753⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,(R (R Z1214 u72 72) u96 96),Z2124,Z2839⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2372,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z868 u2 2),(R u1 Z1644 1),Z2583,Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),(R u70 Z1944 70),Z2771⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,(R Z1263 u91 91),(R Z2169 u122 122),Z2862⟩,⟨⟨(R u7 Z704 7),(R (R Z4098 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2425,(R (R Z3236 u59 59) u64 64)⟩,⟨Z898,Z1699,Z2623,Z3443⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3773,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2794⟩,⟨⟨Z577,(R (R Z4019 u32 32) u96 96),Z577,Z577⟩,Z1307,(R (R Z2222 u105 105) u123 123),Z2903⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4129,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1499,(R u57 Z2502 57),(R (R Z3314 u96 96) u112 112)⟩,⟨Z951,Z1746,Z2682,Z3521⟩⟩,⟨⟨⟨Z451,Z3806,Z451,Z451⟩,(R u71 Z1153 71),(R u48 (R u36 Z2022 36) 48),Z2814⟩,⟨⟨(R u109 Z625 109),Z4042,(R u109 Z625 109),(R u109 Z625 109)⟩,(R (R u27 Z1347 27) u59 59),(R (R u109 (R Z2327 u105 105) 109) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4160,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2547,Z3337⟩,⟨Z997,(R (R Z1797 u67 67) u100 100),(R Z2724 u61 61),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3661,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1048,(R u6 Z1914 6),Z2757⟩,⟨⟨(R u27 Z493 27),Z3841,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),Z2844⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1426 u91 91) u96 96),(R u48 Z2387 48),Z3198⟩,⟨Z876,(R u1 Z1653 1),(R Z2591 u122 122),Z3410⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3721,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),(R u70 Z1950 70),Z2781⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1286,Z2185,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,(R u48 Z2450 48),Z3257⟩,⟨(R u27 Z907 27),(R u36 Z1707 36),Z2632,Z3470⟩⟩,⟨⟨⟨Z424,Z3780,Z424,Z424⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2801⟩,⟨⟨Z583,Z4026,Z583,Z583⟩,(R Z1319 u122 122),Z2265,Z2908⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,Z1512,Z2511,Z3318⟩,⟨(R Z973 u52 52),(R u36 Z1752 36),Z2691,Z3546⟩⟩,⟨⟨⟨Z459,Z3816,Z459,Z459⟩,Z1163,Z2040,Z2819⟩,⟨⟨(R u6 Z641 6),Z4046,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1378 27),(R u48 Z2341 48),Z3095⟩,⟨⟨(R u65 Z837 65),Z4164,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R (R Z2562 u52 52) u58 58),Z3352⟩,⟨Z1001,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2729,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,(R u109 Z1880 109),Z2742⟩,⟨⟨(R Z469 u66 66),Z3826,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1189 u8 8) u32 32),(R u57 Z2072 57),Z2829⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2348,(R (R Z3100 u122 122) u123 123)⟩,⟨Z849,Z1575,Z2570,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3699,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,(R u6 Z1923 6),Z2762⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,(R u57 Z1234 57),Z2158,Z2850⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),Z2399,(R (R Z3207 u122 122) u125 125)⟩,⟨Z886,(R u65 Z1682 65),Z2607,Z3420⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1099 70),(R u7 Z1965 7),Z2786⟩,⟨⟨Z562,Z3883,Z562,Z562⟩,(R Z1295 u58 58),Z2201,Z2890⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R (R u48 (R Z2461 u44 44) 48) u64 64),(R (R Z3263 u123 123) u125 125)⟩,⟨Z928,Z1727,(R Z2645 u123 123),Z3495⟩⟩,⟨⟨⟨Z434,Z3787,Z434,Z434⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2806⟩,⟨⟨(R u109 Z610 109),Z4031,(R u109 Z610 109),(R u109 Z610 109)⟩,(R u27 Z1330 27),(R u109 Z2304 109),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),Z4153,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R u121 Z2525 121),Z3324⟩,⟨Z981,Z1783,(R Z2699 u100 100),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u109 Z1889 109),(R Z2750 u125 125)⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,Z1202,(R Z2086 u45 45),Z2836⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u109 Z2362 109),Z3158⟩,⟨Z860,(R (R Z1583 u91 91) u96 96),Z2577,Z3382⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3708,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2767⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3866,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1252 121),(R (R Z2166 u105 105) u122 122),Z2856⟩,⟨⟨(R u7 Z700 7),(R (R Z4095 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u109 Z2421 109),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z895 u66 66),(R u36 Z1695 36),(R (R Z2619 u52 52) u59 59),Z3434⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u7 Z1973 7),Z2791⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1300,(R Z2218 u105 105),Z2896⟩,⟨⟨Z739,Z4126,Z739,Z739⟩,Z1488,(R u57 Z2496 57),Z3301⟩,⟨(R (R Z948 u67 67) u91 91),(R (R Z1743 u66 66) u100 100),Z2677,Z3515⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3801,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1148 71),Z2011,Z2811⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R (R u27 Z1344 27) u59 59),(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),(R u121 Z2532 121),Z3331⟩,⟨Z992,(R (R Z1794 u67 67) u100 100),Z2713,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3654,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1041,Z1905,Z2754⟩,⟨⟨(R u27 Z484 27),Z3837,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1216,Z2126,Z2840⟩,⟨⟨(R u70 Z673 70),(R (R Z4077 u32 32) u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1422 u91 91) u96 96),Z2374,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z872,(R u1 Z1647 1),Z2586,Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3716,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),(R u70 Z1946 70),Z2776⟩,⟨⟨Z533,Z3875,Z533,Z533⟩,Z1269,Z2170,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),(R (R Z4099 u32 32) u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,Z2427,Z3245⟩,⟨Z902,Z1701,Z2624,Z3445⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3775,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1118 7),(R u7 Z1978 7),Z2796⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1312,Z2252,Z2904⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4130,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1500,(R u57 Z2503 57),(R (R Z3315 u96 96) u112 112)⟩,⟨Z952,(R u36 Z1748 36),Z2684,Z3522⟩⟩,⟨⟨⟨Z453,Z3810,Z453,Z453⟩,(R u71 Z1155 71),(R u36 Z2023 36),Z2815⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R (R u109 (R Z2328 u105 105) 109) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4161,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),Z2548,Z3339⟩,⟨Z998,(R u36 Z1800 36),(R Z2725 u61 61),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),(R u6 Z1915 6),Z2758⟩,⟨⟨(R Z496 u3 3),Z3854,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),Z2845⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,(R u48 Z2388 48),Z3199⟩,⟨Z878,(R u65 Z1670 65),(R Z2592 u122 122),Z3412⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3722,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),(R u70 Z1951 70),Z2782⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1291 u58 58),(R (R Z2191 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4116,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R (R u48 (R Z2456 u44 44) 48) u64 64),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u27 Z913 27),Z1710,Z2633,Z3472⟩⟩,⟨⟨⟨Z425,Z3782,Z425,Z425⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2802⟩,⟨⟨Z586,Z4027,Z586,Z586⟩,(R Z1320 u122 122),(R (R Z2270 u100 100) u112 112),Z2909⟩,⟨⟨(R u1 Z795 1),Z4149,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R u121 Z2516 121),Z3319⟩,⟨(R Z975 u52 52),(R u36 Z1754 36),(R Z2694 u100 100),Z3550⟩⟩,⟨⟨⟨Z460,Z3817,Z460,Z460⟩,Z1170,(R (R (R Z2059 u72 72) u100 100) u112 112),Z2820⟩,⟨⟨(R u6 Z642 6),Z4047,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1379 27),(R u48 Z2342 48),Z3096⟩,⟨⟨Z840,Z4165,Z840,Z840⟩,Z1550,(R (R Z2563 u52 52) u58 58),Z3353⟩,⟨Z1002,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2730,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R u109 Z1883 109),Z2745⟩,⟨⟨(R Z471 u66 66),Z3827,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1190,(R u57 Z2074 57),Z2833⟩,⟨⟨(R u6 Z651 6),Z4056,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R Z2354 u45 45),(R (R Z3101 u122 122) u123 123)⟩,⟨Z854,Z1576,Z2571,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3701,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2764⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3862,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1235 57),Z2161,Z2853⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),Z2401,(R (R Z3209 u122 122) u125 125)⟩,⟨Z889,(R u65 Z1685 65),(R (R Z2615 u52 52) u59 59),Z3424⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),(R u7 Z1967 7),Z2787⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,Z1296,Z2203,Z2892⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2488,Z3291⟩,⟨Z931,Z1736,(R Z2646 u123 123),Z3505⟩⟩,⟨⟨⟨Z437,Z3789,Z437,Z437⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2807⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R u27 Z1333 27),(R u109 Z2306 109),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z811 1),Z4154,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R u121 Z2528 121),Z3325⟩,⟨Z982,Z1784,Z2700,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R u109 Z1892 109),(R Z2751 u125 125)⟩,⟨⟨(R u27 Z477 27),Z3831,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1210 u72 72) u96 96),Z2117,Z2837⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u109 Z2363 109),Z3178⟩,⟨Z863,(R (R Z1585 u91 91) u96 96),Z2579,Z3384⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3710,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1071 6),(R u70 Z1940 70),Z2768⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,(R u121 Z1260 121),(R (R Z2167 u105 105) u122 122),Z2857⟩,⟨⟨(R u7 Z701 7),(R (R Z4096 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R u109 Z2422 109),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z896 u66 66),(R u36 Z1696 36),(R Z2620 u59 59),Z3437⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R u7 Z1974 7),Z2792⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,Z1301,(R (R Z2219 u105 105) u123 123),Z2897⟩,⟨⟨(R u48 Z746 48),Z4127,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R u57 Z2497 57),(R Z3311 u112 112)⟩,⟨(R (R Z949 u67 67) u91 91),(R Z1744 u66 66),Z2678,Z3517⟩⟩,⟨⟨⟨Z448,Z3803,Z448,Z448⟩,(R u71 Z1150 71),(R u48 (R u36 Z2016 36) 48),Z2812⟩,⟨⟨(R u109 Z619 109),Z4038,(R u109 Z619 109),(R u109 Z619 109)⟩,(R (R u27 Z1345 27) u59 59),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3052⟩,⟨⟨(R u65 Z826 65),Z4158,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u96 96),Z2537,Z3333⟩,⟨Z993,(R (R Z1795 u67 67) u100 100),(R Z2721 u61 61),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3656,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1043,(R u6 Z1909 6),Z2755⟩,⟨⟨(R u27 Z486 27),Z3839,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1220 27) 57),Z2135,Z2841⟩,⟨⟨(R u70 Z674 70),Z4079,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1423 u91 91) u96 96),(R Z2381 u112 112),(R (R Z3183 u58 58) u61 61)⟩,⟨Z873,(R u1 Z1649 1),(R Z2588 u122 122),Z3390⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3718,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1077 6),(R u70 Z1947 70),Z2777⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,Z1275,Z2181,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),(R (R Z4100 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R Z2433 u112 112),Z3246⟩,⟨(R u27 Z903 27),(R u36 Z1704 36),Z2626,Z3446⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3776,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1120 7),(R u71 Z1988 71),Z2797⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R Z1317 u122 122),Z2253,Z2906⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4131,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1502 u32 32),(R u57 Z2505 57),(R (R Z3316 u96 96) u112 112)⟩,⟨Z954,(R u36 Z1749 36),Z2686,Z3524⟩⟩,⟨⟨⟨Z454,Z3811,Z454,Z454⟩,(R u71 Z1156 71),(R u48 Z2025 48),Z2817⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,Z1375,Z2329,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z834 65),Z4162,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),Z2551,Z3341⟩,⟨Z999,(R (R (R u36 Z1820 36) u44 44) u52 52),(R Z2726 u61 61),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3665,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),(R u6 Z1918 6),Z2759⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2143 u44 44) u58 58),Z2846⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,Z1439,(R u48 Z2389 48),Z3200⟩,⟨Z880,(R u65 Z1673 65),(R Z2593 u122 122),Z3413⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3724,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),Z1952,Z2783⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1292 u58 58),(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨(R u71 Z723 71),Z4117,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R (R u48 (R Z2458 u44 44) 48) u64 64),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u27 Z916 27),(R Z1718 u2 2),(R Z2641 u123 123),Z3477⟩⟩,⟨⟨⟨Z428,Z3783,Z428,Z428⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2803⟩,⟨⟨Z592,Z4028,Z592,Z592⟩,(R Z1321 u122 122),(R (R Z2271 u100 100) u112 112),Z2910⟩,⟨⟨(R u1 Z798 1),Z4150,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,(R u121 Z2519 121),Z3320⟩,⟨(R Z976 u52 52),Z1760,(R Z2696 u100 100),Z3563⟩⟩,⟨⟨⟨Z463,Z3818,Z463,Z463⟩,Z1176,(R (R (R Z2062 u72 72) u100 100) u112 112),Z2821⟩,⟨⟨(R u6 Z644 6),Z4049,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1383 27),(R u48 Z2343 48),Z3097⟩,⟨⟨Z845,Z4166,Z845,Z845⟩,(R u27 Z1552 27),(R (R Z2565 u52 52) u58 58),Z3355⟩,⟨Z1003,Z1852,Z2736,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3620,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1027 u5 5),Z1884,(R Z2747 u125 125)⟩,⟨⟨(R Z472 u66 66),Z3828,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1193,(R u57 Z2078 57),Z2834⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u109 Z2360 109),(R (R Z3102 u122 122) u123 123)⟩,⟨Z856,(R (R Z1581 u91 91) u96 96),Z2573,Z3378⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3703,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1065 6),(R u6 Z1925 6),Z2765⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3863,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1249 121),(R (R Z2164 u105 105) u122 122),Z2854⟩,⟨⟨(R u7 Z695 7),(R (R Z4091 u32 32) u96 96),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R u109 Z2419 109),Z3211⟩,⟨(R Z892 u66 66),(R Z1687 u105 105),(R (R Z2616 u52 52) u59 59),Z3425⟩⟩,⟨⟨⟨Z391,Z3759,Z391,Z391⟩,(R u70 Z1102 70),(R u7 Z1968 7),Z2788⟩,⟨⟨Z568,Z3885,Z568,Z568⟩,Z1297,Z2214,Z2894⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u57 Z2490 57),Z3292⟩,⟨Z937,(R (R Z1741 u66 66) u100 100),Z2674,Z3509⟩⟩,⟨⟨⟨Z440,Z3791,Z440,Z440⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2808⟩,⟨⟨(R u109 Z613 109),Z4034,(R u109 Z613 109),(R u109 Z613 109)⟩,(R u27 Z1334 27),(R u109 Z2311 109),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z814,Z4155,Z814,Z814⟩,(R Z1528 u96 96),(R u121 Z2529 121),Z3327⟩,⟨Z988,Z1786,Z2704,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3652,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1037,(R u109 Z1895 109),(R Z2752 u125 125)⟩,⟨⟨(R u27 Z480 27),Z3833,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1213 u72 72) u96 96),Z2122,Z2838⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u109 Z2365 109),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z866 u2 2),(R Z1586 u91 91),Z2580,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),(R u70 Z1941 70),Z2770⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,(R u121 Z1261 121),(R (R Z2168 u105 105) u122 122),Z2859⟩,⟨⟨(R u7 Z703 7),(R (R Z4097 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R u109 Z2424 109),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z897 u66 66),Z1698,Z2621,Z3441⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3767,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),(R u7 Z1976 7),Z2793⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1303,(R (R Z2220 u105 105) u123 123),Z2902⟩,⟨⟨(R u48 Z752 48),Z4128,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1491,(R u57 Z2499 57),(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1745 u66 66) u100 100),Z2680,Z3519⟩⟩,⟨⟨⟨Z450,Z3805,Z450,Z450⟩,(R u71 Z1152 71),(R u48 Z2019 48),Z2813⟩,⟨⟨(R u109 Z622 109),Z4041,(R u109 Z622 109),(R u109 Z622 109)⟩,(R (R u27 Z1346 27) u59 59),(R (R u109 Z2326 109) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4159,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1533 u96 96),Z2541,Z3335⟩,⟨Z995,(R (R Z1796 u67 67) u100 100),(R Z2722 u61 61),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3658,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1045,(R u6 Z1912 6),Z2756⟩,⟨⟨(R u27 Z490 27),Z3840,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),Z2843⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1424 u91 91) u96 96),Z2382,(R (R Z3184 u58 58) u64 64)⟩,⟨Z875,(R u1 Z1650 1),(R Z2589 u122 122),Z3408⟩⟩,⟨⟨⟨Z368,Z3719,Z368,Z368⟩,(R u70 Z1086 70),(R u70 Z1949 70),Z2780⟩,⟨⟨Z544,Z3877,Z544,Z544⟩,Z1277,Z2183,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z717 71),(R (R Z4101 u32 32) u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R u48 Z2437 48),Z3247⟩,⟨Z905,(R u36 Z1705 36),Z2630,Z3469⟩⟩,⟨⟨⟨Z421,Z3778,Z421,Z421⟩,(R u7 Z1122 7),(R u71 Z1991 71),Z2800⟩,⟨⟨Z580,Z4025,Z580,Z580⟩,(R Z1318 u122 122),Z2259,Z2907⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4147,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R Z1505 u32 32),(R u57 Z2506 57),Z3317⟩,⟨Z963,(R u36 Z1751 36),Z2688,Z3545⟩⟩,⟨⟨⟨Z457,Z3813,Z457,Z457⟩,Z1158,(R u48 (R u36 Z2028 36) 48),Z2818⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1377 27),(R u48 Z2340 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4163,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),Z2560,Z3351⟩,⟨Z1000,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2727,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3668,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1055 u69 69),(R u6 Z1920 6),Z2760⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,(R u57 (R u27 Z1231 27) 57),Z2154,Z2847⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R Z1450 u61 61),(R u48 Z2390 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z882,(R u65 Z1676 65),Z2594,Z3415⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3746,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1095 70),Z1958,Z2784⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,(R Z1293 u58 58),(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R (R u48 Z2459 48) u64 64),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z921 u3 3),Z1724,(R Z2642 u123 123),Z3488⟩⟩,⟨⟨⟨Z431,Z3784,Z431,Z431⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2804⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4029,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1325 27),(R (R Z2274 u100 100) u112 112),Z2911⟩,⟨⟨(R u1 Z800 1),Z4151,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R u121 Z2522 121),Z3321⟩,⟨(R Z977 u52 52),Z1763,(R Z2697 u100 100),Z3564⟩⟩,⟨⟨⟨Z466,Z3823,Z466,Z466⟩,(R (R Z1184 u8 8) u32 32),(R (R (R Z2063 u72 72) u100 100) u112 112),Z2823⟩,⟨⟨(R u6 Z647 6),(R (R Z4050 u32 32) u96 96),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1384 27),(R u48 Z2345 48),Z3098⟩,⟨⟨Z846,Z4167,Z846,Z846⟩,(R u27 Z1553 27),(R (R Z2567 u52 52) u58 58),Z3372⟩,⟨Z1004,(R (R Z1874 u5 5) u45 45),Z2738,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
